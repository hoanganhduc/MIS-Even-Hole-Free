import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperS6bGlobal
import Statements.PaperS6bEnc

/-!
# Section 6.1.5: the sets `U`, `T`, `M`, lem:route-boundary and lem:route-cut

Proofs of `Statement.routeCutComponents` (paper.tex 2842) and, for an even-hole-free whole
graph, of the statements `zoneFacts` (2746-2753), `routeBoundary` (2757-2760) and `routeCut`
(2787-2789), from `approach_zone`, `common_zone`, `one_route_region` and `zone_cut` of
`OrderedGoal`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## Pendant vertices -/

section Pendant

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two old vertices are adjacent in the pendant graph iff they are adjacent in `G`. -/
theorem p5_adj_ll {c : Fin 3 → V} {u v : V} :
    (pendantGraph G c).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  unfold pendantGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => h.ne (Sum.inl.inj e), Or.inl h⟩

/-- The pendant vertex `i` is adjacent exactly to `c i`. -/
theorem p5_adj_lr {c : Fin 3 → V} {u : V} {i : Fin 3} :
    (pendantGraph G c).Adj (Sum.inl u) (Sum.inr i) ↔ u = c i := by
  unfold pendantGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.elim
  · intro h
    exact ⟨Sum.inl_ne_inr, Or.inl h⟩

/-- Two pendant vertices are not adjacent. -/
theorem p5_adj_rr {c : Fin 3 → V} {i j : Fin 3} :
    ¬ (pendantGraph G c).Adj (Sum.inr i) (Sum.inr j) := by
  unfold pendantGraph
  rw [SimpleGraph.fromRel_adj]
  rintro ⟨_, h | h⟩
  · exact h
  · exact h

/-- A vertex set together with the pendant vertices attached to it. -/
def p5_lift (c : Fin 3 → V) (R : Finset V) : Finset (V ⊕ Fin 3) :=
  R.disjSum (Finset.univ.filter (fun k => c k ∈ R))

theorem p5_lift_inl {c : Fin 3 → V} {R : Finset V} {u : V} :
    (Sum.inl u : V ⊕ Fin 3) ∈ p5_lift c R ↔ u ∈ R := by
  unfold p5_lift
  exact Finset.inl_mem_disjSum

theorem p5_lift_inr {c : Fin 3 → V} {R : Finset V} {k : Fin 3} :
    (Sum.inr k : V ⊕ Fin 3) ∈ p5_lift c R ↔ c k ∈ R := by
  unfold p5_lift
  rw [Finset.inr_mem_disjSum, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The lift of a component of `G[W \ S]` is closed under adjacency in the pendant graph. -/
theorem p5_lift_closed {c : Fin 3 → V} {W S R : Finset V} (piece : Piece G (W \ S) R) :
    ∀ s ∈ p5_lift c R, ∀ s' ∈ (W \ S).disjSum (Finset.univ : Finset (Fin 3)),
      (pendantGraph G c).Adj s s' → s' ∈ p5_lift c R := by
  intro s hs s' hs' adj
  rcases s with u | k <;> rcases s' with v | l
  · exact p5_lift_inl.mpr (piece.2.2 u (p5_lift_inl.mp hs) v (Finset.inl_mem_disjSum.mp hs')
      (p5_adj_ll.mp adj))
  · have e : u = c l := p5_adj_lr.mp adj
    have uR : u ∈ R := p5_lift_inl.mp hs
    rw [e] at uR
    exact p5_lift_inr.mpr uR
  · have e : v = c k := p5_adj_lr.mp adj.symm
    have cR : c k ∈ R := p5_lift_inr.mp hs
    rw [← e] at cR
    exact p5_lift_inl.mpr cR
  · exact (p5_adj_rr adj).elim

end Pendant

/-- paper.tex 2842: the pendant form of the separation is the statement that every
component of `W - S` contains `c i` for at most one index `i`; for injective `c` this means
at most one of the three vertices. -/
theorem routeCutComponents_holds : Statement.routeCutComponents := by
  intro V _ _ G _ W S c
  constructor
  · intro sep C piece i j ij hi hj
    have domInl (u : V) (hu : u ∈ C) :
        (Sum.inl u : V ⊕ Fin 3) ∈ (W \ S).disjSum (Finset.univ : Finset (Fin 3)) :=
      Finset.inl_mem_disjSum.mpr (piece.1 hu)
    have domInr (k : Fin 3) :
        (Sum.inr k : V ⊕ Fin 3) ∈ (W \ S).disjSum (Finset.univ : Finset (Fin 3)) :=
      Finset.inr_mem_disjSum.mpr (Finset.mem_univ k)
    have start : (Sum.inl (c i) : V ⊕ Fin 3) ∈
        region (pendantGraph G c) ((W \ S).disjSum (Finset.univ : Finset (Fin 3))) (Sum.inr i) :=
      region_step (pendantGraph G c) (region_self (pendantGraph G c) (domInr i))
        (domInl _ hi) (p5_adj_lr.mpr rfl).symm
    obtain ⟨L, g, g0, gL, inside, edges⟩ := piece.2.1.2 (c i) hi (c j) hj
    have along (k : ℕ) (hk : k ≤ L) : (Sum.inl (g k) : V ⊕ Fin 3) ∈
        region (pendantGraph G c) ((W \ S).disjSum (Finset.univ : Finset (Fin 3)))
          (Sum.inr i) := by
      induction k with
      | zero =>
        rw [g0]
        exact start
      | succ m ih =>
        exact region_step (pendantGraph G c) (ih (by omega)) (domInl _ (inside _ hk))
          (p5_adj_ll.mpr (edges m (by omega)))
    have fin := along L le_rfl
    rw [gL] at fin
    have last : (Sum.inr j : V ⊕ Fin 3) ∈
        region (pendantGraph G c) ((W \ S).disjSum (Finset.univ : Finset (Fin 3))) (Sum.inr i) :=
      region_step (pendantGraph G c) fin (domInr j) (p5_adj_lr.mpr rfl)
    exact sep _ (region_piece (pendantGraph G c) (domInr i)) i j ij
      (region_self (pendantGraph G c) (domInr i)) last
  · intro comp C' piece' i j ij hi hj
    have ne : (Sum.inr j : V ⊕ Fin 3) ∉ ({Sum.inr i} : Finset (V ⊕ Fin 3)) := by
      intro h
      exact ij (Sum.inr.inj (Finset.mem_singleton.mp h)).symm
    obtain ⟨u, hu, ui, v, hv, vi, adj⟩ := joined_exit (pendantGraph G c)
      (D := ({Sum.inr i} : Finset (V ⊕ Fin 3))) piece'.2.1
      ⟨Sum.inr i, hi, Finset.mem_singleton_self _⟩ ⟨Sum.inr j, hj, ne⟩
    rw [Finset.mem_singleton.mp ui] at adj
    have ciDom : c i ∈ W \ S := by
      rcases v with v | l
      · have e : v = c i := p5_adj_lr.mp adj.symm
        have vd : v ∈ W \ S := Finset.inl_mem_disjSum.mp (piece'.1 hv)
        rw [e] at vd
        exact vd
      · exact (p5_adj_rr adj).elim
    have rpiece : Piece G (W \ S) (region G (W \ S) (c i)) := region_piece G ciDom
    have closed := p5_lift_closed (c := c) rpiece
    have inL : (Sum.inr i : V ⊕ Fin 3) ∈ p5_lift c (region G (W \ S) (c i)) :=
      p5_lift_inr.mpr (region_self G ciDom)
    have jn : (Sum.inr j : V ⊕ Fin 3) ∈ p5_lift c (region G (W \ S) (c i)) := by
      by_contra out
      obtain ⟨u', hu', uin, v', hv', vout, adj'⟩ := joined_exit (pendantGraph G c)
        (D := p5_lift c (region G (W \ S) (c i))) piece'.2.1
        ⟨Sum.inr i, hi, inL⟩ ⟨Sum.inr j, hj, out⟩
      exact vout (closed u' uin v' (piece'.1 hv') adj')
    exact comp _ rpiece i j ij (region_self G ciDom) (p5_lift_inr.mp jn)

/-! ## From the properties of lem:route-naming to `FullLabels` -/

section Zone

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem p5_mem_rim {U D : Finset V} {t : V} :
    t ∈ rim G U D ↔ t ∈ U ∧ t ∉ D ∧ ∃ z ∈ D, G.Adj z t := by
  unfold rim
  rw [Finset.mem_inter, mem_setNbhd G]

theorem p5_mem_closed {J S : Finset V} {u : V} :
    u ∈ closedSetNbhdIn G J S ↔ u ∈ S ∨ u ∈ rim G J S := by
  unfold closedSetNbhdIn
  exact Finset.mem_union

/-- The region of a vertex outside the set is empty. -/
theorem p5_region_out {S : Finset V} {x : V} (h : x ∉ S) : region G S x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  have r : Reach G (fun z => z ∈ S) x u := by
    classical
    simpa [EHFMinimumEdge.region] using hu
  obtain ⟨n, p, first, _, mem, _⟩ := r
  exact h (first ▸ mem 0 (Nat.zero_le _))

/-- In a connected set `E ⊆ D` with a neighbor of `z`, an induced path ends at a prescribed
vertex and has its first vertex as its only neighbor of `z`. -/
theorem p5_first_path {D E : Finset V} {z v e : V} (sub : E ⊆ D) (conn : Joined G E)
    (hv : v ∈ E) (zv : G.Adj z v) (he : e ∈ E) :
    ∃ (g : ℕ → V) (d : ℕ), OnPath G D g (d + 1) ∧ (∀ j ≤ d, g j ∈ E) ∧ g d = e ∧
      ∀ j ≤ d, G.Adj z (g j) ↔ j = 0 := by
  obtain ⟨L, p, p0, pL, inside, step, inj, chord⟩ :=
    exists_chordless G (fun u => u ∈ E) (conn.2 v hv e he)
  have z0 : G.Adj z (p 0) := by
    rw [p0]
    exact zv
  have rL : Nat.findGreatest (fun k => G.Adj z (p k)) L ≤ L := Nat.findGreatest_le L
  have rz : G.Adj z (p (Nat.findGreatest (fun k => G.Adj z (p k)) L)) :=
    Nat.findGreatest_spec (P := fun k => G.Adj z (p k)) (Nat.zero_le L) z0
  have later : ∀ k, Nat.findGreatest (fun k => G.Adj z (p k)) L < k → k ≤ L →
      ¬ G.Adj z (p k) :=
    fun k rk kL => Nat.findGreatest_is_greatest (P := fun k => G.Adj z (p k)) rk kL
  generalize Nat.findGreatest (fun k => G.Adj z (p k)) L = r at rL rz later
  refine ⟨fun k => p (r + k), L - r, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact sub (inside (r + i) (by omega))
  · intro i j ij hj
    refine ⟨fun eq => ?_, ?_, ?_⟩
    · have same := inj (r + i) (r + j) (by omega) (by omega) eq
      omega
    · intro adj
      by_contra gap
      exact chord (r + i) (r + j) (by omega) (by omega) adj
    · intro eq
      subst eq
      show G.Adj (p (r + i)) (p (r + i + 1))
      exact step (r + i) (by omega)
  · intro j hj
    exact inside (r + j) (by omega)
  · show p (r + (L - r)) = e
    rw [show r + (L - r) = L by omega]
    exact pL
  · intro j hj
    constructor
    · intro adj
      by_contra nz
      exact later (r + j) (by omega) (by omega) adj
    · intro eq
      subst eq
      exact rz

/-- The properties (a), (b), (c) of lem:route-naming give `FullLabels` (OrderedGoal 13890). -/
theorem p5_labels {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (props : NamingProps G H a x y z) :
    FullLabels G (outsideIn G H a) x y z := by
  obtain ⟨free, transfer, noEnds⟩ := props
  have freeB (P : Between G (outsideIn G H a) x y) : Missed z P :=
    (missed_iff z P).mpr (free (ofBetween hyp ord P))
  have ends (P : Between G (outsideIn G H a) x y) (E : Finset V) (e : V)
      (sub : E ⊆ outsideIn G H a) (conn : Joined G E) (sees : ∃ v ∈ E, G.Adj z v) (he : e ∈ E)
      (off : ∀ u ∈ E, ∀ i ≤ P.n, u ≠ P.p i) :
      ¬ ((∀ u ∈ E, ∀ i ≤ P.n, G.Adj u (P.p i) ↔ u = e ∧ i = 0) ∨
         (∀ u ∈ E, ∀ i ≤ P.n, G.Adj u (P.p i) ↔ u = e ∧ i = P.n)) := by
    obtain ⟨v, hv, zv⟩ := sees
    obtain ⟨g, d, path, inE, gd, first⟩ := p5_first_path sub conn hv zv he
    have pathW : OnPath G (routeW H a z \
        pathVertices (ofBetween hyp ord P).p (ofBetween hyp ord P).n) g (d + 1) :=
      (onPath_off_iff hyp ord (ofBetween hyp ord P)).mpr
        ⟨path, fun j hj i hi => off (g j) (inE j hj) i hi⟩
    have key (j : ℕ) (hj : j ≤ d) : g j = e ↔ j = d := by
      constructor
      · intro eq
        by_contra ne
        exact (path.2 j d (by omega) (by omega)).1 (eq.trans gd.symm)
      · intro eq
        rw [eq]
        exact gd
    intro bad
    apply noEnds (ofBetween hyp ord P) g d pathW first
    rcases bad with h0 | hn
    · left
      intro j hj i hi
      exact (h0 (g j) (inE j hj) i hi).trans (and_congr_left' (key j hj))
    · right
      intro j hj i hi
      exact (hn (g j) (inE j hj) i hi).trans (and_congr_left' (key j hj))
  refine ⟨freeB, ?_, ?_, ?_⟩
  · intro P Q b f m arm
    obtain ⟨d, armQ⟩ := transfer (ofBetween hyp ord P) (ofBetween hyp ord Q) f m
      ⟨b, (isArmAt_iff_gapArm hyp ord (ofBetween hyp ord P)).mpr arm⟩
    exact ⟨d, (isArmAt_iff_gapArm hyp ord (ofBetween hyp ord Q)).mp armQ⟩
  · intro P E e piece
    obtain ⟨⟨sub, conn, _, sees⟩, last, contacts⟩ := piece
    exact ends P E e sub conn sees last (fun u hu i hi => (contacts u hu i hi).1)
      (Or.inr (fun u hu i hi => (contacts u hu i hi).2))
  · intro P E e piece
    obtain ⟨⟨sub, conn, _, sees⟩, last, contacts⟩ := piece
    have conv (u : V) (hu : u ∈ E) (i : ℕ) (hi : i ≤ P.n) :
        u ≠ P.p i ∧ (G.Adj u (P.p i) ↔ u = e ∧ i = 0) := by
      have c : u ≠ P.p (P.n - (P.n - i)) ∧
          (G.Adj u (P.p (P.n - (P.n - i))) ↔ u = e ∧ P.n - i = P.n) :=
        contacts u hu (P.n - i) (Nat.sub_le _ _)
      rw [show P.n - (P.n - i) = i by omega] at c
      refine ⟨c.1, c.2.trans ?_⟩
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    exact ends P E e sub conn sees last (fun u hu i hi => (conv u hu i hi).1)
      (Or.inl (fun u hu i hi => (conv u hu i hi).2))

/-! ## The sets `U`, `T` of the paper and the zone of OrderedGoal -/

/-- For a neighbor `t` of `z` in `W` and an `xy`-path `P`, the paper's sets `U` and `T`
(defined from `P`) form an `ApproachZone` (OrderedGoal 14063) and a `Zone` (OrderedGoal 13993). -/
theorem p5_zone (ehf : EvenHoleFree G) {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (props : NamingProps G H a x y z)
    {t : V} (tw : t ∈ routeW H a z) (zt : G.Adj z t) (P : Route G (routeW H a z) x y) :
    ApproachZone G (outsideIn G H a) x y z t
        (zoneU G (routeW H a z) P.p P.n t) (zoneT G (routeW H a z) P.p P.n t) ∧
      Zone G (insert x (insert y (outsideIn G H a))) x y t
        (zoneU G (routeW H a z) P.p P.n t) (zoneT G (routeW H a z) P.p P.n t) := by
  have cfg := starts_of_ordering hyp ord
  have labels := p5_labels hyp ord props
  have named : Naming (0 : Fin 3) 1 2 := ⟨by decide, by decide, by decide⟩
  obtain ⟨_, nxz, nyz⟩ := ordering_stable hyp ord
  have weq := routeW_eq hyp ord
  have td : t ∈ outsideIn G H a := by
    have tw' := tw
    rw [weq] at tw'
    rcases Finset.mem_insert.mp tw' with e | r
    · rw [e] at zt
      exact (nxz zt.symm).elim
    rcases Finset.mem_insert.mp r with e | r
    · rw [e] at zt
      exact (nyz zt.symm).elim
    · exact r
  obtain ⟨U, K, az⟩ : ∃ U K, ApproachZone G (outsideIn G H a) x y z t U K :=
    approach_zone (s := ![x, y, z]) (i := 0) (j := 1) (h := 2) cfg named labels td zt
  have zn : Zone G (insert x (insert y (outsideIn G H a))) x y t U K :=
    common_zone (s := ![x, y, z]) (i := 0) (j := 1) (h := 2) ehf cfg named labels az
  have uEq : U = region G (offPath G (outsideIn G H a) P.p (P.n + 1)) t :=
    one_route_region (s := ![x, y, z]) (i := 0) (j := 1) (h := 2) az zn (toBetween hyp ord P)
  have onP (i : ℕ) (hi : i ≤ P.n) : P.p i ∈ pathVertices P.p P.n :=
    mem_pathPortion.mpr ⟨i, Nat.zero_le _, by omega, rfl⟩
  have tOff (i : ℕ) (hi : i ≤ P.n) : t ≠ P.p i := by
    intro e
    apply props.1 P
    refine ⟨i, hi, ?_⟩
    rw [← e]
    exact zt
  have offEq : routeW H a z \ closedSetNbhdIn G (routeW H a z) (pathVertices P.p P.n) =
      offPath G (outsideIn G H a) P.p (P.n + 1) := by
    ext u
    constructor
    · intro hu
      obtain ⟨uW, out⟩ := Finset.mem_sdiff.mp hu
      have notP : u ∉ pathVertices P.p P.n := fun h => out (p5_mem_closed.mpr (Or.inl h))
      have ud : u ∈ outsideIn G H a := by
        have uW' := uW
        rw [weq] at uW'
        rcases Finset.mem_insert.mp uW' with e | r
        · exfalso
          apply notP
          have hx : P.p 0 ∈ pathVertices P.p P.n := onP 0 (Nat.zero_le _)
          rw [P.first] at hx
          rw [e]
          exact hx
        rcases Finset.mem_insert.mp r with e | r
        · exfalso
          apply notP
          have hy : P.p P.n ∈ pathVertices P.p P.n := onP P.n le_rfl
          rw [P.last] at hy
          rw [e]
          exact hy
        · exact r
      refine (mem_offPath G).mpr ⟨ud, fun i hi => ⟨fun e => notP ?_, fun adj => out ?_⟩⟩
      · rw [e]
        exact onP i (by omega)
      · exact p5_mem_closed.mpr (Or.inr (p5_mem_rim.mpr
          ⟨uW, notP, P.p i, onP i (by omega), adj⟩))
    · intro hu
      obtain ⟨ud, far⟩ := (mem_offPath G).mp hu
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [weq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ud)
      · intro h
        rcases p5_mem_closed.mp h with h | h
        · obtain ⟨j, _, hj, e⟩ := mem_pathPortion.mp h
          exact (far j hj).1 e
        · obtain ⟨_, _, w, hw, adj⟩ := p5_mem_rim.mp h
          obtain ⟨j, _, hj, e⟩ := mem_pathPortion.mp hw
          rw [e] at adj
          exact (far j hj).2 adj
  have uZone : zoneU G (routeW H a z) P.p P.n t = U := by
    by_cases sees : SeesPath G t P.p P.n
    · have out : t ∉ offPath G (outsideIn G H a) P.p (P.n + 1) := by
        intro h
        obtain ⟨i, hi, adj⟩ := sees
        exact (((mem_offPath G).mp h).2 i (by omega)).2 adj.symm
      unfold zoneU
      rw [if_pos sees, uEq, p5_region_out out]
    · unfold zoneU
      rw [if_neg sees, offEq]
      exact uEq.symm
  have kZone : zoneT G (routeW H a z) P.p P.n t = K := by
    by_cases sees : SeesPath G t P.p P.n
    · have out : t ∉ offPath G (outsideIn G H a) P.p (P.n + 1) := by
        intro h
        obtain ⟨i, hi, adj⟩ := sees
        exact (((mem_offPath G).mp h).2 i (by omega)).2 adj.symm
      have uEmpty : U = ∅ := by
        rw [uEq]
        exact p5_region_out out
      have kt (k : V) (hk : k ∈ K) : k = t := by
        have m := (az.first k hk).1
        rw [uEmpty] at m
        rcases Finset.mem_insert.mp m with e | e
        · exact e.symm
        · exact (Finset.notMem_empty _ e).elim
      have tk : t ∈ K := by
        obtain ⟨k, hk⟩ := az.ne
        have e := kt k hk
        rw [e] at hk
        exact hk
      unfold zoneT
      rw [if_pos sees]
      exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨tk, kt⟩).symm
    · have tS : t ∈ offPath G (outsideIn G H a) P.p (P.n + 1) := by
        refine (mem_offPath G).mpr ⟨td, fun i hi => ⟨tOff i (by omega), fun adj => ?_⟩⟩
        exact sees ⟨i, by omega, adj.symm⟩
      have tU : t ∈ U := by
        rw [uEq]
        exact region_self G tS
      unfold zoneT
      rw [if_neg sees, uZone]
      ext w
      constructor
      · intro hw
        obtain ⟨wW, wU, u, hu, adj⟩ := p5_mem_rim.mp hw
        rw [weq] at wW
        exact (Finset.mem_union.mp (az.closed u hu w wW adj)).resolve_left wU
      · intro hk
        have wW : w ∈ routeW H a z := by
          rw [weq]
          exact zn.sub (Finset.mem_union_right _ hk)
        have wU : w ∉ U := by
          intro hU
          obtain ⟨d, dn, gap⟩ := zn.gap (toBetween hyp ord P)
          exact az.quiet w hU (toBetween hyp ord P) d dn.le
            ((gap w hk d dn.le).mpr (Or.inl rfl))
        obtain ⟨u, _, uU, v, hv, vU, adj⟩ := joined_exit G (D := U) (az.first w hk).2.1
          ⟨t, Finset.mem_insert_of_mem tU, tU⟩ ⟨w, Finset.mem_insert_self _ _, wU⟩
        have vw : v = w := (Finset.mem_insert.mp hv).resolve_right vU
        rw [vw] at adj
        exact p5_mem_rim.mpr ⟨wW, wU, u, uU, adj⟩
  rw [uZone, kZone]
  exact ⟨az, zn⟩

end Zone

/-! ## The statements -/

/-- paper.tex 2746-2753 for an even-hole-free whole graph. -/
theorem zoneFacts_global : Global.zoneFacts := by
  intro V _ _ G _ H a x y z ehf hyp ord props t tw zt P
  obtain ⟨az, zn⟩ := p5_zone ehf hyp ord props tw zt P
  refine ⟨?_, ?_, zn.hasTip, zn.conn, zn.contains⟩
  · intro Q i hi e
    apply props.1 Q
    refine ⟨i, hi, ?_⟩
    rw [e]
    exact zt
  · intro _ w hw
    obtain ⟨d, dn, gap⟩ := zn.gap (toBetween hyp ord P)
    refine ⟨fun i hi e => ?_, ⟨d, dn.le, (gap w hw d dn.le).mpr (Or.inl rfl)⟩⟩
    exact zn.off (toBetween hyp ord P) w (Finset.mem_union_right _ hw)
      (mem_vertices.mpr ⟨i, hi, e.symm⟩)

/-- lem:route-boundary, paper.tex 2757-2760, for an even-hole-free whole graph. -/
theorem routeBoundary_global : Global.routeBoundary := by
  intro V _ _ G _ H a x y z ehf hyp ord props t tw zt P Q
  obtain ⟨az, zn⟩ := p5_zone ehf hyp ord props tw zt P
  refine ⟨?_, ?_, ?_⟩
  · intro i hi mem
    exact zn.off (toBetween hyp ord Q) _ mem (mem_vertices.mpr ⟨i, hi, rfl⟩)
  · intro u hu i hi adj
    exact az.quiet u hu (toBetween hyp ord Q) i hi adj
  · obtain ⟨d, dn, gap⟩ := zn.gap (toBetween hyp ord Q)
    exact ⟨d, dn, fun w hw i hi => gap w hw i hi⟩

/-- lem:route-cut, paper.tex 2787-2789, for an even-hole-free whole graph. -/
theorem routeCut_global : Global.routeCut := by
  intro V _ _ G _ H a x y z ehf hyp ord props t tw zt
  have cfg := starts_of_ordering hyp ord
  have named : Naming (0 : Fin 3) 1 2 := ⟨by decide, by decide, by decide⟩
  have weq := routeW_eq hyp ord
  obtain ⟨P⟩ : Nonempty (Between G (outsideIn G H a) x y) :=
    starts_route (s := ![x, y, z]) (i := 0) (j := 1) cfg named.1
  obtain ⟨az, zn⟩ := p5_zone ehf hyp ord props tw zt (ofBetween hyp ord P)
  obtain ⟨S, sub, clique, bxy, bxt, byt⟩ := zone_cut ehf zn ⟨P⟩
  refine ⟨S, ?_, clique, ?_⟩
  · rw [weq]
    exact sub
  rw [weq]
  apply (routeCutComponents_holds G _ S ![x, y, t]).mpr
  intro C piece i j ij hi hj
  have blocks : ∀ u v, Blocks G (insert x (insert y (outsideIn G H a))) S u v →
      u ∈ C → v ∈ C → False :=
    fun u v b hu hv => b C (piece.1.trans Finset.sdiff_subset) piece.2.1
      (Finset.disjoint_left.mpr fun w hw => (Finset.mem_sdiff.mp (piece.1 hw)).2) hu hv
  have cases : ∀ i j : Fin 3, i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
  rcases cases i j ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact blocks x y bxy hi hj
  · exact blocks x y bxy hj hi
  · exact blocks x t bxt hi hj
  · exact blocks x t bxt hj hi
  · exact blocks y t byt hi hj
  · exact blocks y t byt hj hi

end EHFPaper
