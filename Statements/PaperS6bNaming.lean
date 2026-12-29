import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperS6bGlobal
import Statements.PaperS6bEnc

/-!
# Section 6.1, first part: routes to an atom, the naming lemma, contacts of the third neighbor

Proofs of the statements of `PaperSec6` (paper.tex 1966-2066) from their `OrderedGoal`
counterparts, with hub-freeness in place of the covered-vertex hypothesis.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Naming

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem p3_mem_nbhdIn {H : Finset V} {a u : V} : u ∈ nbhdIn G H a ↔ u ∈ H ∧ G.Adj a u := by
  unfold nbhdIn
  rw [Finset.mem_inter, mem_nbhd G]

theorem p3_mem_outsideIn {H : Finset V} {a u : V} :
    u ∈ outsideIn G H a ↔ u ∈ H ∧ u ≠ a ∧ ¬ G.Adj a u := by
  show u ∈ H ∩ exterior G a ↔ _
  rw [Finset.mem_inter, mem_exterior G]

/-- paper.tex 1975-1976: an `N(a)`-`A` path with `A` outside `N[a]` has length at least one,
avoids `a`, and its vertices after the first lie outside `N[a]`. -/
theorem p3_setPath_facts {J : Finset V} {a : V} {A : Finset V} (sub : A ⊆ outsideIn G J a)
    {s e : V} (R : Route G J s e) (sp : IsSetPath G (nbhdIn G J a) A R) :
    1 ≤ R.n ∧ (∀ i ≤ R.n, R.p i ≠ a) ∧ ∀ i, 1 ≤ i → i ≤ R.n → R.p i ∈ outsideIn G J a := by
  obtain ⟨front, back⟩ := sp
  have mem : ∀ i ≤ R.n, R.p i ∈ J := fun i hi => R.path.1 i (by omega)
  have a0 : G.Adj a (R.p 0) := (p3_mem_nbhdIn.mp ((front 0 (Nat.zero_le _)).mpr rfl)).2
  have endA : R.p R.n ∈ outsideIn G J a := sub ((back R.n le_rfl).mpr rfl)
  have endFacts := p3_mem_outsideIn.mp endA
  have pos : 1 ≤ R.n := by
    by_contra h
    have z : R.n = 0 := by omega
    rw [z] at endFacts
    exact endFacts.2.2 a0
  have nonadj : ∀ i, 1 ≤ i → i ≤ R.n → ¬ G.Adj a (R.p i) := by
    intro i i1 hi adj
    have := (front i hi).mp (p3_mem_nbhdIn.mpr ⟨mem i hi, adj⟩)
    omega
  have avoid : ∀ i ≤ R.n, R.p i ≠ a := by
    intro i hi eq
    by_cases i0 : i = 0
    · rw [i0] at eq
      exact a0.ne eq.symm
    by_cases i1 : i = 1
    · rw [i1] at eq
      by_cases n1 : R.n = 1
      · rw [n1] at endFacts
        exact endFacts.2.1 eq
      · have edge : G.Adj (R.p 1) (R.p 2) := (R.path.2 1 2 (by omega) (by omega)).2.mpr rfl
        rw [eq] at edge
        exact nonadj 2 (by omega) (by omega) edge
    · have edge : G.Adj (R.p (i - 1)) (R.p i) :=
        (R.path.2 (i - 1) i (by omega) (by omega)).2.mpr (by omega)
      rw [eq] at edge
      exact nonadj (i - 1) (by omega) (by omega) edge.symm
  exact ⟨pos, avoid, fun i i1 hi => p3_mem_outsideIn.mpr ⟨mem i hi, avoid i hi, nonadj i i1 hi⟩⟩

end Naming

/-- paper.tex 1975-1976. -/
theorem routesRemark_holds : Statement.routesRemark := by
  intro V _ _ G _ J a A aJ sub atom s e R sp
  obtain ⟨pos, avoid, tail⟩ := p3_setPath_facts sub R sp
  have at' := (isAtom_iff_atom A).mp atom
  have endA : R.p R.n ∈ A := (sp.2 R.n le_rfl).mpr rfl
  refine ⟨avoid, region G (outsideIn G J a) (R.p R.n), region_piece G (sub endA),
    joined_region G at'.1 sub endA, ?_⟩
  intro i i1 hi
  have conn : Joined G (pathPortion R.p 1 (R.n + 1)) :=
    portion_joined G R.path (show 1 < R.n + 1 by omega) le_rfl
  have tsub : pathPortion R.p 1 (R.n + 1) ⊆ outsideIn G J a := by
    intro u hu
    obtain ⟨k, k1, kn, rfl⟩ := mem_pathPortion.mp hu
    exact tail k k1 (by omega)
  exact joined_region G conn tsub (mem_pathPortion.mpr ⟨R.n, pos, by omega, rfl⟩)
    (mem_pathPortion.mpr ⟨i, i1, by omega, rfl⟩)

/-- lem:routes, paper.tex 1966-1968, from `no_three_routes` (OrderedGoal 14784). -/
theorem routes_global : Global.routes := by
  intro V _ _ G _ J a A ehf hub ehfOn aJ sub atom
  rintro ⟨s, e, R, sp, far⟩
  have facts := fun i => p3_setPath_facts sub (R i) (sp i)
  have subR : A ⊆ remaining G J {a} := by
    rw [← outsideIn_eq_remaining J a]
    exact sub
  have cover : ∀ (i : Fin 3) (u : V),
      u ∈ insert (s i) (pathPortion (R i).p 1 ((R i).n + 1)) → ∃ k ≤ (R i).n, u = (R i).p k := by
    intro i u hu
    rcases Finset.mem_insert.mp hu with h | h
    · exact ⟨0, Nat.zero_le _, h.trans (R i).first.symm⟩
    · obtain ⟨k, _, kn, eq⟩ := mem_pathPortion.mp h
      exact ⟨k, by omega, eq⟩
  refine no_three_routes ehf (noSplitTriple_of_hubFree hub) (noLoading_of_hubFree hub) a aJ A subR
    ((isAtom_iff_atom A).mp atom) s (fun i => pathPortion (R i).p 1 ((R i).n + 1)) ?_ ?_
  · intro i
    obtain ⟨pos, avoid, tail⟩ := facts i
    have s0 : (R i).p 0 = s i := (R i).first
    have start : s i ∈ J := by
      have := (R i).path.1 0 (by omega)
      rwa [s0] at this
    have near : G.Adj a (s i) := by
      have := (p3_mem_nbhdIn.mp (((sp i).1 0 (Nat.zero_le _)).mpr rfl)).2
      rwa [s0] at this
    have contact : G.Adj (s i) ((R i).p 1) := by
      have := ((R i).path.2 0 1 (by omega) (by omega)).2.mpr rfl
      rwa [s0] at this
    refine ⟨start, near, ?_, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨k, k1, kn, rfl⟩ := mem_pathPortion.mp hu
      rw [← outsideIn_eq_remaining J a]
      exact tail k k1 (by omega)
    · exact portion_joined G (R i).path (show 1 < (R i).n + 1 by omega) le_rfl
    · exact ⟨(R i).p 1, mem_pathPortion.mpr ⟨1, le_rfl, by omega, rfl⟩, contact⟩
    · exact ⟨(R i).p (R i).n, mem_pathPortion.mpr ⟨(R i).n, pos, by omega, rfl⟩,
        ((sp i).2 _ le_rfl).mpr rfl⟩
  · intro i j ij u hu v hv
    obtain ⟨k, hk, rfl⟩ := cover i u hu
    obtain ⟨l, hl, rfl⟩ := cover j v hv
    exact far i j ij k hk l hl

/-- paper.tex 1988: `W = H - {a, z}` is connected. -/
theorem namingWConnected_holds : Statement.namingWConnected := by
  intro V _ _ G _ H a x y z hyp ord
  rw [routeW_eq hyp ord]
  obtain ⟨⟨xH, ax⟩, ⟨yH, ay⟩, _⟩ := ordering_mem ord
  obtain ⟨hub, ehfOn, aH, card, indep, conn, nbrs⟩ := hyp
  obtain ⟨u, hu, yu⟩ := nbrs y (p3_mem_nbhdIn.mpr ⟨yH, ay⟩)
  obtain ⟨v, hv, xv⟩ := nbrs x (p3_mem_nbhdIn.mpr ⟨xH, ax⟩)
  exact joined_insert (joined_insert conn hu yu) (Finset.mem_insert_of_mem hv) xv

theorem namingWConnected_global : Global.namingWConnected := by
  intro V _ _ G _ H a x y z _ hyp ord
  exact namingWConnected_holds G H a x y z hyp ord

/-- paper.tex 2056: in a hub-free graph a wheel is not proper, so the neighbors of its center on
the rim are three vertices that induce a path or an edge and a vertex; an edge of the rim joins
consecutive vertices. Even-hole-freeness is not used. -/
theorem threeOnHole_holds : Statement.threeOnHole := by
  intro V _ _ G _ J p n c hub ehfOn wheel
  have cJ : c ∈ J := wheel.2.1
  have rim : Rim G J p n := wheel.1
  have notProper : ¬ IsProperWheel G J p n c := fun h => hub c cJ (Or.inl ⟨p, n, h⟩)
  have shape : InducesPathThree G (rimNeighbors G p n c) ∨
      InducesEdgeAndVertex G (rimNeighbors G p n c) := by
    by_contra no
    exact notProper ⟨wheel, fun h => no (Or.inl h), fun h => no (Or.inr h)⟩
  have key : ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ rimNeighbors G p n c = {x, y, z} ∧ G.Adj x y := by
    rcases shape with ⟨x, y, z, xy, yz, xz, eq, adj, _, _⟩ | ⟨x, y, z, xy, yz, xz, eq, adj, _, _⟩
    · exact ⟨x, y, z, xy, yz, xz, eq, adj⟩
    · exact ⟨x, y, z, xy, yz, xz, eq, adj⟩
  obtain ⟨x, y, z, xy, yz, xz, eq, adj⟩ := key
  have hx : x ∈ rimNeighbors G p n c := by
    rw [eq]
    exact Finset.mem_insert_self _ _
  have hy : y ∈ rimNeighbors G p n c := by
    rw [eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have card : (rimNeighbors G p n c).card = 3 := by
    rw [eq]
    exact Finset.card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
  obtain ⟨⟨i, hi, ix⟩, cx⟩ := mem_rimNeighbors.mp hx
  obtain ⟨⟨j, hj, jy⟩, cy⟩ := mem_rimNeighbors.mp hy
  rw [← ix, ← jy] at adj
  rw [← ix] at cx
  rw [← jy] at cy
  refine ⟨card, ?_⟩
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · rcases (rim.pair i j lt hj).2.mp adj with h | ⟨h0, h1⟩
    · have e : (i + 1) % n = j := by
        rw [Nat.mod_eq_of_lt (show i + 1 < n by omega)]
        exact h
      refine ⟨i, hi, cx, ?_⟩
      rw [e]
      exact cy
    · have e : (j + 1) % n = i := by
        rw [h1, Nat.mod_self]
        exact h0.symm
      refine ⟨j, hj, cy, ?_⟩
      rw [e]
      exact cx
  · exact absurd (ix.symm.trans ((congrArg p same).trans jy)) xy
  · rcases (rim.pair j i gt hi).2.mp adj.symm with h | ⟨h0, h1⟩
    · have e : (j + 1) % n = i := by
        rw [Nat.mod_eq_of_lt (show j + 1 < n by omega)]
        exact h
      refine ⟨j, hj, cy, ?_⟩
      rw [e]
      exact cx
    · have e : (i + 1) % n = j := by
        rw [h1, Nat.mod_self]
        exact h0.symm
      refine ⟨i, hi, cx, ?_⟩
      rw [e]
      exact cy

theorem threeOnHole_global : Global.threeOnHole := by
  intro V _ _ G _ J p n c _ hub ehfOn wheel
  exact threeOnHole_holds G J p n c hub ehfOn wheel

/-- paper.tex 2059-2060, from `route_odd` (OrderedGoal 8640). -/
theorem pathHole_global : Global.pathHole := by
  intro V _ _ G _ H a x y z ehf hyp ord P
  have root := rooted_of_ordering hyp ord
  have odd := route_odd ehf root P
  have ne1 : P.n ≠ 1 := by
    intro one
    have edge : G.Adj (P.p 0) (P.p P.n) := (P.path.2 0 P.n (by omega) (by omega)).2.mpr (by omega)
    rw [P.first, P.last] at edge
    exact root.miss edge
  refine ⟨⟨by omega, ?_, ?_⟩, Nat.odd_iff.mpr odd⟩
  · intro i hi
    rcases i with _ | i'
    · show a ∈ H
      exact root.apex
    · show P.p i' ∈ H
      exact root.inside (P.path.1 i' (by omega))
  · intro i j ij hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases i with _ | i'
    · show a ≠ P.p j' ∧ (G.Adj a (P.p j') ↔ 0 + 1 = j' + 1 ∨ 0 = 0 ∧ j' + 1 + 1 = P.n + 2)
      obtain ⟨ne, adj⟩ := root_edges root P j' (by omega)
      refine ⟨ne.symm, adj.trans ?_⟩
      constructor <;> (intro h; omega)
    · show P.p i' ≠ P.p j' ∧
        (G.Adj (P.p i') (P.p j') ↔ i' + 1 + 1 = j' + 1 ∨ i' + 1 = 0 ∧ j' + 1 + 1 = P.n + 2)
      obtain ⟨ne, adj⟩ := P.path.2 i' j' (by omega) (by omega)
      refine ⟨ne, adj.trans ?_⟩
      constructor <;> (intro h; omega)

/-- paper.tex 2063-2066, from `third_contact` (OrderedGoal 10059). -/
theorem pathNeighbors_global : Global.pathNeighbors := by
  intro V _ _ G _ H a x y z ehf hyp ord P sees
  have cfg := starts_of_ordering hyp ord
  have named : Naming (0 : Fin 3) 1 2 := ⟨by decide, by decide, by decide⟩
  have touch : ¬ Missed z (toBetween hyp ord P) := by
    intro miss
    obtain ⟨i, hi, adj⟩ := sees
    exact miss i hi adj
  exact third_contact ehf (noSplit_of_naming hyp) cfg named (toBetween hyp ord P) touch

section Labels

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any naming of the three starts is an ordering of `N_H(a)`. -/
theorem p3_ordering_of_naming {H D : Finset V} {a : V} {s : Fin 3 → V} (hyp : NamingHyp G H a)
    (cfg : Starts G H D a s) {i j h : Fin 3} (named : Naming i j h) :
    IsNeighborOrdering G H a (s i) (s j) (s h) := by
  have ne1 := (cfg.stable i j named.1).1
  have ne2 := (cfg.stable i h named.2.1).1
  have ne3 := (cfg.stable j h named.2.2).1
  have mem : ∀ k, s k ∈ nbhdIn G H a := fun k =>
    p3_mem_nbhdIn.mpr ⟨(cfg.near k).1, (cfg.near k).2.1⟩
  have sub : ({s i, s j, s h} : Finset V) ⊆ nbhdIn G H a := by
    intro u hu
    rcases Finset.mem_insert.mp hu with e | hu
    · rw [e]
      exact mem i
    rcases Finset.mem_insert.mp hu with e | hu
    · rw [e]
      exact mem j
    · rw [Finset.mem_singleton.mp hu]
      exact mem h
  have card : ({s i, s j, s h} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨s i, s j, s h, ne1, ne2, ne3, rfl⟩
  have three : (nbhdIn G H a).card = 3 := hyp.2.2.2.1
  have eq := Finset.eq_of_subset_of_card_le sub (le_of_eq (three.trans card.symm))
  exact And.intro eq.symm ⟨ne1, ne2, ne3⟩

/-- A path of `D` off the route `Q` whose first vertex sees `z` and whose only edge to `Q` joins
its last vertex to the last vertex of `Q` is an `EndPiece` (OrderedGoal 11279). -/
theorem p3_endPiece {D : Finset V} {x y z : V} (Q : Between G D x y) {e : ℕ → V} {d : ℕ}
    (path : OnPath G D e (d + 1)) (off : ∀ j ≤ d, ∀ i ≤ Q.n, e j ≠ Q.p i)
    (first : G.Adj z (e 0))
    (contacts : ∀ j ≤ d, ∀ i ≤ Q.n, G.Adj (e j) (Q.p i) ↔ j = d ∧ i = Q.n) :
    EndPiece z Q (pathPortion e 0 (d + 1)) (e d) := by
  have lastMem : e d ∈ pathPortion e 0 (d + 1) :=
    mem_pathPortion.mpr ⟨d, Nat.zero_le _, by omega, rfl⟩
  have seesY : G.Adj y (e d) := by
    have := (contacts d le_rfl Q.n le_rfl).mpr ⟨rfl, rfl⟩
    rw [Q.last] at this
    exact this.symm
  have subD : pathPortion e 0 (d + 1) ⊆ D := by
    intro u hu
    obtain ⟨j, _, hj, rfl⟩ := mem_pathPortion.mp hu
    exact path.1 j hj
  have conn : Joined G (pathPortion e 0 (d + 1)) :=
    portion_joined G path (show 0 < d + 1 by omega) le_rfl
  refine ⟨⟨subD, conn, ⟨e d, lastMem, seesY⟩,
    ⟨e 0, mem_pathPortion.mpr ⟨0, le_rfl, by omega, rfl⟩, first⟩⟩, lastMem, ?_⟩
  intro u hu i hi
  obtain ⟨j, _, hj, rfl⟩ := mem_pathPortion.mp hu
  refine ⟨off j (by omega) i hi, (contacts j (by omega) i hi).trans ?_⟩
  constructor
  · rintro ⟨jd, iq⟩
    exact ⟨by rw [jd], iq⟩
  · rintro ⟨eq, iq⟩
    refine ⟨?_, iq⟩
    by_contra ne
    exact (path.2 j d (by omega) (by omega)).1 eq

end Labels

/-- lem:route-naming, paper.tex 2041-2048, from `full_labels` (OrderedGoal 13897). -/
theorem routeNaming_global : Global.routeNaming := by
  intro V _ _ G _ H a ehf hyp
  obtain ⟨x0, y0, z0, ord0⟩ := exists_ordering hyp
  have cfg := starts_of_ordering hyp ord0
  obtain ⟨i, j, h, named, labels⟩ :=
    full_labels ehf (noSplit_of_naming hyp) (noLoading_of_naming hyp) cfg
  have ord := p3_ordering_of_naming hyp cfg named
  refine ⟨_, _, _, ord, ?_, ?_, ?_⟩
  · intro P sees
    obtain ⟨t, ht, adj⟩ := sees
    exact labels.free (toBetween hyp ord P) t ht adj
  · intro P Q f m arm
    obtain ⟨k, armP⟩ := arm
    obtain ⟨l, armQ⟩ := labels.transfer (toBetween hyp ord P) (toBetween hyp ord Q) k f m
      ((isArmAt_iff_gapArm hyp ord P).mp armP)
    exact ⟨l, (isArmAt_iff_gapArm hyp ord Q).mpr armQ⟩
  · intro P e d path first bad
    obtain ⟨pathD, off⟩ := (onPath_off_iff hyp ord P).mp path
    have z0' : G.Adj (![x0, y0, z0] h) (e 0) := (first 0 (Nat.zero_le _)).mpr rfl
    rcases bad with start | fin
    · refine labels.noStart (toBetween hyp ord P) _ _
        (p3_endPiece (reverseBetween (toBetween hyp ord P)) pathD ?_ z0' ?_)
      · intro j hj i hi
        exact off j hj (P.n - i) (Nat.sub_le _ _)
      · intro j hj i hi
        have hi' : i ≤ P.n := hi
        show G.Adj (e j) (P.p (P.n - i)) ↔ j = d ∧ i = P.n
        refine (start j hj (P.n - i) (Nat.sub_le _ _)).trans ?_
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by omega⟩
    · exact labels.noEnd (toBetween hyp ord P) _ _
        (p3_endPiece (toBetween hyp ord P) pathD off z0' fin)

end EHFPaper
