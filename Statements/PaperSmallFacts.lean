import Statements.PaperStatements
import Statements.PaperSec6
import Statements.PaperTreeDecomp
import Statements.PaperBridge

/-!
# In-text claims, examples and the forest of Section 3.3

Proofs of the small statements of Sections 1-3 of `paper.tex` stated in `PaperStatements`, with
some statements of Sections 4 and 5: the empty union and the tree example of Section 4.1, the
bramble in the proof of Lemma 4.9 and facts about the forest.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## Section 1 -/

/-- paper.tex 254. -/
theorem chordalEvenHoleFree_holds : Statement.chordalEvenHoleFree := by
  intro V _ _ G _ chordal
  exact (evenHoleFree_iff G).mpr (fun p n hole _ => chordal p n hole)

/-- paper.tex 257. -/
theorem oddCycle_holds : Statement.oddCycle := by
  intro V _ _ G _ p n rim onto odd five
  refine ⟨?_, fun chordal => chordal p n rim⟩
  rw [evenHoleFree_iff G]
  intro q m hole even
  have pos : ∀ v, ∃ i, i < n ∧ p i = v := fun v => onto v
  have long := hole.long
  have closed : ∀ j < m, ∀ w, G.Adj (q j) w → ∃ j', j' < m ∧ q j' = w := by
    intro j hj w adj
    obtain ⟨a', b', ha', hb', ne', adja, adjb⟩ :
        ∃ a' b', a' < m ∧ b' < m ∧ a' ≠ b' ∧ G.Adj (q j) (q a') ∧ G.Adj (q j) (q b') := by
      by_cases j0 : j = 0
      · have h1 : (1 : ℕ) < m := by omega
        have h2 : m - 1 < m := by omega
        exact ⟨1, m - 1, h1, h2, by omega, (hole.adj hj h1).mpr (by omega),
          (hole.adj hj h2).mpr (by omega)⟩
      · by_cases jm : j + 1 = m
        · have h1 : j - 1 < m := by omega
          have h2 : (0 : ℕ) < m := by omega
          exact ⟨j - 1, 0, h1, h2, by omega, (hole.adj hj h1).mpr (by omega),
            (hole.adj hj h2).mpr (by omega)⟩
        · have h1 : j - 1 < m := by omega
          have h2 : j + 1 < m := by omega
          exact ⟨j - 1, j + 1, h1, h2, by omega, (hole.adj hj h1).mpr (by omega),
            (hole.adj hj h2).mpr (by omega)⟩
    obtain ⟨i, hi, ei⟩ := pos (q j)
    obtain ⟨a, ha, ea⟩ := pos (q a')
    obtain ⟨b, hb, eb⟩ := pos (q b')
    obtain ⟨k, hk, ek⟩ := pos w
    have ab : a ≠ b := by
      intro e
      apply hole.distinct ha' hb' ne'
      rw [← ea, ← eb, e]
    have fa : G.Adj (p i) (p a) := by rw [ei, ea]; exact adja
    have fb : G.Adj (p i) (p b) := by rw [ei, eb]; exact adjb
    have fk : G.Adj (p i) (p k) := by rw [ei, ek]; exact adj
    have ga := (rim.adj hi ha).mp fa
    have gb := (rim.adj hi hb).mp fb
    have gk := (rim.adj hi hk).mp fk
    have cases : k = a ∨ k = b := by omega
    rcases cases with e | e
    · exact ⟨a', ha', by rw [← ea, ← ek, e]⟩
    · exact ⟨b', hb', by rw [← eb, ← ek, e]⟩
  obtain ⟨i₀, hi₀, e₀⟩ := pos (q 0)
  have m_pos : 0 < m := by omega
  have inQ : ∀ i, i < n → ∃ j, j < m ∧ q j = p i := by
    have up : ∀ i, i + 1 < n → (∃ j, j < m ∧ q j = p i) → ∃ j, j < m ∧ q j = p (i + 1) := by
      rintro i hi ⟨j, hj, e⟩
      apply closed j hj
      rw [e]
      have h1 : i < n := by omega
      exact (rim.adj h1 hi).mpr (by omega)
    have above : ∀ d, i₀ + d < n → ∃ j, j < m ∧ q j = p (i₀ + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        exact ⟨0, m_pos, e₀.symm⟩
      | succ d ih =>
        intro h
        exact up (i₀ + d) h (ih (by omega))
    have last : ∃ j, j < m ∧ q j = p (n - 1) := by
      have h := above (n - 1 - i₀) (by omega)
      rw [show i₀ + (n - 1 - i₀) = n - 1 by omega] at h
      exact h
    have zero : ∃ j, j < m ∧ q j = p 0 := by
      obtain ⟨j, hj, e⟩ := last
      apply closed j hj
      rw [e]
      have h1 : n - 1 < n := by omega
      have h2 : 0 < n := by omega
      exact (rim.adj h1 h2).mpr (by omega)
    intro i
    induction i with
    | zero =>
      intro _
      exact zero
    | succ i ih =>
      intro h
      exact up i h (ih (by omega))
  have surj : (Finset.univ : Finset V) ⊆ (Finset.range m).image q := by
    intro v _
    obtain ⟨i, hi, e⟩ := pos v
    obtain ⟨j, hj, e'⟩ := inQ i hi
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, e'.trans e⟩
  have cardV : (Finset.univ : Finset V).card = n := by
    have img : (Finset.range n).image p = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      obtain ⟨i, hi, e⟩ := pos v
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, e⟩
    rw [← img, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb e
    by_contra ne
    exact rim.distinct (Finset.mem_range.mp (Finset.mem_coe.mp ha))
      (Finset.mem_range.mp (Finset.mem_coe.mp hb)) ne e
  have cardQ : ((Finset.range m).image q).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb e
    by_contra ne
    exact hole.distinct (Finset.mem_range.mp (Finset.mem_coe.mp ha))
      (Finset.mem_range.mp (Finset.mem_coe.mp hb)) ne e
  have le₁ := Finset.card_le_card surj
  have le₂ := Finset.card_le_card (Finset.subset_univ ((Finset.range m).image q))
  rw [cardV, cardQ] at le₁
  rw [cardV, cardQ] at le₂
  have same : m = n := by omega
  rw [same] at even
  exact (Nat.not_even_iff_odd.mpr odd) even

/-- The vertices of `S` other than `u`. -/
abbrev Off {V : Type*} (S : Finset V) (u : V) : V → Prop := fun z => z ∈ S ∧ z ≠ u

section Forest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In an even-hole-free graph, let `S` be covered by two independent sets and `uv` an edge in
`S`. Then no walk in `S - u` joins `v` to another neighbor of `u`. -/
theorem bipartite_bridge (ehf : EvenHoleFree G) {S X Y : Finset V} (hX : Independent G X)
    (hY : Independent G Y) (cover : ∀ z ∈ S, z ∈ X ∨ z ∈ Y) {u v : V} (uX : u ∈ X)
    (uv : G.Adj u v) {w : V} (wv : w ≠ v) (uw : G.Adj u w)
    (walk : Reach G (Off S u) v w) : False := by
  obtain ⟨L, g, g0, gL, inside, steps, inj, chord⟩ := exists_chordless G (Off S u) walk
  have side : ∀ k, k ≤ L → (g k ∈ X ↔ k % 2 = 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [g0]
      constructor
      · intro vX
        exact absurd uv (hX u uX v vX)
      · intro h
        omega
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have edge := steps k (by omega)
      constructor
      · intro inX
        have notX : g k ∉ X := fun h => hX _ h _ inX edge
        have notOdd : ¬ k % 2 = 1 := fun h => notX (prev.mpr h)
        omega
      · intro odd
        by_contra notX
        have kX : g k ∉ X := by
          intro h
          have := prev.mp h
          omega
        have kY : g k ∈ Y := (cover _ (inside k (by omega)).1).resolve_left kX
        have k1Y : g (k + 1) ∈ Y := (cover _ (inside (k + 1) hk).1).resolve_left notX
        exact hY _ kY _ k1Y edge
  have Lpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h, g0] at gL
      exact absurd gL.symm wv
    · exact h
  classical
  have ex : ∃ t, 0 < t ∧ t ≤ L ∧ G.Adj u (g t) := ⟨L, Lpos, le_rfl, by rw [gL]; exact uw⟩
  obtain ⟨t, ⟨tpos, tL, ut⟩, tmin⟩ :
      ∃ t, (0 < t ∧ t ≤ L ∧ G.Adj u (g t)) ∧ ∀ k, k < t → ¬ (0 < k ∧ k ≤ L ∧ G.Adj u (g k)) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have tNotX : g t ∉ X := fun h => hX u uX _ h ut
  have tpar : ¬ t % 2 = 1 := fun h => tNotX ((side t tL).mpr h)
  refine not_noEvenHoleThrough_of_path G u g t (by omega) (Nat.even_iff.mpr (by omega))
    ?_ ?_ ?_ ?_ ut ?_ (noEvenHoleThrough_of_evenHoleFree G ehf u)
  · intro k hk
    exact steps k (by omega)
  · intro a b ha hb e
    exact inj a b (by omega) (by omega) e
  · intro a b hab hb
    exact chord a b hab (by omega)
  · rw [g0]
    exact uv
  · intro k kp kt
    exact ⟨(inside k (by omega)).2, fun adj => tmin k kt ⟨kp, by omega, adj⟩⟩

end Forest

/-- paper.tex 307. -/
theorem unionIndependentForest_holds : Statement.unionIndependentForest := by
  intro V _ _ G _ ehf I J hI hJ
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b adj
  rw [SimpleGraph.isBridge_iff]
  intro reach
  have ab : G.Adj a.1 b.1 := adj
  have aS : a.1 ∈ I ∪ J := Finset.mem_coe.mp a.2
  have bS : b.1 ∈ I ∪ J := Finset.mem_coe.mp b.2
  have inv : Reach G (Off (I ∪ J) a.1) b.1 a.1 ∨
      ∃ w, w ≠ b.1 ∧ G.Adj a.1 w ∧ Reach G (Off (I ∪ J) a.1) b.1 w := by
    refine reachable_closed
      (P := fun x : ↥((↑(I ∪ J) : Set V)) => Reach G (Off (I ∪ J) a.1) b.1 x.1 ∨
        ∃ w, w ≠ b.1 ∧ G.Adj a.1 w ∧ Reach G (Off (I ∪ J) a.1) b.1 w)
      (SimpleGraph.Reachable.symm reach)
      (Or.inl (reach_refl G (Off (I ∪ J) a.1) ⟨bS, ab.ne'⟩)) ?_
    intro x y px adjxy
    have px' : Reach G (Off (I ∪ J) a.1) b.1 x.1 ∨
        ∃ w, w ≠ b.1 ∧ G.Adj a.1 w ∧ Reach G (Off (I ∪ J) a.1) b.1 w := px
    show Reach G (Off (I ∪ J) a.1) b.1 y.1 ∨
        ∃ w, w ≠ b.1 ∧ G.Adj a.1 w ∧ Reach G (Off (I ∪ J) a.1) b.1 w
    obtain ⟨adjG, notin⟩ := SimpleGraph.deleteEdges_adj.mp adjxy
    have xyG : G.Adj x.1 y.1 := adjG
    rcases px' with r | r
    · by_cases ya : y.1 = a.1
      · refine Or.inr ⟨x.1, ?_, ?_, r⟩
        · intro xb
          have hx : x = b := Subtype.ext xb
          have hy : y = a := Subtype.ext ya
          exact notin (Set.mem_singleton_iff.mpr (by rw [hx, hy]; exact Sym2.eq_swap))
        · rw [← ya]
          exact xyG.symm
      · exact Or.inl (reach_step G (Off (I ∪ J) a.1) r ⟨Finset.mem_coe.mp y.2, ya⟩ xyG)
    · exact Or.inr r
  have key : ∃ w, w ≠ b.1 ∧ G.Adj a.1 w ∧ Reach G (Off (I ∪ J) a.1) b.1 w := by
    rcases inv with r | r
    · obtain ⟨L, g, _, gL, inside, _⟩ := r
      exact ((inside L le_rfl).2 gL).elim
    · exact r
  obtain ⟨w, wb, aw, walk⟩ := key
  have cover : ∀ z ∈ I ∪ J, z ∈ I ∨ z ∈ J := fun z hz => Finset.mem_union.mp hz
  rcases Finset.mem_union.mp aS with aI | aJ
  · exact bipartite_bridge ehf hI hJ cover aI ab wb aw walk
  · exact bipartite_bridge ehf hJ hI (fun z hz => (cover z hz).symm) aJ ab wb aw walk

/-- paper.tex 350. -/
theorem starExample_holds : Statement.starExample := by
  intro V _ _ G _ x center leaves three
  have cardU : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  have cardL : (Finset.univ.erase x).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), cardU]
  have indL : Independent G (Finset.univ.erase x) := by
    intro u hu v hv
    exact leaves u v (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hv)
  have withX : ∀ I : Finset V, Independent G I → x ∈ I → I.card ≤ 1 := by
    intro I ind xI
    have sub : I ⊆ {x} := by
      intro y hy
      by_contra ne
      exact ind x xI y hy (center y (fun e => ne (Finset.mem_singleton.mpr e)))
    exact (Finset.card_le_card sub).trans (Finset.card_singleton x).le
  have noX : ∀ I : Finset V, x ∉ I → I ⊆ Finset.univ.erase x := by
    intro I xI y hy
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ y⟩
    intro e
    apply xI
    rw [← e]
    exact hy
  have low : Fintype.card V - 1 ≤ alpha G (Finset.univ.erase x) := by
    rw [← cardL]
    exact card_le_alpha G (Finset.Subset.refl _) indL
  have upAll : alpha G Finset.univ ≤ Fintype.card V - 1 := by
    apply alpha_le G
    intro I _ ind
    by_cases xI : x ∈ I
    · have := withX I ind xI
      omega
    · have := Finset.card_le_card (noX I xI)
      omega
  have mono := EHFExchange.alpha_mono G (Finset.erase_subset x Finset.univ)
  refine ⟨by omega, ?_⟩
  intro l lx
  have up : alpha G (Finset.univ.erase l) ≤ Fintype.card V - 2 := by
    apply alpha_le G
    intro I sub ind
    by_cases xI : x ∈ I
    · have := withX I ind xI
      omega
    · have sub' : I ⊆ (Finset.univ.erase x).erase l := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (sub hy), noX I xI hy⟩
      have c := Finset.card_le_card sub'
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨lx, Finset.mem_univ l⟩), cardL] at c
      omega
  omega

/-- paper.tex 441. -/
theorem pathParity_holds : Statement.pathParity := by
  intro V _ _ G _ ehf x a b xa xb ne nonadj P interior
  by_contra notOdd
  have even : Even P.n := Nat.not_odd_iff_even.mp notOdd
  have e2 := Nat.even_iff.mp even
  have pair := P.path.2
  have first := P.first
  have last := P.last
  have n0 : P.n ≠ 0 := by
    intro h
    rw [h] at last
    exact ne (first.symm.trans last)
  have n1 : P.n ≠ 1 := by
    intro h
    have edge := (pair 0 1 (by omega) (by omega)).2.mpr rfl
    rw [h] at last
    rw [first, last] at edge
    exact nonadj edge
  refine not_noEvenHoleThrough_of_path G x P.p P.n (by omega) even ?_ ?_ ?_ ?_ ?_ ?_
    (noEvenHoleThrough_of_evenHoleFree G ehf x)
  · intro k hk
    exact (pair k (k + 1) (by omega) (by omega)).2.mpr rfl
  · intro i j hi hj e
    by_contra neq
    rcases Nat.lt_or_gt_of_ne neq with lt | gt
    · exact (pair i j lt (by omega)).1 e
    · exact (pair j i gt (by omega)).1 e.symm
  · intro i j gap hj adj
    have := (pair i j (by omega) (by omega)).2.mp adj
    omega
  · rw [first]
    exact xa
  · rw [last]
    exact xb
  · intro k kp kn
    exact (mem_exterior G).mp (interior k kp kn)

/-- paper.tex 504 and 1526-1528. -/
theorem heavyBramble_holds : Statement.heavyBramble := by
  intro V _ _ G _ J B _ size
  exact heavy_bramble G size

/-- paper.tex 508 and 1530. -/
theorem heavyHitIffBalanced_holds : Statement.heavyHitIffBalanced := by
  intro V _ _ G _ J B Z _ ZJ
  constructor
  · intro hit
    refine ⟨ZJ, fun R piece => ?_⟩
    rw [Finset.inter_comm]
    exact balance_of_hits G hit R piece.2.1 piece.1
  · rintro ⟨_, bal⟩ X ⟨XJ, conn, heavy⟩
    by_contra miss
    have sub : X ⊆ J \ Z :=
      fun z hz => Finset.mem_sdiff.mpr ⟨XJ hz, fun zZ => miss ⟨z, hz, zZ⟩⟩
    obtain ⟨x, hx⟩ := conn.1
    have inc : X ⊆ region G (J \ Z) x := joined_region G conn sub hx
    have b := bal _ (region_piece G (sub hx))
    have m := EHFExchange.alpha_mono G
      (show X ∩ B ⊆ B ∩ region G (J \ Z) x from fun z hz =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, inc (Finset.mem_inter.mp hz).1⟩)
    omega

/-! ## Section 2 -/

/-- paper.tex 588. -/
theorem alphaEmpty_holds : Statement.alphaEmpty := by
  intro V _ _ G _
  apply Nat.le_zero.mp
  apply alpha_le G
  intro I sub _
  rw [Finset.subset_empty.mp sub, Finset.card_empty]

/-- paper.tex 600. -/
theorem inducedEvenHoleFree_holds : Statement.inducedEvenHoleFree := by
  intro V _ _ G _
  exact ⟨fun W J sub free p n hole => free p n (hole_mono G sub hole),
    fun S ehf => evenHoleFree_induce G ehf S⟩

/-- paper.tex 641. -/
theorem hubInduced_holds : Statement.hubInduced := by
  intro V _ _ G _ W J v sub hub
  rcases hub with ⟨p, n, ⟨hole, cw, off, three⟩, noPath, noEdge⟩ | loaded
  · exact Or.inl ⟨p, n, ⟨hole_mono G sub hole, sub cw, off, three⟩, noPath, noEdge⟩
  · exact Or.inr (EHFHub.LoadedCorner.mono sub loaded)

/-- paper.tex 647. -/
theorem hubFreeInduced_holds : Statement.hubFreeInduced := by
  intro V _ _ G _ W J sub free
  exact hubFree_mono G sub free

/-- paper.tex 774. -/
theorem atomConnected_holds : Statement.atomConnected := by
  intro V _ _ G _ A atom
  exact (isAtom_atom atom).1

/-! ## Section 3 -/

/-- paper.tex 831. -/
theorem unionBoundary_holds : Statement.unionBoundary := by
  intro V _ _ G _ S x r _ _ _
  refine ⟨?_, unionIn_univ x r⟩
  rintro w wS wU ⟨u, uU, uw⟩
  by_contra nxw
  apply wU
  unfold unionIn at uU ⊢
  obtain ⟨u₀, hu₀, found⟩ := Finset.mem_biUnion.mp uU
  have uExt : u ∈ S ∩ exterior G x := region_sub G _ u₀ found
  have ux := (mem_exterior G).mp (Finset.mem_inter.mp uExt).2
  have wx : w ≠ x := by
    intro e
    rw [e] at uw
    exact ux.2 uw.symm
  have wExt : w ∈ S ∩ exterior G x :=
    Finset.mem_inter.mpr ⟨wS, (mem_exterior G).mpr ⟨wx, nxw⟩⟩
  exact Finset.mem_biUnion.mpr ⟨u₀, hu₀, region_step G found wExt uw⟩

/-- paper.tex 1100 (Section 4.1). -/
theorem emptyUnionIff_holds : Statement.emptyUnionIff := by
  intro V _ _ G _ x r xr
  constructor
  · intro empty w hw
    have hw' : w ∈ insert r (nbhd G r) := hw
    show w ∈ insert x (nbhd G x)
    rcases Finset.mem_insert.mp hw' with e | h
    · rw [e]
      exact Finset.mem_insert_of_mem ((mem_nbhd G).mpr xr)
    · have rAdj := (mem_nbhd G).mp h
      by_cases wx : w = x
      · rw [wx]
        exact Finset.mem_insert_self _ _
      · by_cases adj : G.Adj x w
        · exact Finset.mem_insert_of_mem ((mem_nbhd G).mpr adj)
        · have mem : w ∈ touched G x r := (mem_touched G).mpr (Hit.start wx adj rAdj)
          rw [empty] at mem
          simp at mem
  · intro sub
    apply Finset.subset_empty.mp
    apply touched_least G
    refine ⟨Finset.empty_subset _, ?_, ?_⟩
    · intro u hu ru
      obtain ⟨ne, nadj⟩ := (mem_exterior G).mp hu
      have mem : u ∈ insert x (nbhd G x) :=
        sub (show u ∈ insert r (nbhd G r) from Finset.mem_insert_of_mem ((mem_nbhd G).mpr ru))
      rcases Finset.mem_insert.mp mem with e | h
      · exact absurd e ne
      · exact absurd ((mem_nbhd G).mp h) nadj
    · intro u hu
      simp at hu

/-- paper.tex 939-942. -/
theorem constants_holds : Statement.constants :=
  ⟨paperK_eq, rfl, paperL_eq, rfl⟩

/-! ## The ordering and the sets `{v_i, …, v_s}` (paper.tex 999-1000) -/

section Later

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem laterSet_nil (v : V) : laterSet ([] : List V) v = ∅ := by
  simp [laterSet]

theorem laterSet_cons_self (v : V) (l : List V) : laterSet (v :: l) v = (v :: l).toFinset := by
  simp [laterSet, List.dropWhile_cons]

theorem laterSet_cons_ne {a v : V} (h : a ≠ v) (l : List V) :
    laterSet (a :: l) v = laterSet l v := by
  simp [laterSet, List.dropWhile_cons, h]

theorem takeWhile_cons_self (v : V) (l : List V) :
    (v :: l).takeWhile (fun w => decide (w ≠ v)) = [] := by
  simp [List.takeWhile_cons]

theorem takeWhile_cons_ne {a v : V} (h : a ≠ v) (l : List V) :
    (a :: l).takeWhile (fun w => decide (w ≠ v)) =
      a :: l.takeWhile (fun w => decide (w ≠ v)) := by
  simp [List.takeWhile_cons, h]

theorem laterSet_subset (l : List V) (v : V) : laterSet l v ⊆ l.toFinset := by
  induction l with
  | nil =>
    rw [laterSet_nil]
    exact Finset.empty_subset _
  | cons a l ih =>
    by_cases h : a = v
    · rw [h, laterSet_cons_self]
    · rw [laterSet_cons_ne h]
      intro w hw
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp (ih hw)))

theorem laterSet_self {l : List V} {v : V} (hv : v ∈ l) : v ∈ laterSet l v := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    by_cases h : a = v
    · rw [h, laterSet_cons_self]
      exact List.mem_toFinset.mpr List.mem_cons_self
    · rw [laterSet_cons_ne h]
      exact ih ((List.mem_cons.mp hv).resolve_left (Ne.symm h))

theorem laterSet_trans {l : List V} {v w : V} (nd : l.Nodup) (hw : w ∈ laterSet l v) :
    laterSet l w ⊆ laterSet l v := by
  induction l with
  | nil =>
    rw [laterSet_nil] at hw
    simp at hw
  | cons a l ih =>
    by_cases h : a = v
    · rw [h, laterSet_cons_self]
      exact laterSet_subset (v :: l) w
    · rw [laterSet_cons_ne h] at hw ⊢
      have wl : w ∈ l := List.mem_toFinset.mp (laterSet_subset l v hw)
      have aw : a ≠ w := by
        intro e
        rw [← e] at wl
        exact (List.nodup_cons.mp nd).1 wl
      rw [laterSet_cons_ne aw]
      exact ih (List.nodup_cons.mp nd).2 hw

theorem laterSet_total {l : List V} {v w : V} (hv : v ∈ l) (hw : w ∈ l) :
    w ∈ laterSet l v ∨ v ∈ laterSet l w := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    by_cases h : a = v
    · left
      rw [h] at hw ⊢
      rw [laterSet_cons_self]
      exact List.mem_toFinset.mpr hw
    · by_cases h' : a = w
      · right
        rw [h'] at hv ⊢
        rw [laterSet_cons_self]
        exact List.mem_toFinset.mpr hv
      · rw [laterSet_cons_ne h, laterSet_cons_ne h']
        exact ih ((List.mem_cons.mp hv).resolve_left (Ne.symm h))
          ((List.mem_cons.mp hw).resolve_left (Ne.symm h'))

theorem laterSet_anti {l : List V} {v w : V} (nd : l.Nodup) (hw : w ∈ laterSet l v)
    (hv : v ∈ laterSet l w) : v = w := by
  induction l with
  | nil =>
    rw [laterSet_nil] at hw
    simp at hw
  | cons a l ih =>
    have al : a ∉ l := (List.nodup_cons.mp nd).1
    by_cases h : a = v
    · by_cases h' : a = w
      · exact h.symm.trans h'
      · rw [laterSet_cons_ne h'] at hv
        have vl : v ∈ l := List.mem_toFinset.mp (laterSet_subset l w hv)
        rw [← h] at vl
        exact (al vl).elim
    · by_cases h' : a = w
      · rw [laterSet_cons_ne h] at hw
        have wl : w ∈ l := List.mem_toFinset.mp (laterSet_subset l v hw)
        rw [← h'] at wl
        exact (al wl).elim
      · rw [laterSet_cons_ne h] at hw
        rw [laterSet_cons_ne h'] at hv
        exact ih (List.nodup_cons.mp nd).2 hw hv

/-- The vertices from `v` on are those not before `v`. -/
theorem laterSet_eq_sdiff {l : List V} (nd : l.Nodup) (v : V) :
    laterSet l v = l.toFinset \ (l.takeWhile (fun w => decide (w ≠ v))).toFinset := by
  induction l with
  | nil =>
    rw [laterSet_nil]
    simp
  | cons a l ih =>
    by_cases h : a = v
    · rw [h, laterSet_cons_self, takeWhile_cons_self]
      simp
    · rw [laterSet_cons_ne h, takeWhile_cons_ne h, ih (List.nodup_cons.mp nd).2]
      have al : a ∉ l := (List.nodup_cons.mp nd).1
      apply Finset.Subset.antisymm
      · intro w hw
        obtain ⟨wl, wt⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr
          ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp wl)), ?_⟩
        intro mem
        rcases List.mem_cons.mp (List.mem_toFinset.mp mem) with e | m
        · rw [e] at wl
          exact al (List.mem_toFinset.mp wl)
        · exact wt (List.mem_toFinset.mpr m)
      · intro w hw
        obtain ⟨wl, wt⟩ := Finset.mem_sdiff.mp hw
        have wa : w ≠ a := fun e =>
          wt (List.mem_toFinset.mpr (by rw [e]; exact List.mem_cons_self))
        refine Finset.mem_sdiff.mpr
          ⟨List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp wl)).resolve_left wa),
            ?_⟩
        intro mem
        exact wt (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp mem)))

/-- An initial segment cut at the first occurrence of `v` is a prefix `take i`. -/
theorem takeWhile_eq_take (l : List V) (v : V) :
    ∃ i, i ≤ l.length ∧ l.takeWhile (fun w => decide (w ≠ v)) = l.take i := by
  induction l with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons a l ih =>
    by_cases h : a = v
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [h, takeWhile_cons_self]
      rfl
    · obtain ⟨i, hi, e⟩ := ih
      refine ⟨i + 1, by simpa using hi, ?_⟩
      rw [takeWhile_cons_ne h, e]
      rfl

/-- A nonempty set of listed vertices has a first vertex. -/
theorem exists_first {l : List V} (nd : l.Nodup) {R : Finset V} (ne : R.Nonempty)
    (sub : R ⊆ l.toFinset) : ∃ u ∈ R, R ⊆ laterSet l u := by
  obtain ⟨u, uR, max⟩ := Finset.exists_max_image R (fun u => (laterSet l u).card) ne
  refine ⟨u, uR, fun w wR => ?_⟩
  have ul : u ∈ l := List.mem_toFinset.mp (sub uR)
  have wl : w ∈ l := List.mem_toFinset.mp (sub wR)
  rcases laterSet_total ul wl with h | h
  · exact h
  · have inc : laterSet l u ⊆ laterSet l w := laterSet_trans nd h
    have eq : laterSet l u = laterSet l w := Finset.eq_of_subset_of_card_le inc (max w wR)
    rw [eq]
    exact laterSet_self wl

end Later

/-! ## The rooted forest (paper.tex 999-1020) -/

section ForestStructure

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {ord : List V}

theorem mem_region_iff {S : Finset V} {x u : V} :
    u ∈ region G S x ↔ Reach G (fun z => z ∈ S) x u := by
  classical
  simp [region]

theorem mem_children {u v : V} :
    u ∈ children G ord v ↔ u ∈ (subtreeSet G ord v).erase v ∧
      region G ((subtreeSet G ord v).erase v) u ⊆ laterSet ord u := by
  classical
  simp [children]

theorem mem_roots {v : V} :
    v ∈ roots G U ord ↔ v ∈ U ∧ region G U v ⊆ laterSet ord v := by
  classical
  simp [roots]

/-- Two components of the same set with a common vertex are equal. -/
theorem piece_eq_of_mem {S A B : Finset V} {z : V} (pA : Piece G S A) (pB : Piece G S B)
    (zA : z ∈ A) (zB : z ∈ B) : A = B :=
  Finset.Subset.antisymm (piece_absorbs pB pA.1 pA.2.1 ⟨z, zA, zB⟩)
    (piece_absorbs pA pB.1 pB.2.1 ⟨z, zB, zA⟩)

theorem region_eq_of_mem {S : Finset V} {w c : V} (wS : w ∈ S) (cw : c ∈ region G S w) :
    region G S c = region G S w :=
  piece_eq_of_mem (region_piece G (region_sub G S w cw)) (region_piece G wS)
    (region_self G (region_sub G S w cw)) cw

theorem mem_ord (ok : IsOrdering U ord) {v : V} (hv : v ∈ U) : v ∈ ord := by
  rw [← ok.2] at hv
  exact List.mem_toFinset.mp hv

theorem later_sub (ok : IsOrdering U ord) (v : V) : laterSet ord v ⊆ U := by
  have h := laterSet_subset ord v
  rw [ok.2] at h
  exact h

theorem later_self (ok : IsOrdering U ord) {v : V} (hv : v ∈ U) : v ∈ laterSet ord v :=
  laterSet_self (mem_ord ok hv)

theorem subtree_piece (ok : IsOrdering U ord) {v : V} (hv : v ∈ U) :
    Piece G (laterSet ord v) (subtreeSet G ord v) :=
  region_piece G (later_self ok hv)

theorem subtree_self (ok : IsOrdering U ord) {v : V} (hv : v ∈ U) : v ∈ subtreeSet G ord v :=
  region_self G (later_self ok hv)

theorem subtree_sub (ok : IsOrdering U ord) {v : V} (hv : v ∈ U) : subtreeSet G ord v ⊆ U :=
  fun w hw => later_sub ok v ((subtree_piece ok hv).1 hw)

/-- Nesting: the set `D_u` of a vertex `u ∈ D_v` lies in `D_v`. -/
theorem subtree_nest (ok : IsOrdering U ord) {v u : V} (hv : v ∈ U)
    (hu : u ∈ subtreeSet G ord v) : subtreeSet G ord u ⊆ subtreeSet G ord v := by
  have uU : u ∈ U := subtree_sub ok hv hu
  have uL : u ∈ laterSet ord v := (subtree_piece ok hv).1 hu
  have inc : laterSet ord u ⊆ laterSet ord v := laterSet_trans ok.1 uL
  exact piece_absorbs (subtree_piece ok hv)
    (fun w hw => inc ((subtree_piece ok uU).1 hw)) (subtree_piece ok uU).2.1
    ⟨u, subtree_self ok uU, hu⟩

theorem subtree_not_mem (ok : IsOrdering U ord) {v u : V} (hv : v ∈ U)
    (hu : u ∈ subtreeSet G ord v) (ne : u ≠ v) : v ∉ subtreeSet G ord u := by
  intro h
  have uU : u ∈ U := subtree_sub ok hv hu
  exact ne (laterSet_anti ok.1 ((subtree_piece ok uU).1 h) ((subtree_piece ok hv).1 hu))

/-- For a child `u` of `v`, the set `D_u` is the component of `u` in `H[D_v \ {v}]`. -/
theorem child_spec (ok : IsOrdering U ord) {v u : V} (hv : v ∈ U)
    (hu : u ∈ children G ord v) :
    u ∈ subtreeSet G ord v ∧ u ≠ v ∧
      subtreeSet G ord u = region G ((subtreeSet G ord v).erase v) u := by
  obtain ⟨uE, first⟩ := mem_children.mp hu
  obtain ⟨ne, uD⟩ := Finset.mem_erase.mp uE
  have uU : u ∈ U := subtree_sub ok hv uD
  refine ⟨uD, ne, ?_⟩
  apply Finset.Subset.antisymm
  · have sub : subtreeSet G ord u ⊆ (subtreeSet G ord v).erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, subtree_nest ok hv uD hw⟩
      intro e
      rw [e] at hw
      exact subtree_not_mem ok hv uD ne hw
    exact joined_region G (subtree_piece ok uU).2.1 sub (subtree_self ok uU)
  · exact joined_region G (region_piece G uE).2.1 first (region_self G uE)

/-- The first vertex of a component of `H[D_v \ {v}]` is a child of `v`. -/
theorem child_of_first (ok : IsOrdering U ord) {v w c : V} (hv : v ∈ U)
    (wE : w ∈ (subtreeSet G ord v).erase v)
    (cR : c ∈ region G ((subtreeSet G ord v).erase v) w)
    (first : region G ((subtreeSet G ord v).erase v) w ⊆ laterSet ord c) :
    c ∈ children G ord v ∧
      subtreeSet G ord c = region G ((subtreeSet G ord v).erase v) w := by
  have eq := region_eq_of_mem (G := G) wE cR
  have child : c ∈ children G ord v := by
    refine mem_children.mpr ⟨region_sub G _ w cR, ?_⟩
    rw [eq]
    exact first
  exact ⟨child, (child_spec ok hv child).2.2.trans eq⟩

/-- Every vertex of `D_v \ {v}` lies in `D_c` for a child `c` of `v`. -/
theorem exists_child (ok : IsOrdering U ord) {v w : V} (hv : v ∈ U)
    (wE : w ∈ (subtreeSet G ord v).erase v) :
    ∃ c ∈ children G ord v, w ∈ subtreeSet G ord c ∧
      subtreeSet G ord c = region G ((subtreeSet G ord v).erase v) w := by
  have sub : region G ((subtreeSet G ord v).erase v) w ⊆ ord.toFinset := by
    intro z hz
    rw [ok.2]
    exact subtree_sub ok hv (Finset.mem_of_mem_erase (region_sub G _ w hz))
  obtain ⟨c, cR, first⟩ := exists_first ok.1 ⟨w, region_self G wE⟩ sub
  obtain ⟨child, eq⟩ := child_of_first ok hv wE cR first
  refine ⟨c, child, ?_, eq⟩
  rw [eq]
  exact region_self G wE

/-- A vertex has at most one parent. -/
theorem parent_unique_aux (ok : IsOrdering U ord) {v v' u : V} (hv : v ∈ U) (hv' : v' ∈ U)
    (hu : u ∈ children G ord v) (hu' : u ∈ children G ord v')
    (later : v' ∈ laterSet ord v) : v = v' := by
  by_contra ne
  obtain ⟨uD, _, eq⟩ := child_spec ok hv hu
  obtain ⟨uD', ne', _⟩ := child_spec ok hv' hu'
  have inc : laterSet ord v' ⊆ laterSet ord v := laterSet_trans ok.1 later
  have nest : subtreeSet G ord v' ⊆ subtreeSet G ord v :=
    piece_absorbs (subtree_piece ok hv)
      (fun w hw => inc ((subtree_piece ok hv').1 hw)) (subtree_piece ok hv').2.1
      ⟨u, uD', uD⟩
  have sub : subtreeSet G ord v' ⊆ (subtreeSet G ord v).erase v := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_, nest hw⟩
    intro e
    rw [e] at hw
    exact ne (laterSet_anti ok.1 later ((subtree_piece ok hv').1 hw))
  have inU : subtreeSet G ord v' ⊆ subtreeSet G ord u := by
    rw [eq]
    exact joined_region G (subtree_piece ok hv').2.1 sub uD'
  have uU : u ∈ U := subtree_sub ok hv uD
  have h₁ : v' ∈ laterSet ord u := (subtree_piece ok uU).1 (inU (subtree_self ok hv'))
  have h₂ : u ∈ laterSet ord v' := (subtree_piece ok hv').1 uD'
  exact ne' (laterSet_anti ok.1 h₁ h₂)

theorem parent_unique (ok : IsOrdering U ord) {v v' u : V} (hv : v ∈ U) (hv' : v' ∈ U)
    (hu : u ∈ children G ord v) (hu' : u ∈ children G ord v') : v = v' := by
  rcases laterSet_total (mem_ord ok hv) (mem_ord ok hv') with h | h
  · exact parent_unique_aux ok hv hv' hu hu' h
  · exact (parent_unique_aux ok hv' hv hu' hu h).symm

/-- A root is not a child. -/
theorem root_not_child (ok : IsOrdering U ord) {v u : V} (hv : v ∈ U)
    (root : u ∈ roots G U ord) : u ∉ children G ord v := by
  intro hu
  obtain ⟨uD, ne, _⟩ := child_spec ok hv hu
  obtain ⟨uU, first⟩ := mem_roots.mp root
  have inc : subtreeSet G ord v ⊆ region G U u :=
    joined_region G (subtree_piece ok hv).2.1 (subtree_sub ok hv) uD
  have h₁ : v ∈ laterSet ord u := first (inc (subtree_self ok hv))
  have h₂ : u ∈ laterSet ord v := (subtree_piece ok hv).1 uD
  exact ne (laterSet_anti ok.1 h₂ h₁).symm

/-- Every vertex that is not a root has a parent. -/
theorem exists_parent (ok : IsOrdering U ord) {u : V} (hu : u ∈ U)
    (notRoot : u ∉ roots G U ord) : ∃ v, v ∈ U ∧ u ∈ children G ord v := by
  classical
  have sub : region G U u ⊆ ord.toFinset := by
    rw [ok.2]
    exact region_sub G U u
  obtain ⟨r, rC, first⟩ := exists_first ok.1 ⟨u, region_self G hu⟩ sub
  have rU : r ∈ U := region_sub G U u rC
  have ru : r ≠ u := by
    intro e
    rw [e] at first
    exact notRoot (mem_roots.mpr ⟨hu, first⟩)
  have uDr : u ∈ subtreeSet G ord r :=
    joined_region G (region_piece G hu).2.1 first rC (region_self G hu)
  have rA : r ∈ U.filter (fun v => v ≠ u ∧ u ∈ subtreeSet G ord v) :=
    Finset.mem_filter.mpr ⟨rU, ru, uDr⟩
  obtain ⟨v, vA, least⟩ := Finset.exists_min_image
    (U.filter (fun v => v ≠ u ∧ u ∈ subtreeSet G ord v)) (fun v => (laterSet ord v).card)
    ⟨r, rA⟩
  obtain ⟨vU, vu, uD⟩ := Finset.mem_filter.mp vA
  have uE : u ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨Ne.symm vu, uD⟩
  obtain ⟨c, child, uc, eq⟩ := exists_child ok vU uE
  have cE : c ∈ (subtreeSet G ord v).erase v := (mem_children.mp child).1
  obtain ⟨cv, cD⟩ := Finset.mem_erase.mp cE
  have cU : c ∈ U := subtree_sub ok vU cD
  by_cases cu : c = u
  · rw [cu] at child
    exact ⟨v, vU, child⟩
  · have cA : c ∈ U.filter (fun v => v ≠ u ∧ u ∈ subtreeSet G ord v) :=
      Finset.mem_filter.mpr ⟨cU, cu, uc⟩
    have le := least c cA
    have cL : c ∈ laterSet ord v := (subtree_piece ok vU).1 cD
    have inc : laterSet ord c ⊆ laterSet ord v := laterSet_trans ok.1 cL
    have lt : (laterSet ord c).card < (laterSet ord v).card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset inc).mpr
        ⟨v, later_self ok vU, ?_⟩)
      intro h
      exact cv (laterSet_anti ok.1 h cL)
    omega

/-- The sets `D_u` of two distinct children are disjoint. -/
theorem children_disjoint (ok : IsOrdering U ord) {v u w : V} (hv : v ∈ U)
    (hu : u ∈ children G ord v) (hw : w ∈ children G ord v) (ne : u ≠ w) :
    Disjoint (subtreeSet G ord u) (subtreeSet G ord w) := by
  rw [Finset.disjoint_left]
  intro z zu zw
  obtain ⟨uD, uv, equ⟩ := child_spec ok hv hu
  obtain ⟨wD, wv, eqw⟩ := child_spec ok hv hw
  have uE : u ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨uv, uD⟩
  have wE : w ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨wv, wD⟩
  have same : subtreeSet G ord u = subtreeSet G ord w := by
    rw [equ, eqw]
    rw [equ] at zu
    rw [eqw] at zw
    exact piece_eq_of_mem (region_piece G uE) (region_piece G wE) zu zw
  have uU : u ∈ U := subtree_sub ok hv uD
  have wU : w ∈ U := subtree_sub ok hv wD
  have h₁ : u ∈ laterSet ord w := (subtree_piece ok wU).1 (same ▸ subtree_self ok uU)
  have h₂ : w ∈ laterSet ord u := (subtree_piece ok uU).1 (same ▸ subtree_self ok wU)
  exact ne (laterSet_anti ok.1 h₂ h₁)

/-- Eq. (4): `D_v \ {v}` is the union of the sets `D_u` over the children `u` of `v`. -/
theorem subtree_erase_eq (ok : IsOrdering U ord) {v : V} (hv : v ∈ U) :
    (subtreeSet G ord v).erase v = (children G ord v).biUnion (subtreeSet G ord) := by
  apply Finset.Subset.antisymm
  · intro w wE
    obtain ⟨c, child, wc, _⟩ := exists_child ok hv wE
    exact Finset.mem_biUnion.mpr ⟨c, child, wc⟩
  · intro w hw
    obtain ⟨u, hu, wu⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨_, _, eq⟩ := child_spec ok hv hu
    rw [eq] at wu
    exact region_sub G _ u wu

theorem alpha_le_card (G : SimpleGraph V) (S : Finset V) : alpha G S ≤ S.card :=
  alpha_le G (fun I sub _ => Finset.card_le_card sub)

end ForestStructure

/-- paper.tex 1844. -/
theorem subtreeComponent_holds : Statement.subtreeComponent := by
  intro V _ _ G _ U ord ok v hv
  refine ⟨?_, subtree_piece ok hv⟩
  rw [laterSet_eq_sdiff ok.1 v, ok.2]

/-- paper.tex 1001 and 1005-1020, Eq. (4). -/
theorem childrenPartition_holds : Statement.childrenPartition := by
  intro V _ _ G _ U ord ok v hv
  refine ⟨?_, ?_, subtree_erase_eq ok hv, ?_⟩
  · rw [Finset.disjoint_left]
    intro w wB wL
    have wB' : w ∈ U ∩ setNbhd G (subtreeSet G ord v) := wB
    obtain ⟨out, z, zD, adj⟩ := (mem_setNbhd G).mp (Finset.mem_inter.mp wB').2
    exact out ((subtree_piece ok hv).2.2 z zD w wL adj)
  · intro u hu
    obtain ⟨uD, uv, eq⟩ := child_spec ok hv hu
    have uE : u ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨uv, uD⟩
    have piece : Piece G ((subtreeSet G ord v).erase v) (subtreeSet G ord u) := by
      rw [eq]
      exact region_piece G uE
    refine ⟨piece, ?_⟩
    intro w wB
    have wB' : w ∈ U ∩ setNbhd G (subtreeSet G ord u) := wB
    obtain ⟨wU, wN⟩ := Finset.mem_inter.mp wB'
    obtain ⟨out, z, zD, adj⟩ := (mem_setNbhd G).mp wN
    by_cases wv : w = v
    · rw [wv]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      show w ∈ U ∩ setNbhd G (subtreeSet G ord v)
      refine Finset.mem_inter.mpr ⟨wU, (mem_setNbhd G).mpr ⟨?_, z, ?_, adj⟩⟩
      · intro wD
        exact out (piece.2.2 z zD w (Finset.mem_erase.mpr ⟨wv, wD⟩) adj)
      · exact Finset.mem_of_mem_erase (piece.1 zD)
  · intro u hu w hw ne
    have dis := children_disjoint ok hv hu hw ne
    refine ⟨dis, ?_⟩
    intro a ha b hb adj
    obtain ⟨uD, uv, equ⟩ := child_spec ok hv hu
    obtain ⟨wD, wv, eqw⟩ := child_spec ok hv hw
    have uE : u ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨uv, uD⟩
    have wE : w ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨wv, wD⟩
    have pu : Piece G ((subtreeSet G ord v).erase v) (subtreeSet G ord u) := by
      rw [equ]
      exact region_piece G uE
    have pw : Piece G ((subtreeSet G ord v).erase v) (subtreeSet G ord w) := by
      rw [eqw]
      exact region_piece G wE
    exact (Finset.disjoint_left.mp dis) (pu.2.2 a ha b (pw.1 hb) adj) hb

/-- paper.tex 1005 and 1020-1021. -/
theorem uniqueParent_holds : Statement.uniqueParent := by
  intro V _ _ G _ U ord ok
  refine ⟨?_, ?_, ?_⟩
  · intro u hu notRoot
    obtain ⟨v, vU, child⟩ := exists_parent ok hu notRoot
    exact ⟨v, ⟨vU, child⟩, fun v' h => parent_unique ok h.1 vU h.2 child⟩
  · intro u _ root v hv
    exact root_not_child ok hv root
  · intro v hv u hu
    obtain ⟨uD, uv, _⟩ := child_spec ok hv hu
    exact ⟨uv, (subtree_piece ok hv).1 uD⟩

/-- paper.tex 1904-1905. -/
theorem forestSize_holds : Statement.forestSize := by
  intro V _ _ G _ U ord ok
  constructor
  · have dis : (↑U : Set V).PairwiseDisjoint (children G ord) := by
      intro v hv w hw ne
      show Disjoint (children G ord v) (children G ord w)
      rw [Finset.disjoint_left]
      intro u hu hu'
      exact ne (parent_unique ok (Finset.mem_coe.mp hv) (Finset.mem_coe.mp hw) hu hu')
    rw [← Finset.card_biUnion dis]
    refine (Finset.card_le_card ?_).trans (Finset.card_le_univ U)
    intro u hu
    obtain ⟨v, hv, child⟩ := Finset.mem_biUnion.mp hu
    exact subtree_sub ok hv (child_spec ok hv child).1
  · intro v hv P E sub
    unfold choiceValue
    have eCard : E.card ≤ 1 := by
      have inc : E ⊆ {v} := fun z hz => (Finset.mem_sdiff.mp (sub hz)).1
      exact (Finset.card_le_card inc).trans (Finset.card_singleton v).le
    have dis : (↑(children G ord v) : Set V).PairwiseDisjoint (subtreeSet G ord) := by
      intro u hu w hw ne
      exact children_disjoint ok hv (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hw) ne
    have terms : (∑ u ∈ children G ord v, tableValue G ord u (projection G U ord u P E)) ≤
        ∑ u ∈ children G ord v, (subtreeSet G ord u).card := by
      apply Finset.sum_le_sum
      intro u _
      unfold tableValue
      exact (alpha_le_card G _).trans (Finset.card_le_card Finset.sdiff_subset)
    rw [← Finset.card_biUnion dis, ← subtree_erase_eq ok hv,
      Finset.card_erase_of_mem (subtree_self ok hv)] at terms
    have pos : 0 < (subtreeSet G ord v).card := Finset.card_pos.mpr ⟨v, subtree_self ok hv⟩
    have top := Finset.card_le_univ (subtreeSet G ord v)
    omega

/-- Remark 3.2, paper.tex 1031. -/
theorem remarkLaterEndpoint_holds : Statement.remarkLaterEndpoint := by
  intro V _ _ G _ U ord ok u hu v hv adj later
  show u ∈ U ∩ setNbhd G (subtreeSet G ord v)
  refine Finset.mem_inter.mpr ⟨hu, (mem_setNbhd G).mpr ⟨?_, v, subtree_self ok hv, adj.symm⟩⟩
  intro uD
  have e : u = v := laterSet_anti ok.1 later ((subtree_piece ok hv).1 uD)
  rw [e] at adj
  exact G.irrefl adj

/-- Remark 3.2, paper.tex 1040, from Theorem 4.10. -/
theorem remarkBags_of_order (order : Statement.order) : Statement.remarkBags := by
  intro V _ _ G _ ehf U ord free run
  obtain ⟨ok, bound⟩ := (order G ehf U free).2 ord run
  intro v hv
  obtain ⟨i, hi, e⟩ := takeWhile_eq_take ord v
  have piece : Piece G (U \ (ord.take i).toFinset) (subtreeSet G ord v) := by
    rw [← e, ← ok.2, ← laterSet_eq_sdiff ok.1 v]
    exact subtree_piece ok hv
  have small : alpha G (boundarySet G U ord v) ≤ paperL := bound i hi _ piece
  have step : alpha G (insert v (boundarySet G U ord v)) ≤
      alpha G (boundarySet G U ord v) + 1 := by
    apply alpha_le G
    intro I sub ind
    have sub' : I.erase v ⊆ boundarySet G U ord v := by
      intro z hz
      obtain ⟨zv, zI⟩ := Finset.mem_erase.mp hz
      exact (Finset.mem_insert.mp (sub zI)).resolve_left zv
    have c := card_le_alpha G sub' (independent_mono G ind (Finset.erase_subset v I))
    have c' := Finset.pred_card_le_card_erase (s := I) (a := v)
    omega
  omega

/-! ## Remark 3.2: the tree decomposition from the ordering (paper.tex 1027-1037) -/

section RemarkTree

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {ord : List V} {r₀ : V}

/-- `s` is the parent of `t` in the tree of Remark 3.2: `t` is a child of `s` in the forest, or
`t` is a root other than the first vertex `r₀` and `s = r₀`. -/
def ParentOf (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V)
    (r₀ s t : V) : Prop :=
  t ∈ children G ord s ∨ (s = r₀ ∧ t ∈ roots G U ord ∧ t ≠ r₀)

/-- The tree of Remark 3.2 on the vertices of `H`: the forest edges and the edges from the
first vertex `r₀` to the other roots. -/
def remarkTree (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V)
    (r₀ : V) : SimpleGraph {v : V // v ∈ U} :=
  SimpleGraph.fromRel (fun s t => ParentOf G U ord r₀ s.1 t.1)

theorem later_endpoint (ok : IsOrdering U ord) {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (adj : G.Adj u v) (later : v ∈ laterSet ord u) : u ∈ boundarySet G U ord v := by
  show u ∈ U ∩ setNbhd G (subtreeSet G ord v)
  refine Finset.mem_inter.mpr ⟨hu, (mem_setNbhd G).mpr ⟨?_, v, subtree_self ok hv, adj.symm⟩⟩
  intro uD
  have e : u = v := laterSet_anti ok.1 later ((subtree_piece ok hv).1 uD)
  rw [e] at adj
  exact G.irrefl adj

theorem child_boundary (ok : IsOrdering U ord) {v u : V} (hv : v ∈ U)
    (hu : u ∈ children G ord v) :
    boundarySet G U ord u ⊆ insert v (boundarySet G U ord v) := by
  obtain ⟨uD, uv, eq⟩ := child_spec ok hv hu
  have uE : u ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨uv, uD⟩
  have piece : Piece G ((subtreeSet G ord v).erase v) (subtreeSet G ord u) := by
    rw [eq]
    exact region_piece G uE
  intro w wB
  have wB' : w ∈ U ∩ setNbhd G (subtreeSet G ord u) := wB
  obtain ⟨wU, wN⟩ := Finset.mem_inter.mp wB'
  obtain ⟨out, z, zD, adj⟩ := (mem_setNbhd G).mp wN
  by_cases wv : w = v
  · rw [wv]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ?_
    show w ∈ U ∩ setNbhd G (subtreeSet G ord v)
    refine Finset.mem_inter.mpr ⟨wU, (mem_setNbhd G).mpr ⟨?_, z, ?_, adj⟩⟩
    · intro wD
      exact out (piece.2.2 z zD w (Finset.mem_erase.mpr ⟨wv, wD⟩) adj)
    · exact Finset.mem_of_mem_erase (piece.1 zD)

theorem first_root (hr : r₀ ∈ U) (first : U ⊆ laterSet ord r₀) : r₀ ∈ roots G U ord :=
  mem_roots.mpr ⟨hr, fun z hz => first (region_sub G U r₀ hz)⟩

/-- A root in `D_t` is `t`. -/
theorem root_mem_subtree (ok : IsOrdering U ord) {x t : V} (ht : t ∈ U)
    (root : x ∈ roots G U ord) (xD : x ∈ subtreeSet G ord t) : x = t := by
  obtain ⟨_, first⟩ := mem_roots.mp root
  have inc : subtreeSet G ord t ⊆ region G U x :=
    joined_region G (subtree_piece ok ht).2.1 (subtree_sub ok ht) xD
  exact laterSet_anti ok.1 (first (inc (subtree_self ok ht))) ((subtree_piece ok ht).1 xD)

/-- The parent of a vertex of `D_t` other than `t` lies in `D_t`. -/
theorem parent_mem_subtree (ok : IsOrdering U ord) {x t y : V} (ht : t ∈ U) (hy : y ∈ U)
    (xD : x ∈ subtreeSet G ord t) (xt : x ≠ t) (child : x ∈ children G ord y) :
    y ∈ subtreeSet G ord t := by
  obtain ⟨xDy, xy, eq⟩ := child_spec ok hy child
  have xU : x ∈ U := subtree_sub ok ht xD
  rcases laterSet_total (mem_ord ok ht) (mem_ord ok hy) with h | h
  · have inc : laterSet ord y ⊆ laterSet ord t := laterSet_trans ok.1 h
    exact piece_absorbs (subtree_piece ok ht)
      (fun w hw => inc ((subtree_piece ok hy).1 hw)) (subtree_piece ok hy).2.1
      ⟨x, xDy, xD⟩ (subtree_self ok hy)
  · by_cases ty : t = y
    · rw [← ty]
      exact subtree_self ok ht
    · exfalso
      have inc : laterSet ord t ⊆ laterSet ord y := laterSet_trans ok.1 h
      have nest : subtreeSet G ord t ⊆ subtreeSet G ord y :=
        piece_absorbs (subtree_piece ok hy)
          (fun w hw => inc ((subtree_piece ok ht).1 hw)) (subtree_piece ok ht).2.1
          ⟨x, xD, xDy⟩
      have sub : subtreeSet G ord t ⊆ (subtreeSet G ord y).erase y := by
        intro w hw
        refine Finset.mem_erase.mpr ⟨?_, nest hw⟩
        intro e
        rw [e] at hw
        exact ty (laterSet_anti ok.1 ((subtree_piece ok ht).1 hw) h)
      have inX : subtreeSet G ord t ⊆ subtreeSet G ord x := by
        rw [eq]
        exact joined_region G (subtree_piece ok ht).2.1 sub xD
      have h₁ : t ∈ laterSet ord x := (subtree_piece ok xU).1 (inX (subtree_self ok ht))
      have h₂ : x ∈ laterSet ord t := (subtree_piece ok ht).1 xD
      exact xt (laterSet_anti ok.1 h₁ h₂)

theorem parent_later (ok : IsOrdering U ord) {s t : V} (hs : s ∈ U) (ht : t ∈ U)
    (first : U ⊆ laterSet ord r₀) (par : ParentOf G U ord r₀ s t) :
    t ∈ laterSet ord s ∧ t ≠ s := by
  rcases par with child | ⟨e, _, ne⟩
  · obtain ⟨tD, ts, _⟩ := child_spec ok hs child
    exact ⟨(subtree_piece ok hs).1 tD, ts⟩
  · rw [e]
    exact ⟨first ht, ne⟩

theorem parent_card_lt (ok : IsOrdering U ord) {s t : V} (hs : s ∈ U) (ht : t ∈ U)
    (first : U ⊆ laterSet ord r₀) (par : ParentOf G U ord r₀ s t) :
    (laterSet ord t).card < (laterSet ord s).card := by
  obtain ⟨later, ne⟩ := parent_later ok hs ht first par
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (laterSet_trans ok.1 later)).mpr
    ⟨s, later_self ok hs, ?_⟩)
  intro h
  exact ne (laterSet_anti ok.1 later h).symm

theorem parentOf_unique (ok : IsOrdering U ord) {s s' t : V} (hs : s ∈ U) (hs' : s' ∈ U)
    (p : ParentOf G U ord r₀ s t) (p' : ParentOf G U ord r₀ s' t) : s = s' := by
  rcases p with c | ⟨e, root, _⟩
  · rcases p' with c' | ⟨_, root', _⟩
    · exact parent_unique ok hs hs' c c'
    · exact (root_not_child ok hs root' c).elim
  · rcases p' with c' | ⟨e', _, _⟩
    · exact (root_not_child ok hs' root c').elim
    · exact e.trans e'.symm

theorem parentOf_exists (ok : IsOrdering U ord) (hr : r₀ ∈ U) {t : V} (ht : t ∈ U)
    (ne : t ≠ r₀) : ∃ s, s ∈ U ∧ ParentOf G U ord r₀ s t := by
  by_cases root : t ∈ roots G U ord
  · exact ⟨r₀, hr, Or.inr ⟨rfl, root, ne⟩⟩
  · obtain ⟨s, hs, child⟩ := exists_parent ok ht root
    exact ⟨s, hs, Or.inl child⟩

/-- `D_t` is closed under the tree edges other than the edge from `t` to its parent. -/
theorem subtree_closed (ok : IsOrdering U ord) (hr : r₀ ∈ U) (first : U ⊆ laterSet ord r₀)
    {s t x y : V} (hs : s ∈ U) (ht : t ∈ U) (par : ParentOf G U ord r₀ s t) (hx : x ∈ U)
    (hy : y ∈ U) (xD : x ∈ subtreeSet G ord t)
    (edge : ParentOf G U ord r₀ x y ∨ ParentOf G U ord r₀ y x) (other : ¬ (x = t ∧ y = s)) :
    y ∈ subtreeSet G ord t := by
  rcases edge with down | up
  · rcases down with child | ⟨e, _, _⟩
    · exact subtree_nest ok ht xD (child_spec ok hx child).1
    · exfalso
      rw [e] at xD
      have tr : t = r₀ := laterSet_anti ok.1 ((subtree_piece ok ht).1 xD) (first ht)
      rcases par with child | ⟨_, _, ne⟩
      · rw [tr] at child
        exact root_not_child ok hs (first_root hr first) child
      · exact ne tr
  · by_cases xt : x = t
    · exfalso
      rw [xt] at up
      exact other ⟨xt, parentOf_unique ok hy hs up par⟩
    · rcases up with child | ⟨_, root, _⟩
      · exact parent_mem_subtree ok ht hy xD xt child
      · exact (xt (root_mem_subtree ok ht root xD)).elim

theorem remarkTree_reach (ok : IsOrdering U ord) (hr : r₀ ∈ U) (first : U ⊆ laterSet ord r₀) :
    ∀ m : ℕ, ∀ (t : V) (ht : t ∈ U), U.card ≤ (laterSet ord t).card + m →
      (remarkTree G U ord r₀).Reachable ⟨r₀, hr⟩ ⟨t, ht⟩ := by
  intro m
  induction m with
  | zero =>
    intro t ht big
    have eq : laterSet ord t = U :=
      Finset.eq_of_subset_of_card_le (later_sub ok t) (by omega)
    have e : t = r₀ := laterSet_anti ok.1 (by rw [eq]; exact hr) (first ht)
    subst e
    exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    intro t ht big
    by_cases e : t = r₀
    · subst e
      exact SimpleGraph.Reachable.refl _
    · obtain ⟨s, hs, par⟩ := parentOf_exists (G := G) ok hr ht e
      have lt := parent_card_lt ok hs ht first par
      have prev := ih s hs (by omega)
      have adj : (remarkTree G U ord r₀).Adj ⟨s, hs⟩ ⟨t, ht⟩ := by
        show (⟨s, hs⟩ : {v : V // v ∈ U}) ≠ ⟨t, ht⟩ ∧
          (ParentOf G U ord r₀ s t ∨ ParentOf G U ord r₀ t s)
        refine ⟨?_, Or.inl par⟩
        intro h
        exact (parent_later ok hs ht first par).2 (congrArg Subtype.val h).symm
      exact SimpleGraph.Reachable.trans prev (SimpleGraph.Adj.reachable adj)

theorem remarkTree_connected (ok : IsOrdering U ord) (hr : r₀ ∈ U)
    (first : U ⊆ laterSet ord r₀) : (remarkTree G U ord r₀).Connected := by
  haveI : Nonempty {v : V // v ∈ U} := ⟨⟨r₀, hr⟩⟩
  have all : ∀ t : {v : V // v ∈ U}, (remarkTree G U ord r₀).Reachable ⟨r₀, hr⟩ t :=
    fun t => remarkTree_reach ok hr first U.card t.1 t.2 (Nat.le_add_left _ _)
  exact ⟨fun x y =>
    SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (all x)) (all y)⟩

theorem remarkTree_bridge (ok : IsOrdering U ord) (hr : r₀ ∈ U) (first : U ⊆ laterSet ord r₀)
    {s t : {v : V // v ∈ U}} (par : ParentOf G U ord r₀ s.1 t.1) :
    ¬ ((remarkTree G U ord r₀).deleteEdges {s(s, t)}).Reachable t s := by
  intro h
  have key : s.1 ∈ subtreeSet G ord t.1 := by
    refine reachable_closed
      (P := fun x : {v : V // v ∈ U} => x.1 ∈ subtreeSet G ord t.1) h (subtree_self ok t.2) ?_
    intro x y px adj
    have px' : x.1 ∈ subtreeSet G ord t.1 := px
    show y.1 ∈ subtreeSet G ord t.1
    obtain ⟨adjT, notin⟩ := SimpleGraph.deleteEdges_adj.mp adj
    have adjT' : x ≠ y ∧
        (ParentOf G U ord r₀ x.1 y.1 ∨ ParentOf G U ord r₀ y.1 x.1) := adjT
    refine subtree_closed ok hr first s.2 t.2 par x.2 y.2 px' adjT'.2 ?_
    rintro ⟨e₁, e₂⟩
    apply notin
    have hx : x = t := Subtype.ext e₁
    have hy : y = s := Subtype.ext e₂
    rw [Set.mem_singleton_iff, hx, hy]
    exact Sym2.eq_swap
  have later := parent_later ok s.2 t.2 first par
  exact later.2 (laterSet_anti ok.1 later.1 ((subtree_piece ok t.2).1 key)).symm

theorem remarkTree_acyclic (ok : IsOrdering U ord) (hr : r₀ ∈ U)
    (first : U ⊆ laterSet ord r₀) : (remarkTree G U ord r₀).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b adj
  rw [SimpleGraph.isBridge_iff]
  have adj' : a ≠ b ∧ (ParentOf G U ord r₀ a.1 b.1 ∨ ParentOf G U ord r₀ b.1 a.1) := adj
  intro h
  rcases adj'.2 with par | par
  · exact remarkTree_bridge ok hr first par (SimpleGraph.Reachable.symm h)
  · have swap : (s(a, b) : Sym2 {v : V // v ∈ U}) = s(b, a) := Sym2.eq_swap
    rw [swap] at h
    exact remarkTree_bridge ok hr first par h

/-- A node whose bag contains `w`, other than `w`, lies in `D_w`. -/
theorem bag_mem_subtree (ok : IsOrdering U ord) {w t : V} (hw : w ∈ U) (ht : t ∈ U)
    (wB : w ∈ boundarySet G U ord t) : t ∈ subtreeSet G ord w ∧ t ≠ w := by
  have wB' : w ∈ U ∩ setNbhd G (subtreeSet G ord t) := wB
  obtain ⟨out, z, zD, adj⟩ := (mem_setNbhd G).mp (Finset.mem_inter.mp wB').2
  have notLater : w ∉ laterSet ord t :=
    fun h => out ((subtree_piece ok ht).2.2 z zD w h adj)
  have tw : t ≠ w := by
    intro e
    rw [e] at notLater
    exact notLater (later_self ok hw)
  have later : t ∈ laterSet ord w :=
    (laterSet_total (mem_ord ok hw) (mem_ord ok ht)).resolve_right notLater
  have inc : laterSet ord t ⊆ laterSet ord w := laterSet_trans ok.1 later
  have zL : z ∈ laterSet ord w := inc ((subtree_piece ok ht).1 zD)
  have zDw : z ∈ subtreeSet G ord w :=
    (subtree_piece ok hw).2.2 w (subtree_self ok hw) z zL adj.symm
  have nest : subtreeSet G ord t ⊆ subtreeSet G ord w :=
    piece_absorbs (subtree_piece ok hw)
      (fun y hy => inc ((subtree_piece ok ht).1 hy)) (subtree_piece ok ht).2.1
      ⟨z, zD, zDw⟩
  exact ⟨nest (subtree_self ok ht), tw⟩

theorem remark_vertex_reach (ok : IsOrdering U ord) (first : U ⊆ laterSet ord r₀)
    {w : V} (hw : w ∈ U) :
    ∀ m : ℕ, ∀ (t : V) (ht : t ∈ U) (mem : w ∈ insert t (boundarySet G U ord t)),
      U.card ≤ (laterSet ord t).card + m →
      ((remarkTree G U ord r₀).induce
        {x : {v : V // v ∈ U} | w ∈ insert x.1 (boundarySet G U ord x.1)}).Reachable
        ⟨⟨w, hw⟩, Finset.mem_insert_self _ _⟩ ⟨⟨t, ht⟩, mem⟩ := by
  have up : ∀ (t : V) (ht : t ∈ U), w ∈ insert t (boundarySet G U ord t) → t ≠ w →
      ∃ s, ∃ hs : s ∈ U, w ∈ insert s (boundarySet G U ord s) ∧
        ParentOf G U ord r₀ s t := by
    intro t ht mem tw
    have wB : w ∈ boundarySet G U ord t :=
      (Finset.mem_insert.mp mem).resolve_left (Ne.symm tw)
    obtain ⟨tD, _⟩ := bag_mem_subtree ok hw ht wB
    have notRoot : t ∉ roots G U ord := fun root => tw (root_mem_subtree ok hw root tD)
    obtain ⟨s, hs, child⟩ := exists_parent ok ht notRoot
    exact ⟨s, hs, child_boundary ok hs child wB, Or.inl child⟩
  intro m
  induction m with
  | zero =>
    intro t ht mem big
    by_cases e : t = w
    · subst e
      exact SimpleGraph.Reachable.refl _
    · exfalso
      obtain ⟨s, hs, _, par⟩ := up t ht mem e
      have lt := parent_card_lt ok hs ht first par
      have le := Finset.card_le_card (later_sub ok s)
      omega
  | succ m ih =>
    intro t ht mem big
    by_cases e : t = w
    · subst e
      exact SimpleGraph.Reachable.refl _
    · obtain ⟨s, hs, memS, par⟩ := up t ht mem e
      have lt := parent_card_lt ok hs ht first par
      have prev := ih s hs memS (by omega)
      have adj : (remarkTree G U ord r₀).Adj ⟨s, hs⟩ ⟨t, ht⟩ := by
        show (⟨s, hs⟩ : {v : V // v ∈ U}) ≠ ⟨t, ht⟩ ∧
          (ParentOf G U ord r₀ s t ∨ ParentOf G U ord r₀ t s)
        refine ⟨?_, Or.inl par⟩
        intro h
        exact (parent_later ok hs ht first par).2 (congrArg Subtype.val h).symm
      exact SimpleGraph.Reachable.trans prev
        (induce_reachable_of_adj (remarkTree G U ord r₀)
          {x : {v : V // v ∈ U} | w ∈ insert x.1 (boundarySet G U ord x.1)}
          ⟨s, hs⟩ ⟨t, ht⟩ memS mem adj)

/-- The tree decomposition of Remark 3.2. -/
def remarkTD (ok : IsOrdering U ord) (hr : r₀ ∈ U) (first : U ⊆ laterSet ord r₀) :
    TreeDecomposition G U {v : V // v ∈ U} where
  tree := remarkTree G U ord r₀
  bag := fun t => insert t.1 (boundarySet G U ord t.1)
  isTree := ⟨remarkTree_connected ok hr first, remarkTree_acyclic ok hr first⟩
  bag_sub := by
    intro t z hz
    rcases Finset.mem_insert.mp hz with e | h
    · rw [e]
      exact t.2
    · exact (Finset.mem_inter.mp (show z ∈ U ∩ setNbhd G (subtreeSet G ord t.1) from h)).1
  vertex := by
    intro w hw
    refine induce_connected_of (remarkTree G U ord r₀)
      {x : {v : V // v ∈ U} | w ∈ insert x.1 (boundarySet G U ord x.1)} ⟨w, hw⟩
      (Finset.mem_insert_self _ _) ?_
    intro c hc
    exact remark_vertex_reach ok first hw U.card c.1 c.2 hc (Nat.le_add_left _ _)
  edge := by
    intro u hu v hv adj
    rcases laterSet_total (mem_ord ok hu) (mem_ord ok hv) with h | h
    · exact ⟨⟨v, hv⟩, Finset.mem_insert_of_mem (later_endpoint ok hu hv adj h),
        Finset.mem_insert_self _ _⟩
    · exact ⟨⟨u, hu⟩, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (later_endpoint ok hv hu adj.symm h)⟩
  finite := inferInstance

end RemarkTree

/-- Remark 3.2, paper.tex 1029-1037. -/
theorem remarkTreeDecomposition_holds : Statement.remarkTreeDecomposition := by
  intro V _ _ G _ U ord ne ok
  have sub : U ⊆ ord.toFinset := fun z hz => by rw [ok.2]; exact hz
  obtain ⟨r₀, hr, first⟩ := exists_first ok.1 ne sub
  refine ⟨remarkTD ok hr first, fun t => rfl, ?_, ?_⟩
  · intro s t child
    show s ≠ t ∧ (ParentOf G U ord r₀ s.1 t.1 ∨ ParentOf G U ord r₀ t.1 s.1)
    refine ⟨?_, Or.inl (Or.inl child)⟩
    intro e
    exact (child_spec ok s.2 child).2.1 (congrArg Subtype.val e).symm
  · intro s t adj
    have adj' : s ≠ t ∧
        (ParentOf G U ord r₀ s.1 t.1 ∨ ParentOf G U ord r₀ t.1 s.1) := adj
    have rootR : r₀ ∈ roots G U ord := first_root hr first
    rcases adj'.2 with (c | ⟨e, root, _⟩) | (c | ⟨e, root, _⟩)
    · exact Or.inl c
    · exact Or.inr (Or.inr ⟨by rw [e]; exact rootR, root⟩)
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr ⟨root, by rw [e]; exact rootR⟩)

/-! ## Tools for the two concrete graphs -/

/-- The list is a walk: it is nonempty and consecutive entries are adjacent. -/
def walkB {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Bool
  | [] => false
  | [_] => true
  | a :: b :: l => decide (G.Adj a b) && walkB G (b :: l)

/-- The `k`-th stage of the computation of `U(x,r)`: the neighbors of `r` outside `N[x]`, and
then repeatedly the vertices outside `N[x]` with a neighbor in the current set. -/
def approx {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x r : V) : ℕ → Finset V
  | 0 => (exterior G x).filter (fun u => G.Adj r u)
  | k + 1 => approx G x r k ∪ (exterior G x).filter (fun v => ∃ u ∈ approx G x r k, G.Adj u v)

section Compute

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem joined_of_walk (l : List V) (h : walkB G l = true) : Joined G l.toFinset := by
  induction l with
  | nil => simp [walkB] at h
  | cons a t ih =>
    cases t with
    | nil => simpa using joined_singleton G a
    | cons b l =>
      simp only [walkB, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.toFinset_cons]
      exact joined_insert (ih h.2) (List.mem_toFinset.mpr List.mem_cons_self) h.1

theorem piece_of_walk {S D : Finset V} (l : List V) (walk : walkB G l = true)
    (eq : l.toFinset = D) (sub : D ⊆ S) (closed : ∀ u ∈ D, ∀ v ∈ S, G.Adj u v → v ∈ D) :
    Piece G S D := by
  refine ⟨sub, ?_, closed⟩
  rw [← eq]
  exact joined_of_walk G l walk

theorem alpha_eq_of {S I : Finset V} {k : ℕ} (sub : I ⊆ S)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (card : I.card = k)
    (upper : ∀ T ∈ S.powerset, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) → T.card ≤ k) :
    alpha G S = k := by
  apply Nat.le_antisymm
  · exact alpha_le G (fun T hT indT => upper T (Finset.mem_powerset.mpr hT) indT)
  · rw [← card]
    exact card_le_alpha G sub ind

theorem approx_succ (x r : V) (k : ℕ) :
    approx G x r (k + 1) =
      approx G x r k ∪ (exterior G x).filter (fun v => ∃ u ∈ approx G x r k, G.Adj u v) :=
  rfl

theorem approx_sub (x r : V) (k : ℕ) : approx G x r k ⊆ touched G x r := by
  induction k with
  | zero =>
    intro u hu
    have hu' : u ∈ (exterior G x).filter (fun u => G.Adj r u) := hu
    obtain ⟨ext, adj⟩ := Finset.mem_filter.mp hu'
    exact (touched_domain G x r).covers u ext adj
  | succ k ih =>
    intro v hv
    rw [approx_succ] at hv
    rcases Finset.mem_union.mp hv with h | h
    · exact ih h
    · obtain ⟨ext, u, hu, adj⟩ := Finset.mem_filter.mp h
      exact (touched_domain G x r).closed u (ih hu) v ext adj

theorem approx_zero_sub (x r : V) (k : ℕ) : approx G x r 0 ⊆ approx G x r k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    intro u hu
    rw [approx_succ]
    exact Finset.mem_union_left _ (ih hu)

/-- If a stage is closed under the growth step, it is `U(x,r)`. -/
theorem touched_eq_approx (x r : V) (k : ℕ)
    (closed : approx G x r (k + 1) ⊆ approx G x r k) : touched G x r = approx G x r k := by
  apply Finset.Subset.antisymm
  · apply touched_least G
    refine ⟨fun u hu => (touched_domain G x r).inside (approx_sub G x r k hu), ?_, ?_⟩
    · intro u ext adj
      apply approx_zero_sub G x r k
      show u ∈ (exterior G x).filter (fun u => G.Adj r u)
      exact Finset.mem_filter.mpr ⟨ext, adj⟩
    · intro u hu v ext adj
      apply closed
      rw [approx_succ]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ext, u, hu, adj⟩)
  · exact approx_sub G x r k

/-- On a hole, the vertex set has the size of the hole and every vertex has exactly two
neighbors in it. -/
theorem rim_two_neighbors {W : Finset V} {p : ℕ → V} {n : ℕ} (rim : Rim G W p n) :
    ((Finset.range n).image p).card = n ∧
      ∀ v ∈ (Finset.range n).image p,
        (((Finset.range n).image p).filter (fun u => G.Adj v u)).card = 2 := by
  have long := rim.long
  constructor
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb e
    by_contra ne
    exact rim.distinct (Finset.mem_range.mp (Finset.mem_coe.mp ha))
      (Finset.mem_range.mp (Finset.mem_coe.mp hb)) ne e
  · intro v hv
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hv
    have hi : i < n := Finset.mem_range.mp hi'
    obtain ⟨a, b, ha, hb, ab, adja, adjb⟩ :
        ∃ a b, a < n ∧ b < n ∧ a ≠ b ∧ G.Adj (p i) (p a) ∧ G.Adj (p i) (p b) := by
      by_cases i0 : i = 0
      · have h1 : (1 : ℕ) < n := by omega
        have h2 : n - 1 < n := by omega
        exact ⟨1, n - 1, h1, h2, by omega, (rim.adj hi h1).mpr (by omega),
          (rim.adj hi h2).mpr (by omega)⟩
      · by_cases im : i + 1 = n
        · have h1 : i - 1 < n := by omega
          have h2 : (0 : ℕ) < n := by omega
          exact ⟨i - 1, 0, h1, h2, by omega, (rim.adj hi h1).mpr (by omega),
            (rim.adj hi h2).mpr (by omega)⟩
        · have h1 : i - 1 < n := by omega
          have h2 : i + 1 < n := by omega
          exact ⟨i - 1, i + 1, h1, h2, by omega, (rim.adj hi h1).mpr (by omega),
            (rim.adj hi h2).mpr (by omega)⟩
    have ga := (rim.adj hi ha).mp adja
    have gb := (rim.adj hi hb).mp adjb
    have eq : ((Finset.range n).image p).filter (fun u => G.Adj (p i) u) = {p a, p b} := by
      apply Finset.Subset.antisymm
      · intro w hw
        obtain ⟨wS, adj⟩ := Finset.mem_filter.mp hw
        obtain ⟨k, hk', rfl⟩ := Finset.mem_image.mp wS
        have hk : k < n := Finset.mem_range.mp hk'
        have gk := (rim.adj hi hk).mp adj
        have cases : k = a ∨ k = b := by omega
        rcases cases with e | e
        · rw [e]
          exact Finset.mem_insert_self _ _
        · rw [e]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro w hw
        rcases Finset.mem_insert.mp hw with e | e
        · rw [e]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩, adja⟩
        · rw [Finset.mem_singleton.mp e]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩, adjb⟩
    rw [eq]
    exact Finset.card_pair (rim.distinct ha hb ab)

end Compute

/-! ## Example 3.1 (paper.tex 885-904) and the hub example (464-465) -/

/-- The cycle `0, 1, …, 8` of the example as a sequence. -/
def exampleP (i : ℕ) : Fin 10 := if h : i < 10 then ⟨i, h⟩ else 0

/-- A walk through all vertices of `G - N[x]` for `x` on the nine-cycle. -/
def exampleWalk (x : Fin 10) : List (Fin 10) :=
  match x.val with
  | 0 => [2, 3, 4, 5, 6, 7]
  | 1 => [9, 3, 4, 5, 6, 7, 8]
  | 2 => [4, 5, 6, 7, 8, 0, 9]
  | 3 => [5, 6, 7, 8, 0, 1]
  | 4 => [9, 6, 7, 8, 0, 1, 2]
  | 5 => [7, 8, 0, 1, 2, 3, 9]
  | 6 => [8, 0, 1, 2, 3, 4]
  | 7 => [9, 0, 1, 2, 3, 4, 5]
  | 8 => [1, 2, 3, 4, 5, 6, 9]
  | _ => []

theorem example_rim : Rim exampleGraph Finset.univ exampleP 9 := by
  have key : ∀ i : Fin 9, ∀ j : Fin 9, i < j →
      exampleP i.val ≠ exampleP j.val ∧
        (exampleGraph.Adj (exampleP i.val) (exampleP j.val) ↔
          i.val + 1 = j.val ∨ i.val = 0 ∧ j.val + 1 = 9) := by
    decide +kernel
  refine ⟨by omega, fun _ _ => Finset.mem_univ _, ?_⟩
  intro i j lt hj
  have hi : i < 9 := by omega
  exact key ⟨i, hi⟩ ⟨j, hj⟩ lt

/-- In the example graph, no vertex set of even size at least four induces a two-regular
graph. -/
theorem example_no_even_regular : ∀ S : Finset (Fin 10), 4 ≤ S.card → S.card % 2 = 0 →
    ¬ ∀ v ∈ S, (S.filter (fun u => exampleGraph.Adj v u)).card = 2 := by
  decide +kernel

/-- Example 3.1, paper.tex 888. -/
theorem exampleEvenHoleFree_holds : Statement.exampleEvenHoleFree := by
  show EvenHoleFree exampleGraph
  rw [evenHoleFree_iff exampleGraph]
  intro p n hole even
  obtain ⟨card, two⟩ := rim_two_neighbors exampleGraph hole
  have long := hole.long
  have par := Nat.even_iff.mp even
  exact example_no_even_regular _ (by rw [card]; exact long) (by rw [card]; exact par) two

theorem example_cycle_check : ∀ x : Fin 10, x ≠ 9 →
    (walkB exampleGraph (exampleWalk x) = true ∧
      (exampleWalk x).toFinset = exterior exampleGraph x) ∧
    ((exterior exampleGraph x).card = 6 ∨ (exterior exampleGraph x).card = 7) ∧
    ∀ w, exampleGraph.Adj x w → ∃ t ∈ exterior exampleGraph x, exampleGraph.Adj w t := by
  decide +kernel

/-- Example 3.1, paper.tex 892. -/
theorem exampleCycleVertices_holds : Statement.exampleCycleVertices := by
  intro x hx
  obtain ⟨⟨walk, eq⟩, card, sees⟩ := example_cycle_check x hx
  refine ⟨?_, card, sees⟩
  rw [← eq]
  exact joined_of_walk exampleGraph _ walk

/-- Example 3.1, paper.tex 895. -/
theorem exampleCenter_holds : Statement.exampleCenter := by
  have ext : exterior exampleGraph 9 = {1, 2, 4, 5, 7, 8} := by decide +kernel
  have sees : ∀ w : Fin 10, exampleGraph.Adj 9 w →
      ((∃ t ∈ ({1, 2} : Finset (Fin 10)), exampleGraph.Adj w t) ∧
          (∃ t ∈ ({4, 5} : Finset (Fin 10)), exampleGraph.Adj w t) ∧
          ¬ ∃ t ∈ ({7, 8} : Finset (Fin 10)), exampleGraph.Adj w t) ∨
        ((∃ t ∈ ({1, 2} : Finset (Fin 10)), exampleGraph.Adj w t) ∧
          (¬ ∃ t ∈ ({4, 5} : Finset (Fin 10)), exampleGraph.Adj w t) ∧
          ∃ t ∈ ({7, 8} : Finset (Fin 10)), exampleGraph.Adj w t) ∨
        ((¬ ∃ t ∈ ({1, 2} : Finset (Fin 10)), exampleGraph.Adj w t) ∧
          (∃ t ∈ ({4, 5} : Finset (Fin 10)), exampleGraph.Adj w t) ∧
          ∃ t ∈ ({7, 8} : Finset (Fin 10)), exampleGraph.Adj w t) := by
    decide +kernel
  have p12 : Piece exampleGraph (exterior exampleGraph 9) {1, 2} :=
    piece_of_walk exampleGraph [1, 2] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have p45 : Piece exampleGraph (exterior exampleGraph 9) {4, 5} :=
    piece_of_walk exampleGraph [4, 5] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have p78 : Piece exampleGraph (exterior exampleGraph 9) {7, 8} :=
    piece_of_walk exampleGraph [7, 8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have e12 : exampleGraph.Adj 1 2 := by decide +kernel
  have e45 : exampleGraph.Adj 4 5 := by decide +kernel
  have e78 : exampleGraph.Adj 7 8 := by decide +kernel
  exact ⟨ext, p12, p45, p78, e12, e45, e78, sees⟩

theorem example_union_check : ∀ a b : Fin 10, exampleGraph.Adj a b →
    4 ≤ (approx exampleGraph a b 10).card ∧
      (a ≠ 9 → 4 < (approx exampleGraph a b 10).card) := by
  decide +kernel

theorem example_union_90 : approx exampleGraph 9 0 10 = {1, 2, 7, 8} ∧
    approx exampleGraph 9 0 11 ⊆ approx exampleGraph 9 0 10 := by
  decide +kernel

/-- Example 3.1, paper.tex 899. -/
theorem exampleChoice_holds : Statement.exampleChoice := by
  have t : touched exampleGraph 9 0 = {1, 2, 7, 8} := by
    rw [touched_eq_approx exampleGraph 9 0 10 example_union_90.2]
    exact example_union_90.1
  have u : unionIn exampleGraph Finset.univ 9 0 = {1, 2, 7, 8} := by
    rw [unionIn_univ]
    exact t
  have adj90 : exampleGraph.Adj 9 0 := by decide +kernel
  have c4 : ({1, 2, 7, 8} : Finset (Fin 10)).card = 4 := by decide +kernel
  refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _, adj90, ?_⟩, u, t⟩
  intro a _ b _ adj
  obtain ⟨le, lt⟩ := example_union_check a b adj
  have low := Finset.card_le_card (approx_sub exampleGraph a b 10)
  have same : unionIn exampleGraph Finset.univ a b = touched exampleGraph a b :=
    unionIn_univ a b
  rw [u, same, c4]
  by_cases a9 : a = 9
  · rcases Nat.lt_or_ge 4 (touched exampleGraph a b).card with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, Or.inr ⟨a9.symm, Fin.zero_le b⟩⟩
  · have := lt a9
    exact Or.inl (by omega)

/-- Example 3.1, paper.tex 902-904. -/
theorem exampleSets_holds : Statement.exampleSets := by
  have a2 : alpha exampleGraph {1, 2, 7, 8} = 2 :=
    alpha_eq_of exampleGraph (I := {1, 8}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have i18 : ∀ x ∈ ({1, 8} : Finset (Fin 10)), ∀ y ∈ ({1, 8} : Finset (Fin 10)),
      ¬ exampleGraph.Adj x y := by decide +kernel
  have i27 : ∀ x ∈ ({2, 7} : Finset (Fin 10)), ∀ y ∈ ({2, 7} : Finset (Fin 10)),
      ¬ exampleGraph.Adj x y := by decide +kernel
  have s18 : ({1, 8} : Finset (Fin 10)) ⊆ {1, 2, 7, 8} := by decide +kernel
  have s27 : ({2, 7} : Finset (Fin 10)) ⊆ {1, 2, 7, 8} := by decide +kernel
  have c18 : ({1, 8} : Finset (Fin 10)).card = 2 := by decide +kernel
  have c27 : ({2, 7} : Finset (Fin 10)).card = 2 := by decide +kernel
  have dis : Disjoint ({2, 7} : Finset (Fin 10)) (nbhd exampleGraph 0) := by decide +kernel
  exact ⟨⟨s18, i18, c18.trans a2.symm⟩, ⟨s27, i27, c27.trans a2.symm⟩, dis⟩

/-- paper.tex 464-465. -/
theorem exampleHub_holds : Statement.exampleHub := by
  have center : IsProperWheelCenter exampleGraph Finset.univ 9 := by
    refine ⟨exampleP, 9, ⟨example_rim, Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
    · have h : ∀ i : Fin 9, (9 : Fin 10) ≠ exampleP i.val := by decide +kernel
      intro i hi
      exact h ⟨i, hi⟩
    · have h : (rimNeighbors exampleGraph exampleP 9 9).card = 3 := by decide +kernel
      omega
    · unfold InducesPathThree
      decide +kernel
    · unfold InducesEdgeAndVertex
      decide +kernel
  exact ⟨center, fun free => free 9 (Finset.mem_univ _) (Or.inl center)⟩

/-- The union `U(9,0)` of the example is hub-free. -/
theorem example_small_hubFree : HubFree exampleGraph {1, 2, 7, 8} := by
  have key : ∀ a ∈ ({1, 2, 7, 8} : Finset (Fin 10)), ∀ b ∈ ({1, 2, 7, 8} : Finset (Fin 10)),
      ∀ c ∈ ({1, 2, 7, 8} : Finset (Fin 10)),
        exampleGraph.Adj a b → exampleGraph.Adj b c → a = c := by
    decide +kernel
  intro v _ hub
  rcases hub with ⟨p, n, ⟨rim, _⟩, _⟩ | ⟨a, b₁, b₃, S, _⟩
  · have long := rim.long
    have e01 := (rim.pair 0 1 (by omega) (by omega)).2.mpr (Or.inl rfl)
    have e12 := (rim.pair 1 2 (by omega) (by omega)).2.mpr (Or.inl rfl)
    exact (rim.pair 0 2 (by omega) (by omega)).1
      (key _ (rim.inside 0 (by omega)) _ (rim.inside 1 (by omega)) _
        (rim.inside 2 (by omega)) e01 e12)
  · have long := S.long₁
    have path := S.path₁
    have e01 := (path.2 0 1 (by omega) (by omega)).2.mpr rfl
    have e12 := (path.2 1 2 (by omega) (by omega)).2.mpr rfl
    exact (path.2 0 2 (by omega) (by omega)).1
      (key _ (path.1 0 (by omega)) _ (path.1 1 (by omega)) _ (path.1 2 (by omega)) e01 e12)

/-- Example 3.1, paper.tex 904, from Theorem 4.10 and the correctness of the tables. -/
theorem exampleDeletion_of (order : Statement.order) (tables : Statement.tablesCorrect) :
    Statement.exampleDeletion := by
  obtain ⟨⟨ord, run⟩, all⟩ :=
    order exampleGraph exampleEvenHoleFree_holds {1, 2, 7, 8} example_small_hubFree
  obtain ⟨ok, _⟩ := all ord run
  refine ⟨ord, run, ?_⟩
  apply (tables exampleGraph {1, 2, 7, 8} ord _ ok).2.mpr
  have left : alpha exampleGraph
      ({1, 2, 7, 8} \ ({1, 2, 7, 8} ∩ nbhd exampleGraph 0)) = 2 :=
    alpha_eq_of exampleGraph (I := {2, 7}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have right : alpha exampleGraph {1, 2, 7, 8} = 2 :=
    alpha_eq_of exampleGraph (I := {1, 8}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact left.trans right.symm

/-- paper.tex 1214-1217. -/
theorem treeExample_holds : Statement.treeExample := by
  have ext : exterior treeGraph 0 = {2, 3, 4} := by decide +kernel
  have p34 : Piece treeGraph (exterior treeGraph 0) {3, 4} :=
    piece_of_walk treeGraph [3, 4] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have p2 : Piece treeGraph (exterior treeGraph 0) {2} :=
    piece_of_walk treeGraph [2] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have a34 : alpha treeGraph {3, 4} = 1 :=
    alpha_eq_of treeGraph (I := {4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have a2 : alpha treeGraph {2} = 1 :=
    alpha_eq_of treeGraph (I := {2}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have aAll : alpha treeGraph Finset.univ = 3 :=
    alpha_eq_of treeGraph (I := {0, 2, 3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have aDel : alpha treeGraph (Finset.univ.erase 0) = 2 :=
    alpha_eq_of treeGraph (I := {2, 3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have s4 : ({4} : Finset (Fin 5)) ⊆ {3, 4} := by decide +kernel
  have i4 : ∀ x ∈ ({4} : Finset (Fin 5)), ∀ y ∈ ({4} : Finset (Fin 5)),
      ¬ treeGraph.Adj x y := by decide +kernel
  have c4 : ({4} : Finset (Fin 5)).card = 1 := by decide +kernel
  have d4 : Disjoint ({4} : Finset (Fin 5)) (nbhd treeGraph 1) := by decide +kernel
  have m2 : (2 : Fin 5) ∈ nbhd treeGraph 1 := by decide +kernel
  refine ⟨ext, p34, p2, ⟨{4}, ⟨s4, i4, c4.trans a34.symm⟩, d4⟩, ?_, aAll, aDel⟩
  rintro ⟨I, ⟨sub, _, card⟩, dis⟩
  rw [a2] at card
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have z2 : z = 2 := Finset.mem_singleton.mp (sub hz)
  rw [z2] at hz
  exact (Finset.disjoint_left.mp dis) hz m2

/-! ## Further statements on the forest, Remark 3.2 and Example 3.1 -/

/-- paper.tex 1009-1010. -/
theorem childIntact_holds : Statement.childIntact := by
  intro V _ _ G _ U ord ok v hv u hu w wL wv uL
  obtain ⟨uD, uv, eq⟩ := child_spec ok hv hu
  have uE : u ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨uv, uD⟩
  have piece := region_piece G uE
  have uU : u ∈ U := subtree_sub ok hv uD
  have incU : laterSet ord u ⊆ laterSet ord w := laterSet_trans ok.1 uL
  have incW : laterSet ord w ⊆ laterSet ord v := laterSet_trans ok.1 wL
  refine ⟨?_, piece.2.1, ?_⟩
  · intro z hz
    rw [← eq] at hz
    exact incU ((subtree_piece ok uU).1 hz)
  · intro a ha b hb adj
    have aD : a ∈ subtreeSet G ord v := Finset.mem_of_mem_erase (piece.1 ha)
    have bD : b ∈ subtreeSet G ord v := (subtree_piece ok hv).2.2 a aD b (incW hb) adj
    have bv : b ≠ v := by
      intro e
      rw [e] at hb
      exact wv (laterSet_anti ok.1 wL hb).symm
    exact piece.2.2 a ha b (Finset.mem_erase.mpr ⟨bv, bD⟩) adj

/-- Remark 3.2, paper.tex 1034. -/
theorem remarkPath_holds : Statement.remarkPath := by
  intro V _ _ G _ U ord ok u hu z zB w hw uD wD
  have zB' : z ∈ U ∩ setNbhd G (subtreeSet G ord u) := zB
  obtain ⟨zU, zN⟩ := Finset.mem_inter.mp zB'
  obtain ⟨_, y, yD, adj⟩ := (mem_setNbhd G).mp zN
  have yDw : y ∈ subtreeSet G ord w := subtree_nest ok hw uD yD
  by_cases zD : z ∈ subtreeSet G ord w
  · have e : z = w :=
      laterSet_anti ok.1 ((subtree_piece ok zU).1 wD) ((subtree_piece ok hw).1 zD)
    rw [e]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ?_
    show z ∈ U ∩ setNbhd G (subtreeSet G ord w)
    exact Finset.mem_inter.mpr ⟨zU, (mem_setNbhd G).mpr ⟨zD, y, yDw, adj⟩⟩

/-- Remark 3.2, paper.tex 1047. -/
theorem remarkRestriction_holds : Statement.remarkRestriction := by
  intro V _ _ G _ U A ι D
  refine ⟨{ tree := D.tree, bag := fun t => D.bag t \ A, isTree := D.isTree, bag_sub := ?_,
            vertex := ?_, edge := ?_, finite := D.finite }, rfl, fun t => rfl⟩
  · intro t z hz
    obtain ⟨zb, zA⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨D.bag_sub t zb, zA⟩
  · intro v hv
    obtain ⟨vU, vA⟩ := Finset.mem_sdiff.mp hv
    have eq : {t : ι | v ∈ D.bag t \ A} = {t : ι | v ∈ D.bag t} := by
      ext t
      exact ⟨fun h => (Finset.mem_sdiff.mp h).1, fun h => Finset.mem_sdiff.mpr ⟨h, vA⟩⟩
    show (D.tree.induce {t : ι | v ∈ D.bag t \ A}).Connected
    rw [eq]
    exact D.vertex v vU
  · intro u hu v hv adj
    obtain ⟨uU, uA⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨vU, vA⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨t, tu, tv⟩ := D.edge u uU v vU adj
    exact ⟨t, Finset.mem_sdiff.mpr ⟨tu, uA⟩, Finset.mem_sdiff.mpr ⟨tv, vA⟩⟩

/-- Example 3.1, paper.tex 877-878 and 895-899, Figure 3. -/
theorem exampleComponents_holds : Statement.exampleComponents :=
  ⟨piece_of_walk exampleGraph [1, 2] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    piece_of_walk exampleGraph [7, 8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

/-- The two-regular vertex sets containing `9` are the three five-holes through `9`. -/
theorem example_regular_through_center : ∀ S : Finset (Fin 10), 9 ∈ S →
    (∀ v ∈ S, (S.filter (fun u => exampleGraph.Adj v u)).card = 2) →
    S.card = 5 ∧ (S ⊆ {9, 0, 1, 2, 3} ∨ S ⊆ {9, 3, 4, 5, 6} ∨ S ⊆ {9, 6, 7, 8, 0}) := by
  decide +kernel

/-- Example 3.1, paper.tex 888. -/
theorem exampleHoles_holds : Statement.exampleHoles := by
  intro p n hole ⟨i, hi, e⟩
  obtain ⟨card, two⟩ := rim_two_neighbors exampleGraph hole
  have mem : ∀ j, j < n → p j ∈ (Finset.range n).image p :=
    fun j hj => Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have center : (9 : Fin 10) ∈ (Finset.range n).image p := by
    rw [← e]
    exact mem i hi
  obtain ⟨five, sets⟩ := example_regular_through_center _ center two
  rw [card] at five
  refine ⟨five, ?_⟩
  rcases sets with h | h | h
  · exact Or.inl (fun j hj => h (mem j hj))
  · exact Or.inr (Or.inl (fun j hj => h (mem j hj)))
  · exact Or.inr (Or.inr (fun j hj => h (mem j hj)))

/-- For every ordering of `U(9,0)` in the example, the dynamic program answers yes. -/
theorem example_answer_of (tables : Statement.tablesCorrect) (ord : List (Fin 10))
    (ok : IsOrdering ({1, 2, 7, 8} : Finset (Fin 10)) ord) :
    tableAnswer exampleGraph {1, 2, 7, 8} ord ({1, 2, 7, 8} ∩ nbhd exampleGraph 0) := by
  apply (tables exampleGraph {1, 2, 7, 8} ord _ ok).2.mpr
  have left : alpha exampleGraph
      ({1, 2, 7, 8} \ ({1, 2, 7, 8} ∩ nbhd exampleGraph 0)) = 2 :=
    alpha_eq_of exampleGraph (I := {2, 7}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have right : alpha exampleGraph {1, 2, 7, 8} = 2 :=
    alpha_eq_of exampleGraph (I := {1, 8}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact left.trans right.symm

/-- Example 3.1, paper.tex 899-904, from Theorem 4.10 and the correctness of the tables. -/
theorem exampleStep_of (order : Statement.order) (tables : Statement.tablesCorrect) :
    Statement.exampleStep := by
  obtain ⟨pair, u, _⟩ := exampleChoice_holds
  obtain ⟨⟨ord, run⟩, all⟩ :=
    order exampleGraph exampleEvenHoleFree_holds {1, 2, 7, 8} example_small_hubFree
  have yes : ∀ ord', ProcedureOrder exampleGraph {1, 2, 7, 8} ord' →
      tableAnswer exampleGraph {1, 2, 7, 8} ord' ({1, 2, 7, 8} ∩ nbhd exampleGraph 0) :=
    fun ord' run' => example_answer_of tables ord' (all ord' run').1
  constructor
  · have run₀ : ProcedureOrder exampleGraph (unionIn exampleGraph Finset.univ 9 0) ord := by
      rw [u]
      exact run
    have yes₀ : tableAnswer exampleGraph (unionIn exampleGraph Finset.univ 9 0) ord
        (unionIn exampleGraph Finset.univ 9 0 ∩ nbhd exampleGraph 0) := by
      rw [u]
      exact yes ord run
    exact Step.deleteFirst pair run₀ yes₀
  · intro S' step
    have same : ∀ x r : Fin 10, IsChosenPair exampleGraph Finset.univ x r → x = 9 ∧ r = 0 := by
      intro x r pair'
      have h₁ := pair'.2.2.2 9 (Finset.mem_univ _) 0 (Finset.mem_univ _) pair.2.2.1
      have h₂ := pair.2.2.2 x (Finset.mem_univ _) r (Finset.mem_univ _) pair'.2.2.1
      have t₁ : x < 9 ∨ (x = 9 ∧ r ≤ 0) := by
        rcases h₁ with lt | ⟨_, h⟩
        · rcases h₂ with lt' | ⟨eq', _⟩
          · omega
          · omega
        · exact h
      have t₂ : 9 < x ∨ (9 = x ∧ 0 ≤ r) := by
        rcases h₂ with lt | ⟨_, h⟩
        · rcases h₁ with lt' | ⟨eq', _⟩
          · omega
          · omega
        · exact h
      rcases t₁ with a | ⟨a, b⟩
      · rcases t₂ with c | ⟨c, _⟩
        · exact (lt_asymm a c).elim
        · rw [← c] at a
          exact (lt_irrefl _ a).elim
      · exact ⟨a, le_antisymm b (Fin.zero_le r)⟩
    cases step with
    | deleteFirst pair' order' yes' =>
      rw [(same _ _ pair').1]
    | deleteSecond pair' order' no' =>
      exfalso
      obtain ⟨ex, er⟩ := same _ _ pair'
      rw [ex, er, u] at order' no'
      exact no' (yes _ order')

end

end EHFPaper
