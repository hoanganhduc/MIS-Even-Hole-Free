import Statements.PaperStatements
import Statements.PaperBridge

/-!
# Counting and elementary facts about the algorithm (Sections 3-5)

Proofs of the following statements of `PaperStatements`: `kPositive`, `emptyClique`,
`twoChoices`, `pairCount`, `pairCountIn`, `poolStep`, `searchCount`, `unionAvoidsPair`,
`coveredOrSmaller`, `properWheelInduced`, `loadedPyramidInduced`, `loadedPyramidInducedBoth`,
`initialBoundary`, `weightedExchangeFails`, `balanceTest`, `keyCount`, `keyCountGlobal`,
`prefixKeyCount`, `externalChoices`, `familyNonMaximal`, and `archive` from `Statement.order`
and `Statement.subtreeComponent`. Auxiliary lemmas are in `EHFPaper.AlgoFacts`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace EHFPaper

namespace AlgoFacts

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ### The weighted example: the path `0 1 2` with weights `1, 10, 1` -/

/-- The edges `01` and `12`. -/
def pathRel (i j : Fin 3) : Prop := i.val + 1 = j.val

instance (i j : Fin 3) : Decidable (pathRel i j) := by
  unfold pathRel
  infer_instance

/-- The path on the vertices `0, 1, 2`. -/
def pathGraph : SimpleGraph (Fin 3) := SimpleGraph.fromRel pathRel

instance : DecidableRel pathGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (pathRel a b ∨ pathRel b a)))

/-- The weights `1, 10, 1`. -/
def pathWeight (i : Fin 3) : ℕ := if i = 1 then 10 else 1

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mem_rim_iff {U D : Finset V} {t : V} :
    t ∈ rim G U D ↔ t ∈ U ∧ t ∉ D ∧ ∃ z ∈ D, G.Adj z t := by
  unfold rim
  rw [Finset.mem_inter, mem_setNbhd G]

theorem unionIn_sub (S : Finset V) (x r : V) : unionIn G S x r ⊆ exterior G x := by
  intro v hv
  unfold unionIn at hv
  obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_inter.mp (region_sub G _ u hu)).2

theorem indep_single (v : V) : Independent G ({v} : Finset V) := by
  intro a ha b hb e
  rw [Finset.mem_singleton] at ha hb
  rw [ha, hb] at e
  exact e.ne rfl

theorem sum_choose_le (n L : ℕ) :
    ∑ j ∈ Finset.range (L + 1), Nat.choose n j ≤ (n + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have c : Nat.choose n (L + 1) ≤ n ^ (L + 1) := Nat.choose_le_pow n (L + 1)
    have p : n ^ (L + 1) ≤ n * (n + 1) ^ L := by
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) L)
    calc ∑ j ∈ Finset.range (L + 1), Nat.choose n j + Nat.choose n (L + 1)
        ≤ (n + 1) ^ L + n * (n + 1) ^ L := Nat.add_le_add ih (c.trans p)
      _ = (n + 1) ^ (L + 1) := by ring

theorem sum_choose_min (n L : ℕ) :
    ∑ j ∈ Finset.range (min n L + 1), Nat.choose n j ≤ (n + 1) ^ L :=
  (Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.succ_le_succ (min_le_right n L)))).trans (sum_choose_le n L)

/-- A family of independent subsets of a set of independence number at most `L`. -/
theorem indep_family_card {Bd : Finset V} {L : ℕ} (small : alpha G Bd ≤ L)
    (fam : Finset (Finset V)) (h : ∀ T ∈ fam, T ⊆ Bd ∧ Independent G T) :
    fam.card ≤
      ∑ j ∈ Finset.range (min (Fintype.card V) L + 1), Nat.choose (Fintype.card V) j := by
  have sub : fam ⊆ (Finset.range (min (Fintype.card V) L + 1)).biUnion
      (fun j => (Finset.univ : Finset V).powersetCard j) := by
    intro T hT
    obtain ⟨tb, ind⟩ := h T hT
    have c1 : T.card ≤ L := (card_le_alpha G tb ind).trans small
    have c2 : T.card ≤ Fintype.card V := Finset.card_le_univ T
    exact Finset.mem_biUnion.mpr ⟨T.card,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min c2 c1)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.card_powersetCard, Finset.card_univ]

/-- A family of sets, each determined by an independent subset of `Bd`. -/
theorem keys_card {Bd : Finset V} {L : ℕ} (small : alpha G Bd ≤ L)
    (key : Finset V → Finset V) (F : Finset (Finset V))
    (h : ∀ P ∈ F, ∃ T, T ⊆ Bd ∧ Independent G T ∧ P = key T) :
    F.card ≤
      ∑ j ∈ Finset.range (min (Fintype.card V) L + 1), Nat.choose (Fintype.card V) j := by
  classical
  let fam := Bd.powerset.filter (fun T => Independent G T)
  have sub : F ⊆ fam.image key := by
    intro P hP
    obtain ⟨T, tb, ind, rfl⟩ := h P hP
    exact Finset.mem_image.mpr
      ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr tb, ind⟩, rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    (indep_family_card small fam (fun T hT =>
      ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩)))

/-- A family of independent subsets of a subset `Bd` of `W` of independence number at most
`L`, counted inside `W`. -/
theorem indep_family_card_in {Bd W : Finset V} {L : ℕ} (inW : Bd ⊆ W)
    (small : alpha G Bd ≤ L) (fam : Finset (Finset V))
    (h : ∀ T ∈ fam, T ⊆ Bd ∧ Independent G T) :
    fam.card ≤ ∑ j ∈ Finset.range (min W.card L + 1), Nat.choose W.card j := by
  have sub : fam ⊆ (Finset.range (min W.card L + 1)).biUnion
      (fun j => W.powersetCard j) := by
    intro T hT
    obtain ⟨tb, ind⟩ := h T hT
    have c1 : T.card ≤ L := (card_le_alpha G tb ind).trans small
    have c2 : T.card ≤ W.card := Finset.card_le_card (tb.trans inW)
    exact Finset.mem_biUnion.mpr ⟨T.card,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min c2 c1)),
      Finset.mem_powersetCard.mpr ⟨tb.trans inW, rfl⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.card_powersetCard]

/-- A family of sets, each determined by an independent subset of `Bd ⊆ W`. -/
theorem keys_card_in {Bd W : Finset V} {L : ℕ} (inW : Bd ⊆ W) (small : alpha G Bd ≤ L)
    (key : Finset V → Finset V) (F : Finset (Finset V))
    (h : ∀ P ∈ F, ∃ T, T ⊆ Bd ∧ Independent G T ∧ P = key T) :
    F.card ≤ ∑ j ∈ Finset.range (min W.card L + 1), Nat.choose W.card j := by
  classical
  let fam := Bd.powerset.filter (fun T => Independent G T)
  have sub : F ⊆ fam.image key := by
    intro P hP
    obtain ⟨T, tb, ind, rfl⟩ := h P hP
    exact Finset.mem_image.mpr
      ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr tb, ind⟩, rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    (indep_family_card_in inW small fam (fun T hT =>
      ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩)))

theorem takeWhile_take (l : List V) (p : V → Bool) :
    ∃ i ≤ l.length, l.takeWhile p = l.take i := by
  induction l with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons a t ih =>
    obtain ⟨i, hi, eq⟩ := ih
    by_cases h : p a = true
    · exact ⟨i + 1, Nat.succ_le_succ hi, by
        rw [List.takeWhile_cons_of_pos h, List.take_succ_cons, eq]⟩
    · exact ⟨0, Nat.zero_le _, by rw [List.takeWhile_cons_of_neg h]; rfl⟩

end Basic

section Ordered

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mem_forbiddenFamily {U : Finset V} {ord : List V} {v : V} {P : Finset V} :
    P ∈ forbiddenFamily G U ord v ↔ ∃ T, (T ⊆ boundarySet G U ord v ∧ Independent G T) ∧
      subtreeSet G ord v ∩ rim G U T = P := by
  unfold forbiddenFamily
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]

theorem mem_of_mem_dropWhile (p : V → Bool) :
    ∀ l : List V, ∀ w ∈ l.dropWhile p, w ∈ l := by
  intro l
  induction l with
  | nil =>
    intro w hw
    exact hw
  | cons a t ih =>
    intro w hw
    by_cases h : p a = true
    · rw [List.dropWhile_cons_of_pos h] at hw
      exact List.mem_cons_of_mem _ (ih w hw)
    · rw [List.dropWhile_cons_of_neg h] at hw
      exact hw

theorem laterSet_sub_toFinset (l : List V) (v : V) : laterSet l v ⊆ l.toFinset := by
  intro w hw
  unfold laterSet at hw
  exact List.mem_toFinset.mpr (mem_of_mem_dropWhile _ l w (List.mem_toFinset.mp hw))

end Ordered

end AlgoFacts

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance AlgoFacts

/-- paper.tex 1937. -/
theorem kPositive_holds : Statement.kPositive := by
  unfold Statement.kPositive paperK
  omega

/-- paper.tex 774. -/
theorem emptyClique_holds : Statement.emptyClique := by
  intro V _ _ G _ u hu
  simp at hu

/-- paper.tex 1872. -/
theorem twoChoices_holds : Statement.twoChoices := by
  have two : ∀ {V : Type} [DecidableEq V] (v : V) (P : Finset V),
      (({v} \ P).powerset).card ≤ 2 := by
    intro V _ v P
    rw [Finset.card_powerset]
    have c : ({v} \ P).card ≤ 1 := (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
    calc 2 ^ ({v} \ P).card ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) c
      _ = 2 := rfl
  refine ⟨two, ?_⟩
  intro V _ _ G _ U ord v u P
  calc ((({v} \ P).powerset).image (fun E => projection G U ord u P E)).card
      ≤ (({v} \ P).powerset).card := Finset.card_image_le
    _ ≤ 2 := two v P

/-- paper.tex 1742. -/
theorem pairCount_holds : Statement.pairCount := by
  intro V _ _ G _
  have key : ∀ n : ℕ, n * (n - 1) + n = n * n := by
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have sub : ((Finset.univ : Finset (V × V)).filter (fun q => G.Adj q.1 q.2)) ⊆
      (Finset.univ : Finset V).offDiag := by
    intro q hq
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp hq).2.ne⟩
  have c := Finset.card_le_card sub
  rw [Finset.offDiag_card, Finset.card_univ] at c
  refine c.trans ?_
  have := key (Fintype.card V)
  omega

/-- paper.tex 1781. -/
theorem poolStep_holds : Statement.poolStep := by
  intro V _ _ G _ v ys
  refine ⟨Nat.add_le_add_right
    ((Finset.card_filter_le _ _).trans (List.toFinset_card_le ys)) 1, ?_⟩
  rw [cliqueFamilyOfList]
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
  exact Finset.card_image_le.trans
    ((Finset.card_filter_le _ _).trans (List.toFinset_card_le ys))

/-- paper.tex 1766. -/
theorem searchCount_holds : Statement.searchCount := by
  intro V _ _ G _ U q out
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    induction h with
    | done => exact ⟨0, OrderRunSearches.done⟩
    | keep meet run ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s, OrderRunSearches.keep meet hs⟩
    | fresh miss found meet run ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s + 1, OrderRunSearches.fresh miss found meet hs⟩
  · rintro ⟨s, h⟩
    induction h with
    | done => exact OrderRun.done
    | keep meet run ih => exact OrderRun.keep meet ih
    | fresh miss found meet run ih => exact OrderRun.fresh miss found meet ih
  · intro s h
    induction h with
    | done => exact Nat.le_refl 0
    | keep meet run ih => exact ih.trans (Nat.le_succ _)
    | fresh miss found meet run ih => exact Nat.succ_le_succ ih

/-- paper.tex 354, 429, 993. -/
theorem unionAvoidsPair_holds : Statement.unionAvoidsPair := by
  intro V _ _ G _ S x r edge
  have in1 := unionIn_sub (G := G) S x r
  have in2 := (touched_domain G x r).inside
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact ((mem_exterior G).mp (in1 h)).1 rfl
  · exact ((mem_exterior G).mp (in1 h)).2 edge
  · exact ((mem_exterior G).mp (in2 h)).1 rfl
  · exact ((mem_exterior G).mp (in2 h)).2 edge

/-- paper.tex 458. -/
theorem coveredOrSmaller_holds : Statement.coveredOrSmaller := by
  intro V _ _ G _ ehf x r edge y hy
  rcases covered_or_smaller G ehf edge hy with cov | small
  · exact Or.inl ((covered_iff_coveredIn (G := G) _ _).mp cov)
  · exact Or.inr small

/-- paper.tex 641, proper wheels. -/
theorem properWheelInduced_holds : Statement.properWheelInduced := by
  intro V _ _ G _ W J p n v sub wheel
  obtain ⟨⟨hole, cw, off, three⟩, noPath, noEdge⟩ := wheel
  exact ⟨⟨hole_mono G sub hole, sub cw, off, three⟩, noPath, noEdge⟩

/-- A pyramid of an induced subgraph, with the same paths, in a larger induced subgraph; every
loading path stays a loading path. -/
theorem AlgoFacts.lift_pyramid {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {W J : Finset V} {a b₁ v b₃ : V} (sub : W ⊆ J) (S : EHFHub.ShortPyramid G W a b₁ v b₃) :
    ∃ S' : EHFHub.ShortPyramid G J a b₁ v b₃,
      S'.n₁ = S.n₁ ∧ S'.q₁ = S.q₁ ∧ S'.n₃ = S.n₃ ∧ S'.q₃ = S.q₃ ∧
        ∀ (g : ℕ → V) (d : ℕ), EHFHub.Loads G S g d → EHFHub.Loads G S' g d := by
  refine ⟨{ n₁ := S.n₁,
            q₁ := S.q₁,
            n₃ := S.n₃,
            q₃ := S.q₃,
            corner := sub S.corner,
            path₁ := ⟨fun i hi => sub (S.path₁.1 i hi), S.path₁.2⟩,
            path₃ := ⟨fun i hi => sub (S.path₃.1 i hi), S.path₃.2⟩,
            first₁ := S.first₁,
            last₁ := S.last₁,
            first₃ := S.first₃,
            last₃ := S.last₃,
            long₁ := S.long₁,
            long₃ := S.long₃,
            off₁ := S.off₁,
            off₃ := S.off₃,
            apart := S.apart }, rfl, rfl, rfl, rfl, ?_⟩
  intro g d L
  exact ⟨⟨fun i hi => sub (L.path.1 i hi), L.path.2⟩, L.fresh₁, L.clear₃, L.atCorner, L.touch,
    L.prior⟩

/-- paper.tex 641, loaded pyramids. -/
theorem loadedPyramidInduced_holds : Statement.loadedPyramidInduced := by
  intro V _ _ G _ W J a b₁ v b₃ S g d sub L
  obtain ⟨S', e1, e2, e3, e4, lift⟩ := AlgoFacts.lift_pyramid sub S
  exact ⟨S', e1, e2, e3, e4, lift g d L⟩

/-- paper.tex 641, loaded pyramids in either orientation. -/
theorem loadedPyramidInducedBoth_holds : Statement.loadedPyramidInducedBoth := by
  intro V _ _ G _ W J a b₁ v b₃ S g d sub L
  obtain ⟨S', e1, e2, e3, e4, lift⟩ := AlgoFacts.lift_pyramid sub S
  refine ⟨S', e1, e2, e3, e4, ?_⟩
  rcases L with L | ⟨S2, f1, f2, f3, f4, L2⟩
  · exact Or.inl (lift g d L)
  · obtain ⟨S2', g1, g2, g3, g4, lift2⟩ := AlgoFacts.lift_pyramid sub S2
    exact Or.inr ⟨S2', (g1.trans f1).trans e3.symm, (g2.trans f2).trans e4.symm,
      (g3.trans f3).trans e1.symm, (g4.trans f4).trans e2.symm, lift2 g d L2⟩

/-- paper.tex 489. -/
theorem initialBoundary_holds : Statement.initialBoundary := by
  intro V _ _ G _ U C hC
  have piece := (scanPieces_spec G U).2 C hC
  by_contra ne
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  obtain ⟨tU, tC, z, zC, edge⟩ := mem_rim_iff.mp ht
  exact tC (piece.2.2 z zC t tU edge)

/-- paper.tex 3652-3653. -/
theorem weightedExchangeFails_holds : Statement.weightedExchangeFails := by
  have ext2 : ∀ u : Fin 3, u ≠ 0 ∧ ¬ pathGraph.Adj 0 u → u = 2 := by decide
  have rest : ∀ u : Fin 3, u ≠ 1 → u ∈ ({0, 2} : Finset (Fin 3)) := by decide
  have e12 : pathGraph.Adj 1 2 := by decide
  have mem2 : (2 : Fin 3) ∈ touched pathGraph 0 1 :=
    (mem_touched pathGraph).mpr (Hit.start (by decide) (by decide) e12)
  have w2 : weight pathWeight ({2} : Finset (Fin 3)) = 1 := by
    rw [weight, Finset.sum_singleton]
    rfl
  have w1 : weight pathWeight ({1} : Finset (Fin 3)) = 10 := by
    rw [weight, Finset.sum_singleton]
    rfl
  have w02 : weight pathWeight ({0, 2} : Finset (Fin 3)) = 2 := by decide
  refine ⟨Fin 3, inferInstance, inferInstance, pathGraph, inferInstance, pathWeight, 0, 1,
    ?_, by decide, ?_, ?_, ?_⟩
  · intro n hn _ ⟨f, inj, _⟩
    have := Fintype.card_le_of_injective f inj
    simp at this
    omega
  · intro u
    unfold pathWeight
    split <;> omega
  · have lhs : weightedAlpha pathGraph pathWeight
        (touched pathGraph 0 1 \ nbhd pathGraph 1) ≤ 0 := by
      unfold weightedAlpha
      apply Finset.sup_le
      intro I hI
      obtain ⟨sub, _⟩ := (mem_independentFamily pathGraph _ I).mp hI
      have empty : I = ∅ := by
        by_contra ne
        obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr ne
        obtain ⟨ut, un⟩ := Finset.mem_sdiff.mp (sub hu)
        have u2 : u = 2 :=
          ext2 u ((mem_exterior pathGraph).mp ((touched_domain pathGraph 0 1).inside ut))
        rw [u2] at un
        exact un ((mem_nbhd pathGraph).mpr e12)
      rw [empty]
      simp [weight]
    have rhs : weight pathWeight ({2} : Finset (Fin 3)) ≤
        weightedAlpha pathGraph pathWeight (touched pathGraph 0 1) :=
      Finset.le_sup (f := weight pathWeight)
        ((mem_independentFamily pathGraph _ _).mpr
          ⟨Finset.singleton_subset_iff.mpr mem2, indep_single 2⟩)
    have pos : 0 < weight pathWeight ({2} : Finset (Fin 3)) := by rw [w2]; exact Nat.one_pos
    exact (lhs.trans_lt pos).trans_le rhs
  · have lhs : weightedAlpha pathGraph pathWeight (Finset.univ.erase 1) ≤ 2 := by
      unfold weightedAlpha
      apply Finset.sup_le
      intro I hI
      obtain ⟨sub, _⟩ := (mem_independentFamily pathGraph _ I).mp hI
      have inc : I ⊆ ({0, 2} : Finset (Fin 3)) :=
        fun u hu => rest u (Finset.mem_erase.mp (sub hu)).1
      have := Finset.sum_le_sum_of_subset (f := pathWeight) inc
      rw [← w02]
      exact this
    have rhs : weight pathWeight ({1} : Finset (Fin 3)) ≤
        weightedAlpha pathGraph pathWeight Finset.univ :=
      Finset.le_sup (f := weight pathWeight)
        ((mem_independentFamily pathGraph _ _).mpr
          ⟨Finset.subset_univ _, indep_single 1⟩)
    have pos : 2 < weight pathWeight ({1} : Finset (Fin 3)) := by rw [w1]; decide
    exact (lhs.trans_lt pos).trans_le rhs

/-- paper.tex 1808-1811. -/
theorem balanceTest_holds : Statement.balanceTest := by
  intro V _ _ G _ J B Z n zj bj jn
  constructor
  · constructor
    · intro notBal
      have found : ∃ R, Piece G (J \ Z) R ∧ paperK < alpha G (B ∩ R) := by
        by_contra none
        apply notBal
        refine ⟨zj, fun R piece => ?_⟩
        by_contra big
        exact none ⟨R, piece, by omega⟩
      obtain ⟨R, piece, big⟩ := found
      rw [Finset.inter_comm] at big
      obtain ⟨I, sub, ind, size⟩ := (heavy_test G R B paperK).mp big
      refine ⟨I, Finset.mem_powersetCard.mpr ⟨?_, size⟩, ind, R, piece,
        fun u hu => (Finset.mem_inter.mp (sub hu)).1⟩
      intro u hu
      obtain ⟨uR, uB⟩ := Finset.mem_inter.mp (sub hu)
      exact Finset.mem_sdiff.mpr ⟨uB, (Finset.mem_sdiff.mp (piece.1 uR)).2⟩
    · rintro ⟨I, hI, ind, R, piece, iR⟩ bal
      obtain ⟨iB, size⟩ := Finset.mem_powersetCard.mp hI
      have sub : I ⊆ B ∩ R :=
        fun u hu => Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (iB hu)).1, iR hu⟩
      have big := card_le_alpha G sub ind
      have small := bal.2 R piece
      omega
  · rw [Finset.card_powersetCard]
    have c : (B \ Z).card ≤ n :=
      (Finset.card_le_card (Finset.sdiff_subset.trans bj)).trans jn
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left c _)

/-- Eq. (10), paper.tex 1844-1853, in the current graph `G[U]`. -/
theorem keyCount_holds : Statement.keyCount := by
  intro V _ _ G _ U ord v small
  refine ⟨?_, sum_choose_min _ _⟩
  apply keys_card_in (show boundarySet G U ord v ⊆ U from Finset.inter_subset_left) small
    (fun T => subtreeSet G ord v ∩ rim G U T)
  intro P hP
  obtain ⟨T, ⟨tb, ind⟩, rfl⟩ := mem_forbiddenFamily.mp hP
  exact ⟨T, tb, ind, rfl⟩

/-- Eq. (10), paper.tex 1844-1853, with the number of vertices of the whole graph. -/
theorem keyCountGlobal_holds : Statement.keyCountGlobal := by
  intro V _ _ G _ U ord v small
  refine ⟨?_, sum_choose_min _ _⟩
  apply keys_card small (fun T => subtreeSet G ord v ∩ rim G U T)
  intro P hP
  obtain ⟨T, ⟨tb, ind⟩, rfl⟩ := mem_forbiddenFamily.mp hP
  exact ⟨T, tb, ind, rfl⟩

/-- paper.tex 1742, for the current graph `G[S]`. -/
theorem pairCountIn_holds : Statement.pairCountIn := by
  intro V _ _ G _ S
  have key : ∀ n : ℕ, n * (n - 1) + n = n * n := by
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have sub : ((S ×ˢ S).filter (fun q => G.Adj q.1 q.2)) ⊆ S.offDiag := by
    intro q hq
    obtain ⟨m, adj⟩ := Finset.mem_filter.mp hq
    obtain ⟨a, b⟩ := Finset.mem_product.mp m
    exact Finset.mem_offDiag.mpr ⟨a, b, adj.ne⟩
  have c := Finset.card_le_card sub
  rw [Finset.offDiag_card] at c
  refine c.trans ?_
  have := key S.card
  omega

/-- paper.tex 474-475. -/
theorem prefixKeyCount_holds : Statement.prefixKeyCount := by
  intro V _ _ G _ U X C xu piece small F hF
  refine (keys_card small (fun T => C ∩ rim G U T) F ?_).trans (sum_choose_min _ _)
  intro P hP
  obtain ⟨T, tx, ind, rfl⟩ := hF P hP
  refine ⟨T ∩ rim G U C, Finset.inter_subset_right,
    independent_mono G ind Finset.inter_subset_left, ?_⟩
  ext c
  rw [Finset.mem_inter, Finset.mem_inter]
  constructor
  · rintro ⟨cC, cr⟩
    refine ⟨cC, ?_⟩
    obtain ⟨cU, cT, z, zT, edge⟩ := mem_rim_iff.mp cr
    have zX := tx zT
    have zC : z ∉ C := fun h => (Finset.mem_sdiff.mp (piece.1 h)).2 zX
    exact mem_rim_iff.mpr ⟨cU, fun h => cT (Finset.mem_inter.mp h).1, z,
      Finset.mem_inter.mpr ⟨zT, mem_rim_iff.mpr ⟨xu zX, zC, c, cC, edge.symm⟩⟩, edge⟩
  · rintro ⟨cC, cr⟩
    obtain ⟨cU, _, z, zT', edge⟩ := mem_rim_iff.mp cr
    have cX : c ∉ X := (Finset.mem_sdiff.mp (piece.1 cC)).2
    exact ⟨cC, mem_rim_iff.mpr ⟨cU, fun h => cX (tx h), z, (Finset.mem_inter.mp zT').1, edge⟩⟩

/-- paper.tex 541 and 1052-1058. -/
theorem externalChoices_holds : Statement.externalChoices := by
  intro V _ _ G _ U ord ok v hv
  have dU : subtreeSet G ord v ⊆ U := by
    intro w hw
    rw [← ok.2]
    exact laterSet_sub_toFinset ord v (region_sub G _ v hw)
  constructor
  · intro P
    constructor
    · intro hP
      obtain ⟨T, ⟨tb, ind⟩, rfl⟩ := mem_forbiddenFamily.mp hP
      refine ⟨T, ?_, ind, rfl⟩
      intro t ht
      obtain ⟨tU, tD, _⟩ := mem_rim_iff.mp (tb ht)
      exact Finset.mem_sdiff.mpr ⟨tU, tD⟩
    · rintro ⟨I, iout, ind, rfl⟩
      refine mem_forbiddenFamily.mpr ⟨I ∩ boundarySet G U ord v,
        ⟨Finset.inter_subset_right, independent_mono G ind Finset.inter_subset_left⟩, ?_⟩
      ext c
      rw [Finset.mem_inter, Finset.mem_inter]
      constructor
      · rintro ⟨cD, cr⟩
        obtain ⟨cU, _, z, zT, edge⟩ := mem_rim_iff.mp cr
        have cI : c ∉ I := fun h => (Finset.mem_sdiff.mp (iout h)).2 cD
        exact ⟨cD, mem_rim_iff.mpr ⟨cU, cI, z, (Finset.mem_inter.mp zT).1, edge⟩⟩
      · rintro ⟨cD, cr⟩
        obtain ⟨cU, cI, z, zI, edge⟩ := mem_rim_iff.mp cr
        obtain ⟨zU, zD⟩ := Finset.mem_sdiff.mp (iout zI)
        have zB : z ∈ boundarySet G U ord v := mem_rim_iff.mpr ⟨zU, zD, c, cD, edge.symm⟩
        exact ⟨cD, mem_rim_iff.mpr ⟨cU, fun h => cI (Finset.mem_inter.mp h).1, z,
          Finset.mem_inter.mpr ⟨zI, zB⟩, edge⟩⟩
  · intro I J iout indI jsub indJ
    constructor
    · intro both
      rw [Finset.disjoint_left]
      intro c cJ cm
      obtain ⟨_, cr⟩ := Finset.mem_inter.mp cm
      obtain ⟨_, _, z, zI, edge⟩ := mem_rim_iff.mp cr
      exact both z (Finset.mem_union_left _ zI) c (Finset.mem_union_right _ cJ) edge
    · intro dis
      apply independent_union G indI indJ
      intro x hx y hy edge
      have yD := jsub hy
      have yI : y ∉ I := fun h => (Finset.mem_sdiff.mp (iout h)).2 yD
      exact Finset.disjoint_left.mp dis hy
        (Finset.mem_inter.mpr ⟨yD, mem_rim_iff.mpr ⟨dU yD, yI, x, hx, edge⟩⟩)

/-- Eq. (11), paper.tex 1858-1861, from Theorem 4.10 and the description of `D_v` as a component
(paper.tex 1844). -/
theorem archive_of (order : Statement.order) (comp : Statement.subtreeComponent) :
    Statement.archive := by
  intro V _ _ G _ ehf U ord free run
  obtain ⟨ok, bound⟩ := (@order V _ _ G _ ehf U free).2 ord run
  have small : ∀ v ∈ U, alpha G (boundarySet G U ord v) ≤ paperL := by
    intro v hv
    obtain ⟨eqLater, piece⟩ := @comp V _ _ G _ U ord ok v hv
    obtain ⟨i, hi, eq⟩ := takeWhile_take ord (fun w => decide (w ≠ v))
    rw [eqLater, eq] at piece
    exact bound i hi (subtreeSet G ord v) piece
  refine ⟨small, ?_⟩
  calc ∑ v ∈ U, (forbiddenFamily G U ord v).card
      ≤ ∑ v ∈ U, (U.card + 1) ^ paperL :=
        Finset.sum_le_sum (fun v hv =>
          (@keyCount_holds V _ _ G _ U ord v (small v hv)).1.trans
            (@keyCount_holds V _ _ G _ U ord v (small v hv)).2)
    _ = U.card * (U.card + 1) ^ paperL := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card V * (Fintype.card V + 1) ^ paperL :=
        Nat.mul_le_mul (Finset.card_le_univ U)
          (Nat.pow_le_pow_left (Nat.succ_le_succ (Finset.card_le_univ U)) _)

/-- paper.tex 921 and 1453. -/
theorem familyNonMaximal_holds : Statement.familyNonMaximal := by
  intro V _ _ G _ J ne
  obtain ⟨x, hx⟩ := ne
  have mem : (∅ : Finset V) ∈ cliqueFamily G J := by
    unfold cliqueFamily
    cases (J.sort (· ≤ ·)) <;> simp [cliqueFamilyOfList]
  refine ⟨∅, mem, by simp [IsComplete], ?_⟩
  rintro ⟨_, _, largest⟩
  have single : IsComplete G ({x} : Finset V) := by
    intro u hu w hw diff
    rw [Finset.mem_singleton] at hu hw
    exact absurd (hu.trans hw.symm) diff
  have e := largest {x} (Finset.singleton_subset_iff.mpr hx) single (Finset.empty_subset _)
  exact Finset.singleton_ne_empty x e

end EHFPaper
