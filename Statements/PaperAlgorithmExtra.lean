import Statements.PaperAlgorithm
import Statements.PaperAlgoFactsB

/-!
# In-text assertions about the algorithm

Proofs of `componentMaximum`, `noLossWitness`, `strictExchange`, `boundaryIndependentSmall`,
`chooseLePow` and `independentSubsetCount`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- paper.tex 1656 and 1049. -/
theorem componentMaximum_holds : Statement.componentMaximum := by
  intro V _ _ G _ U
  have sums : ∀ ord : List V, ord.Nodup → ord.toFinset = U →
      alpha G U = ∑ v ∈ roots G U ord, alpha G (subtreeSet G ord v) := by
    intro ord nd ordU
    have s := Alg.roots_sum G nd ordU (∅ : Finset V)
    simp only [Finset.sdiff_empty] at s
    exact s
  constructor
  · intro I
    have nd : U.toList.Nodup := Finset.nodup_toList U
    have ordU : U.toList.toFinset = U := Finset.toList_toFinset U
    have cover := Alg.roots_cover G ordU
    have pieceD : ∀ v ∈ roots G U U.toList, Piece G U (subtreeSet G U.toList v) := by
      intro v hv
      rw [Alg.root_subtree G ordU hv]
      exact region_piece G ((Alg.mem_roots G).mp hv).1
    have pieceIs : ∀ C, Piece G U C → ∃ v ∈ roots G U U.toList, C = subtreeSet G U.toList v := by
      intro C piece
      obtain ⟨w, hwC⟩ := piece.2.1.1
      have hwU : w ∈ U := piece.1 hwC
      rw [cover, Finset.mem_biUnion] at hwU
      obtain ⟨v, hv, hwD⟩ := hwU
      refine ⟨v, hv, Finset.Subset.antisymm ?_ ?_⟩
      · exact piece_absorbs (pieceD v hv) piece.1 piece.2.1 ⟨w, hwC, hwD⟩
      · exact piece_absorbs piece (pieceD v hv).1 (pieceD v hv).2.1 ⟨w, hwD, hwC⟩
    have cardI : ∀ J : Finset V, J ⊆ U →
        J.card = ∑ v ∈ roots G U U.toList, (J ∩ subtreeSet G U.toList v).card := by
      intro J sub
      have eq : J = (roots G U U.toList).biUnion (fun v => J ∩ subtreeSet G U.toList v) := by
        ext z
        rw [Finset.mem_biUnion]
        constructor
        · intro hz
          have hzU := sub hz
          rw [cover, Finset.mem_biUnion] at hzU
          obtain ⟨v, hv, hzD⟩ := hzU
          exact ⟨v, hv, Finset.mem_inter.mpr ⟨hz, hzD⟩⟩
        · rintro ⟨v, _, hz⟩
          exact (Finset.mem_inter.mp hz).1
      have dis : ((roots G U U.toList : Finset V) : Set V).PairwiseDisjoint
          (fun v => J ∩ subtreeSet G U.toList v) := by
        intro a ha b hb ne
        show Disjoint (J ∩ subtreeSet G U.toList a) (J ∩ subtreeSet G U.toList b)
        refine Finset.disjoint_left.mpr (fun z hz hz' => ?_)
        exact ((Alg.roots_far G nd ordU (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) ne) z
          (Finset.mem_inter.mp hz).2 z (Finset.mem_inter.mp hz').2).1 rfl
      have c := Finset.card_biUnion dis
      rw [← eq] at c
      exact c
    constructor
    · rintro ⟨sub, stable, size⟩
      refine ⟨sub, ?_⟩
      have le : ∀ v ∈ roots G U U.toList,
          (I ∩ subtreeSet G U.toList v).card ≤ alpha G (subtreeSet G U.toList v) :=
        fun v _ => card_le_alpha G Finset.inter_subset_right
          (independent_mono G stable Finset.inter_subset_left)
      have total : ∑ v ∈ roots G U U.toList, (I ∩ subtreeSet G U.toList v).card =
          ∑ v ∈ roots G U U.toList, alpha G (subtreeSet G U.toList v) := by
        rw [← cardI I sub, ← sums U.toList nd ordU]
        exact size
      have each := (Finset.sum_eq_sum_iff_of_le le).mp total
      intro C piece
      obtain ⟨v, hv, eq⟩ := pieceIs C piece
      rw [eq]
      exact ⟨Finset.inter_subset_right, independent_mono G stable Finset.inter_subset_left,
        each v hv⟩
    · rintro ⟨sub, all⟩
      refine ⟨sub, ?_, ?_⟩
      · intro a ha b hb ab
        have piece := region_piece G (sub ha)
        have aC : a ∈ region G U a := region_self G (sub ha)
        have bC : b ∈ region G U a := region_step G aC (sub hb) ab
        exact (all _ piece).2.1 a (Finset.mem_inter.mpr ⟨ha, aC⟩) b
          (Finset.mem_inter.mpr ⟨hb, bC⟩) ab
      · rw [cardI I sub, sums U.toList nd ordU]
        exact Finset.sum_congr rfl (fun v hv => (all _ (pieceD v hv)).2.2)
  · intro ord ordering
    refine ⟨sums ord ordering.1 ordering.2, fun A => ?_⟩
    rw [sums ord ordering.1 ordering.2]
    apply Finset.sum_congr rfl
    intro v hv
    have vOrd : v ∈ ord :=
      List.mem_toFinset.mp (by rw [ordering.2]; exact ((Alg.mem_roots G).mp hv).1)
    have h := (Alg.computed_spec G ordering.1 ordering.2 A vOrd
      ((Alg.root_forbidden G ordering.2 hv ∅).mpr rfl)).1
    rw [h]
    unfold tableValue
    rw [Finset.sdiff_empty]

/-- paper.tex 433. -/
theorem noLossWitness_holds : Statement.noLossWitness := by
  intro V _ _ G _ x r edge eq
  have cancel := cancellation G edge (touched_domain G x r)
  have hr : r ∈ nbhd G x := (mem_nbhd G).mpr edge
  obtain ⟨K, sub, stable, size⟩ := alpha_attained G (exterior G x \ setNbhd G {r})
  have contacts : ∀ v ∈ K, (v ≠ x ∧ ¬ G.Adj x v) ∧ ∀ u ∈ ({r} : Finset V), ¬ G.Adj u v :=
    fun v hv => (mem_eligible G (Finset.singleton_subset_iff.mpr hr) v).mp (sub hv)
  have rK : r ∉ K := fun h => (contacts r h).1.2 edge
  refine ⟨insert r K, ?_, Finset.mem_insert_self r K, ?_⟩
  · intro a ha b hb ab
    rcases Finset.mem_insert.mp ha with ea | ha'
    · rcases Finset.mem_insert.mp hb with eb | hb'
      · rw [ea, eb] at ab
        exact G.loopless.irrefl _ ab
      · rw [ea] at ab
        exact (contacts b hb').2 r (Finset.mem_singleton_self r) ab
    · rcases Finset.mem_insert.mp hb with eb | hb'
      · rw [eb] at ab
        exact (contacts a ha').2 r (Finset.mem_singleton_self r) ab.symm
      · exact stable a ha' b hb' ab
  · intro I indI xI
    have subI : I.erase x ⊆ exterior G x \ setNbhd G ∅ := by
      intro z hz
      obtain ⟨zx, zI⟩ := Finset.mem_erase.mp hz
      exact (mem_eligible G (Finset.empty_subset _) z).mpr
        ⟨⟨zx, fun a => indI x xI z zI a⟩, fun t ht => absurd ht (Finset.notMem_empty t)⟩
    have b1 := card_le_alpha G subI (independent_mono G indI (Finset.erase_subset _ _))
    have c1 := Finset.card_erase_add_one xI
    have c2 := Finset.card_insert_of_notMem rK
    unfold completion at cancel
    omega

/-- paper.tex 436 and 3652. -/
theorem strictExchange_holds : Statement.strictExchange := by
  intro V _ _ G _ ehf x r T edge sub stable hr lt
  have ex := @exchange_holds V _ _ G _ ehf x r T sub stable hr
  have cancel := cancellation G edge (touched_domain G x r)
  omega

/-- paper.tex 1847. -/
theorem boundaryIndependentSmall_holds : Statement.boundaryIndependentSmall := by
  intro V _ _ G _ ehf U ord hub run v hv T sub ind
  exact (card_le_alpha G sub ind).trans ((@archive_holds V _ _ G _ ehf U ord hub run).1 v hv)

/-- paper.tex 1853. -/
theorem chooseLePow_holds : Statement.chooseLePow :=
  fun m j _ => Nat.choose_le_pow m j

/-- paper.tex 323-329, the counting fact. -/
theorem independentSubsetCount_holds : Statement.independentSubsetCount := by
  intro V _ _ G _ B b small
  refine ⟨fun T sub ind => (card_le_alpha G sub ind).trans small, ?_⟩
  have h := AlgoFacts.indep_family_card_in (G := G) (Finset.Subset.refl B) small
    (independentFamily G B) (fun T hT => (mem_independentFamily G B T).mp hT)
  exact h.trans (AlgoFacts.sum_choose_min _ _)

end EHFPaper
