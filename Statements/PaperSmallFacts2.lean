import Statements.PaperSmallFacts
import Statements.PaperOrder
import Statements.PaperAlgorithm

/-!
# Small statements that use Lemma 4.6, Theorem 4.10 and the tables

`chosenBlockSmall` (paper.tex 970) uses Lemma 4.6 (`family_complete` of `PaperBridge`);
`remarkBags` uses Theorem 4.10 (`PaperOrder`); `exampleDeletion` and `exampleStep` use
Theorem 4.10 and the correctness of the tables (`PaperAlgorithm`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- The union of a family of cliques has independence number at most the size of the family. -/
theorem alpha_cliqueUnion_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset (Finset V)) (cl : ∀ L ∈ T, IsComplete G L) :
    alpha G (T.biUnion id) ≤ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.card_empty]
    apply alpha_le G
    intro I sub _
    simpa using Finset.card_le_card sub
  | @insert L T fresh ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem fresh]
    have one := alpha_of_complete (cl L (Finset.mem_insert_self L T))
    have rest := ih (fun A h => cl A (Finset.mem_insert_of_mem h))
    have bound := alpha_cover G (Finset.Subset.refl (L ∪ T.biUnion id))
    change alpha G (L ∪ T.biUnion id) ≤ _
    omega

/-- paper.tex 970. -/
theorem chosenBlockSmall_holds : Statement.chosenBlockSmall := by
  intro V _ _ G _ U D T _ ne h4 hT
  classical
  unfold chooseBlock at hT
  obtain ⟨Z, hZ, rfl⟩ := Option.map_eq_some_iff.mp hT
  have small : alpha G Z ≤ paperK := by
    unfold search at hZ
    by_cases hne : (searchPassing G (D ∪ rim G U D) (rim G U D)).Nonempty
    · rw [dif_pos hne] at hZ
      have eqZ := Option.some.inj hZ
      have mem := Finset.min'_mem (searchPassing G (D ∪ rim G U D) (rim G U D)) hne
      unfold searchPassing at mem
      obtain ⟨Z₀, hZ₀, e⟩ := Finset.mem_image.mp mem
      have cand := (Finset.mem_filter.mp hZ₀).1
      unfold searchCandidates at cand
      obtain ⟨F, hF, eF⟩ := Finset.mem_image.mp cand
      obtain ⟨Fsub, Fcard⟩ := Finset.mem_powersetCard.mp hF
      have Zeq : Z = Z₀ := by
        rw [← eqZ]
        unfold searchPassing
        rw [← e, Finset.sort_toFinset]
      have cliques : ∀ L ∈ F, IsComplete G L := by
        intro L hL
        have inFam : L ∈ cliqueFamilyOfList G ((D ∪ rim G U D).sort (· ≤ ·)) := Fsub hL
        have free : NoInducedFourCycle G ((D ∪ rim G U D).sort (· ≤ ·)).toFinset := by
          rw [Finset.sort_toFinset]
          exact h4
        exact (family_complete _ (Finset.sort_nodup _ _) free L inFam).2
      have bound := alpha_cliqueUnion_le G F cliques
      have fk : F.card ≤ paperK := by
        rw [Fcard]
        exact Nat.min_le_left _ _
      rw [Zeq, ← eF]
      exact bound.trans fk
    · rw [dif_neg hne] at hZ
      cases hZ
  unfold retainBlock
  by_cases h1 : (D ∩ Z).Nonempty
  · rw [if_pos h1]
    exact ⟨Finset.inter_subset_left, h1,
      (EHFExchange.alpha_mono G Finset.inter_subset_right).trans small⟩
  · rw [if_neg h1, dif_pos ne]
    refine ⟨Finset.singleton_subset_iff.mpr (D.min'_mem ne), Finset.singleton_nonempty _, ?_⟩
    have one := alpha_le_card G {D.min' ne}
    rw [Finset.card_singleton] at one
    have pos : 1 ≤ paperK := by decide
    omega

/-- Remark 3.2, paper.tex 1040. -/
theorem remarkBags_holds : Statement.remarkBags :=
  remarkBags_of_order order_holds

/-- Example 3.1, paper.tex 904. -/
theorem exampleDeletion_holds : Statement.exampleDeletion :=
  exampleDeletion_of order_holds tablesCorrect_holds

/-- Example 3.1, paper.tex 899-904. -/
theorem exampleStep_holds : Statement.exampleStep :=
  exampleStep_of order_holds tablesCorrect_holds

end

end EHFPaper
