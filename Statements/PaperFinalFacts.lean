import Statements.PaperSmallFacts2
import Statements.PaperWheel
import Statements.PaperTreeDecomp

/-!
# Proofs of five in-text claims of Sections 1-4

Proofs of `Statement.prismNearPrism`, `Statement.noPrism`, `Statement.subpathIsPath`,
`Statement.unitWeights` and `Statement.treeIndependenceBound`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- paper.tex 613-615. -/
theorem prismNearPrism_holds : Statement.prismNearPrism := by
  intro V _ _ G _ J a b prism
  obtain ⟨P, paths, pos⟩ := prism
  exact ⟨P, paths, fun i j _ => Or.inl (pos i)⟩

/-- paper.tex 613 with 1302. -/
theorem noPrism_holds : Statement.noPrism := by
  intro V _ _ G _ ehf prism
  obtain ⟨a, b, pr⟩ := prism
  obtain ⟨_, near, _⟩ := @chudnovskySeymour_holds V _ _ G _ ehf
  exact near ⟨a, b, @prismNearPrism_holds V _ _ G _ Finset.univ a b pr⟩

/-- paper.tex 596. -/
theorem subpathIsPath_holds : Statement.subpathIsPath := by
  intro V _ _ G _ J x y P i j hi hj
  by_cases h : i ≤ j
  · have el : subpathLength i j = j - i := if_pos h
    have ep : ∀ k, subpath P.p i j k = P.p (i + k) := fun k => if_pos h
    rw [el]
    refine ⟨⟨fun k hk => ?_, fun a b ab hb => ?_⟩, ep 0, ?_, ?_, ?_⟩
    · rw [ep]
      exact P.path.1 _ (by omega)
    · rw [ep, ep]
      obtain ⟨ne, adj⟩ := P.path.2 (i + a) (i + b) (by omega) (by omega)
      exact ⟨ne, adj.trans (by omega)⟩
    · have e := ep (j - i)
      rw [show i + (j - i) = j by omega] at e
      exact e
    · intro k hk
      exact ⟨i + k, by omega, by omega, ep k⟩
    · intro m lo up
      have e := ep (m - i)
      rw [show i + (m - i) = m by omega] at e
      exact ⟨m - i, by omega, e⟩
  · have el : subpathLength i j = i - j := if_neg h
    have ep : ∀ k, subpath P.p i j k = P.p (i - k) := fun k => if_neg h
    rw [el]
    refine ⟨⟨fun k hk => ?_, fun a b ab hb => ?_⟩, ep 0, ?_, ?_, ?_⟩
    · rw [ep]
      exact P.path.1 _ (by omega)
    · rw [ep, ep]
      obtain ⟨ne, adj⟩ := P.path.2 (i - b) (i - a) (by omega) (by omega)
      exact ⟨ne.symm, (G.adj_comm _ _).trans (adj.trans (by omega))⟩
    · have e := ep (i - j)
      rw [show i - (i - j) = j by omega] at e
      exact e
    · intro k hk
      exact ⟨i - k, by omega, by omega, ep k⟩
    · intro m lo up
      have e := ep (i - m)
      rw [show i - (i - m) = m by omega] at e
      exact ⟨i - m, by omega, e⟩

/-- paper.tex 249 and 267. -/
theorem unitWeights_holds : Statement.unitWeights := by
  intro V _ _ G _ S
  have unit : ∀ I : Finset V, weightOf (fun _ : V => (1 : ℕ)) I = I.card := by
    intro I
    simp [weightOf]
  unfold maxWeight
  apply le_antisymm
  · apply Finset.sup'_le
    intro I hI
    obtain ⟨sub, ind⟩ := (mem_independentFamily G S I).mp hI
    rw [unit I]
    exact card_le_alpha G sub ind
  · obtain ⟨I, sub, ind, card⟩ := alpha_attained G S
    rw [← card, ← unit I]
    exact Finset.le_sup' (weightOf fun _ : V => (1 : ℕ))
      ((mem_independentFamily G S I).mpr ⟨sub, ind⟩)

/-- paper.tex 315 with Remark 3.2. -/
theorem treeIndependenceBound_holds : Statement.treeIndependenceBound := by
  intro V _ _ G _ ehf U free
  have bound : HasBagBound G U (paperL + 1) := by
    by_cases ne : U.Nonempty
    · obtain ⟨⟨ord, run⟩, all⟩ := @order_holds V _ _ G _ ehf U free
      obtain ⟨ok, _⟩ := all ord run
      obtain ⟨D, bags, _, _⟩ := @remarkTreeDecomposition_holds V _ _ G _ U ord ne ok
      refine ⟨_, D, fun t => ?_⟩
      rw [bags t]
      exact @remarkBags_holds V _ _ G _ ehf U ord free run t.val t.property
    · have e : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      refine ⟨Unit, singleTD G U, fun t => ?_⟩
      show alpha G U ≤ paperL + 1
      rw [e]
      have z : alpha G (∅ : Finset V) = 0 := @alphaEmpty_holds V _ _ G _
      omega
  refine ⟨bound, ?_⟩
  classical
  unfold treeIndependenceNumber
  rw [dif_pos ⟨_, bound⟩]
  exact Nat.find_min' _ bound

end EHFPaper
