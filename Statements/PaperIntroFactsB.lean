import Statements.PaperFinalFacts

/-!
# paper.tex 361: no uniform ordering bound for all even-hole-free graphs

The tree-decomposition part of Remark 3.2 for every ordering with a given prefix bound, and the
consequence (paper.tex 361) that no constant bound works for all even-hole-free graphs, assuming
the cited unbounded tree-independence number of even-hole-free graphs (paper.tex 332-334) as an
explicit premise.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Statement

/-- Remark 3.2, paper.tex 1027-1040 (with 479): for every graph `H = G[U]` and every ordering of all
its vertices whose prefix bound is `b`, every bag `B_v ∪ {v}` has independence number at most
`b + 1`; for nonempty `U` the tree decomposition of Remark 3.2 has these bags, and in all cases
`H` has a tree decomposition with bag independence at most `b + 1`, so its tree-independence
number is at most `b + 1`. No property of `H` or of the ordering beyond the bound is used. -/
def remarkBagsGeneral : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (b : ℕ), IsOrdering U ord → PrefixBound G U ord b →
      (∀ v ∈ U, alpha G (insert v (boundarySet G U ord v)) ≤ b + 1) ∧
      (U.Nonempty → ∃ D : TreeDecomposition G U {v : V // v ∈ U},
        (∀ t, D.bag t = insert t.val (boundarySet G U ord t.val)) ∧
          ∀ t, alpha G (D.bag t) ≤ b + 1) ∧
      HasBagBound G U (b + 1) ∧ treeIndependenceNumber G U ≤ b + 1

/-- paper.tex 361 with 315-335 and Remark 3.2: if even-hole-free graphs have unbounded
tree-independence number (for every `b` some finite even-hole-free graph has no tree
decomposition whose bags all have independence number at most `b`), then there is no `b` such
that every finite even-hole-free graph has an ordering of all its vertices with prefix bound
`b`. The premise is the cited result (layered wheels, paper.tex 332-334, with the cited
treewidth lemma); it is assumed here, not proved. The quantified labelling `LinearOrder V`
plays no role: `IsOrdering` and `PrefixBound` do not depend on it. -/
def noUniformOrdering : Prop :=
  (∀ b : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), EvenHoleFree G ∧ ¬ HasBagBound G Finset.univ b) →
    ¬ ∃ b : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      [DecidableRel G.Adj], EvenHoleFree G →
        ∃ ord : List V, IsOrdering Finset.univ ord ∧ PrefixBound G Finset.univ ord b

end Statement

/-- Remark 3.2, paper.tex 1027-1040, for every ordering with prefix bound `b`. -/
theorem remarkBagsGeneral_holds : Statement.remarkBagsGeneral := by
  intro V _ _ G _ U ord b ok bound
  have bags : ∀ v ∈ U, alpha G (insert v (boundarySet G U ord v)) ≤ b + 1 := by
    intro v hv
    obtain ⟨i, hi, e⟩ := takeWhile_eq_take ord v
    have piece : Piece G (U \ (ord.take i).toFinset) (subtreeSet G ord v) := by
      rw [← e, ← ok.2, ← laterSet_eq_sdiff ok.1 v]
      exact subtree_piece ok hv
    have small : alpha G (boundarySet G U ord v) ≤ b := bound i hi _ piece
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
  have td : U.Nonempty → ∃ D : TreeDecomposition G U {v : V // v ∈ U},
      (∀ t, D.bag t = insert t.val (boundarySet G U ord t.val)) ∧
        ∀ t, alpha G (D.bag t) ≤ b + 1 := by
    intro ne
    obtain ⟨D, eq, _, _⟩ := @remarkTreeDecomposition_holds V _ _ G _ U ord ne ok
    refine ⟨D, eq, fun t => ?_⟩
    rw [eq t]
    exact bags t.val t.property
  have hbb : HasBagBound G U (b + 1) := by
    by_cases ne : U.Nonempty
    · obtain ⟨D, _, h⟩ := td ne
      exact ⟨_, D, h⟩
    · have e : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      refine ⟨Unit, singleTD G U, fun t => ?_⟩
      show alpha G U ≤ b + 1
      rw [e]
      have z : alpha G (∅ : Finset V) = 0 := @alphaEmpty_holds V _ _ G _
      omega
  refine ⟨bags, td, hbb, ?_⟩
  classical
  unfold treeIndependenceNumber
  rw [dif_pos ⟨_, hbb⟩]
  exact Nat.find_min' _ hbb

/-- paper.tex 361, with the cited unbounded tree-independence number as a premise. -/
theorem noUniformOrdering_holds : Statement.noUniformOrdering := by
  rintro lw ⟨b, uni⟩
  obtain ⟨V, fV, G, dG, ehf, nob⟩ := lw (b + 1)
  let lo : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨ord, ok, pb⟩ := @uni V fV lo G dG ehf
  have hb := (@remarkBagsGeneral_holds V fV lo G dG Finset.univ ord b ok pb).2.2.1
  exact nob hb

end

end EHFPaper
