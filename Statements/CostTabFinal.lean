import Statements.CostStatements
import Statements.CostTabC

/-!
# Operation count of sec:time: the statements on the forest and the tables

Proofs of `CostStatement.forest`, `CostStatement.lookup` and `CostStatement.tablePasses`.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.CostStatement

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A table with integer scores as a table of `CostTabA`. -/
def toN {n : ℕ} (rows : List (List V × Fin (n + 1) × Bool)) : List (Row V) :=
  rows.map (fun r => (r.1, r.2.1.val, r.2.2))

theorem numOf_fin {n : ℕ} (k : Fin (n + 1)) : (numOf k.val : Val V n) = Val.num k :=
  numOf_eq (Nat.le_of_lt_succ k.isLt)

theorem encRowsN_toN {n : ℕ} : ∀ rows : List (List V × Fin (n + 1) × Bool),
    (encRowsN (toN rows) : Val V n) = encRows rows
  | [] => rfl
  | r :: t => by
    show Val.cons (Val.pair (encL r.1) (Val.pair (numOf r.2.1.val) (Val.bool r.2.2)))
      (encRowsN (toN t)) = Val.cons (encRow r) (encRows t)
    rw [numOf_fin, encRowsN_toN t]
    rfl

theorem lookL_toN {n : ℕ} (P : List V) : ∀ rows : List (List V × Fin (n + 1) × Bool),
    (encOpt (lookL (oracleOf G) P (toN rows)) : Val V n) =
      encEntry ((rows.find? (fun row => decide (row.1 = P))).map (fun row => row.2))
  | [] => rfl
  | r :: t => by
    by_cases h : r.1 = P
    · have hq : eqQ (oracleOf G) P r.1 = true := by
        rw [eqQ_oracle]
        exact decide_eq_true h.symm
      have ev : lookL (oracleOf G) P (toN (r :: t)) = some (r.2.1.val, r.2.2) := by
        show lookL (oracleOf G) P ((r.1, r.2.1.val, r.2.2) :: toN t) = _
        simp only [lookL, hq, cond_true]
      have ef : (r :: t).find? (fun row => decide (row.1 = P)) = some r :=
        List.find?_cons_of_pos (by simpa using h)
      rw [ev, ef]
      show Val.cons (Val.pair (numOf r.2.1.val) (Val.bool r.2.2)) Val.nil =
        Val.cons (Val.pair (Val.num r.2.1) (Val.bool r.2.2)) Val.nil
      rw [numOf_fin]
    · have hq : eqQ (oracleOf G) P r.1 = false := by
        rw [eqQ_oracle]
        exact decide_eq_false (fun e => h e.symm)
      have ev : lookL (oracleOf G) P (toN (r :: t)) = lookL (oracleOf G) P (toN t) := by
        show lookL (oracleOf G) P ((r.1, r.2.1.val, r.2.2) :: toN t) = _
        simp only [lookL, hq, cond_false]
      have ef : (r :: t).find? (fun row => decide (row.1 = P)) =
          t.find? (fun row => decide (row.1 = P)) :=
        List.find?_cons_of_neg (by simpa using h)
      rw [ev, ef]
      exact lookL_toN P t

end Graph

/-- paper.tex 1877-1886: one search in a table. -/
theorem lookup_holds : CostStatement.lookup := by
  refine ⟨12, ?_⟩
  intro V _ _ G _ P rows hP _
  obtain ⟨k, h, bk⟩ := look_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables P
    (toN rows)
  rw [encRowsN_toN, lookL_toN] at h
  refine ⟨k, h, ?_⟩
  have len : (toN rows).length = rows.length := List.length_map _
  rw [len] at bk
  have m : rows.length * (6 * P.length + 12) ≤ rows.length * (12 * (Fintype.card V + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : 12 * (Fintype.card V + 1) * (rows.length + 1) =
      rows.length * (12 * (Fintype.card V + 1)) + 12 * (Fintype.card V + 1) := by ring
  omega

/-- paper.tex 1899-1910: the two passes and the test at the roots under the width invariant. -/
theorem tablePasses_holds : CostStatement.tablePasses := by
  refine ⟨1000, ?_⟩
  intro V _ _ G _ U A ord nd hU _ hw h1
  exact tablePasses_width G prog_hasTables nd hU A hw h1

/-- paper.tex 1836: the forest. -/
theorem forest_holds : CostStatement.forest := by
  refine ⟨640, ?_⟩
  intro V _ _ G _ U ord nd hU h1
  have cU : U.card ≤ Fintype.card V := Finset.card_le_univ U
  have two : U.card + 1 ≤ 2 * Fintype.card V := by omega
  constructor
  · obtain ⟨F, k, h, hF, bk⟩ := forest_cost G (Fintype.card V) nd hU
    refine ⟨F, k, h, hF, bk.trans ?_⟩
    have m : (U.card + 1) ^ 3 ≤ (2 * Fintype.card V) ^ 3 := Nat.pow_le_pow_left two 3
    have e : (2 * Fintype.card V) ^ 3 = 8 * Fintype.card V ^ 3 := by ring
    omega
  · obtain ⟨rs, k, h, n1, n2, bk⟩ := roots_cost G (Fintype.card V) nd hU
    refine ⟨rs, k, h, n1, n2, bk.trans ?_⟩
    have m : (U.card + 1) ^ 2 ≤ (2 * Fintype.card V) ^ 2 := Nat.pow_le_pow_left two 2
    have e : (2 * Fintype.card V) ^ 2 = 4 * Fintype.card V ^ 2 := by ring
    omega

end EHFPaper.Lang
