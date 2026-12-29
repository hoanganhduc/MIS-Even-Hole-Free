import Statements.CostProg
import Mathlib.Tactic.IntervalCases

/-!
# Operation count of sec:time: programs that extend the program of `CostProg`

The functions 0-35 of `prog` call only functions 0-35. An evaluation of one of them is therefore
also an evaluation in every program that has the same bodies at the numbers 0-35. The modules
for the forest and the tables state their results for such a program, with their own functions
at the numbers 200 and above.
-/

namespace EHFPaper.Lang

/-- Every function called in the expression has a number below `N`. -/
def Expr.callsBelow (N : ℕ) : Expr → Bool
  | .ret _ => true
  | .letA _ _ b => Expr.callsBelow N b
  | .letC _ f _ b => decide (f < N) && Expr.callsBelow N b
  | .ifE _ t e => Expr.callsBelow N t && Expr.callsBelow N e
  | .caseL _ a _ _ b => Expr.callsBelow N a && Expr.callsBelow N b

/-- If the functions below `N` of `P` call only functions below `N`, and `P'` has the same
bodies below `N`, an evaluation in `P` of an expression that calls only functions below `N` is
an evaluation in `P'`, with the same value and the same number of steps. -/
theorem Eval.transfer {ι : Type} {n : ℕ} {o : Oracle ι} {P P' : Prog} {N : ℕ}
    (closed : ∀ f, f < N → Expr.callsBelow N (P f) = true) (same : ∀ f, f < N → P' f = P f)
    {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ} (h : Eval n o P ρ e v c) :
    Expr.callsBelow N e = true → Eval n o P' ρ e v c := by
  induction h with
  | ret h =>
    intro _
    exact Eval.ret h
  | letA ha hb ih =>
    intro hb'
    exact Eval.letA ha (ih hb')
  | @letC ρ x f args body vals w v c1 c2 hargs hc hb ih1 ih2 =>
    intro hbelow
    have hb2 : (decide (f < N) && Expr.callsBelow N body) = true := hbelow
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb2
    refine Eval.letC hargs ?_ (ih2 hb2.2)
    rw [same f hb2.1]
    exact ih1 (closed f hb2.1)
  | @ifT ρ x t e v c hx ht ih =>
    intro hbelow
    have hb2 : (Expr.callsBelow N t && Expr.callsBelow N e) = true := hbelow
    rw [Bool.and_eq_true] at hb2
    exact Eval.ifT hx (ih hb2.1)
  | @ifF ρ x t e v c hx he ih =>
    intro hbelow
    have hb2 : (Expr.callsBelow N t && Expr.callsBelow N e) = true := hbelow
    rw [Bool.and_eq_true] at hb2
    exact Eval.ifF hx (ih hb2.2)
  | @caseNil ρ x h t nilCase consCase v c hx hn ih =>
    intro hbelow
    have hb2 : (Expr.callsBelow N nilCase && Expr.callsBelow N consCase) = true := hbelow
    rw [Bool.and_eq_true] at hb2
    exact Eval.caseNil hx (ih hb2.1)
  | @caseCons ρ x h t nilCase consCase a b v c hx hk ih =>
    intro hbelow
    have hb2 : (Expr.callsBelow N nilCase && Expr.callsBelow N consCase) = true := hbelow
    rw [Bool.and_eq_true] at hb2
    exact Eval.caseCons hx (ih hb2.2)

theorem below_unitsGo (N : ℕ) : ∀ j : ℕ, Expr.callsBelow N (unitsGo j) = true
  | 0 => rfl
  | j + 1 => below_unitsGo N j

theorem below_units (N k : ℕ) : Expr.callsBelow N (unitsBody k) = true := below_unitsGo N k

/-- The functions 0-35 of `prog` call only functions 0-35. -/
theorem prog_closed : ∀ f, f < 36 → Expr.callsBelow 36 (prog f) = true := by
  intro f hf
  interval_cases f <;> first | exact below_units 36 _ | rfl | decide

/-- An evaluation of one of the functions 0-35 of `prog` is an evaluation in every program with
the same bodies at the numbers 0-35. -/
theorem lift_call {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog}
    (base : ∀ f, f < 36 → P f = prog f) {f : ℕ} (hf : f < 36) {ρ : Env ι n} {v : Val ι n}
    {c : ℕ} (h : Eval n o prog ρ (prog f) v c) : Eval n o P ρ (P f) v c := by
  rw [base f hf]
  exact Eval.transfer prog_closed base h (prog_closed f hf)

end EHFPaper.Lang
