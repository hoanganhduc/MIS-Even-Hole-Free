import Statements.CostProg

/-!
# Operation count of sec:time: the program is a finite table

`prog_finite`: every function of `prog` with a number of 400 or more returns at once, so
`prog` consists of finitely many bodies. `prog_width`: one constant bounds, for every body of
`prog`, the numbers of its variables and the number of arguments of each of its calls. A step
of the evaluation relation therefore handles a number of values that is bounded by a constant
of the program. (That the functions below 36 call only functions below 36, and the transfer
of evaluations between programs that agree on them, are `prog_closed` and `Eval.transfer` in
`CostExt`.)
-/

namespace EHFPaper.Lang

/-- The largest variable number of a primitive. -/
def Atom.width : Atom → ℕ
  | .var x => x
  | .tt => 0
  | .ff => 0
  | .zero => 0
  | .one => 0
  | .nil => 0
  | .pair x y => max x y
  | .cons x y => max x y
  | .fst x => x
  | .snd x => x
  | .not x => x
  | .adj x y => max x y
  | .vEq x y => max x y
  | .vLt x y => max x y
  | .add x y => max x y
  | .nEq x y => max x y
  | .nLt x y => max x y

/-- A bound for the variable numbers of an expression and for the number of arguments of each
of its calls. -/
def Expr.width : Expr → ℕ
  | .ret x => x
  | .letA x a body => max (max x a.width) body.width
  | .letC x _ args body => max (max x (args.foldr max 0)) (max args.length body.width)
  | .ifE x t e => max x (max t.width e.width)
  | .caseL x nilCase h t consCase => max (max x (max h t)) (max nilCase.width consCase.width)

/-- A program with finitely many bodies other than "return at once" has bounded width. -/
theorem finite_width (P : Prog) (N : ℕ) (h : ∀ f, N ≤ f → P f = .ret 0) :
    ∃ A, ∀ f, (P f).width ≤ A := by
  refine ⟨(Finset.range N).sup (fun f => (P f).width), fun f => ?_⟩
  by_cases hf : f < N
  · exact Finset.le_sup (f := fun f => (P f).width) (Finset.mem_range.mpr hf)
  · rw [h f (by omega)]
    exact Nat.zero_le _

theorem blt_false {f N : ℕ} (h : N ≤ f) : Nat.blt f N = false := by
  cases hb : Nat.blt f N with
  | false => rfl
  | true =>
    exfalso
    have j : f < N := by simpa [Nat.blt_eq] using hb
    omega

/-- The program of the algorithm has no body other than "return at once" from number 400 on. -/
theorem prog_finite : ∀ f, 400 ≤ f → prog f = .ret 0 := by
  intro f hf
  show (bif Nat.blt f 100 then progA f
    else bif Nat.blt f 300 then progB f else progC f) = .ret 0
  rw [blt_false (by omega : 100 ≤ f), blt_false (by omega : 300 ≤ f)]
  show progC f = .ret 0
  unfold progC
  first | rfl | (split <;> first | omega | rfl)

/-- One constant bounds the variable numbers and the numbers of arguments in all bodies of the
program. -/
theorem prog_width : ∃ A, ∀ f, (prog f).width ≤ A := finite_width prog 400 prog_finite

end EHFPaper.Lang
