import Proof.OrderedGoal

/-!
# Operation count of sec:time (paper.tex 1714-1945): the language and its counted semantics

A small first-order language, given as data, in which the algorithm of the paper is written
as one closed program, and a big-step evaluation relation that counts every step.

* Values (`Val ι n`): vertices of an abstract type `ι`, integers between 0 and n (`Fin (n+1)`,
  so that no larger integer exists), flags, pairs, and linked lists (`nil`, `cons`). A list is
  immutable and shared: a variable holds a reference, and `cons` makes one new link.
* Programs (`Expr`, `Atom`): variables are numbers; every operand is a variable. An expression
  returns a variable, binds the result of one primitive, binds the result of a call, branches
  on a flag, or inspects the first link of a list. A program is a map from function numbers to
  bodies; a call binds its arguments to the variables 0, 1, 2, ... of the callee. There are no
  functions as values, no vertex constants and no access to the graph except through the
  oracle primitives `adj`, `vEq` and `vLt`.
* Semantics (`Eval`): `Eval n o P ρ e v c` says that `e` evaluates in the environment `ρ` to
  `v` and that this takes `c` steps. Every construct costs one step: a return, a primitive, a
  call (plus the cost of the body), a branch, a list inspection. Steps are not a one-for-one
  count of the operations of paper.tex 1725-1729 (one list inspection is a move and up to two
  reads, a call copies its arguments). `CostOps` charges every construct its operations of the
  paper and proves `ops ≤ (2W + 6) · steps` for every evaluation of an expression of width at
  most `W` under a program whose bodies have width at most `W` (`opsOfSteps`). That this
  charge table models the operations of the paper, with a value being one word or a reference
  to a shared immutable cell, is a modelling assumption.
* A primitive applied to a value of the wrong kind, or an addition whose sum exceeds n, has
  no evaluation. A derivation of `Eval` is thus also a proof that no such step occurs. This is
  a check of the executed steps only, not a typing of the program: `cons` accepts any two
  values, and a missing argument reads as the empty list.
* `Prog` is a map from function numbers to bodies. The program of the algorithm (`prog`,
  `CostProg`) has only finitely many bodies other than "return at once" (`prog_finite`,
  `CostFinite`); it is a finite table, and the number of arguments of a call and the number of
  variables of a body are bounded by a constant of the program (`prog_width`).
-/

namespace EHFPaper.Lang

/-- Values: a vertex, an integer between 0 and n, a flag, a pair, the empty list, a link. -/
inductive Val (ι : Type) (n : ℕ) : Type
  | vtx (v : ι)
  | num (k : Fin (n + 1))
  | bool (b : Bool)
  | pair (a b : Val ι n)
  | nil
  | cons (h t : Val ι n)

/-- An environment gives a value to every variable. -/
abbrev Env (ι : Type) (n : ℕ) := ℕ → Val ι n

/-- The environment with the variable `x` set to `v`. -/
def Env.set {ι : Type} {n : ℕ} (ρ : Env ι n) (x : ℕ) (v : Val ι n) : Env ι n :=
  fun y => if y = x then v else ρ y

/-- The environment of a callee: the arguments are the variables 0, 1, 2, .... -/
def argsEnv {ι : Type} {n : ℕ} (vals : List (Val ι n)) : Env ι n :=
  fun i => vals.getD i Val.nil

/-- paper.tex 1725: what a program may ask about the input graph: adjacency and the fixed
order of the vertices. -/
structure Oracle (ι : Type) where
  /-- Adjacency. -/
  adj : ι → ι → Bool
  /-- The fixed order on the vertices. -/
  cmp : ι → ι → Ordering

/-- Whether a comparison answered "equal". -/
def isEq : Ordering → Bool
  | .eq => true
  | _ => false

/-- Whether a comparison answered "less". -/
def isLt : Ordering → Bool
  | .lt => true
  | _ => false

/-- The primitives. Every operand is a variable. -/
inductive Atom : Type
  /-- Copy a variable. -/
  | var (x : ℕ)
  /-- The flags. -/
  | tt
  | ff
  /-- The integers 0 and 1. -/
  | zero
  | one
  /-- The empty list. -/
  | nil
  /-- Build a pair. -/
  | pair (x y : ℕ)
  /-- Build one link of a list (paper.tex 1729, writing). -/
  | cons (x y : ℕ)
  /-- The components of a pair. -/
  | fst (x : ℕ)
  | snd (x : ℕ)
  /-- Negation of a flag. -/
  | not (x : ℕ)
  /-- paper.tex 1728: adjacency test. -/
  | adj (x y : ℕ)
  /-- paper.tex 1728: comparison of two vertices in the fixed order. -/
  | vEq (x y : ℕ)
  | vLt (x y : ℕ)
  /-- paper.tex 1728: addition and comparison of integers between 0 and n. -/
  | add (x y : ℕ)
  | nEq (x y : ℕ)
  | nLt (x y : ℕ)

/-- The result of a primitive; `none` when an operand has the wrong kind, when the sum of an
addition exceeds n, or when the integer 1 is asked for and n = 0. -/
def evalAtom {ι : Type} {n : ℕ} (o : Oracle ι) (ρ : Env ι n) : Atom → Option (Val ι n)
  | .var x => some (ρ x)
  | .tt => some (.bool true)
  | .ff => some (.bool false)
  | .zero => some (.num ⟨0, Nat.succ_pos n⟩)
  | .one => if h : 1 ≤ n then some (.num ⟨1, Nat.lt_succ_of_le h⟩) else none
  | .nil => some .nil
  | .pair x y => some (.pair (ρ x) (ρ y))
  | .cons x y => some (.cons (ρ x) (ρ y))
  | .fst x =>
    match ρ x with
    | .pair a _ => some a
    | _ => none
  | .snd x =>
    match ρ x with
    | .pair _ b => some b
    | _ => none
  | .not x =>
    match ρ x with
    | .bool b => some (.bool (!b))
    | _ => none
  | .adj x y =>
    match ρ x, ρ y with
    | .vtx u, .vtx v => some (.bool (o.adj u v))
    | _, _ => none
  | .vEq x y =>
    match ρ x, ρ y with
    | .vtx u, .vtx v => some (.bool (isEq (o.cmp u v)))
    | _, _ => none
  | .vLt x y =>
    match ρ x, ρ y with
    | .vtx u, .vtx v => some (.bool (isLt (o.cmp u v)))
    | _, _ => none
  | .add x y =>
    match ρ x, ρ y with
    | .num a, .num b =>
      if h : a.val + b.val ≤ n then some (.num ⟨a.val + b.val, Nat.lt_succ_of_le h⟩) else none
    | _, _ => none
  | .nEq x y =>
    match ρ x, ρ y with
    | .num a, .num b => some (.bool (decide (a.val = b.val)))
    | _, _ => none
  | .nLt x y =>
    match ρ x, ρ y with
    | .num a, .num b => some (.bool (decide (a.val < b.val)))
    | _, _ => none

/-- Expressions. -/
inductive Expr : Type
  /-- Return the value of a variable. -/
  | ret (x : ℕ)
  /-- Bind `x` to the result of a primitive, then continue. -/
  | letA (x : ℕ) (a : Atom) (body : Expr)
  /-- Bind `x` to the result of the function `f` on the given variables, then continue. -/
  | letC (x : ℕ) (f : ℕ) (args : List ℕ) (body : Expr)
  /-- Branch on the flag `x`. -/
  | ifE (x : ℕ) (t e : Expr)
  /-- Inspect the list `x`: the first expression for the empty list; otherwise bind the first
  member to `h` and the rest to `t` and take the second expression (paper.tex 1729, moving to
  the next member of a list and reading it). -/
  | caseL (x : ℕ) (nilCase : Expr) (h t : ℕ) (consCase : Expr)

/-- A program: the body of every function. -/
abbrev Prog := ℕ → Expr

/-- Counted evaluation: `Eval n o P ρ e v c` says that, in the program `P` with the oracle `o`,
the expression `e` evaluates in the environment `ρ` to the value `v` in exactly `c` steps. -/
inductive Eval {ι : Type} (n : ℕ) (o : Oracle ι) (P : Prog) :
    Env ι n → Expr → Val ι n → ℕ → Prop
  | ret {ρ : Env ι n} {x : ℕ} {v : Val ι n} (h : ρ x = v) : Eval n o P ρ (.ret x) v 1
  | letA {ρ : Env ι n} {x : ℕ} {a : Atom} {body : Expr} {w v : Val ι n} {c : ℕ}
      (ha : evalAtom o ρ a = some w) (hb : Eval n o P (ρ.set x w) body v c) :
      Eval n o P ρ (.letA x a body) v (c + 1)
  | letC {ρ : Env ι n} {x f : ℕ} {args : List ℕ} {body : Expr} {vals : List (Val ι n)}
      {w v : Val ι n} {c1 c2 : ℕ}
      (hargs : args.map ρ = vals) (hc : Eval n o P (argsEnv vals) (P f) w c1)
      (hb : Eval n o P (ρ.set x w) body v c2) :
      Eval n o P ρ (.letC x f args body) v (c1 + c2 + 1)
  | ifT {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n} {c : ℕ}
      (hx : ρ x = .bool true) (ht : Eval n o P ρ t v c) : Eval n o P ρ (.ifE x t e) v (c + 1)
  | ifF {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n} {c : ℕ}
      (hx : ρ x = .bool false) (he : Eval n o P ρ e v c) : Eval n o P ρ (.ifE x t e) v (c + 1)
  | caseNil {ρ : Env ι n} {x h t : ℕ} {nilCase consCase : Expr} {v : Val ι n} {c : ℕ}
      (hx : ρ x = .nil) (hn : Eval n o P ρ nilCase v c) :
      Eval n o P ρ (.caseL x nilCase h t consCase) v (c + 1)
  | caseCons {ρ : Env ι n} {x h t : ℕ} {nilCase consCase : Expr} {a b v : Val ι n} {c : ℕ}
      (hx : ρ x = .cons a b) (hk : Eval n o P ((ρ.set h a).set t b) consCase v c) :
      Eval n o P ρ (.caseL x nilCase h t consCase) v (c + 1)

/-- Evaluation is deterministic: the value and the number of steps are unique. -/
theorem Eval.det {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {ρ : Env ι n} {e : Expr}
    {v : Val ι n} {c : ℕ} (h : Eval n o P ρ e v c) :
    ∀ {v' : Val ι n} {c' : ℕ}, Eval n o P ρ e v' c' → v = v' ∧ c = c' := by
  induction h with
  | ret h =>
    intro v' c' h'
    cases h' with
    | ret h2 => exact ⟨h.symm.trans h2, rfl⟩
  | letA ha hb ih =>
    intro v' c' h'
    cases h' with
    | letA ha2 hb2 =>
      have e := Option.some.inj (ha.symm.trans ha2)
      subst e
      obtain ⟨e1, e2⟩ := ih hb2
      exact ⟨e1, by rw [e2]⟩
  | letC hargs hc hb ih1 ih2 =>
    intro v' c' h'
    cases h' with
    | letC hargs2 hc2 hb2 =>
      have e := hargs.symm.trans hargs2
      subst e
      obtain ⟨e1, e2⟩ := ih1 hc2
      subst e1
      obtain ⟨e3, e4⟩ := ih2 hb2
      exact ⟨e3, by rw [e2, e4]⟩
  | ifT hx ht ih =>
    intro v' c' h'
    cases h' with
    | ifT hx2 ht2 =>
      obtain ⟨e1, e2⟩ := ih ht2
      exact ⟨e1, by rw [e2]⟩
    | ifF hx2 he2 => exact absurd (hx.symm.trans hx2) (by simp)
  | ifF hx he ih =>
    intro v' c' h'
    cases h' with
    | ifT hx2 ht2 => exact absurd (hx.symm.trans hx2) (by simp)
    | ifF hx2 he2 =>
      obtain ⟨e1, e2⟩ := ih he2
      exact ⟨e1, by rw [e2]⟩
  | caseNil hx hn ih =>
    intro v' c' h'
    cases h' with
    | caseNil hx2 hn2 =>
      obtain ⟨e1, e2⟩ := ih hn2
      exact ⟨e1, by rw [e2]⟩
    | caseCons hx2 hk2 => exact absurd (hx.symm.trans hx2) (by simp)
  | caseCons hx hk ih =>
    intro v' c' h'
    cases h' with
    | caseNil hx2 hn2 => exact absurd (hx.symm.trans hx2) (by simp)
    | caseCons hx2 hk2 =>
      have e := hx.symm.trans hx2
      injection e with e1 e2
      subst e1
      subst e2
      obtain ⟨e3, e4⟩ := ih hk2
      exact ⟨e3, by rw [e4]⟩

/-- Every evaluation takes at least one step. -/
theorem Eval.cost_pos {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {ρ : Env ι n} {e : Expr}
    {v : Val ι n} {c : ℕ} (h : Eval n o P ρ e v c) : 1 ≤ c := by
  cases h <;> omega

/-- A list of vertices as a value: one link per member. -/
def encL {ι : Type} {n : ℕ} : List ι → Val ι n
  | [] => .nil
  | a :: t => .cons (.vtx a) (encL t)

/-- The oracle of a concrete graph: adjacency of `G` and the order of `V`. -/
def oracleOf {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] : Oracle V :=
  ⟨fun u v => decide (G.Adj u v), fun u v => compare u v⟩

theorem oracleOf_adj {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : (oracleOf G).adj u v = decide (G.Adj u v) := rfl

theorem oracleOf_isEq {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : isEq ((oracleOf G).cmp u v) = decide (u = v) := by
  show isEq (compare u v) = decide (u = v)
  rcases lt_trichotomy u v with h | h | h
  · rw [compare_lt_iff_lt.mpr h]
    exact (decide_eq_false (ne_of_lt h)).symm
  · rw [compare_eq_iff_eq.mpr h]
    exact (decide_eq_true h).symm
  · rw [compare_gt_iff_gt.mpr h]
    exact (decide_eq_false (ne_of_gt h)).symm

theorem oracleOf_isLt {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : isLt ((oracleOf G).cmp u v) = decide (u < v) := by
  show isLt (compare u v) = decide (u < v)
  rcases lt_trichotomy u v with h | h | h
  · rw [compare_lt_iff_lt.mpr h]
    exact (decide_eq_true h).symm
  · rw [compare_eq_iff_eq.mpr h]
    exact (decide_eq_false (by rw [h]; exact lt_irrefl v)).symm
  · rw [compare_gt_iff_gt.mpr h]
    exact (decide_eq_false (not_lt_of_gt h)).symm

/-- paper.tex 1725: the members of a set listed in the fixed order. -/
def sortSet {V : Type} [LinearOrder V] (S : Finset V) : List V := S.sort (· ≤ ·)

/-- A sublist of a set listed in the fixed order is the listing of its own set of members. -/
theorem sortSet_of_sublist {V : Type} [LinearOrder V] {S : Finset V} {l : List V}
    (sub : l.Sublist (sortSet S)) : l = sortSet l.toFinset := by
  have pw : l.Pairwise (· ≤ ·) := (Finset.pairwise_sort S (· ≤ ·)).sublist sub
  have nd : l.Nodup := (Finset.sort_nodup S (· ≤ ·)).sublist sub
  exact ((List.toFinset_sort (· ≤ ·) nd).mpr pw).symm

end EHFPaper.Lang
