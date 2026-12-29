import Statements.CostMain
import Statements.CostBag

/-!
# Operation count of sec:time: from program steps to the operations of the paper

`EvalO` is `Eval` with a second count: the operations of the paper (paper.tex 1725-1729) that a
run performs. Each construct is charged the operations of its implementation under the
representation convention of `CostLang`: a value is one word (a vertex, an integer between 0
and `n`, a flag) or a reference to a shared immutable cell, so a read or write of one value is
a read or write of one vertex or integer. `EvalO` has the same runs, values and steps as `Eval`
and a unique operation count (`opsAgree`); with bodies of width at most `W`, every run of an
expression of width at most `W` makes at most `(2W + 6)` operations per step (`opsOfSteps`); the
restated bounds take for `W` the larger of the width of the program and that of the expression
the run starts from. The step bounds of `CostStatements` then
give the same bounds, up to a constant of the program, in the paper's operations.
-/

namespace EHFPaper.Lang

/-- paper.tex 1725-1729: the paper's operations charged to binding the result of a primitive:
the reads of its operands, the operation itself (adjacency test, vertex comparison, integer
addition or comparison) and the writes of the result (for `pair`/`cons`, the two words of the
new cell and the reference). Constants cost one write. -/
def Atom.paperOps : Atom → ℕ
  | .var _ => 2
  | .tt => 1
  | .ff => 1
  | .zero => 1
  | .one => 1
  | .nil => 1
  | .pair _ _ => 5
  | .cons _ _ => 5
  | .fst _ => 3
  | .snd _ => 3
  | .not _ => 2
  | .adj _ _ => 4
  | .vEq _ _ => 4
  | .vLt _ _ => 4
  | .add _ _ => 4
  | .nEq _ _ => 4
  | .nLt _ _ => 4

theorem Atom.paperOps_le (a : Atom) : a.paperOps ≤ 6 := by
  cases a <;> simp [Atom.paperOps]

/-- paper.tex 1725-1729: `EvalO n o P ρ e v c d` is `Eval n o P ρ e v c` together with the number
`d` of operations of the paper made by the run. Charges: `ret` one read and one write (2);
`letA` the charge of its primitive (`Atom.paperOps`); `letC` one read and one write per argument
copied into the callee's frame and one write of the result (`2 |args| + 1`); `ifE` one read (1);
`caseL` one read of the reference and one list move (empty list: 2), plus reads of the two words
of the link and writes of the two bound variables (nonempty list: 6). -/
inductive EvalO {ι : Type} (n : ℕ) (o : Oracle ι) (P : Prog) :
    Env ι n → Expr → Val ι n → ℕ → ℕ → Prop
  | ret {ρ : Env ι n} {x : ℕ} {v : Val ι n} (h : ρ x = v) : EvalO n o P ρ (.ret x) v 1 2
  | letA {ρ : Env ι n} {x : ℕ} {a : Atom} {body : Expr} {w v : Val ι n} {c d : ℕ}
      (ha : evalAtom o ρ a = some w) (hb : EvalO n o P (ρ.set x w) body v c d) :
      EvalO n o P ρ (.letA x a body) v (c + 1) (d + a.paperOps)
  | letC {ρ : Env ι n} {x f : ℕ} {args : List ℕ} {body : Expr} {vals : List (Val ι n)}
      {w v : Val ι n} {c1 c2 d1 d2 : ℕ}
      (hargs : args.map ρ = vals) (hc : EvalO n o P (argsEnv vals) (P f) w c1 d1)
      (hb : EvalO n o P (ρ.set x w) body v c2 d2) :
      EvalO n o P ρ (.letC x f args body) v (c1 + c2 + 1) (d1 + d2 + (2 * args.length + 1))
  | ifT {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n} {c d : ℕ}
      (hx : ρ x = .bool true) (ht : EvalO n o P ρ t v c d) :
      EvalO n o P ρ (.ifE x t e) v (c + 1) (d + 1)
  | ifF {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n} {c d : ℕ}
      (hx : ρ x = .bool false) (he : EvalO n o P ρ e v c d) :
      EvalO n o P ρ (.ifE x t e) v (c + 1) (d + 1)
  | caseNil {ρ : Env ι n} {x h t : ℕ} {nilCase consCase : Expr} {v : Val ι n} {c d : ℕ}
      (hx : ρ x = .nil) (hn : EvalO n o P ρ nilCase v c d) :
      EvalO n o P ρ (.caseL x nilCase h t consCase) v (c + 1) (d + 2)
  | caseCons {ρ : Env ι n} {x h t : ℕ} {nilCase consCase : Expr} {a b v : Val ι n} {c d : ℕ}
      (hx : ρ x = .cons a b) (hk : EvalO n o P ((ρ.set h a).set t b) consCase v c d) :
      EvalO n o P ρ (.caseL x nilCase h t consCase) v (c + 1) (d + 6)

theorem EvalO.toEval {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {ρ : Env ι n} {e : Expr}
    {v : Val ι n} {c d : ℕ} (h : EvalO n o P ρ e v c d) : Eval n o P ρ e v c := by
  induction h with
  | ret h => exact Eval.ret h
  | letA ha _ ih => exact Eval.letA ha ih
  | letC hargs _ _ ih1 ih2 => exact Eval.letC hargs ih1 ih2
  | ifT hx _ ih => exact Eval.ifT hx ih
  | ifF hx _ ih => exact Eval.ifF hx ih
  | caseNil hx _ ih => exact Eval.caseNil hx ih
  | caseCons hx _ ih => exact Eval.caseCons hx ih

theorem Eval.toEvalO {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {ρ : Env ι n} {e : Expr}
    {v : Val ι n} {c : ℕ} (h : Eval n o P ρ e v c) : ∃ d, EvalO n o P ρ e v c d := by
  induction h with
  | ret h => exact ⟨_, EvalO.ret h⟩
  | letA ha _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, EvalO.letA ha hd⟩
  | letC hargs _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1
    obtain ⟨d2, h2⟩ := ih2
    exact ⟨_, EvalO.letC hargs h1 h2⟩
  | ifT hx _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, EvalO.ifT hx hd⟩
  | ifF hx _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, EvalO.ifF hx hd⟩
  | caseNil hx _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, EvalO.caseNil hx hd⟩
  | caseCons hx _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, EvalO.caseCons hx hd⟩

theorem EvalO.det {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {ρ : Env ι n} {e : Expr}
    {v : Val ι n} {c d : ℕ} (h : EvalO n o P ρ e v c d) :
    ∀ {v' : Val ι n} {c' d' : ℕ}, EvalO n o P ρ e v' c' d' → v = v' ∧ c = c' ∧ d = d' := by
  induction h with
  | ret h =>
    intro v' c' d' h'
    cases h' with
    | ret h2 => exact ⟨h.symm.trans h2, rfl, rfl⟩
  | letA ha hb ih =>
    intro v' c' d' h'
    cases h' with
    | letA ha2 hb2 =>
      have e := Option.some.inj (ha.symm.trans ha2)
      subst e
      obtain ⟨e1, e2, e3⟩ := ih hb2
      exact ⟨e1, by rw [e2], by rw [e3]⟩
  | letC hargs hc hb ih1 ih2 =>
    intro v' c' d' h'
    cases h' with
    | letC hargs2 hc2 hb2 =>
      have e := hargs.symm.trans hargs2
      subst e
      obtain ⟨e1, e2, e3⟩ := ih1 hc2
      subst e1
      obtain ⟨e4, e5, e6⟩ := ih2 hb2
      exact ⟨e4, by rw [e2, e5], by rw [e3, e6]⟩
  | ifT hx ht ih =>
    intro v' c' d' h'
    cases h' with
    | ifT hx2 ht2 =>
      obtain ⟨e1, e2, e3⟩ := ih ht2
      exact ⟨e1, by rw [e2], by rw [e3]⟩
    | ifF hx2 he2 => exact absurd (hx.symm.trans hx2) (by simp)
  | ifF hx he ih =>
    intro v' c' d' h'
    cases h' with
    | ifT hx2 ht2 => exact absurd (hx.symm.trans hx2) (by simp)
    | ifF hx2 he2 =>
      obtain ⟨e1, e2, e3⟩ := ih he2
      exact ⟨e1, by rw [e2], by rw [e3]⟩
  | caseNil hx hn ih =>
    intro v' c' d' h'
    cases h' with
    | caseNil hx2 hn2 =>
      obtain ⟨e1, e2, e3⟩ := ih hn2
      exact ⟨e1, by rw [e2], by rw [e3]⟩
    | caseCons hx2 hk2 => exact absurd (hx.symm.trans hx2) (by simp)
  | caseCons hx hk ih =>
    intro v' c' d' h'
    cases h' with
    | caseNil hx2 hn2 => exact absurd (hx.symm.trans hx2) (by simp)
    | caseCons hx2 hk2 =>
      have e := hx.symm.trans hx2
      injection e with e1 e2
      subst e1
      subst e2
      obtain ⟨e3, e4, e5⟩ := ih hk2
      exact ⟨e3, by rw [e4], by rw [e5]⟩

end EHFPaper.Lang

namespace EHFPaper.CostOps

open EHFPaper.Lang

theorem w_letA {x : ℕ} {a : Atom} {body : Expr} {W : ℕ} (h : (Expr.letA x a body).width ≤ W) :
    body.width ≤ W :=
  (le_max_right (max x a.width) body.width).trans h

theorem w_letC {x f : ℕ} {args : List ℕ} {body : Expr} {W : ℕ}
    (h : (Expr.letC x f args body).width ≤ W) : args.length ≤ W ∧ body.width ≤ W :=
  have h2 : max args.length body.width ≤ W :=
    (le_max_right (max x (args.foldr max 0)) (max args.length body.width)).trans h
  ⟨(le_max_left args.length body.width).trans h2, (le_max_right args.length body.width).trans h2⟩

theorem w_ifE {x : ℕ} {t e : Expr} {W : ℕ} (h : (Expr.ifE x t e).width ≤ W) :
    t.width ≤ W ∧ e.width ≤ W :=
  have h2 : max t.width e.width ≤ W := (le_max_right x (max t.width e.width)).trans h
  ⟨(le_max_left t.width e.width).trans h2, (le_max_right t.width e.width).trans h2⟩

theorem w_caseL {x hd tl : ℕ} {nc cc : Expr} {W : ℕ} (h : (Expr.caseL x nc hd tl cc).width ≤ W) :
    nc.width ≤ W ∧ cc.width ≤ W :=
  have h2 : max nc.width cc.width ≤ W :=
    (le_max_right (max x (max hd tl)) (max nc.width cc.width)).trans h
  ⟨(le_max_left nc.width cc.width).trans h2, (le_max_right nc.width cc.width).trans h2⟩

/-- Each step adds at most `C` operations when `6 ≤ C` and `2W + 1 ≤ C`. -/
theorem ops_le_aux {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {W C : ℕ}
    (hP : ∀ f, (P f).width ≤ W) (h6 : 6 ≤ C) (hW : 2 * W + 1 ≤ C) {ρ : Env ι n} {e : Expr}
    {v : Val ι n} {c d : ℕ} (h : EvalO n o P ρ e v c d) : e.width ≤ W → d ≤ C * c := by
  induction h with
  | ret _ =>
    intro _
    rw [Nat.mul_one]
    omega
  | @letA ρ x a body w v c d ha hb ih =>
    intro hw
    have i := ih (w_letA hw)
    have j := Atom.paperOps_le a
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | letC hargs hc hb ih1 ih2 =>
    intro hw
    have i1 := ih1 (hP _)
    have i2 := ih2 (w_letC hw).2
    have j := (w_letC hw).1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | ifT hx ht ih =>
    intro hw
    have i := ih (w_ifE hw).1
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | ifF hx he ih =>
    intro hw
    have i := ih (w_ifE hw).2
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | caseNil hx hn ih =>
    intro hw
    have i := ih (w_caseL hw).1
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | caseCons hx hk ih =>
    intro hw
    have i := ih (w_caseL hw).2
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- A run of an expression of width at most `W`, in a program whose bodies have width at most
`W`, makes at most `(2W + 6)` operations of the paper per step. -/
theorem ops_le {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {W : ℕ}
    (hP : ∀ f, (P f).width ≤ W) {ρ : Env ι n} {e : Expr} {v : Val ι n} {c d : ℕ}
    (h : EvalO n o P ρ e v c d) (he : e.width ≤ W) : d ≤ (2 * W + 6) * c :=
  ops_le_aux hP (by omega) (by omega) h he

theorem ops_of_eval {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {W : ℕ}
    (hP : ∀ f, (P f).width ≤ W) {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ}
    (he : e.width ≤ W) (h : Eval n o P ρ e v c) :
    ∃ d, EvalO n o P ρ e v c d ∧ d ≤ (2 * W + 6) * c := by
  obtain ⟨d, hd⟩ := h.toEvalO
  exact ⟨d, hd, ops_le hP hd he⟩

theorem prog_ops {ι : Type} {n : ℕ} {o : Oracle ι} (A : ℕ) (hA : ∀ f, (prog f).width ≤ A)
    (e : Expr) {ρ : Env ι n} {v : Val ι n} {c : ℕ} (h : Eval n o prog ρ e v c) :
    ∃ d, EvalO n o prog ρ e v c d ∧ d ≤ (2 * max A e.width + 6) * c :=
  ops_of_eval (fun f => (hA f).trans (le_max_left _ _)) (le_max_right _ _) h

end EHFPaper.CostOps

namespace EHFPaper.CostStatement

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang EHFPaper.CostBag

/-- `RunO G e args v k d`: the run `Run G e args v k` of the program of the algorithm, with its
number `d` of operations of the paper (paper.tex 1725-1729). -/
abbrev RunO {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Expr) (args : List (Val V (Fintype.card V))) (v : Val V (Fintype.card V)) (k d : ℕ) :
    Prop :=
  EvalO (Fintype.card V) (oracleOf G) prog (argsEnv args) e v k d

/-- paper.tex 1725-1729: the operation count is a count of the same runs. The charge per
construct of `EvalO` is the formal model of the paper's operations (adjacency test, comparison
of two vertices, addition or comparison of integers between 0 and `n`, move to the next member
of a list, read or write of one vertex or integer); reading: a value is a word or a reference
to a shared immutable cell, and its read or write is the paper's read or write of one vertex or
integer. For every program, environment and expression: a run of `Eval` with value `v` and `c`
steps exists exactly when a run of `EvalO` with the same value and steps exists, and value,
steps and operation count of `EvalO` are unique. -/
def opsAgree : Prop :=
  ∀ {ι : Type} (n : ℕ) (o : Oracle ι) (P : Prog) (ρ : Env ι n) (e : Expr) (v : Val ι n) (c : ℕ),
    (Eval n o P ρ e v c ↔ ∃ d, EvalO n o P ρ e v c d) ∧
    ∀ (d : ℕ) (v' : Val ι n) (c' d' : ℕ), EvalO n o P ρ e v c d → EvalO n o P ρ e v' c' d' →
      v' = v ∧ c' = c ∧ d' = d

/-- paper.tex 1725-1729 (with the charges of `EvalO`, the paper's operations): for every program
whose bodies all have width at most `W` (`Expr.width`: variable numbers and numbers of call
arguments) and every expression of width at most `W`, every run of `c` steps makes a unique
number `d` of operations of the paper, and `d ≤ (2W + 6) c`. Reading: the constant is `2W + 6`
(a call copies at most `W` arguments: `2W + 1`; every other construct costs at most 6). -/
def opsOfSteps : Prop :=
  ∀ {ι : Type} (n : ℕ) (o : Oracle ι) (P : Prog) (W : ℕ), (∀ f, (P f).width ≤ W) →
    ∀ (ρ : Env ι n) (e : Expr) (v : Val ι n) (c : ℕ), e.width ≤ W → Eval n o P ρ e v c →
      ∃ d, EvalO n o P ρ e v c d ∧ d ≤ (2 * W + 6) * c ∧
        ∀ (v' : Val ι n) (c' d' : ℕ), EvalO n o P ρ e v' c' d' → v' = v ∧ c' = c ∧ d' = d

/-- thm:main (paper.tex 277-280; bound 1937-1941) in the paper's operations: there is `c` such that
on every even-hole-free graph with `n ≥ 1` vertices, the run of the algorithm of
`CostStatement.mainTheorem` (same value, same steps, same `I` and `k` with
`AlgorithmReturns G k I`, `k ≤ n - 1`, `I` maximum independent) makes at most
`c n^3 (n+1)^(2L)` operations of the paper (charges of `EvalO`, the formal model of paper.tex
1725-1729; values are words or references to shared immutable cells). -/
def opsMainTheorem : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → 1 ≤ Fintype.card V → ∃ (I : Finset V) (k steps d : ℕ),
      Run G algBody [encL (sortSet (Finset.univ : Finset V))]
        (Val.cons (encL (sortSet I)) Val.nil) steps ∧
      RunO G algBody [encL (sortSet (Finset.univ : Finset V))]
        (Val.cons (encL (sortSet I)) Val.nil) steps d ∧
      AlgorithmReturns G k I ∧ k ≤ Fintype.card V - 1 ∧
      IsMaximumIndependent G Finset.univ I ∧
      d ≤ c * Fintype.card V ^ 3 * (Fintype.card V + 1) ^ (2 * paperL)

/-- paper.tex 271 and thm:main in the paper's operations: one polynomial bounds the number of
operations of the paper (charges of `EvalO`, modelling paper.tex 1725-1729; values are words or
references to shared immutable cells) of the run of the algorithm on every even-hole-free graph,
the empty graph included; the run returns a maximum independent set. -/
def opsPolynomialTime : Prop :=
  ∃ p : Polynomial ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj], EvenHoleFree G → ∃ (I : Finset V) (steps d : ℕ),
      Run G algBody [encL (sortSet (Finset.univ : Finset V))]
        (Val.cons (encL (sortSet I)) Val.nil) steps ∧
      RunO G algBody [encL (sortSet (Finset.univ : Finset V))]
        (Val.cons (encL (sortSet I)) Val.nil) steps d ∧
      IsMaximumIndependent G Finset.univ I ∧ d ≤ p.eval (Fintype.card V)

/-- lem:balanced (paper.tex 1513-1516; counts 1772-1820), the time part in the paper's
operations (charges of `EvalO`, modelling paper.tex 1725-1729; values are words or references to
shared immutable cells): one search, the run of `CostStatement.balancedSearchTime`, makes at most
`c (n^6 + n^(K+1) (n+1)^(2K) + 1)` operations and returns the result of `EHFPaper.search`. All
graphs, all `B ⊆ J`. -/
def opsBalancedSearch : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J B : Finset V), B ⊆ J → ∃ k d,
      Run G sepSearchBody [encL (sortSet J), encL (sortSet B)]
        (encO ((search G J B).map sortSet)) k ∧
      RunO G sepSearchBody [encL (sortSet J), encL (sortSet B)]
        (encO ((search G J B).map sortSet)) k d ∧
      d ≤ c * (Fintype.card V ^ 6 +
        Fintype.card V ^ (paperK + 1) * (Fintype.card V + 1) ^ (2 * paperK) + 1)

/-- thm:order (paper.tex 1546-1548; counts 1766 and 1826-1828), the time part in the paper's
operations (charges of `EvalO`, modelling paper.tex 1725-1729; values are words or references to
shared immutable cells): the run of `CostStatement.orderTime` makes at most
`c (n^7 + n^(K+2) (n+1)^(2K) + 1)` operations, on success (an ordering of `ProcedureOrder`) and on
failure (a failing run `OrderFails` with at most `|U|` searches). All graphs, all `U`. -/
def opsOrderTime : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V), ∃ (res : Option (List V)) (k d : ℕ),
      Run G procBody [encL (sortSet U)] (encO res) k ∧
      RunO G procBody [encL (sortSet U)] (encO res) k d ∧
      d ≤ c * (Fintype.card V ^ 7 +
        Fintype.card V ^ (paperK + 2) * (Fintype.card V + 1) ^ (2 * paperK) + 1) ∧
      (∀ ord, res = some ord → ProcedureOrder G U ord) ∧
      (res = none → ∃ pre s, OrderFails G U (queueWith (scanPieces G U) ∅) pre s ∧ s ≤ U.card)

/-- paper.tex 323-324 in the paper's operations (charges of `EvalO`, modelling paper.tex
1725-1729; values are words or references to shared immutable cells): the run of `bagProg` of
`CostStatement.bagEnumeration`, which outputs exactly the independent subsets of the bag with at
most `b` vertices, makes at most `c (b+1)^2 (|Bl|+1)^b` and at most `c (n+1)^(3b)` operations. -/
def opsBagEnumeration : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Bl : List V) (b : ℕ), Bl.Nodup →
    ∃ (out : List (List V)) (k d : ℕ),
      Eval (Fintype.card V) (oracleOf G) bagProg
        (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) (encLL out) k ∧
      EvalO (Fintype.card V) (oracleOf G) bagProg
        (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) (encLL out) k d ∧
      (∀ T : Finset V, T ∈ out.map List.toFinset ↔
        T ⊆ Bl.toFinset ∧ T.card ≤ b ∧ Independent G T) ∧
      d ≤ c * (b + 1) ^ 2 * (Bl.length + 1) ^ b ∧ d ≤ c * (Fintype.card V + 1) ^ (3 * b)

end EHFPaper.CostStatement

namespace EHFPaper.CostOps

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang EHFPaper.CostBag

theorem opsAgree_holds : CostStatement.opsAgree := by
  unfold CostStatement.opsAgree
  intro ι n o P ρ e v c
  refine ⟨⟨fun h => h.toEvalO, fun ⟨_, h⟩ => h.toEval⟩, ?_⟩
  intro d v' c' d' h h'
  obtain ⟨e1, e2, e3⟩ := h.det h'
  exact ⟨e1.symm, e2.symm, e3.symm⟩

theorem opsOfSteps_holds : CostStatement.opsOfSteps := by
  unfold CostStatement.opsOfSteps
  intro ι n o P W hP ρ e v c he h
  obtain ⟨d, hd, b⟩ := ops_of_eval hP he h
  refine ⟨d, hd, b, ?_⟩
  intro v' c' d' h'
  obtain ⟨e1, e2, e3⟩ := hd.det h'
  exact ⟨e1.symm, e2.symm, e3.symm⟩

theorem opsMainTheorem_holds : CostStatement.opsMainTheorem := by
  unfold CostStatement.opsMainTheorem
  obtain ⟨c, hc⟩ := EHFPaper.Lang.mainTheorem_holds
  obtain ⟨A, hA⟩ := prog_width
  refine ⟨(2 * max A algBody.width + 6) * c, ?_⟩
  intro V _ _ G _ ehf hn
  obtain ⟨I, k, steps, h, run, hk, hmax, b⟩ := @hc V _ _ G _ ehf hn
  obtain ⟨d, hd, bd⟩ := prog_ops A hA algBody h
  exact ⟨I, k, steps, d, h, hd, run, hk, hmax,
    le_trans bd (le_of_le_of_eq (Nat.mul_le_mul_left _ b) (by simp only [Nat.mul_assoc]))⟩

theorem opsPolynomialTime_holds : CostStatement.opsPolynomialTime := by
  unfold CostStatement.opsPolynomialTime
  obtain ⟨p, hp⟩ := EHFPaper.Lang.polynomialTime_holds
  obtain ⟨A, hA⟩ := prog_width
  refine ⟨Polynomial.C (2 * max A algBody.width + 6) * p, ?_⟩
  intro V _ _ G _ ehf
  obtain ⟨I, steps, h, hmax, b⟩ := @hp V _ _ G _ ehf
  obtain ⟨d, hd, bd⟩ := prog_ops A hA algBody h
  refine ⟨I, steps, d, h, hd, hmax, ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  exact le_trans bd (Nat.mul_le_mul_left _ b)

theorem opsBalancedSearch_holds : CostStatement.opsBalancedSearch := by
  unfold CostStatement.opsBalancedSearch
  obtain ⟨c, hc⟩ := EHFPaper.Lang.balancedSearchTime_holds
  obtain ⟨A, hA⟩ := prog_width
  refine ⟨(2 * max A sepSearchBody.width + 6) * c, ?_⟩
  intro V _ _ G _ J B hBJ
  obtain ⟨k, h, b⟩ := @hc V _ _ G _ J B hBJ
  obtain ⟨d, hd, bd⟩ := prog_ops A hA sepSearchBody h
  exact ⟨k, d, h, hd,
    le_trans bd (le_of_le_of_eq (Nat.mul_le_mul_left _ b) (by simp only [Nat.mul_assoc]))⟩

theorem opsOrderTime_holds : CostStatement.opsOrderTime := by
  unfold CostStatement.opsOrderTime
  obtain ⟨c, hc⟩ := EHFPaper.Lang.orderTime_holds
  obtain ⟨A, hA⟩ := prog_width
  refine ⟨(2 * max A procBody.width + 6) * c, ?_⟩
  intro V _ _ G _ U
  obtain ⟨res, k, h, b, ok, bad⟩ := @hc V _ _ G _ U
  obtain ⟨d, hd, bd⟩ := prog_ops A hA procBody h
  exact ⟨res, k, d, h, hd,
    le_trans bd (le_of_le_of_eq (Nat.mul_le_mul_left _ b) (by simp only [Nat.mul_assoc])), ok, bad⟩

theorem opsBagEnumeration_holds : CostStatement.opsBagEnumeration := by
  unfold CostStatement.opsBagEnumeration
  obtain ⟨A, hA⟩ := bagProg_width
  refine ⟨(2 * A + 6) * 17, ?_⟩
  intro V _ _ G _ Bl b nd
  obtain ⟨_, _, hb⟩ := EHFPaper.CostBag.bagEnumeration_holds
  obtain ⟨out, tried, k, tr, hT, _, _, _, _, _, _, _, _, _, _, hout, _, k1, _, k3⟩ :=
    @hb V _ _ G _ Bl b nd
  obtain ⟨d, hd, bd⟩ := ops_of_eval hA (hA 4) hT.toEval
  exact ⟨out, k, d, hT.toEval, hd, hout,
    le_trans bd (le_of_le_of_eq (Nat.mul_le_mul_left _ k1) (by simp only [Nat.mul_assoc])),
    le_trans bd (le_of_le_of_eq (Nat.mul_le_mul_left _ k3) (by simp only [Nat.mul_assoc]))⟩

end EHFPaper.CostOps
