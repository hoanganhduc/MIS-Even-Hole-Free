import Statements.CostProg
import Mathlib.Tactic.IntervalCases

/-!
# Operation count of sec:time: evaluation with the list of events

`EvalT n o P g ρ e v c tr` is the counted evaluation `Eval n o P ρ e v c` of `CostLang`
together with the function `g` whose body is being evaluated and the list `tr` of the events
of the evaluation, in order:

* `Ev.call g f`: the body of function `g` calls function `f`;
* `Ev.adj g`: the body of function `g` makes an adjacency test;
* `Ev.cmp g`: the body of function `g` compares two vertices in the fixed order.

`EvalT` agrees with `Eval` (`EvalT.toEval`, `Eval.toEvalT`), and value, number of steps and
event list are unique (`EvalT.det`). So `cnt e tr`, the number of occurrences of the event `e`
in a run, is a well-defined number; there are at most as many events as steps
(`EvalT.trace_le`). Composition: the events of a call are `Ev.call g f`, then the events of
the callee, then those of the rest (`cnt_cons`, `cnt_append`). `EvalT.callers`: in a run of a
function of a set of functions closed under calls, every event is made by a function of the
set; `cnt_zero` turns this into "no event of another function".
-/

namespace EHFPaper.Lang

/-- An event of an evaluation. -/
inductive Ev : Type
  /-- The body of function `g` calls function `f`. -/
  | call (g f : ℕ)
  /-- The body of function `g` makes an adjacency test. -/
  | adj (g : ℕ)
  /-- The body of function `g` compares two vertices in the fixed order. -/
  | cmp (g : ℕ)
  deriving DecidableEq

/-- The function that makes the event. -/
def Ev.caller : Ev → ℕ
  | .call g _ => g
  | .adj g => g
  | .cmp g => g

/-- The events of one primitive in the body of function `g`. -/
def atomEv (g : ℕ) : Atom → List Ev
  | .var _ => []
  | .tt => []
  | .ff => []
  | .zero => []
  | .one => []
  | .nil => []
  | .pair _ _ => []
  | .cons _ _ => []
  | .fst _ => []
  | .snd _ => []
  | .not _ => []
  | .adj _ _ => [Ev.adj g]
  | .vEq _ _ => [Ev.cmp g]
  | .vLt _ _ => [Ev.cmp g]
  | .add _ _ => []
  | .nEq _ _ => []
  | .nLt _ _ => []

theorem atomEv_length (g : ℕ) (a : Atom) : (atomEv g a).length ≤ 1 := by
  cases a <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1

theorem atomEv_caller (g : ℕ) (a : Atom) (ev : Ev) (h : ev ∈ atomEv g a) : ev.caller = g := by
  cases a <;> first
    | exact absurd h List.not_mem_nil
    | (have e := List.mem_singleton.mp h
       subst e
       rfl)

/-- The number of occurrences of the event `e`. -/
def cnt (e : Ev) : List Ev → ℕ
  | [] => 0
  | a :: l => (if a = e then 1 else 0) + cnt e l

theorem cnt_nil (e : Ev) : cnt e [] = 0 := rfl

theorem cnt_cons (e a : Ev) (l : List Ev) :
    cnt e (a :: l) = (if a = e then 1 else 0) + cnt e l := rfl

theorem cnt_cons_ne {e a : Ev} (h : a ≠ e) (l : List Ev) : cnt e (a :: l) = cnt e l := by
  rw [cnt_cons, if_neg h, Nat.zero_add]

theorem cnt_cons_self (e : Ev) (l : List Ev) : cnt e (e :: l) = cnt e l + 1 := by
  rw [cnt_cons, if_pos rfl, Nat.add_comm]

theorem cnt_append (e : Ev) : ∀ l1 l2 : List Ev, cnt e (l1 ++ l2) = cnt e l1 + cnt e l2
  | [], l2 => (Nat.zero_add (cnt e l2)).symm
  | a :: l, l2 => by
    have ih := cnt_append e l l2
    show (if a = e then 1 else 0) + cnt e (l ++ l2) = (if a = e then 1 else 0) + cnt e l + cnt e l2
    rw [ih]
    exact (Nat.add_assoc _ _ _).symm

/-- No event of a function outside a set that contains the maker of every event. -/
theorem cnt_zero {p : ℕ → Bool} {e : Ev} (he : p e.caller = false) :
    ∀ tr : List Ev, (∀ ev ∈ tr, p ev.caller = true) → cnt e tr = 0
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have hne : a ≠ e := by
      intro eq
      rw [eq, he] at ha
      exact Bool.false_ne_true ha
    rw [cnt_cons_ne hne]
    exact cnt_zero he l (fun ev hev => h ev (List.mem_cons_of_mem _ hev))

/-- Counted evaluation with events: `EvalT n o P g ρ e v c tr` says that, in the program `P`
with the oracle `o`, the expression `e` of the body of function `g` evaluates in the
environment `ρ` to the value `v` in exactly `c` steps, with the events `tr`. -/
inductive EvalT {ι : Type} (n : ℕ) (o : Oracle ι) (P : Prog) :
    ℕ → Env ι n → Expr → Val ι n → ℕ → List Ev → Prop
  | ret {g : ℕ} {ρ : Env ι n} {x : ℕ} {v : Val ι n} (h : ρ x = v) :
      EvalT n o P g ρ (.ret x) v 1 []
  | letA {g : ℕ} {ρ : Env ι n} {x : ℕ} {a : Atom} {body : Expr} {w v : Val ι n} {c : ℕ}
      {tr : List Ev}
      (ha : evalAtom o ρ a = some w) (hb : EvalT n o P g (ρ.set x w) body v c tr) :
      EvalT n o P g ρ (.letA x a body) v (c + 1) (atomEv g a ++ tr)
  | letC {g : ℕ} {ρ : Env ι n} {x f : ℕ} {args : List ℕ} {body : Expr} {vals : List (Val ι n)}
      {w v : Val ι n} {c1 c2 : ℕ} {tr1 tr2 : List Ev}
      (hargs : args.map ρ = vals) (hc : EvalT n o P f (argsEnv vals) (P f) w c1 tr1)
      (hb : EvalT n o P g (ρ.set x w) body v c2 tr2) :
      EvalT n o P g ρ (.letC x f args body) v (c1 + c2 + 1) (Ev.call g f :: (tr1 ++ tr2))
  | ifT {g : ℕ} {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev}
      (hx : ρ x = .bool true) (ht : EvalT n o P g ρ t v c tr) :
      EvalT n o P g ρ (.ifE x t e) v (c + 1) tr
  | ifF {g : ℕ} {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev}
      (hx : ρ x = .bool false) (he : EvalT n o P g ρ e v c tr) :
      EvalT n o P g ρ (.ifE x t e) v (c + 1) tr
  | caseNil {g : ℕ} {ρ : Env ι n} {x h t : ℕ} {nilCase consCase : Expr} {v : Val ι n} {c : ℕ}
      {tr : List Ev}
      (hx : ρ x = .nil) (hn : EvalT n o P g ρ nilCase v c tr) :
      EvalT n o P g ρ (.caseL x nilCase h t consCase) v (c + 1) tr
  | caseCons {g : ℕ} {ρ : Env ι n} {x h t : ℕ} {nilCase consCase : Expr} {a b v : Val ι n}
      {c : ℕ} {tr : List Ev}
      (hx : ρ x = .cons a b) (hk : EvalT n o P g ((ρ.set h a).set t b) consCase v c tr) :
      EvalT n o P g ρ (.caseL x nilCase h t consCase) v (c + 1) tr

/-- An evaluation with events is an evaluation, with the same value and number of steps. -/
theorem EvalT.toEval {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {g : ℕ} {ρ : Env ι n}
    {e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev} (h : EvalT n o P g ρ e v c tr) :
    Eval n o P ρ e v c := by
  induction h with
  | ret h => exact Eval.ret h
  | letA ha _ ih => exact Eval.letA ha ih
  | letC hargs _ _ ih1 ih2 => exact Eval.letC hargs ih1 ih2
  | ifT hx _ ih => exact Eval.ifT hx ih
  | ifF hx _ ih => exact Eval.ifF hx ih
  | caseNil hx _ ih => exact Eval.caseNil hx ih
  | caseCons hx _ ih => exact Eval.caseCons hx ih

/-- Every evaluation has a list of events, whatever function the expression belongs to. -/
theorem Eval.toEvalT {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {ρ : Env ι n} {e : Expr}
    {v : Val ι n} {c : ℕ} (h : Eval n o P ρ e v c) :
    ∀ g : ℕ, ∃ tr : List Ev, EvalT n o P g ρ e v c tr := by
  induction h with
  | ret h =>
    intro g
    exact ⟨_, EvalT.ret h⟩
  | letA ha _ ih =>
    intro g
    obtain ⟨tr, h1⟩ := ih g
    exact ⟨_, EvalT.letA ha h1⟩
  | @letC ρ x f args body vals w v c1 c2 hargs hc hb ih1 ih2 =>
    intro g
    obtain ⟨tr1, h1⟩ := ih1 f
    obtain ⟨tr2, h2⟩ := ih2 g
    exact ⟨_, EvalT.letC hargs h1 h2⟩
  | ifT hx _ ih =>
    intro g
    obtain ⟨tr, h1⟩ := ih g
    exact ⟨_, EvalT.ifT hx h1⟩
  | ifF hx _ ih =>
    intro g
    obtain ⟨tr, h1⟩ := ih g
    exact ⟨_, EvalT.ifF hx h1⟩
  | caseNil hx _ ih =>
    intro g
    obtain ⟨tr, h1⟩ := ih g
    exact ⟨_, EvalT.caseNil hx h1⟩
  | caseCons hx _ ih =>
    intro g
    obtain ⟨tr, h1⟩ := ih g
    exact ⟨_, EvalT.caseCons hx h1⟩

/-- Evaluation with events is deterministic: value, number of steps and events are unique. -/
theorem EvalT.det {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {g : ℕ} {ρ : Env ι n}
    {e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev} (h : EvalT n o P g ρ e v c tr) :
    ∀ {v' : Val ι n} {c' : ℕ} {tr' : List Ev}, EvalT n o P g ρ e v' c' tr' →
      v = v' ∧ c = c' ∧ tr = tr' := by
  induction h with
  | ret h =>
    intro v' c' tr' h'
    cases h' with
    | ret h2 => exact ⟨h.symm.trans h2, rfl, rfl⟩
  | letA ha hb ih =>
    intro v' c' tr' h'
    cases h' with
    | letA ha2 hb2 =>
      have e := Option.some.inj (ha.symm.trans ha2)
      subst e
      obtain ⟨e1, e2, e3⟩ := ih hb2
      exact ⟨e1, by rw [e2], by rw [e3]⟩
  | letC hargs hc hb ih1 ih2 =>
    intro v' c' tr' h'
    cases h' with
    | letC hargs2 hc2 hb2 =>
      have e := hargs.symm.trans hargs2
      subst e
      obtain ⟨e1, e2, e3⟩ := ih1 hc2
      subst e1
      obtain ⟨e4, e5, e6⟩ := ih2 hb2
      exact ⟨e4, by rw [e2, e5], by rw [e3, e6]⟩
  | ifT hx ht ih =>
    intro v' c' tr' h'
    cases h' with
    | ifT hx2 ht2 =>
      obtain ⟨e1, e2, e3⟩ := ih ht2
      exact ⟨e1, by rw [e2], e3⟩
    | ifF hx2 he2 => exact absurd (hx.symm.trans hx2) (by simp)
  | ifF hx he ih =>
    intro v' c' tr' h'
    cases h' with
    | ifT hx2 ht2 => exact absurd (hx.symm.trans hx2) (by simp)
    | ifF hx2 he2 =>
      obtain ⟨e1, e2, e3⟩ := ih he2
      exact ⟨e1, by rw [e2], e3⟩
  | caseNil hx hn ih =>
    intro v' c' tr' h'
    cases h' with
    | caseNil hx2 hn2 =>
      obtain ⟨e1, e2, e3⟩ := ih hn2
      exact ⟨e1, by rw [e2], e3⟩
    | caseCons hx2 hk2 => exact absurd (hx.symm.trans hx2) (by simp)
  | caseCons hx hk ih =>
    intro v' c' tr' h'
    cases h' with
    | caseNil hx2 hn2 => exact absurd (hx.symm.trans hx2) (by simp)
    | caseCons hx2 hk2 =>
      have e := hx.symm.trans hx2
      injection e with e1 e2
      subst e1
      subst e2
      obtain ⟨e3, e4, e5⟩ := ih hk2
      exact ⟨e3, by rw [e4], e5⟩

/-- `Eval` and `EvalT` describe the same runs. -/
theorem evalT_iff {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} (g : ℕ) {ρ : Env ι n}
    {e : Expr} {v : Val ι n} {c : ℕ} :
    Eval n o P ρ e v c ↔ ∃ tr : List Ev, EvalT n o P g ρ e v c tr :=
  ⟨fun h => h.toEvalT g, fun ⟨_, h⟩ => h.toEval⟩

/-- There are at most as many events as steps. -/
theorem EvalT.trace_le {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {g : ℕ} {ρ : Env ι n}
    {e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev} (h : EvalT n o P g ρ e v c tr) :
    tr.length ≤ c := by
  induction h with
  | ret _ => exact Nat.zero_le _
  | @letA g ρ x a body w v c tr ha hb ih =>
    rw [List.length_append]
    have hl := atomEv_length g a
    omega
  | letC _ _ _ ih1 ih2 =>
    rw [List.length_cons, List.length_append]
    omega
  | ifT _ _ ih => omega
  | ifF _ _ ih => omega
  | caseNil _ _ ih => omega
  | caseCons _ _ ih => omega

/-! ## Sets of functions closed under calls -/

/-- Every function called in the expression satisfies `p`. -/
def Expr.callsOnly (p : ℕ → Bool) : Expr → Bool
  | .ret _ => true
  | .letA _ _ b => Expr.callsOnly p b
  | .letC _ f _ b => p f && Expr.callsOnly p b
  | .ifE _ t e => Expr.callsOnly p t && Expr.callsOnly p e
  | .caseL _ a _ _ b => Expr.callsOnly p a && Expr.callsOnly p b

/-- If the functions that satisfy `p` call only functions that satisfy `p`, then every event of
an evaluation that starts in such a function, on an expression with such calls only, is made
by such a function. -/
theorem EvalT.callers {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {p : ℕ → Bool}
    (closed : ∀ f, p f = true → Expr.callsOnly p (P f) = true)
    {g : ℕ} {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev}
    (h : EvalT n o P g ρ e v c tr) :
    p g = true → Expr.callsOnly p e = true → ∀ ev ∈ tr, p ev.caller = true := by
  induction h with
  | ret _ =>
    intro _ _ ev hev
    exact absurd hev List.not_mem_nil
  | @letA g ρ x a body w v c tr ha hb ih =>
    intro hg he ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · rw [atomEv_caller g a ev h1]
      exact hg
    · exact ih hg he ev h2
  | @letC g ρ x f args body vals w v c1 c2 tr1 tr2 hargs hc hb ih1 ih2 =>
    intro hg he ev hev
    have he2 : (p f && Expr.callsOnly p body) = true := he
    rw [Bool.and_eq_true] at he2
    rcases List.mem_cons.mp hev with h0 | h0
    · rw [h0]
      exact hg
    · rcases List.mem_append.mp h0 with h1 | h2
      · exact ih1 he2.1 (closed f he2.1) ev h1
      · exact ih2 hg he2.2 ev h2
  | @ifT g ρ x t e v c tr hx ht ih =>
    intro hg he ev hev
    have he2 : (Expr.callsOnly p t && Expr.callsOnly p e) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih hg he2.1 ev hev
  | @ifF g ρ x t e v c tr hx hf ih =>
    intro hg he ev hev
    have he2 : (Expr.callsOnly p t && Expr.callsOnly p e) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih hg he2.2 ev hev
  | @caseNil g ρ x h t nilCase consCase v c tr hx hn ih =>
    intro hg he ev hev
    have he2 : (Expr.callsOnly p nilCase && Expr.callsOnly p consCase) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih hg he2.1 ev hev
  | @caseCons g ρ x h t nilCase consCase a b v c tr hx hk ih =>
    intro hg he ev hev
    have he2 : (Expr.callsOnly p nilCase && Expr.callsOnly p consCase) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih hg he2.2 ev hev

theorem only_unitsGo (p : ℕ → Bool) : ∀ j : ℕ, Expr.callsOnly p (unitsGo j) = true
  | 0 => rfl
  | j + 1 => only_unitsGo p j

theorem only_units (p : ℕ → Bool) (k : ℕ) : Expr.callsOnly p (unitsBody k) = true :=
  only_unitsGo p k

/-- The functions with a number below `N`. -/
def pBelow (N f : ℕ) : Bool := decide (f < N)

/-- The one function `k`. -/
def pIs (k f : ℕ) : Bool := f == k

/-- The functions 0-30 of `prog` call only functions 0-30: the search for a balanced
separator (31-35) is not called from them. -/
theorem below31_closed : ∀ f, pBelow 31 f = true → Expr.callsOnly (pBelow 31) (prog f) = true := by
  intro f hf
  have h : f < 31 := of_decide_eq_true hf
  interval_cases f <;> first | exact only_units _ _ | rfl

/-- The functions 0-35 of `prog` call only functions 0-35. -/
theorem below36_closed : ∀ f, pBelow 36 f = true → Expr.callsOnly (pBelow 36) (prog f) = true := by
  intro f hf
  have h : f < 36 := of_decide_eq_true hf
  interval_cases f <;> first | exact only_units _ _ | rfl

/-- Function 0 (append) calls only itself. -/
theorem self0_closed : ∀ f, pIs 0 f = true → Expr.callsOnly (pIs 0) (prog f) = true := by
  intro f hf
  have h2 : (f == 0) = true := hf
  have e : f = 0 := eq_of_beq h2
  subst e
  rfl

/-- Function 1 (exterior) calls only itself. -/
theorem self1_closed : ∀ f, pIs 1 f = true → Expr.callsOnly (pIs 1) (prog f) = true := by
  intro f hf
  have h2 : (f == 1) = true := hf
  have e : f = 1 := eq_of_beq h2
  subst e
  rfl

/-- Function 2 (scan of a list for the neighbors of a vertex) calls only itself. -/
theorem self2_closed : ∀ f, pIs 2 f = true → Expr.callsOnly (pIs 2) (prog f) = true := by
  intro f hf
  have h2 : (f == 2) = true := hf
  have e : f = 2 := eq_of_beq h2
  subst e
  rfl

/-- Function 31 (lexicographic comparison) calls only itself. -/
theorem self31_closed : ∀ f, pIs 31 f = true → Expr.callsOnly (pIs 31) (prog f) = true := by
  intro f hf
  have h2 : (f == 31) = true := hf
  have e : f = 31 := eq_of_beq h2
  subst e
  rfl

/-- Function 32 calls only itself. -/
theorem self32_closed : ∀ f, pIs 32 f = true → Expr.callsOnly (pIs 32) (prog f) = true := by
  intro f hf
  have h2 : (f == 32) = true := hf
  have e : f = 32 := eq_of_beq h2
  subst e
  rfl

/-- Functions 4 and 5 (membership, intersection). -/
def pKeep (f : ℕ) : Bool := f == 4 || f == 5

theorem keep_closed : ∀ f, pKeep f = true → Expr.callsOnly pKeep (prog f) = true := by
  intro f hf
  have h2 : (f == 4 || f == 5) = true := hf
  rw [Bool.or_eq_true] at h2
  rcases h2 with h | h
  · have e : f = 4 := eq_of_beq h
    subst e
    rfl
  · have e : f = 5 := eq_of_beq h
    subst e
    rfl

end EHFPaper.Lang
