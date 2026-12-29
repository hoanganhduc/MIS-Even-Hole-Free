import Statements.CostCount
import Statements.CostOrderStep

/-!
# Operation count of sec:time: events with their data (scans, running minimum, rounds)

`EvalD` is the evaluation with events of `CostTrace` in which every event carries its data: the
argument values of a call, the two operands of an adjacency test or a comparison. A run with
data erases to the run with events (`EvalD.toEvalT`), every run with events has one (`liftD`),
and runs with data are deterministic (`EvalD.det`). With it: the scans of the search for
`U(x,r)` (paper.tex 1749-1751) and the comparisons with the running minimum of the search for a
balanced separator (1819-1820); with `EvalT`: the order of searches and appends of the
ordering procedure (1766); and the uses of the component lists (1725).
-/

namespace EHFPaper.CostCountB

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang

/-! ## Events with their data -/

/-- An event with its data: a call of `f` by `g` with the values of its arguments; an adjacency
test or a comparison of two vertices made by `g`, with its two operands. -/
inductive EvD (ι : Type) (n : ℕ) : Type
  | call (g f : ℕ) (vals : List (Val ι n))
  | adj (g : ℕ) (a b : Val ι n)
  | cmp (g : ℕ) (a b : Val ι n)

/-- The event of `CostTrace`: the data dropped. -/
def EvD.erase {ι : Type} {n : ℕ} : EvD ι n → Ev
  | .call g f _ => .call g f
  | .adj g _ _ => .adj g
  | .cmp g _ _ => .cmp g

/-- The events of one primitive in the body of `g`, with their operands in `ρ`. -/
def atomEvD {ι : Type} {n : ℕ} (g : ℕ) (ρ : Env ι n) : Atom → List (EvD ι n)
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
  | .adj x y => [.adj g (ρ x) (ρ y)]
  | .vEq x y => [.cmp g (ρ x) (ρ y)]
  | .vLt x y => [.cmp g (ρ x) (ρ y)]
  | .add _ _ => []
  | .nEq _ _ => []
  | .nLt _ _ => []

theorem atomEvD_erase {ι : Type} {n : ℕ} (g : ℕ) (ρ : Env ι n) (a : Atom) :
    (atomEvD g ρ a).map EvD.erase = atomEv g a := by
  cases a <;> rfl

theorem erase_call {ι : Type} {n : ℕ} (g f : ℕ) (vals : List (Val ι n)) :
    (EvD.call g f vals).erase = Ev.call g f := rfl

theorem erase_adj {ι : Type} {n : ℕ} (g : ℕ) (a b : Val ι n) :
    (EvD.adj g a b).erase = Ev.adj g := rfl

theorem erase_cmp {ι : Type} {n : ℕ} (g : ℕ) (a b : Val ι n) :
    (EvD.cmp g a b).erase = Ev.cmp g := rfl

/-- `EvalT` with the data of the events: `EvalD n o P g ρ e v c T`. -/
inductive EvalD {ι : Type} (n : ℕ) (o : Oracle ι) (P : Prog) :
    ℕ → Env ι n → Expr → Val ι n → ℕ → List (EvD ι n) → Prop
  | ret {g : ℕ} {ρ : Env ι n} {x : ℕ} {v : Val ι n} (h : ρ x = v) :
      EvalD n o P g ρ (.ret x) v 1 []
  | letA {g : ℕ} {ρ : Env ι n} {x : ℕ} {a : Atom} {body : Expr} {w v : Val ι n} {c : ℕ}
      {tr : List (EvD ι n)}
      (ha : evalAtom o ρ a = some w) (hb : EvalD n o P g (ρ.set x w) body v c tr) :
      EvalD n o P g ρ (.letA x a body) v (c + 1) (atomEvD g ρ a ++ tr)
  | letC {g : ℕ} {ρ : Env ι n} {x f : ℕ} {args : List ℕ} {body : Expr} {vals : List (Val ι n)}
      {w v : Val ι n} {c1 c2 : ℕ} {tr1 tr2 : List (EvD ι n)}
      (hargs : args.map ρ = vals) (hc : EvalD n o P f (argsEnv vals) (P f) w c1 tr1)
      (hb : EvalD n o P g (ρ.set x w) body v c2 tr2) :
      EvalD n o P g ρ (.letC x f args body) v (c1 + c2 + 1) (EvD.call g f vals :: (tr1 ++ tr2))
  | ifT {g : ℕ} {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n} {c : ℕ} {tr : List (EvD ι n)}
      (hx : ρ x = .bool true) (ht : EvalD n o P g ρ t v c tr) :
      EvalD n o P g ρ (.ifE x t e) v (c + 1) tr
  | ifF {g : ℕ} {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n} {c : ℕ} {tr : List (EvD ι n)}
      (hx : ρ x = .bool false) (he : EvalD n o P g ρ e v c tr) :
      EvalD n o P g ρ (.ifE x t e) v (c + 1) tr
  | caseNil {g : ℕ} {ρ : Env ι n} {x h t : ℕ} {nilCase consCase : Expr} {v : Val ι n} {c : ℕ}
      {tr : List (EvD ι n)}
      (hx : ρ x = .nil) (hn : EvalD n o P g ρ nilCase v c tr) :
      EvalD n o P g ρ (.caseL x nilCase h t consCase) v (c + 1) tr
  | caseCons {g : ℕ} {ρ : Env ι n} {x h t : ℕ} {nilCase consCase : Expr} {a b v : Val ι n}
      {c : ℕ} {tr : List (EvD ι n)}
      (hx : ρ x = .cons a b) (hk : EvalD n o P g ((ρ.set h a).set t b) consCase v c tr) :
      EvalD n o P g ρ (.caseL x nilCase h t consCase) v (c + 1) tr

/-- A run with data erases to the run with events. -/
theorem EvalD.toEvalT {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {g : ℕ} {ρ : Env ι n}
    {e : Expr} {v : Val ι n} {c : ℕ} {tr : List (EvD ι n)} (h : EvalD n o P g ρ e v c tr) :
    EvalT n o P g ρ e v c (tr.map EvD.erase) := by
  induction h with
  | ret h => exact EvalT.ret h
  | letA ha _ ih =>
    rw [List.map_append, atomEvD_erase]
    exact EvalT.letA ha ih
  | letC hargs _ _ ih1 ih2 =>
    rw [List.map_cons, List.map_append]
    exact EvalT.letC hargs ih1 ih2
  | ifT hx _ ih => exact EvalT.ifT hx ih
  | ifF hx _ ih => exact EvalT.ifF hx ih
  | caseNil hx _ ih => exact EvalT.caseNil hx ih
  | caseCons hx _ ih => exact EvalT.caseCons hx ih

/-- Every run with events is the erasure of a run with data. -/
theorem liftD {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {g : ℕ} {ρ : Env ι n} {e : Expr}
    {v : Val ι n} {c : ℕ} {tr : List Ev} (h : EvalT n o P g ρ e v c tr) :
    ∃ T : List (EvD ι n), EvalD n o P g ρ e v c T ∧ T.map EvD.erase = tr := by
  induction h with
  | ret h => exact ⟨[], EvalD.ret h, rfl⟩
  | letA ha _ ih =>
    obtain ⟨T, h1, e1⟩ := ih
    exact ⟨_, EvalD.letA ha h1, by rw [List.map_append, atomEvD_erase, e1]⟩
  | letC hargs _ _ ih1 ih2 =>
    obtain ⟨T1, h1, e1⟩ := ih1
    obtain ⟨T2, h2, e2⟩ := ih2
    exact ⟨_, EvalD.letC hargs h1 h2, by rw [List.map_cons, List.map_append, e1, e2] <;> rfl⟩
  | ifT hx _ ih =>
    obtain ⟨T, h1, e1⟩ := ih
    exact ⟨T, EvalD.ifT hx h1, e1⟩
  | ifF hx _ ih =>
    obtain ⟨T, h1, e1⟩ := ih
    exact ⟨T, EvalD.ifF hx h1, e1⟩
  | caseNil hx _ ih =>
    obtain ⟨T, h1, e1⟩ := ih
    exact ⟨T, EvalD.caseNil hx h1, e1⟩
  | caseCons hx _ ih =>
    obtain ⟨T, h1, e1⟩ := ih
    exact ⟨T, EvalD.caseCons hx h1, e1⟩

/-- Runs with data are deterministic: value, number of steps and events are unique. -/
theorem EvalD.det {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {g : ℕ} {ρ : Env ι n}
    {e : Expr} {v : Val ι n} {c : ℕ} {tr : List (EvD ι n)} (h : EvalD n o P g ρ e v c tr) :
    ∀ {v' : Val ι n} {c' : ℕ} {tr' : List (EvD ι n)}, EvalD n o P g ρ e v' c' tr' →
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

/-- A run of a function of a set closed under calls has a run with data whose events are all
made by functions of the set. -/
theorem runIn {ι : Type} {n : ℕ} {o : Oracle ι} {p : ℕ → Bool}
    (closed : ∀ f, p f = true → Expr.callsOnly p (prog f) = true)
    {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ} (h : Eval n o prog ρ e v c)
    (g : ℕ) (hg : p g = true) (he : Expr.callsOnly p e = true) :
    ∃ T : List (EvD ι n), EvalD n o prog g ρ e v c T ∧ ∀ x ∈ T, p x.erase.caller = true := by
  obtain ⟨tr, ht⟩ := Eval.toEvalT h g
  obtain ⟨T, hT, eT⟩ := liftD ht
  have z := EvalT.callers closed ht hg he
  refine ⟨T, hT, fun x hx => z x.erase ?_⟩
  rw [← eT]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-- No selected event in the events of a run of the functions of `p`, when no selected event is
made by such a function. -/
theorem filt_none {ι : Type} {n : ℕ} {p : ℕ → Bool} {s : Ev → Bool}
    (hs : ∀ E, s E = true → p E.caller = false) (T : List (EvD ι n))
    (h : ∀ x ∈ T, p x.erase.caller = true) : T.filter (fun e => s e.erase) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx hsx
  have h1 := h x hx
  rw [hs x.erase hsx] at h1
  exact Bool.false_ne_true h1

/-- Selecting the events `s` from the events with data keeps the number of each selected event. -/
theorem cntD_filt {ι : Type} {n : ℕ} (s : Ev → Bool) (e : Ev) (he : s e = true) :
    ∀ T : List (EvD ι n),
      cnt e ((T.filter (fun x => s x.erase)).map EvD.erase) = cnt e (T.map EvD.erase)
  | [] => rfl
  | x :: T => by
    by_cases hx : s x.erase = true
    · rw [List.filter_cons_of_pos (p := fun (y : EvD ι n) => s y.erase) hx, List.map_cons, List.map_cons,
        cnt_cons, cnt_cons, cntD_filt s e he T]
    · rw [List.filter_cons_of_neg (p := fun (y : EvD ι n) => s y.erase) hx, List.map_cons, cnt_cons,
        cntD_filt s e he T]
      have hne : x.erase ≠ e := fun h => hx (by rw [h]; exact he)
      rw [if_neg hne, Nat.zero_add]

/-- Lists with the same code are equal. -/
theorem encL_inj {ι : Type} {n : ℕ} : ∀ a b : List ι, (encL a : Val ι n) = encL b → a = b
  | [], [], _ => rfl
  | [], y :: t, h => by
    have h' : (Val.nil : Val ι n) = Val.cons (Val.vtx y) (encL t) := h
    cases h'
  | x :: s, [], h => by
    have h' : (Val.cons (Val.vtx x) (encL s) : Val ι n) = Val.nil := h
    cases h'
  | x :: s, y :: t, h => by
    have h' : (Val.cons (Val.vtx x) (encL s) : Val ι n) = Val.cons (Val.vtx y) (encL t) := h
    injection h' with h1 h2
    injection h1 with h3
    rw [h3, encL_inj s t h2]

/-! ## The scans of the graph search (paper.tex 1749-1751) -/

/-- The rounds of the graph search of function 3 on the lists `fr` (reached, not scanned) and
`un` (not reached): for each round, the list `un` of the candidates examined and the vertex
processed. -/
def scansL {ι : Type} (o : Oracle ι) : List ι → List ι → List ι → List (List ι × ι)
  | [], _, _ => []
  | _ :: _, [], _ => []
  | _ :: cl, u :: fr, un =>
    (un, u) :: scansL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u))

/-- The call of function 2 by function 3 for a scan: candidates `p.1`, vertex `p.2`. -/
def scanCall {ι : Type} {n : ℕ} (p : List ι × ι) : EvD ι n :=
  EvD.call 3 2 [encL p.1, Val.vtx p.2]

/-- The adjacency tests of function 2 on the list `l` and the vertex `u`: one test of `u`
against each member of `l`, the last member first. -/
def testsOf {ι : Type} {n : ℕ} (u : ι) : List ι → List (EvD ι n)
  | [] => []
  | a :: t => testsOf u t ++ [EvD.adj 2 (Val.vtx u) (Val.vtx a)]

/-- A scan: a call of function 2 by function 3. -/
def isScan (E : Ev) : Bool := E == Ev.call 3 2

/-- An adjacency test of function 2. -/
def isTest (E : Ev) : Bool := E == Ev.adj 2

theorem scan_not {p : ℕ → Bool} (h3 : p 3 = false) : ∀ E, isScan E = true → p E.caller = false := by
  intro E hE
  have e : E = Ev.call 3 2 := beq_iff_eq.mp hE
  subst e
  exact h3

theorem test_not {p : ℕ → Bool} (h2 : p 2 = false) : ∀ E, isTest E = true → p E.caller = false := by
  intro E hE
  have e : E = Ev.adj 2 := beq_iff_eq.mp hE
  subst e
  exact h2

theorem scansL_length {ι : Type} (o : Oracle ι) : ∀ (clock fr un : List ι),
    (scansL o clock fr un).length ≤ clock.length
  | [], _, _ => Nat.le_refl 0
  | _ :: _, [], _ => Nat.zero_le _
  | _ :: cl, u :: fr, un => by
    have ih := scansL_length o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u))
    show (scansL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u))).length + 1 ≤
      cl.length + 1
    omega

theorem scansL_sub {ι : Type} (o : Oracle ι) : ∀ (clock fr un : List ι) (p : List ι × ι),
    p ∈ scansL o clock fr un → p.1.Sublist un
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], _, _, h => absurd h List.not_mem_nil
  | _ :: cl, u :: fr, un, p, h => by
    rcases List.mem_cons.mp h with e | e
    · subst e
      exact List.Sublist.refl _
    · exact (scansL_sub o cl _ _ p e).trans List.filter_sublist

/-- The scanned list of the search is the list of the processed vertices, the last first. -/
theorem searchL_scans {ι : Type} (o : Oracle ι) : ∀ (clock fr un re : List ι),
    (searchL o clock fr un re).1 = ((scansL o clock fr un).map Prod.snd).reverse ++ re
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: cl, u :: fr, un, re => by
    have ih := searchL_scans o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u)) (u :: re)
    show (searchL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u)) (u :: re)).1 =
      (u :: (scansL o cl (un.filter (adjQ o u) ++ fr)
        (un.filter (nadjQ o u))).map Prod.snd).reverse ++ re
    rw [ih, List.reverse_cons, List.append_assoc] <;> rfl

section ScanRuns

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Function 2 on `xs` and `u`, with data: no scan, and one test of `u` per member of `xs`. -/
theorem split_runD (u : ι) : ∀ xs : List ι, ∃ (c : ℕ) (T : List (EvD ι n)),
    EvalD n o prog 2 (argsEnv [encL xs, Val.vtx u]) splitBody
      (Val.pair (encL (xs.filter (adjQ o u))) (encL (xs.filter (nadjQ o u)))) c T ∧
      T.filter (fun e => isScan e.erase) = [] ∧ T.filter (fun e => isTest e.erase) = testsOf u xs
  | [] => ⟨_, _, EvalD.caseNil rfl
      (EvalD.letA (w := Val.nil) rfl
        (EvalD.letA (w := Val.pair Val.nil Val.nil) rfl (EvalD.ret rfl))), rfl, rfl⟩
  | a :: t => by
    obtain ⟨c1, T1, h1, k1, k2⟩ := split_runD u t
    cases ha : o.adj u a with
    | true =>
      have e1 : (a :: t).filter (adjQ o u) = a :: t.filter (adjQ o u) :=
        List.filter_cons_of_pos (by simp [adjQ, ha])
      have e2 : (a :: t).filter (nadjQ o u) = t.filter (nadjQ o u) :=
        List.filter_cons_of_neg (by simp [nadjQ, ha])
      rw [e1, e2]
      refine ⟨_, _, EvalD.caseCons (a := Val.vtx a) (b := encL t) rfl
        (EvalD.letC (vals := [encL t, Val.vtx u]) rfl h1
          (EvalD.letA (w := encL (t.filter (adjQ o u))) rfl
            (EvalD.letA (w := encL (t.filter (nadjQ o u))) rfl
              (EvalD.letA (w := Val.bool (o.adj u a)) rfl
                (EvalD.ifT (congrArg Val.bool ha)
                  (EvalD.letA (w := encL (a :: t.filter (adjQ o u))) rfl
                    (EvalD.letA (w := Val.pair (encL (a :: t.filter (adjQ o u)))
                        (encL (t.filter (nadjQ o u)))) rfl
                      (EvalD.ret rfl)))))))), ?_, ?_⟩
      · simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
          atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, k1] <;> rfl
      · simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
          atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
          k2] <;> rfl
    | false =>
      have e1 : (a :: t).filter (adjQ o u) = t.filter (adjQ o u) :=
        List.filter_cons_of_neg (by simp [adjQ, ha])
      have e2 : (a :: t).filter (nadjQ o u) = a :: t.filter (nadjQ o u) :=
        List.filter_cons_of_pos (by simp [nadjQ, ha])
      rw [e1, e2]
      refine ⟨_, _, EvalD.caseCons (a := Val.vtx a) (b := encL t) rfl
        (EvalD.letC (vals := [encL t, Val.vtx u]) rfl h1
          (EvalD.letA (w := encL (t.filter (adjQ o u))) rfl
            (EvalD.letA (w := encL (t.filter (nadjQ o u))) rfl
              (EvalD.letA (w := Val.bool (o.adj u a)) rfl
                (EvalD.ifF (congrArg Val.bool ha)
                  (EvalD.letA (w := encL (a :: t.filter (nadjQ o u))) rfl
                    (EvalD.letA (w := Val.pair (encL (t.filter (adjQ o u)))
                        (encL (a :: t.filter (nadjQ o u)))) rfl
                      (EvalD.ret rfl)))))))), ?_, ?_⟩
      · simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
          atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, k1] <;> rfl
      · simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
          atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
          k2] <;> rfl

/-- Function 3 with data: its scans are the calls of function 2 of `scansL`, in order, and its
tests are those of these scans. -/
theorem search_runD : ∀ (clock fr un re : List ι), ∃ (c : ℕ) (T : List (EvD ι n)),
    EvalD n o prog 3 (argsEnv [encL clock, encL fr, encL un, encL re]) searchBody
      (encL (searchL o clock fr un re).1) c T ∧
      T.filter (fun e => isScan e.erase) = (scansL o clock fr un).map scanCall ∧
      T.filter (fun e => isTest e.erase) =
        (scansL o clock fr un).flatMap (fun p => testsOf p.2 p.1)
  | [], fr, un, re => ⟨_, _, EvalD.caseNil rfl (EvalD.ret rfl), rfl, rfl⟩
  | k :: cl, [], un, re => ⟨_, _, EvalD.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (EvalD.caseNil rfl (EvalD.ret rfl)), rfl, rfl⟩
  | k :: cl, v :: ft, un, re => by
    obtain ⟨cs, Ts, hs, ks1, ks2⟩ := split_runD n o v un
    obtain ⟨ca, ha, _⟩ := app_spec n o (un.filter (adjQ o v)) ft
    obtain ⟨Ta, hta, za⟩ := runIn self0_closed ha 0 rfl rfl
    obtain ⟨cr, Tr, hr, kr1, kr2⟩ := search_runD cl (un.filter (adjQ o v) ++ ft)
      (un.filter (nadjQ o v)) (v :: re)
    have a1 := filt_none (scan_not (p := pIs 0) rfl) Ta za
    have a2 := filt_none (test_not (p := pIs 0) rfl) Ta za
    refine ⟨_, _, EvalD.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (EvalD.caseCons (a := Val.vtx v) (b := encL ft) rfl
        (EvalD.letC (vals := [encL un, Val.vtx v]) rfl hs
          (EvalD.letA (w := encL (un.filter (adjQ o v))) rfl
            (EvalD.letA (w := encL (un.filter (nadjQ o v))) rfl
              (EvalD.letC (vals := [encL (un.filter (adjQ o v)), encL ft]) rfl hta
                (EvalD.letA (w := encL (v :: re)) rfl
                  (EvalD.letC (vals := [encL cl, encL (un.filter (adjQ o v) ++ ft),
                      encL (un.filter (nadjQ o v)), encL (v :: re)]) rfl hr
                    (EvalD.ret rfl)))))))), ?_, ?_⟩
    · simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
        atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
        ks1, a1, kr1] <;> rfl
    · simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
        atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
        ks2, a2, kr2] <;> rfl

/-- Function 6 on `S`, `x`, `r` with data: `E` is the exterior list, the search starts from its
members adjacent to `r`; the scans are those of the search, and the tests are those of the
split of `E` by `r` followed by those of the scans. -/
theorem union_runD (S : List ι) (x r : ι) : ∃ (w : Val ι n) (c : ℕ) (T : List (EvD ι n))
    (E res : List ι),
    EvalD n o prog 6 (argsEnv [encL S, Val.vtx x, Val.vtx r]) unionBody w c T ∧
    E = S.filter (extQ o x) ∧
    res = (searchL o E (E.filter (adjQ o r)) (E.filter (nadjQ o r)) []).1 ∧
    w = encL (E.filter (memQ o res)) ∧
    T.filter (fun e => isScan e.erase) =
      (scansL o E (E.filter (adjQ o r)) (E.filter (nadjQ o r))).map scanCall ∧
    T.filter (fun e => isTest e.erase) = testsOf r E ++
      (scansL o E (E.filter (adjQ o r)) (E.filter (nadjQ o r))).flatMap
        (fun p => testsOf p.2 p.1) := by
  obtain ⟨c1, h1, _⟩ := ext_spec n o x S
  obtain ⟨T1, t1, z1⟩ := runIn self1_closed h1 1 rfl rfl
  obtain ⟨c2, T2, t2, k21, k22⟩ := split_runD n o r (S.filter (extQ o x))
  obtain ⟨c3, T3, t3, k31, k32⟩ := search_runD n o (S.filter (extQ o x))
    ((S.filter (extQ o x)).filter (adjQ o r)) ((S.filter (extQ o x)).filter (nadjQ o r)) []
  obtain ⟨c4, h4, _⟩ := keep_spec n o (searchL o (S.filter (extQ o x))
    ((S.filter (extQ o x)).filter (adjQ o r)) ((S.filter (extQ o x)).filter (nadjQ o r)) []).1
    (S.filter (extQ o x))
  obtain ⟨T4, t4, z4⟩ := runIn keep_closed h4 5 rfl rfl
  have a1 := filt_none (scan_not (p := pIs 1) rfl) T1 z1
  have b1 := filt_none (test_not (p := pIs 1) rfl) T1 z1
  have a4 := filt_none (scan_not (p := pKeep) rfl) T4 z4
  have b4 := filt_none (test_not (p := pKeep) rfl) T4 z4
  refine ⟨_, _, _, S.filter (extQ o x), _, EvalD.letC (vals := [encL S, Val.vtx x]) rfl t1
    (EvalD.letC (vals := [encL (S.filter (extQ o x)), Val.vtx r]) rfl t2
      (EvalD.letA (w := encL ((S.filter (extQ o x)).filter (adjQ o r))) rfl
        (EvalD.letA (w := encL ((S.filter (extQ o x)).filter (nadjQ o r))) rfl
          (EvalD.letA (w := Val.nil) rfl
            (EvalD.letC (vals := [encL (S.filter (extQ o x)),
                encL ((S.filter (extQ o x)).filter (adjQ o r)),
                encL ((S.filter (extQ o x)).filter (nadjQ o r)), encL []]) rfl t3
              (EvalD.letC (vals := [encL (S.filter (extQ o x)),
                  encL (searchL o (S.filter (extQ o x)) ((S.filter (extQ o x)).filter (adjQ o r))
                    ((S.filter (extQ o x)).filter (nadjQ o r)) []).1]) rfl t4
                (EvalD.ret rfl))))))), rfl, rfl, rfl, ?_, ?_⟩
  · simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
      atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
      a1, k21, k31, a4] <;> rfl
  · simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
      atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
      b1, k22, k32, b4] <;> rfl

end ScanRuns

section ScanGraph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The scans of the search from the members of `E` adjacent to `r`: the processed vertices are
distinct, they are the scanned vertices, these lie in `E`, there are at most `|E|` scans, and the
candidates of each scan form a sublist of `E`. -/
theorem scan_facts (E : List V) (r : V) (ndE : E.Nodup) :
    ((scansL (oracleOf G) E (E.filter (adjQ (oracleOf G) r))
        (E.filter (nadjQ (oracleOf G) r))).map Prod.snd).Nodup ∧
    (∀ u, u ∈ (scansL (oracleOf G) E (E.filter (adjQ (oracleOf G) r))
        (E.filter (nadjQ (oracleOf G) r))).map Prod.snd ↔
      u ∈ (searchL (oracleOf G) E (E.filter (adjQ (oracleOf G) r))
        (E.filter (nadjQ (oracleOf G) r)) []).1) ∧
    (∀ u, u ∈ (searchL (oracleOf G) E (E.filter (adjQ (oracleOf G) r))
        (E.filter (nadjQ (oracleOf G) r)) []).1 → u ∈ E) ∧
    (scansL (oracleOf G) E (E.filter (adjQ (oracleOf G) r))
        (E.filter (nadjQ (oracleOf G) r))).length ≤ E.length ∧
    ∀ p, p ∈ scansL (oracleOf G) E (E.filter (adjQ (oracleOf G) r))
        (E.filter (nadjQ (oracleOf G) r)) → p.1.Sublist E := by
  have hres := searchL_scans (oracleOf G) E (E.filter (adjQ (oracleOf G) r))
    (E.filter (nadjQ (oracleOf G) r)) []
  rw [List.append_nil] at hres
  refine ⟨?_, ?_, ?_, scansL_length (oracleOf G) _ _ _, ?_⟩
  · have nd : (searchL (oracleOf G) E (E.filter (adjQ (oracleOf G) r))
        (E.filter (nadjQ (oracleOf G) r)) []).1.Nodup := by
      apply List.nodup_iff_count_le_one.mpr
      intro w
      have j := searchL_count G w E (E.filter (adjQ (oracleOf G) r))
        (E.filter (nadjQ (oracleOf G) r)) []
      have j2 := count_split G r w E
      have j3 := List.nodup_iff_count_le_one.mp ndE w
      rw [List.count_nil] at j
      omega
    rw [hres] at nd
    exact List.nodup_reverse.mp nd
  · intro u
    rw [hres, List.mem_reverse]
  · intro u hu
    rcases searchL_mem (oracleOf G) _ _ _ _ u hu with h | h | h
    · exact List.mem_of_mem_filter h
    · exact List.mem_of_mem_filter h
    · exact absurd h List.not_mem_nil
  · intro p hp
    exact (scansL_sub (oracleOf G) _ _ _ p hp).trans List.filter_sublist

end ScanGraph

/-! ## The running minimum of the search for a balanced separator (paper.tex 1819-1820) -/

/-- `scanL f b l`: `b`, then the results of folding `f` over the longer and longer prefixes. -/
def scanL {α β : Type} (f : β → α → β) : β → List α → List β
  | b, [] => [b]
  | b, a :: l => b :: scanL f (f b a) l

/-- `seqL f g l b`: the lists `g a b'` for the members `a` of `l` in order, where `b'` is `b`
folded by `f` over the members before `a`. -/
def seqL {α β γ : Type} (f : β → α → β) (g : α → β → List γ) : List α → β → List γ
  | [], _ => []
  | a :: l, b => g a b ++ seqL f g l (f b a)

theorem scanL_length {α β : Type} (f : β → α → β) :
    ∀ (b : β) (l : List α), (scanL f b l).length = l.length + 1
  | _, [] => rfl
  | b, a :: l => by
    show (scanL f (f b a) l).length + 1 = l.length + 1 + 1
    rw [scanL_length f (f b a) l]

theorem scanL_getD {α β : Type} (f : β → α → β) (d : β) :
    ∀ (l : List α) (b : β) (i : ℕ), i ≤ l.length → (scanL f b l).getD i d = (l.take i).foldl f b
  | [], b, i, h => by
    have e : i = 0 := Nat.le_zero.mp h
    subst e
    rfl
  | _ :: _, _, 0, _ => rfl
  | a :: l, b, i + 1, h => by
    rw [show scanL f b (a :: l) = b :: scanL f (f b a) l from rfl, List.getD_cons_succ,
      scanL_getD f d l (f b a) i (Nat.le_of_succ_le_succ h)] <;> rfl

theorem seqL_append {α β γ : Type} (f : β → α → β) (g : α → β → List γ) :
    ∀ (A C : List α) (b : β), seqL f g (A ++ C) b = seqL f g A b ++ seqL f g C (A.foldl f b)
  | [], _, _ => rfl
  | a :: A, C, b => by
    show g a b ++ seqL f g (A ++ C) (f b a) =
      (g a b ++ seqL f g A (f b a)) ++ seqL f g C (A.foldl f (f b a))
    rw [seqL_append f g A C (f b a), List.append_assoc]

theorem seqL_zip {α β γ : Type} (f : β → α → β) (g : α → β → List γ) :
    ∀ (l : List α) (b : β), seqL f g l b = (l.zip (scanL f b l)).flatMap (fun p => g p.1 p.2)
  | [], _ => rfl
  | a :: l, b => by
    show g a b ++ seqL f g l (f b a) =
      ((a :: l).zip (b :: scanL f (f b a) l)).flatMap (fun p => g p.1 p.2)
    rw [seqL_zip f g l (f b a), List.zip_cons_cons, List.flatMap_cons] <;> rfl

/-- The comparison made by function 34 for the choice `ch` when the best union so far is `b`:
none unless `b` holds a union `m` and the union of `ch` passes the test of Eq. (3); then the
call of function 31 on the union of `ch` and `m`. -/
def cmpEvs {ι : Type} {n : ℕ} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit)
    (ch : List (List ι)) : Option (List ι) → List (EvD ι n)
  | none => []
  | some m => bif passQ o J B (J.filter (unionQ o ch)) kcl1 then
      [EvD.call 34 31 [encL (J.filter (unionQ o ch)), encL m]] else []

/-- The counted events of one choice `ch` with the best union `b` so far: the call of function
34 by function 33 with its arguments, then the comparison. -/
def candEvs {ι : Type} {n : ℕ} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit)
    (ch : List (List ι)) (b : Option (List ι)) : List (EvD ι n) :=
  EvD.call 33 34 [encLL ch, encL J, encL B, encU kcl1, encO b] :: cmpEvs o J B kcl1 ch b

/-- A call of function 34 by function 33 or of function 31 by function 34. -/
def isCand (E : Ev) : Bool := E == Ev.call 33 34 || E == Ev.call 34 31

theorem cand_not {p : ℕ → Bool} (h33 : p 33 = false) (h34 : p 34 = false) :
    ∀ E, isCand E = true → p E.caller = false := by
  intro E hE
  have h : (E == Ev.call 33 34 || E == Ev.call 34 31) = true := hE
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  rcases h with e | e <;> subst e
  · exact h33
  · exact h34

theorem cmpEvs_neg {ι : Type} {n : ℕ} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit)
    (ch : List (List ι)) (b : Option (List ι))
    (h : passQ o J B (J.filter (unionQ o ch)) kcl1 = false) :
    cmpEvs (n := n) o J B kcl1 ch b = [] := by
  cases b with
  | none => rfl
  | some m =>
    show (bif passQ o J B (J.filter (unionQ o ch)) kcl1 then
      [EvD.call 34 31 [encL (J.filter (unionQ o ch)), encL m]] else []) = []
    rw [h] <;> rfl

theorem cmpEvs_pos {ι : Type} {n : ℕ} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit)
    (ch : List (List ι)) (m : List ι) (h : passQ o J B (J.filter (unionQ o ch)) kcl1 = true) :
    cmpEvs (n := n) o J B kcl1 ch (some m) =
      [EvD.call 34 31 [encL (J.filter (unionQ o ch)), encL m]] := by
  show (bif passQ o J B (J.filter (unionQ o ch)) kcl1 then
    [EvD.call 34 31 [encL (J.filter (unionQ o ch)), encL m]] else []) = _
  rw [h] <;> rfl

theorem evQ_some {ι : Type} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit)
    (s : List (List ι)) (m : List ι) : ∃ m', evQ o J B kcl1 s (some m) = some m' := by
  show ∃ m', (bif passQ o J B (J.filter (unionQ o s)) kcl1 then
    (bif lexR o m (J.filter (unionQ o s)) then some (J.filter (unionQ o s)) else some m)
    else some m) = some m'
  cases passQ o J B (J.filter (unionQ o s)) kcl1 <;>
    cases lexR o m (J.filter (unionQ o s)) <;> exact ⟨_, rfl⟩

theorem cand_cnt {ι : Type} {n : ℕ} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit)
    (s : List (List ι)) (b : Option (List ι)) :
    cnt (Ev.call 34 31) ((candEvs (n := n) o J B kcl1 s b).map EvD.erase) =
      bif b.isSome && passQ o J B (J.filter (unionQ o s)) kcl1 then 1 else 0 := by
  cases b with
  | none => rfl
  | some m =>
    cases hp : passQ o J B (J.filter (unionQ o s)) kcl1 with
    | false =>
      show cnt (Ev.call 34 31) ((EvD.call 33 34 [encLL s, encL J, encL B, encU kcl1,
        encO (some m)] :: cmpEvs (n := n) o J B kcl1 s (some m)).map EvD.erase) = 0
      rw [cmpEvs_neg o J B kcl1 s (some m) hp] <;> rfl
    | true =>
      show cnt (Ev.call 34 31) ((EvD.call 33 34 [encLL s, encL J, encL B, encU kcl1,
        encO (some m)] :: cmpEvs (n := n) o J B kcl1 s (some m)).map EvD.erase) = 1
      rw [cmpEvs_pos o J B kcl1 s m hp] <;> rfl

/-- The number of comparisons over a sequence of choices: the number of passing choices, less
one when no best union exists at the start. -/
theorem seq_cnt {ι : Type} {n : ℕ} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit) :
    ∀ (sels : List (List (List ι))) (b : Option (List ι)),
      cnt (Ev.call 34 31) ((seqL (fun b s => evQ o J B kcl1 s b) (candEvs (n := n) o J B kcl1)
        sels b).map EvD.erase) =
        (sels.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length -
          (bif b.isSome then 0 else 1)
  | [], b => by cases b <;> rfl
  | s :: rest, b => by
    have ih := seq_cnt (n := n) o J B kcl1 rest (evQ o J B kcl1 s b)
    have hc := cand_cnt (n := n) o J B kcl1 s b
    have e1 : seqL (fun b s => evQ o J B kcl1 s b) (candEvs (n := n) o J B kcl1) (s :: rest) b =
        candEvs o J B kcl1 s b ++ seqL (fun b s => evQ o J B kcl1 s b) (candEvs o J B kcl1) rest
          (evQ o J B kcl1 s b) := rfl
    rw [e1, List.map_append, cnt_append, hc, ih]
    cases hp : passQ o J B (J.filter (unionQ o s)) kcl1 with
    | false =>
      have ev : evQ o J B kcl1 s b = b := by
        unfold evQ
        rw [hp] <;> rfl
      rw [ev, List.filter_cons_of_neg (by simp [hp])]
      cases b with
      | none =>
        show 0 + ((rest.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length - 1) =
          (rest.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length - 1
        omega
      | some m =>
        show 0 + ((rest.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length - 0) =
          (rest.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length - 0
        omega
    | true =>
      rw [List.filter_cons_of_pos (by simp [hp]), List.length_cons]
      cases b with
      | none =>
        have ev : evQ o J B kcl1 s none = some (J.filter (unionQ o s)) := by
          unfold evQ
          rw [hp] <;> rfl
        rw [ev]
        show 0 + ((rest.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length - 0) =
          (rest.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length + 1 - 1
        omega
      | some m =>
        obtain ⟨m', hm⟩ := evQ_some o J B kcl1 s m
        rw [hm]
        show 1 + ((rest.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length - 0) =
          (rest.filter (fun s => passQ o J B (J.filter (unionQ o s)) kcl1)).length + 1 - 0
        omega

/-- A fold of the candidate function is the fold of `stepMin` over the unions. -/
theorem fold_conv {ι : Type} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit)
    (l : List (List (List ι))) (b : Option (List ι)) :
    l.foldl (fun b s => evQ o J B kcl1 s b) b =
      (l.map (fun s => J.filter (unionQ o s))).foldl
        (stepMin (fun Z => passQ o J B Z kcl1) (lexR o)) b := by
  rw [List.foldl_map]
  congr 1
  funext b s
  exact evQ_step o J B kcl1 s b

section CandRuns

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Function 34 with data: its counted events are the comparison of `cmpEvs`. -/
theorem cand_runD (J B : List ι) (q k : ℕ) (ch : List (List ι)) (best : Option (List ι))
    (hk : ∀ C ∈ ch, C.length ≤ k) : ∃ (c : ℕ) (T : List (EvD ι n)),
    EvalD n o prog 34
      (argsEnv [encLL ch, encL J, encL B, encU (List.replicate (q + 1) ()), encO best])
      evalCandBody (encO (evQ o J B (List.replicate (q + 1) ()) ch best)) c T ∧
    T.filter (fun e => isCand e.erase) = cmpEvs o J B (List.replicate (q + 1) ()) ch best := by
  obtain ⟨cu, hu, _⟩ := unionOf_spec n o ch k hk J
  obtain ⟨cp, hp, _⟩ := passes_spec n o J B (J.filter (unionQ o ch)) q (q + 1) (Nat.le_refl _)
  obtain ⟨Tu, tu, zu⟩ := runIn below31_closed hu 30 rfl rfl
  have fu := filt_none (cand_not (p := pBelow 31) rfl rfl) Tu zu
  cases hpass : passQ o J B (J.filter (unionQ o ch)) (List.replicate (q + 1) ()) with
  | false =>
    rw [hpass] at hp
    obtain ⟨Tp, tp, zp⟩ := runIn below31_closed hp 28 rfl rfl
    have fp := filt_none (cand_not (p := pBelow 31) rfl rfl) Tp zp
    have e : evQ o J B (List.replicate (q + 1) ()) ch best = best := by
      unfold evQ
      rw [hpass] <;> rfl
    rw [e, cmpEvs_neg o J B _ ch best hpass]
    refine ⟨_, _, EvalD.letC (vals := [encL J, encLL ch]) rfl tu
      (EvalD.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
          encU (List.replicate (q + 1) ())]) rfl tp (EvalD.ifF rfl (EvalD.ret rfl))), ?_⟩
    simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
      atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, fu, fp] <;> rfl
  | true =>
    rw [hpass] at hp
    obtain ⟨Tp, tp, zp⟩ := runIn below31_closed hp 28 rfl rfl
    have fp := filt_none (cand_not (p := pBelow 31) rfl rfl) Tp zp
    cases best with
    | none =>
      have e : evQ o J B (List.replicate (q + 1) ()) ch none =
          some (J.filter (unionQ o ch)) := by
        unfold evQ
        rw [hpass] <;> rfl
      rw [e]
      refine ⟨_, _, EvalD.letC (vals := [encL J, encLL ch]) rfl tu
        (EvalD.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
            encU (List.replicate (q + 1) ())]) rfl tp
          (EvalD.ifT rfl
            (EvalD.caseNil rfl
              (EvalD.letA (w := Val.nil) rfl
                (EvalD.letA (w := encO (some (J.filter (unionQ o ch)))) rfl
                  (EvalD.ret rfl)))))), ?_⟩
      simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
        atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
        fu, fp] <;> rfl
    | some Zb =>
      obtain ⟨cl, hl, _⟩ := lexLt_spec n o Zb (J.filter (unionQ o ch))
      rw [cmpEvs_pos o J B _ ch Zb hpass]
      cases hlex : lexR o Zb (J.filter (unionQ o ch)) with
      | true =>
        have e : evQ o J B (List.replicate (q + 1) ()) ch (some Zb) =
            some (J.filter (unionQ o ch)) := by
          unfold evQ
          rw [hpass]
          show (bif lexR o Zb (J.filter (unionQ o ch)) then some (J.filter (unionQ o ch))
            else some Zb) = _
          rw [hlex] <;> rfl
        rw [e]
        rw [hlex] at hl
        obtain ⟨Tl, tl, zl⟩ := runIn self31_closed hl 31 rfl rfl
        have fl := filt_none (cand_not (p := pIs 31) rfl rfl) Tl zl
        refine ⟨_, _, EvalD.letC (vals := [encL J, encLL ch]) rfl tu
          (EvalD.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
              encU (List.replicate (q + 1) ())]) rfl tp
            (EvalD.ifT rfl
              (EvalD.caseCons (a := encL Zb) (b := Val.nil) rfl
                (EvalD.letC (vals := [encL (J.filter (unionQ o ch)), encL Zb]) rfl tl
                  (EvalD.ifT rfl
                    (EvalD.letA (w := Val.nil) rfl
                      (EvalD.letA (w := encO (some (J.filter (unionQ o ch)))) rfl
                        (EvalD.ret rfl)))))))), ?_⟩
        simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
          atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
          fu, fp, fl] <;> rfl
      | false =>
        have e : evQ o J B (List.replicate (q + 1) ()) ch (some Zb) = some Zb := by
          unfold evQ
          rw [hpass]
          show (bif lexR o Zb (J.filter (unionQ o ch)) then some (J.filter (unionQ o ch))
            else some Zb) = _
          rw [hlex] <;> rfl
        rw [e]
        rw [hlex] at hl
        obtain ⟨Tl, tl, zl⟩ := runIn self31_closed hl 31 rfl rfl
        have fl := filt_none (cand_not (p := pIs 31) rfl rfl) Tl zl
        refine ⟨_, _, EvalD.letC (vals := [encL J, encLL ch]) rfl tu
          (EvalD.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
              encU (List.replicate (q + 1) ())]) rfl tp
            (EvalD.ifT rfl
              (EvalD.caseCons (a := encL Zb) (b := Val.nil) rfl
                (EvalD.letC (vals := [encL (J.filter (unionQ o ch)), encL Zb]) rfl tl
                  (EvalD.ifF rfl (EvalD.ret rfl)))))), ?_⟩
        simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
          atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
          fu, fp, fl] <;> rfl

/-- Function 33 with data: its counted events are `candEvs` of its complete choices in the order
of the enumeration, each with the best union before it. -/
theorem enum_runD (J B : List ι) (q k : ℕ) :
    ∀ (cl : List Unit) (F ch : List (List ι)) (best : Option (List ι)),
      (∀ C ∈ ch, C.length ≤ k) → (∀ C ∈ F, C.length ≤ k) → ∃ (c : ℕ) (T : List (EvD ι n)),
        EvalD n o prog 33
          (argsEnv [encU cl, encLL F, encLL ch, encL J, encL B,
            encU (List.replicate (q + 1) ()), encO best])
          enumSubBody (encO (enumL (evQ o J B (List.replicate (q + 1) ())) cl F ch best)) c T ∧
        T.filter (fun e => isCand e.erase) =
          seqL (fun b s => evQ o J B (List.replicate (q + 1) ()) s b)
            (candEvs o J B (List.replicate (q + 1) ())) (selsL cl F ch) best
  | [], F, ch, best, hk, _ => by
    obtain ⟨ce, Te, he, fe⟩ := cand_runD n o J B q k ch best hk
    rw [enumL_nil, selsL_nil]
    refine ⟨_, _, EvalD.caseNil rfl
      (EvalD.letC (vals := [encLL ch, encL J, encL B, encU (List.replicate (q + 1) ()),
        encO best]) rfl he (EvalD.ret rfl)), ?_⟩
    simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
      atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
      seqL, candEvs, fe] <;> rfl
  | u :: cl, [], ch, best, _, _ =>
    ⟨_, _, EvalD.caseCons (a := Val.nil) (b := encU cl) rfl (EvalD.caseNil rfl (EvalD.ret rfl)),
      rfl⟩
  | u :: cl, C :: Ft, ch, best, hk, hF => by
    obtain ⟨c1, T1, h1, f1⟩ := enum_runD J B q k cl Ft (C :: ch) best
      (fun D hD => by
        rcases List.mem_cons.mp hD with e | e
        · rw [e]
          exact hF C List.mem_cons_self
        · exact hk D e)
      (fun D hD => hF D (List.mem_cons_of_mem _ hD))
    obtain ⟨c2, T2, h2, f2⟩ := enum_runD J B q k (u :: cl) Ft ch
      (enumL (evQ o J B (List.replicate (q + 1) ())) cl Ft (C :: ch) best)
      hk (fun D hD => hF D (List.mem_cons_of_mem _ hD))
    rw [enumL_fold] at f2
    refine ⟨_, _, EvalD.caseCons (a := Val.nil) (b := encU cl) rfl
      (EvalD.caseCons (a := encL C) (b := encLL Ft) rfl
        (EvalD.letA (w := encLL (C :: ch)) rfl
          (EvalD.letC (vals := [encU cl, encLL Ft, encLL (C :: ch), encL J, encL B,
              encU (List.replicate (q + 1) ()), encO best]) rfl h1
            (EvalD.letC (vals := [encU (u :: cl), encLL Ft, encLL ch, encL J, encL B,
                encU (List.replicate (q + 1) ()),
                encO (enumL (evQ o J B (List.replicate (q + 1) ())) cl Ft (C :: ch) best)])
              rfl h2 (EvalD.ret rfl))))), ?_⟩
    rw [show selsL (u :: cl) (C :: Ft) ch = selsL cl Ft (C :: ch) ++ selsL (u :: cl) Ft ch from
      rfl, seqL_append]
    simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp,
      atomEvD, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, f1, f2] <;> rfl

/-- Function 35 with data: its counted events are those of the enumeration from no best union. -/
theorem sep_runD (J B : List ι) : ∃ (c : ℕ) (T : List (EvD ι n)),
    EvalD n o prog 35 (argsEnv [encL J, encL B]) sepSearchBody (encO (sepL o J B)) c T ∧
      T.filter (fun e => isCand e.erase) =
        seqL (fun b s => evQ o J B (List.replicate (10074 + 1) ()) s b)
          (candEvs o J B (List.replicate (10074 + 1) ()))
          (selsL (minU (List.replicate 10074 ()) (famL o J)) (famL o J) []) none := by
  obtain ⟨cf, hf, _⟩ := fam_spec n o J
  have hu1 := units_spec n o prog 10074
  have hu2 := units_spec n o prog (10074 + 1)
  obtain ⟨cm, hm, _⟩ := minClock_spec n o (List.replicate 10074 ()) (famL o J)
  obtain ⟨ce, Te, he, fe⟩ := enum_runD n o J B 10074 J.length
    (minU (List.replicate 10074 ()) (famL o J)) (famL o J) [] none
    (fun C hC => absurd hC List.not_mem_nil) (famL_mem_len o J)
  obtain ⟨Tf, tf, zf⟩ := runIn below31_closed hf 19 rfl rfl
  obtain ⟨Ta, ta, za⟩ := runIn below31_closed hu1 24 rfl (only_units _ _)
  obtain ⟨Tb, tb, zb⟩ := runIn below31_closed hu2 25 rfl (only_units _ _)
  obtain ⟨Tm, tm, zm⟩ := runIn self32_closed hm 32 rfl rfl
  have a1 := filt_none (cand_not (p := pBelow 31) rfl rfl) Tf zf
  have a2 := filt_none (cand_not (p := pBelow 31) rfl rfl) Ta za
  have a3 := filt_none (cand_not (p := pBelow 31) rfl rfl) Tb zb
  have a4 := filt_none (cand_not (p := pIs 32) rfl rfl) Tm zm
  refine ⟨_, _, EvalD.letC (vals := [encL J]) rfl tf
    (EvalD.letC (vals := []) rfl ta
      (EvalD.letC (vals := []) rfl tb
        (EvalD.letC (vals := [encU (List.replicate 10074 ()), encLL (famL o J)]) rfl tm
          (EvalD.letA (w := Val.nil) rfl
            (EvalD.letC (vals := [encU (minU (List.replicate 10074 ()) (famL o J)),
                encLL (famL o J), encLL [], encL J, encL B,
                encU (List.replicate (10074 + 1) ()), encO none]) rfl he
              (EvalD.ret rfl)))))), ?_⟩
  simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, erase_call, erase_adj, erase_cmp, atomEvD,
    ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, a1, a2, a3, a4, fe] <;> rfl

end CandRuns

section CandGraph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The complete choices of the search of function 35 for `J`, in the order of the enumeration:
the subfamilies of `min(K, |C(J)|)` members of `C(J)` (paper.tex 955; `FamFacts.cands`). -/
def candChoices (J : Finset V) : List (List (List V)) :=
  selsL (minU (List.replicate paperK ()) (famL (oracleOf G) (sortSet J)))
    (famL (oracleOf G) (sortSet J)) []

/-- The union of a choice, listed in the fixed order. -/
def candUnion (J : Finset V) (s : List (List V)) : List V :=
  (sortSet J).filter (unionQ (oracleOf G) s)

/-- The test of Eq. (3) by function 28 on the union of a choice. -/
def candPass (J : Finset V) (Bl : List V) (s : List (List V)) : Bool :=
  passQ (oracleOf G) (sortSet J) Bl (candUnion G J s) (List.replicate (paperK + 1) ())

end CandGraph

/-! ## The rounds of the ordering procedure (paper.tex 1766) -/

/-- The events of the rounds of the ordering procedure: a search (function 302 calls function 35)
and an append (function 306 calls function 305). -/
def isRound (E : Ev) : Bool := E == Ev.call 302 35 || E == Ev.call 306 305

/-- Words over a search `s` and an append `a`: `Rounds true` is `(s? a)* s?`, and `Rounds false`
is `(s? a)*`. -/
inductive Rounds : Bool → List Ev → Prop
  | nil (b : Bool) : Rounds b []
  | last : Rounds true [Ev.call 302 35]
  | app {b : Bool} {t : List Ev} (h : Rounds b t) : Rounds b (Ev.call 306 305 :: t)
  | srch {b : Bool} {t : List Ev} (h : Rounds b t) :
      Rounds b (Ev.call 302 35 :: Ev.call 306 305 :: t)

theorem isRound_eq {E : Ev} (h : isRound E = true) :
    E = Ev.call 302 35 ∨ E = Ev.call 306 305 := by
  have h' : (E == Ev.call 302 35 || E == Ev.call 306 305) = true := h
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h'
  exact h'

theorem callsOnly_mono {p q : ℕ → Bool} (hpq : ∀ f, p f = true → q f = true) :
    ∀ e : Expr, Expr.callsOnly p e = true → Expr.callsOnly q e = true
  | .ret _, _ => rfl
  | .letA _ _ b, h => callsOnly_mono hpq b h
  | .letC _ f _ b, h => by
    have h2 : (p f && Expr.callsOnly p b) = true := h
    rw [Bool.and_eq_true] at h2
    show (q f && Expr.callsOnly q b) = true
    rw [Bool.and_eq_true]
    exact ⟨hpq f h2.1, callsOnly_mono hpq b h2.2⟩
  | .ifE _ t e, h => by
    have h2 : (Expr.callsOnly p t && Expr.callsOnly p e) = true := h
    rw [Bool.and_eq_true] at h2
    show (Expr.callsOnly q t && Expr.callsOnly q e) = true
    rw [Bool.and_eq_true]
    exact ⟨callsOnly_mono hpq t h2.1, callsOnly_mono hpq e h2.2⟩
  | .caseL _ a _ _ b, h => by
    have h2 : (Expr.callsOnly p a && Expr.callsOnly p b) = true := h
    rw [Bool.and_eq_true] at h2
    show (Expr.callsOnly q a && Expr.callsOnly q b) = true
    rw [Bool.and_eq_true]
    exact ⟨callsOnly_mono hpq a h2.1, callsOnly_mono hpq b h2.2⟩

/-- The functions of `pLow` and function 302. -/
def pLow2 (f : ℕ) : Bool := pLow f || f == 302

theorem low2_closed : ∀ f, pLow2 f = true → Expr.callsOnly pLow2 (prog f) = true := by
  intro f hf
  have h2 : (pLow f || f == 302) = true := hf
  rw [Bool.or_eq_true] at h2
  rcases h2 with h | h
  · exact callsOnly_mono (fun g hg => by simp [pLow2, hg]) _ (low_closed f h)
  · have e : f = 302 := eq_of_beq h
    subst e
    rfl

theorem cnt_filt (s : Ev → Bool) (e : Ev) (he : s e = true) :
    ∀ l : List Ev, cnt e (l.filter s) = cnt e l
  | [] => rfl
  | x :: l => by
    by_cases hx : s x = true
    · rw [List.filter_cons_of_pos hx, cnt_cons, cnt_cons, cnt_filt s e he l]
    · rw [List.filter_cons_of_neg hx, cnt_cons, cnt_filt s e he l]
      have hne : x ≠ e := fun h => hx (by rw [h]; exact he)
      rw [if_neg hne, Nat.zero_add]

theorem single_of_all {a : Ev} : ∀ l : List Ev, (∀ x ∈ l, x = a) → cnt a l = 1 → l = [a]
  | [], _, h => by
    rw [cnt_nil] at h
    exact absurd h Nat.zero_ne_one
  | [x], hx, _ => by rw [hx x List.mem_cons_self]
  | x :: y :: l, hx, h => by
    rw [hx x List.mem_cons_self, hx y (List.mem_cons_of_mem _ List.mem_cons_self), cnt_cons_self,
      cnt_cons_self] at h
    omega

section RoundRuns

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- A run of a function of `pLow` has no round event. -/
theorem low_filt {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ} (h : Eval n o prog ρ e v c)
    (f : ℕ) (hf : pLow f = true) (he : Expr.callsOnly pLow e = true) :
    ∃ tr, EvalT n o prog f ρ e v c tr ∧ tr.filter isRound = [] := by
  obtain ⟨tr, ht⟩ := Eval.toEvalT h f
  have z := EvalT.callers (p := pLow) low_closed ht hf he
  refine ⟨tr, ht, List.filter_eq_nil_iff.mpr ?_⟩
  intro x hx hr
  have zx := z x hx
  rcases isRound_eq hr with e1 | e1 <;> rw [e1] at zx <;> exact absurd zx (by decide)

/-- Function 302: exactly one round event, its search. -/
theorem block_rounds (U D : List ι) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 302 (argsEnv [encL U, encL D]) blockBody (encO (blockL o U D)) c tr ∧
      tr.filter isRound = [Ev.call 302 35] := by
  obtain ⟨c, tr, h, k1, _⟩ := block_trace n o U D
  have z := EvalT.callers (p := pLow2) low2_closed h rfl rfl
  refine ⟨c, tr, h, single_of_all _ ?_ ?_⟩
  · intro x hx
    obtain ⟨hm, hr⟩ := List.mem_filter.mp hx
    rcases isRound_eq hr with e1 | e1
    · exact e1
    · have zx := z x hm
      rw [e1] at zx
      exact absurd zx (by decide)
  · rw [cnt_filt isRound (Ev.call 302 35) rfl tr]
    exact k1

/-- Function 305: the round events of its call of function 306. -/
theorem adv_rounds (cl U C T : List ι) (v : ι) (rest : List (List ι × List ι))
    {c5 : ℕ} {t5 : List Ev}
    (h5 : EvalT n o prog 306 (argsEnv [encL cl, encL U, encQ (nextQ o C T v rest)]) orderBody
      (encO (orderL o cl U (nextQ o C T v rest))) c5 t5) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 305 (argsEnv [encL cl, encL U, encL C, encL T, Val.vtx v, encQ rest]) advBody
      (encO ((orderL o cl U (nextQ o C T v rest)).map (List.cons v))) c tr ∧
      tr.filter isRound = t5.filter isRound := by
  obtain ⟨c1, e1, _⟩ := keepNot_spec n o [v] C
  obtain ⟨c2, e2, _⟩ := comps_spec n o (C.filter (nmemQ o [v])).length
    (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])) (Nat.le_refl _)
  obtain ⟨c3, e3, _⟩ := sortEach_spec n o (C.filter (nmemQ o [v]))
    (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))
  obtain ⟨c4, e4, _⟩ := pairAll_spec n o T rest (sortEachL o (C.filter (nmemQ o [v]))
    (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v]))))
  obtain ⟨t1, h1, x1⟩ := low_filt n o e1 26 rfl rfl
  obtain ⟨t2, h2, x2⟩ := low_filt n o e2 21 rfl rfl
  obtain ⟨t3, h3, x3⟩ := low_filt n o e3 303 rfl rfl
  obtain ⟨t4, h4, x4⟩ := low_filt n o e4 304 rfl rfl
  cases hr : orderL o cl U (nextQ o C T v rest) with
  | none =>
    rw [hr] at h5
    exact ⟨_, _, EvalT.letA (w := Val.nil) rfl
      (EvalT.letA (w := encL [v]) rfl
        (EvalT.letC (vals := [encL C, encL [v]]) rfl h1
          (EvalT.letC (vals := [encL (C.filter (nmemQ o [v])),
              encL (C.filter (nmemQ o [v]))]) rfl h2
            (EvalT.letC (vals := [encL (C.filter (nmemQ o [v])),
                encLL (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))]) rfl h3
              (EvalT.letC (vals := [encLL (sortEachL o (C.filter (nmemQ o [v]))
                  (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))),
                  encL T, encQ rest]) rfl h4
                (EvalT.letC (vals := [encL cl, encL U, encQ (nextQ o C T v rest)]) rfl h5
                  (EvalT.caseNil rfl (EvalT.ret rfl)))))))),
      by simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, atomEv,
        ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
        x1, x2, x3, x4] <;> rfl⟩
  | some out =>
    rw [hr] at h5
    exact ⟨_, _, EvalT.letA (w := Val.nil) rfl
      (EvalT.letA (w := encL [v]) rfl
        (EvalT.letC (vals := [encL C, encL [v]]) rfl h1
          (EvalT.letC (vals := [encL (C.filter (nmemQ o [v])),
              encL (C.filter (nmemQ o [v]))]) rfl h2
            (EvalT.letC (vals := [encL (C.filter (nmemQ o [v])),
                encLL (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))]) rfl h3
              (EvalT.letC (vals := [encLL (sortEachL o (C.filter (nmemQ o [v]))
                  (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))),
                  encL T, encQ rest]) rfl h4
                (EvalT.letC (vals := [encL cl, encL U, encQ (nextQ o C T v rest)]) rfl h5
                  (EvalT.caseCons (a := encL out) (b := Val.nil) rfl
                    (EvalT.letA (w := encL (v :: out)) rfl
                      (EvalT.letA (w := encO (some (v :: out))) rfl (EvalT.ret rfl)))))))))),
      by simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, atomEv,
        ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
        x1, x2, x3, x4] <;> rfl⟩

/-- Function 306: its round events form a word of `Rounds true`, and of `Rounds false` when it
returns an ordering. -/
theorem order_rounds : ∀ (clock U : List ι) (q : List (List ι × List ι)),
    ∃ (c : ℕ) (tr : List Ev),
      EvalT n o prog 306 (argsEnv [encL clock, encL U, encQ q]) orderBody
        (encO (orderL o clock U q)) c tr ∧
      Rounds true (tr.filter isRound) ∧
      ∀ ord, orderL o clock U q = some ord → Rounds false (tr.filter isRound)
  | [], U, [] =>
    ⟨_, _, EvalT.caseNil rfl (EvalT.letA (w := Val.cons Val.nil Val.nil) rfl (EvalT.ret rfl)),
      Rounds.nil true, fun _ _ => Rounds.nil false⟩
  | k :: cl, U, [] =>
    ⟨_, _, EvalT.caseNil rfl (EvalT.letA (w := Val.cons Val.nil Val.nil) rfl (EvalT.ret rfl)),
      Rounds.nil true, fun _ _ => Rounds.nil false⟩
  | [], U, e :: rest =>
    ⟨_, _, EvalT.caseCons (a := Val.pair (encL e.1) (encL e.2)) (b := encQ rest) rfl
      (EvalT.caseNil rfl (EvalT.ret rfl)), Rounds.nil true, fun _ _ => Rounds.nil false⟩
  | k :: cl, U, (C, T) :: rest => by
    obtain ⟨c1, e1, _⟩ := keep_spec n o T C
    obtain ⟨t1, h1, x1⟩ := low_filt n o e1 5 rfl rfl
    cases hk : C.filter (memQ o T) with
    | cons v w =>
      rw [hk] at h1
      obtain ⟨c5, t5, h5, i1, i2⟩ := order_rounds cl U (nextQ o C T v rest)
      obtain ⟨c3, t3, h3, x3⟩ := adv_rounds n o cl U C T v rest h5
      rw [orderL_keep o k cl U C T rest hk]
      have key : ∃ (c : ℕ) (tr : List Ev),
          EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ ((C, T) :: rest)]) orderBody
            (encO ((orderL o cl U (nextQ o C T v rest)).map (List.cons v))) c tr ∧
          tr.filter isRound = Ev.call 306 305 :: t5.filter isRound :=
        ⟨_, _, EvalT.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
          (EvalT.caseCons (a := Val.vtx k) (b := encL cl) rfl
            (EvalT.letA (w := encL C) rfl
              (EvalT.letA (w := encL T) rfl
                (EvalT.letC (vals := [encL C, encL T]) rfl h1
                  (EvalT.caseCons (a := Val.vtx v) (b := encL w) rfl
                    (EvalT.letC (vals := [encL cl, encL U, encL C, encL T, Val.vtx v, encQ rest])
                      rfl h3 (EvalT.ret rfl))))))),
          by simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, atomEv,
            ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, x1, x3] <;> rfl⟩
      obtain ⟨c, tr, h, e⟩ := key
      refine ⟨c, tr, h, ?_, ?_⟩
      · rw [e]
        exact Rounds.app i1
      · intro ord hord
        obtain ⟨out, ho, _⟩ := map_cons_some hord
        rw [e]
        exact Rounds.app (i2 out ho)
    | nil =>
      rw [hk] at h1
      obtain ⟨c4, t4, h4, x4⟩ := block_rounds n o U C
      cases hb : blockL o U C with
      | none =>
        rw [hb] at h4
        rw [orderL_none o k cl U C T rest hk hb]
        have key : ∃ (c : ℕ) (tr : List Ev),
            EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ ((C, T) :: rest)])
              orderBody (encO none) c tr ∧ tr.filter isRound = [Ev.call 302 35] :=
          ⟨_, _, EvalT.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
            (EvalT.caseCons (a := Val.vtx k) (b := encL cl) rfl
              (EvalT.letA (w := encL C) rfl
                (EvalT.letA (w := encL T) rfl
                  (EvalT.letC (vals := [encL C, encL T]) rfl h1
                    (EvalT.caseNil rfl
                      (EvalT.letC (vals := [encL U, encL C]) rfl h4
                        (EvalT.caseNil rfl (EvalT.ret rfl)))))))),
            by simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, atomEv,
              ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, x1, x4] <;> rfl⟩
        obtain ⟨c, tr, h, e⟩ := key
        refine ⟨c, tr, h, ?_, ?_⟩
        · rw [e]
          exact Rounds.last
        · intro ord hord
          cases hord
      | some T' =>
        rw [hb] at h4
        obtain ⟨c6, e6, _⟩ := keep_spec n o T' C
        obtain ⟨t6, h6, x6⟩ := low_filt n o e6 5 rfl rfl
        cases hk2 : C.filter (memQ o T') with
        | nil =>
          rw [hk2] at h6
          rw [orderL_stuck o k cl U C T rest hk hb hk2]
          have key : ∃ (c : ℕ) (tr : List Ev),
              EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ ((C, T) :: rest)])
                orderBody (encO none) c tr ∧ tr.filter isRound = [Ev.call 302 35] :=
            ⟨_, _, EvalT.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
              (EvalT.caseCons (a := Val.vtx k) (b := encL cl) rfl
                (EvalT.letA (w := encL C) rfl
                  (EvalT.letA (w := encL T) rfl
                    (EvalT.letC (vals := [encL C, encL T]) rfl h1
                      (EvalT.caseNil rfl
                        (EvalT.letC (vals := [encL U, encL C]) rfl h4
                          (EvalT.caseCons (a := encL T') (b := Val.nil) rfl
                            (EvalT.letC (vals := [encL C, encL T']) rfl h6
                              (EvalT.caseNil rfl (EvalT.ret rfl)))))))))),
              by simp +decide only [List.filter_cons, List.filter_append, List.filter_nil,
                atomEv, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
                x1, x4, x6] <;> rfl⟩
          obtain ⟨c, tr, h, e⟩ := key
          refine ⟨c, tr, h, ?_, ?_⟩
          · rw [e]
            exact Rounds.last
          · intro ord hord
            cases hord
        | cons v w =>
          rw [hk2] at h6
          obtain ⟨c5, t5, h5, i1, i2⟩ := order_rounds cl U (nextQ o C T' v rest)
          obtain ⟨c3, t3, h3, x3⟩ := adv_rounds n o cl U C T' v rest h5
          rw [orderL_fresh o k cl U C T rest hk hb hk2]
          have key : ∃ (c : ℕ) (tr : List Ev),
              EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ ((C, T) :: rest)])
                orderBody
                (encO ((orderL o cl U (nextQ o C T' v rest)).map (List.cons v))) c tr ∧
              tr.filter isRound = Ev.call 302 35 :: Ev.call 306 305 :: t5.filter isRound :=
            ⟨_, _, EvalT.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
              (EvalT.caseCons (a := Val.vtx k) (b := encL cl) rfl
                (EvalT.letA (w := encL C) rfl
                  (EvalT.letA (w := encL T) rfl
                    (EvalT.letC (vals := [encL C, encL T]) rfl h1
                      (EvalT.caseNil rfl
                        (EvalT.letC (vals := [encL U, encL C]) rfl h4
                          (EvalT.caseCons (a := encL T') (b := Val.nil) rfl
                            (EvalT.letC (vals := [encL C, encL T']) rfl h6
                              (EvalT.caseCons (a := Val.vtx v) (b := encL w) rfl
                                (EvalT.letC (vals := [encL cl, encL U, encL C, encL T',
                                    Val.vtx v, encQ rest]) rfl h3 (EvalT.ret rfl))))))))))),
              by simp +decide only [List.filter_cons, List.filter_append, List.filter_nil,
                atomEv, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append,
                x1, x4, x6, x3] <;> rfl⟩
          obtain ⟨c, tr, h, e⟩ := key
          refine ⟨c, tr, h, ?_, ?_⟩
          · rw [e]
            exact Rounds.srch i1
          · intro ord hord
            obtain ⟨out, ho, _⟩ := map_cons_some hord
            rw [e]
            exact Rounds.srch (i2 out ho)

/-- Function 307: the round events of its call of function 306. -/
theorem proc_rounds (U : List ι) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 307 (argsEnv [encL U]) procBody (encO (procL o U)) c tr ∧
      Rounds true (tr.filter isRound) ∧
      ∀ ord, procL o U = some ord → Rounds false (tr.filter isRound) := by
  obtain ⟨c1, e1, _⟩ := comps_spec n o U.length U U (Nat.le_refl _)
  obtain ⟨c2, e2, _⟩ := sortEach_spec n o U (compsL o U U)
  obtain ⟨c3, e3, _⟩ := pairAll_spec n o [] [] (sortEachL o U (compsL o U U))
  obtain ⟨t1, h1, x1⟩ := low_filt n o e1 21 rfl rfl
  obtain ⟨t2, h2, x2⟩ := low_filt n o e2 303 rfl rfl
  obtain ⟨t3, h3, x3⟩ := low_filt n o e3 304 rfl rfl
  obtain ⟨c4, t4, h4, i1, i2⟩ := order_rounds n o U U
    (pairAllL (sortEachL o U (compsL o U U)) [] [])
  have key : ∃ (c : ℕ) (tr : List Ev),
      EvalT n o prog 307 (argsEnv [encL U]) procBody (encO (procL o U)) c tr ∧
      tr.filter isRound = t4.filter isRound :=
    ⟨_, _, EvalT.letC (vals := [encL U, encL U]) rfl h1
      (EvalT.letC (vals := [encL U, encLL (compsL o U U)]) rfl h2
        (EvalT.letA (w := Val.nil) rfl
          (EvalT.letC (vals := [encLL (sortEachL o U (compsL o U U)), encL [], encQ []]) rfl h3
            (EvalT.letC (vals := [encL U, encL U,
                encQ (pairAllL (sortEachL o U (compsL o U U)) [] [])]) rfl h4
              (EvalT.ret rfl))))),
      by simp +decide only [List.filter_cons, List.filter_append, List.filter_nil, atomEv,
        ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, x1, x2, x3] <;> rfl⟩
  obtain ⟨c, tr, h, e⟩ := key
  refine ⟨c, tr, h, ?_, ?_⟩
  · rw [e]
    exact i1
  · intro ord hord
    rw [e]
    exact i2 ord hord

end RoundRuns

end EHFPaper.CostCountB

/-! ## The statements -/

namespace EHFPaper.CostStatement

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang EHFPaper.CostCountB

/-- `RunD G f args v k T`: the run of function `f` of the program on `args` with the oracle of
`G` returns `v` in `k` steps, with the events `T` and their data. -/
abbrev RunD {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ) (args : List (Val V (Fintype.card V))) (v : Val V (Fintype.card V)) (k : ℕ)
    (T : List (EvD V (Fintype.card V))) : Prop :=
  EvalD (Fintype.card V) (oracleOf G) prog f (argsEnv args) (prog f) v k T

/-- paper.tex 1725-1729, support for 1749-1751 and 1819-1820: the runs with data (`EvalD`) are
the runs with events (`RunT`) with their data added: each erases to a run with events, each
run with events has one, and it is unique. All graphs, functions and arguments. -/
def dataEvents : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ) (args : List (Val V (Fintype.card V))) (v : Val V (Fintype.card V)) (k : ℕ),
    (∀ T, RunD G f args v k T → RunT G f args v k (T.map EvD.erase)) ∧
    (∀ tr, RunT G f args v k tr → ∃ T, RunD G f args v k T ∧ T.map EvD.erase = tr) ∧
    ∀ (T T' : List (EvD V (Fintype.card V))) (v' : Val V (Fintype.card V)) (k' : ℕ),
      RunD G f args v k T → RunD G f args v' k' T' → v = v' ∧ k = k' ∧ T = T'

/-- paper.tex 1749-1751: in every run of function 6 on `S` (fixed order), `x`, `r`, the scans of
the search, read from the events with data (calls of function 2 by function 3 with candidate
list `p.1` and vertex `p.2`), process distinct vertices, exactly those of `U(x,r)`, at most
`|S| ≤ n` of them, and make one adjacency test per candidate, each candidate list having at
most `|S|` distinct vertices of `S`; first the exterior list `E` is tested against `r`. All
graphs. Unlike paper.tex 850 and 1749-1751, which compute all components of `G - N[x]` and then
test which meet `N(r)`, function 6 makes one search started from all members of `E` adjacent to
`r`, so it scans only the vertices of `U(x,r)`; the set and the `O(n^2)` bound are the same. -/
def searchVertexScans : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x r : V) (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
    RunT G 6 [encL (sortSet S), Val.vtx x, Val.vtx r] v k tr →
    ∃ (T : List (EvD V (Fintype.card V))) (E : List V) (scans : List (List V × V)),
      RunD G 6 [encL (sortSet S), Val.vtx x, Val.vtx r] v k T ∧ T.map EvD.erase = tr ∧
      T.filter (fun e => isScan e.erase) = scans.map scanCall ∧
      T.filter (fun e => isTest e.erase) =
        testsOf r E ++ scans.flatMap (fun p => testsOf p.2 p.1) ∧
      (scans.map Prod.snd).Nodup ∧
      (∀ u, u ∈ scans.map Prod.snd ↔ u ∈ unionIn G S x r) ∧
      scans.length ≤ S.card ∧ S.card ≤ Fintype.card V ∧
      (∀ w, w ∈ E ↔ w ∈ S ∧ w ≠ x ∧ ¬ G.Adj x w) ∧ E.Sublist (sortSet S) ∧
      ∀ p, p ∈ scans → p.1.Sublist (sortSet S) ∧ p.1.length ≤ S.card

/-- paper.tex 1819-1820: in every run of function 35 on `J` (fixed order) and `Bl`, with the
choices `s_i` of `candChoices` in enumeration order and `bs_i` the best union before `s_i`, the
counted events with data are, for each `i`, the call of function 34 on `s_i` and `bs_i`, then a
comparison of the union of `s_i` with `m` exactly when it passes and `bs_i = some m`; `bs_i` is
the least earlier passing union (none if there is none); the result is the last `bs`; there are
`p - 1` comparisons for `p ≥ 1` passing choices (0 if `p = 0`); passing is Eq. (3). A
candidate is a choice of members of `C(J)`, so equal unions of different choices count
separately. All graphs. -/
def candidateMinimumInvariant : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (Bl : List V) (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
    RunT G 35 [encL (sortSet J), encL Bl] v k tr →
    ∃ (T : List (EvD V (Fintype.card V))) (bs : List (Option (List V))),
      RunD G 35 [encL (sortSet J), encL Bl] v k T ∧ T.map EvD.erase = tr ∧
      bs.length = (candChoices G J).length + 1 ∧
      T.filter (fun e => isCand e.erase) = ((candChoices G J).zip bs).flatMap (fun sb =>
        candEvs (oracleOf G) (sortSet J) Bl (List.replicate (paperK + 1) ()) sb.1 sb.2) ∧
      (∀ i, i ≤ (candChoices G J).length →
        (bs.getD i none = none ↔ ∀ s, s ∈ (candChoices G J).take i → candPass G J Bl s = false) ∧
        ∀ m, bs.getD i none = some m →
          (∃ s, s ∈ (candChoices G J).take i ∧ candUnion G J s = m ∧ candPass G J Bl s = true) ∧
          ∀ s, s ∈ (candChoices G J).take i → candPass G J Bl s = true →
            ¬ List.Lex (· < ·) (candUnion G J s) m) ∧
      v = encO (bs.getD (candChoices G J).length none) ∧
      cnt (Ev.call 34 31) tr = ((candChoices G J).filter (candPass G J Bl)).length - 1 ∧
      ∀ s, s ∈ candChoices G J →
        (candPass G J Bl s = true ↔
          IsBalancedSeparator G J Bl.toFinset (candUnion G J s).toFinset)

/-- paper.tex 1766: in every run of function 307 on `U` (fixed order), the subsequence of
searches (function 302 calls 35) and appends (function 306 calls 305) is a word of
`(search? append)* search?`, and of `(search? append)*` with `|ord|` appends when the run
returns the ordering `ord`. All graphs. -/
def searchCallsByRound : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
    RunT G 307 [encL (sortSet U)] v k tr →
      Rounds true (tr.filter isRound) ∧
      ∀ ord : List V, v = encO (some ord) →
        Rounds false (tr.filter isRound) ∧ cnt (Ev.call 306 305) tr = ord.length

/-- paper.tex 1725 with 975, 984, 1005-1007 and 1836: the uses of the component lists of function
21. paper.tex 1725 lists every set in the fixed order, but function 21 lists each component in
the reverse of the order in which its search scans the vertices, its start vertex last (for a
single edge on the input list `[u, w]` it returns `[[w, u]]`). For every run: (1) given a list
`rem` without repetition as both clock and input, function 21 returns the components of the
graph induced by `rem`, each list without a repeated vertex and ending with its first vertex in
`rem`; (2) applied to the output of function 21 on `sortSet R` (as clock and input), function
303 returns the components of `R` in least-label order, each in the fixed order (ordering
procedure, paper.tex 975 and 984); (3) if `ord` lists `U` without repetition and `v :: rest` is a
suffix of `ord`, function 202 on `sortSet U` and `v :: rest` returns `v`, `D_v` in the fixed
order and the children of `v` once each (in some order) within `75 (|U|+1)^2` steps; (4) if
`ord` lists `U` without repetition, function 204 on `ord` returns the roots once each (in some
order) within `41 (|U|+1)^2` steps (forest). The test of
Eq. (3) is covered by `fixedOrder`. All graphs. -/
def componentListsUse : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ (rem : List V) (w : Val V (Fintype.card V)) (k : ℕ), rem.Nodup →
      Run G compsBody [encL rem, encL rem] w k →
      ∃ comps : List (List V), w = encLL comps ∧
        (∀ Q : Finset V, Piece G rem.toFinset Q ↔ ∃ C, C ∈ comps ∧ C.toFinset = Q) ∧
        ∀ C, C ∈ comps → C.Nodup ∧
          ∃ (pre : List V) (u : V), C = pre ++ [u] ∧ ∀ y, y ∈ C → y ∈ laterSet rem u) ∧
    (∀ (R : Finset V) (w w' : Val V (Fintype.card V)) (k1 k2 : ℕ),
      Run G compsBody [encL (sortSet R), encL (sortSet R)] w k1 →
      Run G sortEachBody [encL (sortSet R), w] w' k2 →
        w' = encLL ((scanPieces G R).map sortSet)) ∧
    (∀ (U : Finset V) (ord pre rest : List V) (v : V) (w : Val V (Fintype.card V)) (k : ℕ),
      ord.Nodup → ord.toFinset = U → ord = pre ++ v :: rest →
      Run G nodeBody [encL (sortSet U), encL (v :: rest)] w k →
      ∃ kids : List V, w = encNode (v, sortSet (subtreeSet G ord v), kids) ∧ kids.Nodup ∧
        (∀ u, u ∈ kids ↔ u ∈ children G ord v) ∧ k ≤ 75 * (U.card + 1) ^ 2) ∧
    (∀ (U : Finset V) (ord : List V) (w : Val V (Fintype.card V)) (k : ℕ),
      ord.Nodup → ord.toFinset = U → Run G rootsBody [encL ord] w k →
      ∃ rs : List V, w = encL rs ∧ rs.Nodup ∧ (∀ u, u ∈ rs ↔ u ∈ roots G U ord) ∧
        k ≤ 41 * (U.card + 1) ^ 2)

end EHFPaper.CostStatement

/-! ## The proofs -/

namespace EHFPaper.CostCountB

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang

/-- paper.tex 1725-1729. -/
theorem dataEvents_holds : CostStatement.dataEvents := by
  intro V _ _ G _ f args v k
  exact ⟨fun T h => h.toEvalT, fun tr h => liftD h, fun T T' v' k' h h' => h.det h'⟩

/-- paper.tex 1749-1751. -/
theorem searchVertexScans_holds : CostStatement.searchVertexScans := by
  intro V _ _ G _ S x r v k tr hrun
  obtain ⟨w0, c0, T0, E, res, h0, hE, hres, ew, f1, f2⟩ :=
    union_runD (Fintype.card V) (oracleOf G) (sortSet S) x r
  obtain ⟨ev, ek, et⟩ := h0.toEvalT.det hrun
  obtain ⟨c1, h1, _⟩ := union_spec G (Fintype.card V) S x r
  have keep : E.filter (memQ (oracleOf G) res) = sortSet (unionIn G S x r) :=
    encL_inj _ _ (ew.symm.trans (h0.toEvalT.toEval.det h1).1)
  have lenS : (sortSet S).length = S.card := Finset.length_sort (· ≤ ·)
  have subE : E.Sublist (sortSet S) := by
    rw [hE]
    exact List.filter_sublist
  have ndE : E.Nodup := (Finset.sort_nodup S (· ≤ ·)).sublist subE
  obtain ⟨p1, p2, p3, p4, p5⟩ := scan_facts G E r ndE
  rw [← hres] at p2 p3
  subst ev
  subst ek
  refine ⟨T0, E, _, h0, et, f1, f2, p1, ?_, ?_, Finset.card_le_univ S, ?_, subE, ?_⟩
  · intro u
    rw [p2 u]
    constructor
    · intro hu
      have hk : u ∈ E.filter (memQ (oracleOf G) res) :=
        List.mem_filter.mpr ⟨p3 u hu, by rw [memQ_oracle G]; exact decide_eq_true hu⟩
      rw [keep] at hk
      exact (Finset.mem_sort (· ≤ ·)).mp hk
    · intro hu
      have hk : u ∈ E.filter (memQ (oracleOf G) res) := by
        rw [keep]
        exact (Finset.mem_sort (· ≤ ·)).mpr hu
      have hm := (List.mem_filter.mp hk).2
      rw [memQ_oracle G] at hm
      exact of_decide_eq_true hm
  · exact p4.trans (subE.length_le.trans (le_of_eq lenS))
  · intro w
    rw [hE, List.mem_filter, extQ_oracle G, decide_eq_true_iff]
    show w ∈ S.sort (· ≤ ·) ∧ _ ↔ _
    rw [Finset.mem_sort]
  · intro p hp
    have sp := (p5 p hp).trans subE
    exact ⟨sp, sp.length_le.trans (le_of_eq lenS)⟩

/-- paper.tex 1819-1820. -/
theorem candidateMinimumInvariant_holds : CostStatement.candidateMinimumInvariant := by
  intro V _ _ G _ J Bl v k tr hrun
  obtain ⟨c0, T0, h0, f0⟩ := sep_runD (Fintype.card V) (oracleOf G) (sortSet J) Bl
  obtain ⟨ev, ek, et⟩ := h0.toEvalT.det hrun
  have mc := @minimumComparisons_holds V _ _ G _ J Bl
  subst ev
  subst ek
  have hsel : candChoices G J = selsL (minU (List.replicate 10074 ())
      (famL (oracleOf G) (sortSet J))) (famL (oracleOf G) (sortSet J)) [] := rfl
  refine ⟨T0, scanL (fun b s => evQ (oracleOf G) (sortSet J) Bl (List.replicate (10074 + 1) ()) s b)
      none (selsL (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J)))
        (famL (oracleOf G) (sortSet J)) []),
    h0, et, by rw [hsel, scanL_length], ?_, ?_, ?_, ?_, mc.1⟩
  · rw [f0, seqL_zip, hsel] <;> rfl
  · intro i hi
    rw [hsel] at hi
    rw [scanL_getD _ none _ none i hi, fold_conv]
    obtain ⟨fA, fB⟩ := foldMin
      (fun Z => passQ (oracleOf G) (sortSet J) Bl Z (List.replicate (10074 + 1) ()))
      (lexR (oracleOf G)) (fun x y : List V => LexLt x y) (fun zb z => lexR_oracle G zb z)
      lexLt_irr lexLt_trans lexLt_tri
      (((selsL (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J)))
        (famL (oracleOf G) (sortSet J)) []).take i).map
          (fun s => (sortSet J).filter (unionQ (oracleOf G) s))) none
    refine ⟨?_, ?_⟩
    · rw [fA]
      constructor
      · rintro ⟨_, h⟩ s hs
        exact h _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      · intro h
        refine ⟨rfl, fun z hz => ?_⟩
        obtain ⟨s, hs, e⟩ := List.mem_map.mp hz
        subst e
        exact h s hs
    · intro m hm
      obtain ⟨b1, b2, _⟩ := fB m hm
      rcases b1 with b1 | ⟨b1, b3⟩
      · cases b1
      · obtain ⟨s, hs, e⟩ := List.mem_map.mp b1
        subst e
        exact ⟨⟨s, hs, rfl, b3⟩, fun s' hs' hp => b2 _ (List.mem_map.mpr ⟨s', hs', rfl⟩) hp⟩
  · have e1 := scanL_getD
      (fun b s => evQ (oracleOf G) (sortSet J) Bl (List.replicate (10074 + 1) ()) s b) none
      (selsL (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J)))
        (famL (oracleOf G) (sortSet J)) []) none _ (Nat.le_refl _)
    rw [List.take_length, ← enumL_fold] at e1
    exact congrArg encO e1.symm
  · rw [← et, ← cntD_filt isCand (Ev.call 34 31) rfl T0, f0]
    exact seq_cnt (oracleOf G) (sortSet J) Bl _ _ none

/-- paper.tex 1766. -/
theorem searchCallsByRound_holds : CostStatement.searchCallsByRound := by
  intro V _ _ G _ U v k tr hrun
  obtain ⟨c0, tr0, h0, r1, r2⟩ := proc_rounds (Fintype.card V) (oracleOf G) (sortSet U)
  have sc := searchCalls_holds G U v k tr hrun
  obtain ⟨ev, _, et⟩ := h0.det hrun
  subst et
  refine ⟨r1, fun ord hv => ⟨?_, (sc.2.2.2 ord hv).1⟩⟩
  rw [hv] at ev
  cases hp : procL (oracleOf G) (sortSet U) with
  | none =>
    rw [hp] at ev
    have ev' : (Val.nil : Val V (Fintype.card V)) = Val.cons (encL ord) Val.nil := ev
    cases ev'
  | some out => exact r2 out hp

/-- paper.tex 1725, 975, 984, 1005-1007, 1836. -/
theorem componentListsUse_holds : CostStatement.componentListsUse := by
  intro V _ _ G _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rem w k nd hrun
    obtain ⟨c0, h0, _⟩ := comps_spec (Fintype.card V) (oracleOf G) rem.length rem rem
      (Nat.le_refl _)
    refine ⟨compsL (oracleOf G) rem rem, ((Eval.det h0 hrun).1).symm,
      comps_pieces G rem rem nd (Nat.le_refl _), ?_⟩
    intro C hC
    obtain ⟨u, pre, e, later⟩ :=
      compsL_heads (oracleOf G) nd rem rem (List.Sublist.refl rem) C hC
    exact ⟨comps_nodup G rem rem nd C hC, pre, u, e, later⟩
  · intro R w w' k1 k2 h1 h2
    obtain ⟨c1, e1, _⟩ := comps_spec (Fintype.card V) (oracleOf G) (sortSet R).length
      (sortSet R) (sortSet R) (Nat.le_refl _)
    have ew := (Eval.det e1 h1).1
    subst ew
    obtain ⟨c2, e2, _⟩ := sortEach_spec (Fintype.card V) (oracleOf G) (sortSet R)
      (compsL (oracleOf G) (sortSet R) (sortSet R))
    rw [← (Eval.det e2 h2).1, sortEach_oracle G R]
  · intro U ord pre rest v w k nd hU e hrun
    have lenO : ord.length = U.card := by
      rw [← hU, List.toFinset_card_of_nodup nd]
    have lenU : (sortSet U).length = U.card := Finset.length_sort (· ≤ ·)
    have hs : rest.length + 1 ≤ U.card := by
      rw [← lenO, e, List.length_append, List.length_cons]
      omega
    obtain ⟨c, h, b⟩ := node_spec (n := Fintype.card V) (o := oracleOf G) prog_hasForest U.card
      (sortSet U) v rest (le_of_eq lenU) hs
    obtain ⟨e1, e2⟩ := Eval.det h hrun
    obtain ⟨d1, d2, d3⟩ := node_math G nd hU e
    refine ⟨kidsL (oracleOf G) v rest, ?_, d2, d3, ?_⟩
    · rw [← e1]
      show encNode (v, (sortSet U).filter (memQ (oracleOf G) (reL (oracleOf G) v rest)),
        kidsL (oracleOf G) v rest) = _
      rw [d1]
    · rw [← e2]
      exact b
  · intro U ord w k nd hU hrun
    obtain ⟨rs, c, h, r1, r2, r3⟩ := roots_cost G (Fintype.card V) nd hU
    obtain ⟨e1, e2⟩ := Eval.det h hrun
    subst e1
    subst e2
    exact ⟨rs, rfl, r1, r2, r3⟩

end EHFPaper.CostCountB
