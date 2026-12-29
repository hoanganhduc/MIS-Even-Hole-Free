import Statements.CostTabPropsB
import Statements.CostTabD

/-!
# Operation count of sec:time: proofs of `CostTabPropsB`

General facts: the run of a call found by `SubRun` and its events, which come right after the
event of the call, at the position that `SubRun` gives, in the events of the evaluation; every
call event at every position is found by `SubRun` at that position; `EvalA` agrees with
`EvalT`. Then the searches of function 213 (inversion of `SubRun` along its body), the
comparisons of one run of function 16, the lookups for each child in the runs of functions 217,
218 and 219 (inversion of `EvalA`), and the two statements `generationComparisons` and
`secondPassSearchesPerChild`.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

namespace EHFPaper.Lang.CostTabE

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang

/-! ## Calls found inside an evaluation -/

section SubRunFacts

variable {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog} {c f : ℕ} {vs : List (Val ι n)}
  {w : Val ι n} {k : ℕ} {tr : List Ev}

theorem subRun_run {g : ℕ} {ρ : Env ι n} {e : Expr} {pre : List Ev}
    (h : SubRun n o P c f vs w k tr g ρ e pre) : EvalT n o P f (argsEnv vs) (P f) w k tr := by
  induction h with
  | here _ _ _ hrun => exact hrun
  | inCall _ _ ih => exact ih
  | inBody _ _ _ ih => exact ih
  | letA _ _ ih => exact ih
  | ifT _ _ ih => exact ih
  | ifF _ _ ih => exact ih
  | caseNil _ _ ih => exact ih
  | caseCons _ _ ih => exact ih

theorem subRun_caller {p : ℕ → Bool}
    (closed : ∀ f, p f = true → Expr.callsOnly p (P f) = true)
    {g : ℕ} {ρ : Env ι n} {e : Expr} {pre : List Ev} (h : SubRun n o P c f vs w k tr g ρ e pre) :
    p g = true → Expr.callsOnly p e = true → p c = true := by
  induction h with
  | here hg _ _ _ =>
    intro pg _
    rw [← hg]
    exact pg
  | @inCall g ρ x f' args body vals pre hargs h ih =>
    intro _ he
    have he2 : (p f' && Expr.callsOnly p body) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih he2.1 (closed f' he2.1)
  | @inBody g ρ x f' args body vals w' k' tr' pre hargs hc h ih =>
    intro pg he
    have he2 : (p f' && Expr.callsOnly p body) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih pg he2.2
  | @letA g ρ x a body w' pre ha h ih =>
    intro pg he
    exact ih pg he
  | @ifT g ρ x t e pre hx h ih =>
    intro pg he
    have he2 : (Expr.callsOnly p t && Expr.callsOnly p e) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih pg he2.1
  | @ifF g ρ x t e pre hx h ih =>
    intro pg he
    have he2 : (Expr.callsOnly p t && Expr.callsOnly p e) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih pg he2.2
  | @caseNil g ρ x hd tl nilCase consCase pre hx h ih =>
    intro pg he
    have he2 : (Expr.callsOnly p nilCase && Expr.callsOnly p consCase) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih pg he2.1
  | @caseCons g ρ x hd tl nilCase consCase a b pre hx h ih =>
    intro pg he
    have he2 : (Expr.callsOnly p nilCase && Expr.callsOnly p consCase) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih pg he2.2

/-- The events of a call found by `SubRun` at the position `pre` follow the event of the call,
as one block, and that event comes right after `pre` in the events of the evaluation. -/
theorem subRun_infix {g : ℕ} {ρ : Env ι n} {e : Expr} {pre : List Ev}
    (h : SubRun n o P c f vs w k tr g ρ e pre) :
    ∀ {v' : Val ι n} {c' : ℕ} {tr' : List Ev}, EvalT n o P g ρ e v' c' tr' →
      ∃ post, tr' = pre ++ Ev.call c f :: (tr ++ post) := by
  induction h with
  | @here g ρ x f' args body hg hf hargs hrun =>
    intro v' c' tr' hT
    cases hT with
    | @letC _ _ _ _ _ _ vals2 w2 _ c1 c2 tr1 tr2 hargs2 hc hb =>
      have e1 : vals2 = vs := hargs2.symm.trans hargs
      rw [e1, hf] at hc
      obtain ⟨_, _, e3⟩ := hrun.det hc
      exact ⟨tr2, by rw [hg, hf, e3, List.nil_append]⟩
  | @inCall g ρ x f' args body vals pre hargs h ih =>
    intro v' c' tr' hT
    cases hT with
    | @letC _ _ _ _ _ _ vals2 w2 _ c1 c2 tr1 tr2 hargs2 hc hb =>
      have e1 : vals2 = vals := hargs2.symm.trans hargs
      rw [e1] at hc
      obtain ⟨post, e2⟩ := ih hc
      refine ⟨post ++ tr2, ?_⟩
      rw [e2]
      simp
  | @inBody g ρ x f' args body vals w' k' tr'' pre hargs hc h ih =>
    intro v' c' tr' hT
    cases hT with
    | @letC _ _ _ _ _ _ vals2 w2 _ c1 c2 tr1 tr2 hargs2 hc2 hb =>
      have e1 : vals2 = vals := hargs2.symm.trans hargs
      rw [e1] at hc2
      obtain ⟨e2, _, e4⟩ := hc.det hc2
      rw [← e2] at hb
      obtain ⟨post, e3⟩ := ih hb
      refine ⟨post, ?_⟩
      rw [e3, e4]
      simp
  | @letA g ρ x a body w' pre ha h ih =>
    intro v' c' tr' hT
    cases hT with
    | @letA _ _ _ _ _ w2 _ c1 tr1 ha2 hb =>
      have e1 : w' = w2 := Option.some.inj (ha.symm.trans ha2)
      rw [← e1] at hb
      obtain ⟨post, e3⟩ := ih hb
      refine ⟨post, ?_⟩
      rw [e3]
      simp
  | @ifT g ρ x t e pre hx h ih =>
    intro v' c' tr' hT
    cases hT with
    | ifT hx2 ht => exact ih ht
    | ifF hx2 he => exact absurd (hx.symm.trans hx2) (by simp)
  | @ifF g ρ x t e pre hx h ih =>
    intro v' c' tr' hT
    cases hT with
    | ifT hx2 ht => exact absurd (hx.symm.trans hx2) (by simp)
    | ifF hx2 he => exact ih he
  | @caseNil g ρ x hd tl nilCase consCase pre hx h ih =>
    intro v' c' tr' hT
    cases hT with
    | caseNil hx2 hn => exact ih hn
    | caseCons hx2 hk => exact absurd (hx.symm.trans hx2) (by simp)
  | @caseCons g ρ x hd tl nilCase consCase a b pre hx h ih =>
    intro v' c' tr' hT
    cases hT with
    | caseNil hx2 hn => exact absurd (hx.symm.trans hx2) (by simp)
    | @caseCons _ _ _ _ _ _ _ a2 b2 _ _ _ hx2 hk =>
      have e := hx.symm.trans hx2
      injection e with e1 e2
      rw [← e1, ← e2] at hk
      exact ih hk

end SubRunFacts

/-! ## Events with the arguments of the invocations -/

section EvalAFacts

variable {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog}

theorem atomEvA_ev (g : ℕ) (cur : List (Val ι n)) (a : Atom) :
    (atomEvA g cur a).map EvA.ev = atomEv g a := by
  cases a <;> rfl

theorem atomEv_noCall (g : ℕ) (a : Atom) : ∀ ev, ev ∈ atomEv g a → ∀ g' f', ev ≠ Ev.call g' f' := by
  cases a <;> simp [atomEv]

/-- Forgetting the arguments of the invocations gives the run with events. -/
theorem evalA_erase {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n} {e : Expr} {v : Val ι n}
    {c : ℕ} {tr : List (EvA ι n)} (h : EvalA n o P g cur ρ e v c tr) :
    EvalT n o P g ρ e v c (tr.map EvA.ev) := by
  induction h with
  | ret h => exact EvalT.ret h
  | @letA g cur ρ x a body w v c tr ha hb ih =>
    rw [List.map_append, atomEvA_ev]
    exact EvalT.letA ha ih
  | letC hargs hc hb ih1 ih2 =>
    rw [List.map_cons, List.map_append]
    exact EvalT.letC hargs ih1 ih2
  | ifT hx _ ih => exact EvalT.ifT hx ih
  | ifF hx _ ih => exact EvalT.ifF hx ih
  | caseNil hx _ ih => exact EvalT.caseNil hx ih
  | caseCons hx _ ih => exact EvalT.caseCons hx ih

/-- Every run with events has a run with the arguments of the invocations, for any arguments
of the first invocation; forgetting them gives back the events. -/
theorem evalT_toEvalA {g : ℕ} {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev}
    (h : EvalT n o P g ρ e v c tr) :
    ∀ cur : List (Val ι n), ∃ trA, EvalA n o P g cur ρ e v c trA ∧ trA.map EvA.ev = tr := by
  induction h with
  | ret h => exact fun cur => ⟨[], EvalA.ret h, rfl⟩
  | @letA g ρ x a body w v c tr ha hb ih =>
    intro cur
    obtain ⟨t, ht, et⟩ := ih cur
    exact ⟨_, EvalA.letA ha ht, by rw [List.map_append, atomEvA_ev, et]⟩
  | @letC g ρ x f args body vals w v c1 c2 tr1 tr2 hargs hc hb ih1 ih2 =>
    intro cur
    obtain ⟨t1, h1, e1⟩ := ih1 vals
    obtain ⟨t2, h2, e2⟩ := ih2 cur
    exact ⟨_, EvalA.letC hargs h1 h2, by rw [List.map_cons, List.map_append, e1, e2] <;> rfl⟩
  | ifT hx _ ih =>
    intro cur
    obtain ⟨t, ht, et⟩ := ih cur
    exact ⟨t, EvalA.ifT hx ht, et⟩
  | ifF hx _ ih =>
    intro cur
    obtain ⟨t, ht, et⟩ := ih cur
    exact ⟨t, EvalA.ifF hx ht, et⟩
  | caseNil hx _ ih =>
    intro cur
    obtain ⟨t, ht, et⟩ := ih cur
    exact ⟨t, EvalA.caseNil hx ht, et⟩
  | caseCons hx _ ih =>
    intro cur
    obtain ⟨t, ht, et⟩ := ih cur
    exact ⟨t, EvalA.caseCons hx ht, et⟩

/-- In an expression without calls every event is an adjacency test or a comparison. -/
theorem noCall_evalT {g : ℕ} {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev}
    (h : EvalT n o P g ρ e v c tr) :
    Expr.callsOnly (fun _ => false) e = true → ∀ ev, ev ∈ tr → ∀ g' f', ev ≠ Ev.call g' f' := by
  induction h with
  | ret _ =>
    intro _ ev hev
    exact absurd hev List.not_mem_nil
  | @letA g ρ x a body w v c tr ha hb ih =>
    intro he ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact atomEv_noCall g a ev h1
    · exact ih he ev h2
  | @letC g ρ x f args body vals w v c1 c2 tr1 tr2 hargs hc hb ih1 ih2 =>
    intro he
    have h2 : (false && Expr.callsOnly (fun _ => false) body) = true := he
    exact absurd h2 (by simp)
  | @ifT g ρ x t e v c tr hx ht ih =>
    intro he
    have h2 : (Expr.callsOnly (fun _ => false) t && Expr.callsOnly (fun _ => false) e) = true :=
      he
    rw [Bool.and_eq_true] at h2
    exact ih h2.1
  | @ifF g ρ x t e v c tr hx hf ih =>
    intro he
    have h2 : (Expr.callsOnly (fun _ => false) t && Expr.callsOnly (fun _ => false) e) = true :=
      he
    rw [Bool.and_eq_true] at h2
    exact ih h2.2
  | @caseNil g ρ x h t nilCase consCase v c tr hx hn ih =>
    intro he
    have h2 : (Expr.callsOnly (fun _ => false) nilCase &&
        Expr.callsOnly (fun _ => false) consCase) = true := he
    rw [Bool.and_eq_true] at h2
    exact ih h2.1
  | @caseCons g ρ x h t nilCase consCase a b v c tr hx hk ih =>
    intro he
    have h2 : (Expr.callsOnly (fun _ => false) nilCase &&
        Expr.callsOnly (fun _ => false) consCase) = true := he
    rw [Bool.and_eq_true] at h2
    exact ih h2.2

/-- Every call event in the events of an evaluation, with the events `pre` before it, is the
call of a run found by `SubRun` at the position `pre`, whose events follow it. -/
theorem subRun_complete {g : ℕ} {ρ : Env ι n} {e : Expr} {v : Val ι n} {c0 : ℕ} {tr : List Ev}
    (h : EvalT n o P g ρ e v c0 tr) : ∀ (c f : ℕ) (pre post : List Ev),
    tr = pre ++ Ev.call c f :: post → ∃ (vs : List (Val ι n)) (w : Val ι n) (k : ℕ)
      (tr' post' : List Ev), SubRun n o P c f vs w k tr' g ρ e pre ∧ post = tr' ++ post' := by
  induction h with
  | ret _ =>
    intro c f pre post e
    exact absurd e (by simp)
  | @letA g ρ x a body w v c1 trb ha hb ih =>
    intro c f pre post e
    rcases List.append_eq_append_iff.mp e with ⟨a', h1, h2⟩ | ⟨b', h1, h2⟩
    · obtain ⟨vs, w', k, tr', post', hs, hp⟩ := ih c f a' post h2
      subst h1
      exact ⟨vs, w', k, tr', post', SubRun.letA ha hs, hp⟩
    · rcases List.cons_eq_append_iff.mp h2 with ⟨hb', h4⟩ | ⟨c'', h3, _⟩
      · obtain ⟨vs, w', k, tr', post', hs, hp⟩ :=
          ih c f [] post (h4.trans (List.nil_append _).symm)
        have ep : pre = atomEv g a ++ [] := by rw [List.append_nil, h1, hb', List.append_nil]
        subst ep
        exact ⟨vs, w', k, tr', post', SubRun.letA ha hs, hp⟩
      · have m : Ev.call c f ∈ atomEv g a := by
          rw [h1, h3]
          simp
        exact absurd rfl (atomEv_noCall g a _ m c f)
  | @letC g ρ x f0 args body vals w v c1 c2 tr1 tr2 hargs hc hb ih1 ih2 =>
    intro c f pre post e
    rcases List.cons_eq_append_iff.mp e with ⟨hpre, h2⟩ | ⟨a', hpre, h2⟩
    · injection h2 with h3 h4
      injection h3 with h5 h6
      subst h5
      subst h6
      subst hpre
      exact ⟨vals, w, c1, tr1, tr2, SubRun.here rfl rfl hargs hc, h4⟩
    · subst hpre
      rcases List.append_eq_append_iff.mp h2 with ⟨a'', h3, h4⟩ | ⟨b', h3, h4⟩
      · obtain ⟨vs, w', k, tr', post', hs, hp⟩ := ih2 c f a'' post h4
        subst h3
        exact ⟨vs, w', k, tr', post', SubRun.inBody hargs hc hs, hp⟩
      · rcases List.cons_eq_append_iff.mp h4 with ⟨hb', h6⟩ | ⟨c'', h5, h6⟩
        · obtain ⟨vs, w', k, tr', post', hs, hp⟩ :=
            ih2 c f [] post (h6.trans (List.nil_append _).symm)
          have ep : a' = tr1 ++ [] := by rw [h3, hb', List.append_nil, List.append_nil]
          subst ep
          exact ⟨vs, w', k, tr', post', SubRun.inBody hargs hc hs, hp⟩
        · rw [h5] at h3
          obtain ⟨vs, w', k, tr', post', hs, hp⟩ := ih1 c f a' c'' h3
          exact ⟨vs, w', k, tr', post' ++ tr2, SubRun.inCall hargs hs,
            by rw [h6, hp, List.append_assoc]⟩
  | ifT hx _ ih =>
    intro c f pre post e
    obtain ⟨vs, w', k, tr', post', hs, hp⟩ := ih c f pre post e
    exact ⟨vs, w', k, tr', post', SubRun.ifT hx hs, hp⟩
  | ifF hx _ ih =>
    intro c f pre post e
    obtain ⟨vs, w', k, tr', post', hs, hp⟩ := ih c f pre post e
    exact ⟨vs, w', k, tr', post', SubRun.ifF hx hs, hp⟩
  | caseNil hx _ ih =>
    intro c f pre post e
    obtain ⟨vs, w', k, tr', post', hs, hp⟩ := ih c f pre post e
    exact ⟨vs, w', k, tr', post', SubRun.caseNil hx hs, hp⟩
  | caseCons hx _ ih =>
    intro c f pre post e
    obtain ⟨vs, w', k, tr', post', hs, hp⟩ := ih c f pre post e
    exact ⟨vs, w', k, tr', post', SubRun.caseCons hx hs, hp⟩

/-- In an expression of function `g` whose calls go to a set closed under calls, every event is
made by `g` or by a function of the set. -/
theorem callers_or {p : ℕ → Bool} (closed : ∀ f, p f = true → Expr.callsOnly p (P f) = true)
    {g : ℕ} {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ} {tr : List Ev}
    (h : EvalT n o P g ρ e v c tr) :
    Expr.callsOnly p e = true → ∀ ev, ev ∈ tr → ev.caller = g ∨ p ev.caller = true := by
  induction h with
  | ret _ =>
    intro _ ev hev
    exact absurd hev List.not_mem_nil
  | @letA g ρ x a body w v c tr ha hb ih =>
    intro he ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact Or.inl (atomEv_caller g a ev h1)
    · exact ih he ev h2
  | @letC g ρ x f args body vals w v c1 c2 tr1 tr2 hargs hc hb ih1 ih2 =>
    intro he ev hev
    have he2 : (p f && Expr.callsOnly p body) = true := he
    rw [Bool.and_eq_true] at he2
    rcases List.mem_cons.mp hev with h0 | h0
    · rw [h0]
      exact Or.inl rfl
    · rcases List.mem_append.mp h0 with h1 | h2
      · exact Or.inr (EvalT.callers closed hc he2.1 (closed f he2.1) ev h1)
      · exact ih2 he2.2 ev h2
  | @ifT g ρ x t e v c tr hx ht ih =>
    intro he
    have he2 : (Expr.callsOnly p t && Expr.callsOnly p e) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih he2.1
  | @ifF g ρ x t e v c tr hx hf ih =>
    intro he
    have he2 : (Expr.callsOnly p t && Expr.callsOnly p e) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih he2.2
  | @caseNil g ρ x h t nilCase consCase v c tr hx hn ih =>
    intro he
    have he2 : (Expr.callsOnly p nilCase && Expr.callsOnly p consCase) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih he2.1
  | @caseCons g ρ x h t nilCase consCase a b v c tr hx hk ih =>
    intro he
    have he2 : (Expr.callsOnly p nilCase && Expr.callsOnly p consCase) = true := he
    rw [Bool.and_eq_true] at he2
    exact ih he2.2

/-! ### Counting the lookups -/

theorem lw_nil (q : Option ι → Bool) : lookupsWith q ([] : List (EvA ι n)) = 0 := rfl

theorem lw_append (q : Option ι → Bool) : ∀ l1 l2 : List (EvA ι n),
    lookupsWith q (l1 ++ l2) = lookupsWith q l1 + lookupsWith q l2
  | [], l2 => (Nat.zero_add _).symm
  | x :: l, l2 => by
    show (bif decide (x.ev = Ev.call 217 291) && q (firstKid x.inv) then 1 else 0) +
        lookupsWith q (l ++ l2) =
      (bif decide (x.ev = Ev.call 217 291) && q (firstKid x.inv) then 1 else 0) +
        lookupsWith q l + lookupsWith q l2
    rw [lw_append q l l2, Nat.add_assoc]

theorem lw_zero (q : Option ι → Bool) : ∀ l : List (EvA ι n),
    (∀ x, x ∈ l → x.ev ≠ Ev.call 217 291) → lookupsWith q l = 0
  | [], _ => rfl
  | x :: l, h => by
    show (bif decide (x.ev = Ev.call 217 291) && q (firstKid x.inv) then 1 else 0) +
        lookupsWith q l = 0
    rw [decide_eq_false (h x List.mem_cons_self), Bool.false_and, Bool.cond_false, Nat.zero_add]
    exact lw_zero q l (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem lw_call_ne (q : Option ι → Bool) (g f : ℕ) (hne : Ev.call g f ≠ Ev.call 217 291)
    {cur vals : List (Val ι n)} {l1 l2 : List (EvA ι n)} :
    lookupsWith q (EvA.mk (Ev.call g f) cur vals :: (l1 ++ l2)) =
      lookupsWith q l1 + lookupsWith q l2 := by
  show (bif decide (Ev.call g f = Ev.call 217 291) && q (firstKid cur) then 1 else 0) +
      lookupsWith q (l1 ++ l2) = _
  rw [decide_eq_false hne, Bool.false_and, Bool.cond_false, Nat.zero_add, lw_append]

theorem lw_call_look (q : Option ι → Bool) {cur vals : List (Val ι n)}
    {l1 l2 : List (EvA ι n)} :
    lookupsWith q (EvA.mk (Ev.call 217 291) cur vals :: (l1 ++ l2)) =
      (bif q (firstKid cur) then 1 else 0) + lookupsWith q l1 + lookupsWith q l2 := by
  show (bif decide (Ev.call 217 291 = Ev.call 217 291) && q (firstKid cur) then 1 else 0) +
      lookupsWith q (l1 ++ l2) = _
  rw [decide_eq_true (rfl : Ev.call 217 291 = Ev.call 217 291), Bool.true_and, lw_append,
    Nat.add_assoc]

theorem lw_atomEvA (q : Option ι → Bool) {g : ℕ} {cur : List (Val ι n)} {a : Atom} :
    lookupsWith q (atomEvA g cur a) = 0 := by
  apply lw_zero q
  intro x hx
  have hm : x.ev ∈ atomEv g a := by
    rw [← atomEvA_ev g cur a]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  exact atomEv_noCall g a x.ev hm 217 291

theorem lw_atom (q : Option ι → Bool) {g : ℕ} {cur : List (Val ι n)} {a : Atom}
    {l : List (EvA ι n)} : lookupsWith q (atomEvA g cur a ++ l) = lookupsWith q l := by
  rw [lw_append, lw_atomEvA, Nat.zero_add]

theorem lw_noCalls (q : Option ι → Bool) {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n}
    {e : Expr} {v : Val ι n} {c : ℕ} {tr : List (EvA ι n)} (h : EvalA n o P g cur ρ e v c tr)
    (he : Expr.callsOnly (fun _ => false) e = true) : lookupsWith q tr = 0 := by
  apply lw_zero q tr
  intro x hx ex
  have m : x.ev ∈ tr.map EvA.ev := List.mem_map.mpr ⟨x, hx, rfl⟩
  exact noCall_evalT (evalA_erase h) he x.ev m 217 291 ex

theorem lw_callers (q : Option ι → Bool) {p : ℕ → Bool}
    (closed : ∀ f, p f = true → Expr.callsOnly p (P f) = true) (p217 : p 217 = false)
    {g : ℕ} (hg : g ≠ 217) {cur : List (Val ι n)} {ρ : Env ι n} {e : Expr} {v : Val ι n}
    {c : ℕ} {tr : List (EvA ι n)} (h : EvalA n o P g cur ρ e v c tr)
    (he : Expr.callsOnly p e = true) : lookupsWith q tr = 0 := by
  have hc := callers_or closed (evalA_erase h) he
  apply lw_zero q tr
  intro x hx ex
  have m : x.ev ∈ tr.map EvA.ev := List.mem_map.mpr ⟨x, hx, rfl⟩
  rcases hc x.ev m with k | k
  · rw [ex] at k
    exact hg k.symm
  · rw [ex] at k
    have k2 : p 217 = true := k
    rw [p217] at k2
    exact Bool.false_ne_true k2

theorem lw_closed (q : Option ι → Bool) {p : ℕ → Bool}
    (closed : ∀ f, p f = true → Expr.callsOnly p (P f) = true) {f : ℕ} (pf : p f = true)
    (p217 : p 217 = false) {cur : List (Val ι n)} {ρ : Env ι n} {v : Val ι n} {c : ℕ}
    {tr : List (EvA ι n)} (h : EvalA n o P f cur ρ (P f) v c tr) : lookupsWith q tr = 0 := by
  have hf : f ≠ 217 := by
    intro e
    rw [e, p217] at pf
    exact Bool.false_ne_true pf
  exact lw_callers q closed p217 hf h (closed f pf)

theorem lw_true_cnt : ∀ tr : List (EvA ι n),
    lookupsWith (fun _ => true) tr = cnt (Ev.call 217 291) (tr.map EvA.ev)
  | [] => rfl
  | x :: l => by
    show (bif decide (x.ev = Ev.call 217 291) && true then 1 else 0) +
        lookupsWith (fun _ => true) l =
      (if x.ev = Ev.call 217 291 then 1 else 0) + cnt (Ev.call 217 291) (l.map EvA.ev)
    rw [lw_true_cnt l, Bool.and_true]
    by_cases h : x.ev = Ev.call 217 291
    · rw [decide_eq_true h, if_pos h, Bool.cond_true]
    · rw [decide_eq_false h, if_neg h, Bool.cond_false]

/-! ### Properties of every search in a table -/

/-- Every call of function 291 by function 217 in `tr` satisfies `Pr`. -/
def AllLook (Pr : EvA ι n → Prop) (tr : List (EvA ι n)) : Prop :=
  ∀ x, x ∈ tr → x.ev = Ev.call 217 291 → Pr x

theorem lw_pos {x : EvA ι n} (ex : x.ev = Ev.call 217 291) : ∀ tr : List (EvA ι n),
    x ∈ tr → 0 < lookupsWith (fun _ => true) tr
  | [], hx => absurd hx List.not_mem_nil
  | y :: l, hx => by
    show 0 < (bif decide (y.ev = Ev.call 217 291) && true then 1 else 0) +
      lookupsWith (fun _ => true) l
    rcases List.mem_cons.mp hx with h | h
    · rw [← h, decide_eq_true ex, Bool.and_true, Bool.cond_true]
      omega
    · have k := lw_pos ex l h
      omega

theorem al_zero {Pr : EvA ι n → Prop} {tr : List (EvA ι n)}
    (h : lookupsWith (fun _ => true) tr = 0) : AllLook Pr tr := by
  intro x hx ex
  have k := lw_pos ex tr hx
  omega

theorem al_nil (Pr : EvA ι n → Prop) : AllLook Pr [] := fun _ hx => absurd hx List.not_mem_nil

theorem al_mono {Pr Qr : EvA ι n → Prop} {tr : List (EvA ι n)} (a : AllLook Pr tr)
    (h : ∀ x, Pr x → Qr x) : AllLook Qr tr := fun x hx ex => h x (a x hx ex)

theorem al_append {Pr : EvA ι n → Prop} {l1 l2 : List (EvA ι n)} (a1 : AllLook Pr l1)
    (a2 : AllLook Pr l2) : AllLook Pr (l1 ++ l2) := by
  intro x hx ex
  rcases List.mem_append.mp hx with h | h
  · exact a1 x h ex
  · exact a2 x h ex

theorem al_atom {Pr : EvA ι n → Prop} {g : ℕ} {cur : List (Val ι n)} {a : Atom}
    {l : List (EvA ι n)} (al : AllLook Pr l) : AllLook Pr (atomEvA g cur a ++ l) :=
  al_append (al_zero (lw_atomEvA _)) al

theorem al_call_ne {Pr : EvA ι n → Prop} (g f : ℕ) (hne : Ev.call g f ≠ Ev.call 217 291)
    {cur vals : List (Val ι n)} {l1 l2 : List (EvA ι n)} (a1 : AllLook Pr l1)
    (a2 : AllLook Pr l2) : AllLook Pr (EvA.mk (Ev.call g f) cur vals :: (l1 ++ l2)) := by
  intro x hx ex
  rcases List.mem_cons.mp hx with h | h
  · rw [h] at ex
    exact absurd ex hne
  · exact al_append a1 a2 x h ex

theorem al_call_look {Pr : EvA ι n → Prop} {cur vals : List (Val ι n)} {l1 l2 : List (EvA ι n)}
    (hp : Pr (EvA.mk (Ev.call 217 291) cur vals)) (a1 : AllLook Pr l1) (a2 : AllLook Pr l2) :
    AllLook Pr (EvA.mk (Ev.call 217 291) cur vals :: (l1 ++ l2)) := by
  intro x hx ex
  rcases List.mem_cons.mp hx with h | h
  · rw [h]
    exact hp
  · exact al_append a1 a2 x h ex

end EvalAFacts

/-! ## Lists of children -/

section Kids

variable {ι : Type}

/-- The number of members `w` of `kids` with `q (some w)`. -/
def kidCount (q : Option ι → Bool) (kids : List ι) : ℕ := (kids.filter (fun w => q (some w))).length

theorem kidCount_cons (q : Option ι → Bool) (w : ι) (t : List ι) :
    kidCount q (w :: t) = (bif q (some w) then 1 else 0) + kidCount q t := by
  unfold kidCount
  cases h : q (some w) with
  | true =>
    have e : (w :: t).filter (fun w => q (some w)) = w :: t.filter (fun w => q (some w)) :=
      List.filter_cons_of_pos h
    rw [e, List.length_cons, Bool.cond_true] <;> omega
  | false =>
    have e : (w :: t).filter (fun w => q (some w)) = t.filter (fun w => q (some w)) :=
      List.filter_cons_of_neg (by simp [h])
    rw [e, Bool.cond_false] <;> omega

theorem kidCount_zero (q : Option ι → Bool) : ∀ l : List ι, (∀ w, w ∈ l → q (some w) = false) →
    kidCount q l = 0
  | [], _ => rfl
  | a :: t, h => by
    rw [kidCount_cons, h a List.mem_cons_self, Bool.cond_false,
      kidCount_zero q t (fun w hw => h w (List.mem_cons_of_mem _ hw))] <;> omega

theorem kidCount_one (q : Option ι → Bool) (u : ι) (hu : q (some u) = true)
    (hne : ∀ w, w ≠ u → q (some w) = false) : ∀ l : List ι, l.Nodup → u ∈ l →
    kidCount q l = 1
  | [], _, h => absurd h List.not_mem_nil
  | a :: t, nd, h => by
    obtain ⟨fresh, ndt⟩ := List.nodup_cons.mp nd
    rw [kidCount_cons]
    by_cases e : a = u
    · rw [e, hu, Bool.cond_true, kidCount_zero q t
        (fun w hw => hne w (fun e2 => fresh (by rw [e, ← e2]; exact hw)))] <;> omega
    · rw [hne a e, Bool.cond_false, Nat.zero_add]
      exact kidCount_one q u hu hne t ndt ((List.mem_cons.mp h).resolve_left (fun e2 => e e2.symm))

theorem kidCount_all (q : Option ι → Bool) (h : ∀ w, q (some w) = true) : ∀ l : List ι,
    kidCount q l = l.length
  | [] => rfl
  | a :: t => by
    rw [kidCount_cons, h a, Bool.cond_true, kidCount_all q h t, List.length_cons] <;> omega

theorem sum_twice (o : Oracle ι) (v : ι) : ∀ Ks : List (List ι),
    (Ks.map (fun K => bif memQ o K v then 1 else 2)).sum =
      Ks.length + (Ks.filter (fun K => !memQ o K v)).length
  | [] => rfl
  | K :: t => by
    have ih := sum_twice o v t
    have em : (K :: t).map (fun K => bif memQ o K v then 1 else 2) =
        (bif memQ o K v then 1 else 2) :: t.map (fun K => bif memQ o K v then 1 else 2) := rfl
    rw [em, List.sum_cons, ih, List.length_cons]
    cases h : memQ o K v with
    | true =>
      have e : (K :: t).filter (fun K => !memQ o K v) = t.filter (fun K => !memQ o K v) :=
        List.filter_cons_of_neg (by simp [h])
      rw [e, Bool.cond_true] <;> omega
    | false =>
      have e : (K :: t).filter (fun K => !memQ o K v) = K :: t.filter (fun K => !memQ o K v) :=
        List.filter_cons_of_pos (by simp [h])
      rw [e, List.length_cons, Bool.cond_false] <;> omega

end Kids

/-! ## The programs: searches of function 213, comparisons of function 16, lookups of
functions 217, 218, 219 -/

section Programs

variable {ι : Type} {n : ℕ} {o : Oracle ι}

/-- Every run of function 16 on `l` and `F` calls the comparison function 15 at most `|F|`
times. -/
theorem memList_cmp (l : List ι) : ∀ (F : List (List ι)) (w : Val ι n) (c : ℕ) (tr : List Ev),
    EvalT n o prog 16 (argsEnv [encL l, encLL F]) memListBody w c tr →
    cnt (Ev.call 16 15) tr ≤ F.length
  | [], w, c, tr, h => by
    cases h with
    | caseNil hx hn =>
      cases hn with
      | letA ha hb =>
        cases hb with
        | ret _ => exact Nat.le_refl 0
    | caseCons hx hk =>
      have hx' : (Val.nil : Val ι n) = _ := hx
      cases hx'
  | C :: t, w, c, tr, h => by
    cases h with
    | caseNil hx hn =>
      have hx' : Val.cons (encL C) (encLL t) = _ := hx
      cases hx'
    | caseCons hx hk =>
      have hx' : Val.cons (encL C) (encLL t) = _ := hx
      injection hx' with e1 e2
      subst e1
      subst e2
      cases hk with
      | @letC _ _ _ _ _ _ vals w1 _ c1 c2 tr1 tr2 hargs hc hb =>
        have ev : vals = [encL l, encL C] := hargs.symm
        subst ev
        have z1 : cnt (Ev.call 16 15) tr1 = 0 :=
          cnt_zero (p := pIs 15) rfl tr1 (EvalT.callers self15_closed hc rfl (self15_closed 15 rfl))
        cases hb with
        | ifT hx2 ht =>
          cases ht with
          | ret _ =>
            rw [cnt_cons_self, cnt_append, z1, cnt_nil, List.length_cons] <;> omega
        | ifF hx2 he =>
          cases he with
          | @letC _ _ _ _ _ _ vals2 w2 _ c3 c4 tr3 tr4 hargs2 hc2 hb2 =>
            have ev2 : vals2 = [encL l, encLL t] := hargs2.symm
            subst ev2
            have ih := memList_cmp l t _ _ _ hc2
            cases hb2 with
            | ret _ =>
              rw [cnt_cons_self, cnt_append, z1, cnt_cons_ne (by decide), cnt_append, cnt_nil,
                List.length_cons] <;> omega

/-- A search of function 212 (a run of function 16 called by it) is on its two arguments. -/
theorem ins_searches {cand : List ι} {acc : List (List ι)} {vs : List (Val ι n)} {w : Val ι n}
    {k : ℕ} {tr pre : List Ev}
    (h : SubRun n o prog 212 16 vs w k tr 212 (argsEnv [encL cand, encLL acc]) insBody pre) :
    vs = [encL cand, encLL acc] := by
  cases h with
  | here _ _ hargs _ => exact hargs.symm
  | inCall _ h2 =>
    exact absurd (subRun_caller memL_closed h2 rfl (memL_closed 16 rfl)) (by decide)
  | inBody _ _ h2 =>
    cases h2 with
    | ifT _ h3 => cases h3
    | ifF _ h3 =>
      cases h3 with
      | letA _ h4 => cases h4

/-- The searches of function 213 on `D`, `v`, `Ks` and `acc`: each is the search for
`projL v false K D` in the accumulator after the sets before `K`, or, when `v ∉ K`, for
`projL v true K D` in that accumulator with the first set inserted. -/
theorem genKid_searches (D : List ι) (v : ι) {vs : List (Val ι n)} {w : Val ι n} {k : ℕ}
    {tr : List Ev} : ∀ (Ks acc : List (List ι)) (pre : List Ev),
    SubRun n o prog 212 16 vs w k tr 213 (argsEnv [encL D, Val.vtx v, encLL Ks, encLL acc])
      genKidBody pre →
    ∃ Ks1 K rest, Ks = Ks1 ++ K :: rest ∧
      (vs = [encL (projL o v false K D), encLL (genKidL o D v Ks1 acc)] ∨
        (memQ o K v = false ∧ vs = [encL (projL o v true K D),
          encLL (insQ o (genKidL o D v Ks1 acc) (projL o v false K D))]))
  | [], acc, pre, h => by
    cases h with
    | caseNil hx h1 => cases h1
    | caseCons hx h1 =>
      have hx' : (Val.nil : Val ι n) = _ := hx
      cases hx'
  | K :: t, acc, pre, h => by
    cases h with
    | caseNil hx h1 =>
      have hx' : Val.cons (encL K) (encLL t) = _ := hx
      cases hx'
    | caseCons hx h1 =>
      have hx' : Val.cons (encL K) (encLL t) = _ := hx
      injection hx' with e1 e2
      subst e1
      subst e2
      cases h1 with
      | @letA _ _ _ _ _ w6 _ hfa h2 =>
        have e6 : w6 = Val.bool false := (Option.some.inj hfa).symm
        subst e6
        cases h2 with
        | here hg _ _ _ => exact absurd hg (by decide)
        | @inCall _ _ _ _ _ _ vals _ hargs h3 =>
          exact absurd (subRun_caller proj_closed h3 rfl (proj_closed 211 rfl)) (by decide)
        | @inBody _ _ _ _ _ _ vals w7 k7 tr7 _ hargs hc h3 =>
          have ev : vals = [encL D, encL K, Val.vtx v, Val.bool false] := hargs.symm
          subst ev
          have e7 : w7 = encL (projL o v false K D) := by
            obtain ⟨cp, hp, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v false D K
            exact ((Eval.det hp hc.toEval).1).symm
          subst e7
          cases h3 with
          | here hg _ _ _ => exact absurd hg (by decide)
          | @inCall _ _ _ _ _ _ vals _ hargs8 h4 =>
            have ev8 : vals = [encL (projL o v false K D), encLL acc] := hargs8.symm
            subst ev8
            exact ⟨[], K, t, rfl, Or.inl (ins_searches h4)⟩
          | @inBody _ _ _ _ _ _ vals w8 k8 tr8 _ hargs8 hc8 h4 =>
            have ev8 : vals = [encL (projL o v false K D), encLL acc] := hargs8.symm
            subst ev8
            have e8 : w8 = encLL (insQ o acc (projL o v false K D)) := by
              obtain ⟨ci, hi, _⟩ :=
                ins_spec (n := n) (o := o) prog_hasTables (projL o v false K D) acc
              exact ((Eval.det hi hc8.toEval).1).symm
            subst e8
            cases h4 with
            | here hg _ _ _ => exact absurd hg (by decide)
            | @inCall _ _ _ _ _ _ vals _ hargs9 h5 =>
              exact absurd (subRun_caller self4_closed h5 rfl (self4_closed 4 rfl)) (by decide)
            | @inBody _ _ _ _ _ _ vals w9 k9 tr9 _ hargs9 hc9 h5 =>
              have ev9 : vals = [Val.vtx v, encL K] := hargs9.symm
              subst ev9
              have e9 : w9 = Val.bool (memQ o K v) := by
                obtain ⟨cm, hm, _⟩ := mem_spec n o v K
                exact ((Eval.det hm hc9.toEval).1).symm
              subst e9
              cases h5 with
              | ifT hx9 h6 =>
                have hx9' : Val.bool (memQ o K v) = Val.bool true := hx9
                have hq : memQ o K v = true := Val.bool.inj hx9'
                cases h6 with
                | here hg _ _ _ => exact absurd hg (by decide)
                | @inCall _ _ _ _ _ _ vals _ hargs10 h7 =>
                  have ev10 : vals = [encL D, Val.vtx v, encLL t,
                      encLL (insQ o acc (projL o v false K D))] := hargs10.symm
                  subst ev10
                  obtain ⟨Ks1, K', rest, hs, hv⟩ :=
                    genKid_searches D v t (insQ o acc (projL o v false K D)) _ h7
                  have eg : genKidL o D v (K :: Ks1) acc =
                      genKidL o D v Ks1 (insQ o acc (projL o v false K D)) := by
                    simp only [genKidL, hq, Bool.cond_true]
                  refine ⟨K :: Ks1, K', rest, by simp [hs], ?_⟩
                  rw [eg]
                  exact hv
                | inBody _ _ h7 => cases h7
              | ifF hx9 h6 =>
                have hx9' : Val.bool (memQ o K v) = Val.bool false := hx9
                have hq : memQ o K v = false := Val.bool.inj hx9'
                cases h6 with
                | @letA _ _ _ _ _ w10 _ ha10 h7 =>
                  have e10 : w10 = Val.bool true := (Option.some.inj ha10).symm
                  subst e10
                  cases h7 with
                  | here hg _ _ _ => exact absurd hg (by decide)
                  | @inCall _ _ _ _ _ _ vals _ hargs11 h8 =>
                    exact absurd (subRun_caller proj_closed h8 rfl (proj_closed 211 rfl))
                      (by decide)
                  | @inBody _ _ _ _ _ _ vals w11 k11 tr11 _ hargs11 hc11 h8 =>
                    have ev11 : vals = [encL D, encL K, Val.vtx v, Val.bool true] :=
                      hargs11.symm
                    subst ev11
                    have e11 : w11 = encL (projL o v true K D) := by
                      obtain ⟨cp, hp, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v true D K
                      exact ((Eval.det hp hc11.toEval).1).symm
                    subst e11
                    cases h8 with
                    | here hg _ _ _ => exact absurd hg (by decide)
                    | @inCall _ _ _ _ _ _ vals _ hargs12 h9 =>
                      have ev12 : vals = [encL (projL o v true K D),
                          encLL (insQ o acc (projL o v false K D))] := hargs12.symm
                      subst ev12
                      exact ⟨[], K, t, rfl, Or.inr ⟨hq, ins_searches h9⟩⟩
                    | @inBody _ _ _ _ _ _ vals w12 k12 tr12 _ hargs12 hc12 h9 =>
                      have ev12 : vals = [encL (projL o v true K D),
                          encLL (insQ o acc (projL o v false K D))] := hargs12.symm
                      subst ev12
                      have e12 : w12 = encLL (insQ o (insQ o acc (projL o v false K D))
                          (projL o v true K D)) := by
                        obtain ⟨ci, hi, _⟩ := ins_spec (n := n) (o := o) prog_hasTables
                          (projL o v true K D) (insQ o acc (projL o v false K D))
                        exact ((Eval.det hi hc12.toEval).1).symm
                      subst e12
                      cases h9 with
                      | here hg _ _ _ => exact absurd hg (by decide)
                      | @inCall _ _ _ _ _ _ vals _ hargs13 h10 =>
                        have ev13 : vals = [encL D, Val.vtx v, encLL t,
                            encLL (insQ o (insQ o acc (projL o v false K D))
                              (projL o v true K D))] := hargs13.symm
                        subst ev13
                        obtain ⟨Ks1, K', rest, hs, hv⟩ := genKid_searches D v t _ _ h10
                        have eg : genKidL o D v (K :: Ks1) acc =
                            genKidL o D v Ks1 (insQ o (insQ o acc (projL o v false K D))
                              (projL o v true K D)) := by
                          simp only [genKidL, hq, Bool.cond_false]
                        refine ⟨K :: Ks1, K', rest, by simp [hs], ?_⟩
                        rw [eg]
                        exact hv
                      | inBody _ _ h10 => cases h10

/-- One set `K'` processed by function 213 before a search: the search then also takes place
in the run that starts with `K'`. -/
theorem genKid_lift (D : List ι) (v : ι) (K' : List ι) (Ks acc : List (List ι))
    {vs : List (Val ι n)} {w : Val ι n} {k : ℕ} {tr pre : List Ev}
    (h : SubRun n o prog 212 16 vs w k tr 213
      (argsEnv [encL D, Val.vtx v, encLL Ks, encLL (genKidL o D v [K'] acc)]) genKidBody pre) :
    ∃ pre' : List Ev, SubRun n o prog 212 16 vs w k tr 213
      (argsEnv [encL D, Val.vtx v, encLL (K' :: Ks), encLL acc]) genKidBody pre' := by
  obtain ⟨cp0, hp0, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v false D K'
  obtain ⟨tp0, htp0⟩ := hp0.toEvalT 211
  obtain ⟨ci0, hi0, _⟩ := ins_spec (n := n) (o := o) prog_hasTables (projL o v false K' D) acc
  obtain ⟨ti0, hti0⟩ := hi0.toEvalT 212
  obtain ⟨cm, hm, _⟩ := mem_spec n o v K'
  obtain ⟨tm, htm⟩ := hm.toEvalT 4
  cases hq : memQ o K' v with
  | true =>
    have eg : genKidL o D v [K'] acc = insQ o acc (projL o v false K' D) := by
      simp only [genKidL, hq, Bool.cond_true]
    rw [eg] at h
    rw [hq] at htm
    exact ⟨_, SubRun.caseCons (a := encL K') (b := encLL Ks) rfl
      (SubRun.letA (w' := Val.bool false) rfl
        (SubRun.inBody (vals := [encL D, encL K', Val.vtx v, Val.bool false]) rfl htp0
          (SubRun.inBody (vals := [encL (projL o v false K' D), encLL acc]) rfl hti0
            (SubRun.inBody (vals := [Val.vtx v, encL K']) rfl htm
              (SubRun.ifT rfl
                (SubRun.inCall (vals := [encL D, Val.vtx v, encLL Ks,
                  encLL (insQ o acc (projL o v false K' D))]) rfl h))))))⟩
  | false =>
    have eg : genKidL o D v [K'] acc =
        insQ o (insQ o acc (projL o v false K' D)) (projL o v true K' D) := by
      simp only [genKidL, hq, Bool.cond_false]
    rw [eg] at h
    rw [hq] at htm
    obtain ⟨cp1, hp1, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v true D K'
    obtain ⟨tp1, htp1⟩ := hp1.toEvalT 211
    obtain ⟨ci1, hi1, _⟩ := ins_spec (n := n) (o := o) prog_hasTables (projL o v true K' D)
      (insQ o acc (projL o v false K' D))
    obtain ⟨ti1, hti1⟩ := hi1.toEvalT 212
    exact ⟨_, SubRun.caseCons (a := encL K') (b := encLL Ks) rfl
      (SubRun.letA (w' := Val.bool false) rfl
        (SubRun.inBody (vals := [encL D, encL K', Val.vtx v, Val.bool false]) rfl htp0
          (SubRun.inBody (vals := [encL (projL o v false K' D), encLL acc]) rfl hti0
            (SubRun.inBody (vals := [Val.vtx v, encL K']) rfl htm
              (SubRun.ifF rfl
                (SubRun.letA (w' := Val.bool true) rfl
                  (SubRun.inBody (vals := [encL D, encL K', Val.vtx v, Val.bool true]) rfl htp1
                    (SubRun.inBody (vals := [encL (projL o v true K' D),
                        encLL (insQ o acc (projL o v false K' D))]) rfl hti1
                      (SubRun.inCall (vals := [encL D, Val.vtx v, encLL Ks,
                        encLL (insQ o (insQ o acc (projL o v false K' D))
                          (projL o v true K' D))]) rfl h)))))))))⟩

/-- Every search described by `genKid_searches` takes place. -/
theorem genKid_search_exists (D : List ι) (v : ι) : ∀ (Ks1 : List (List ι)) (K : List ι)
    (rest acc : List (List ι)),
    (∃ (w : Val ι n) (k : ℕ) (tr pre : List Ev), SubRun n o prog 212 16
      [encL (projL o v false K D), encLL (genKidL o D v Ks1 acc)] w k tr 213
      (argsEnv [encL D, Val.vtx v, encLL (Ks1 ++ K :: rest), encLL acc]) genKidBody pre) ∧
    (memQ o K v = false → ∃ (w : Val ι n) (k : ℕ) (tr pre : List Ev), SubRun n o prog 212 16
      [encL (projL o v true K D), encLL (insQ o (genKidL o D v Ks1 acc) (projL o v false K D))]
      w k tr 213 (argsEnv [encL D, Val.vtx v, encLL (Ks1 ++ K :: rest), encLL acc]) genKidBody
      pre)
  | [], K, rest, acc => by
    obtain ⟨cp0, hp0, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v false D K
    obtain ⟨tp0, htp0⟩ := hp0.toEvalT 211
    obtain ⟨cm0, hm0, _⟩ := memList_spec n o (projL o v false K D) acc
    obtain ⟨tm0, htm0⟩ := hm0.toEvalT 16
    refine ⟨⟨_, _, _, _, SubRun.caseCons (a := encL K) (b := encLL rest) rfl
      (SubRun.letA (w' := Val.bool false) rfl
        (SubRun.inBody (vals := [encL D, encL K, Val.vtx v, Val.bool false]) rfl htp0
          (SubRun.inCall (vals := [encL (projL o v false K D), encLL acc]) rfl
            (SubRun.here rfl rfl rfl htm0))))⟩, fun hq => ?_⟩
    obtain ⟨ci0, hi0, _⟩ := ins_spec (n := n) (o := o) prog_hasTables (projL o v false K D) acc
    obtain ⟨ti0, hti0⟩ := hi0.toEvalT 212
    obtain ⟨cm, hm, _⟩ := mem_spec n o v K
    obtain ⟨tm, htm⟩ := hm.toEvalT 4
    rw [hq] at htm
    obtain ⟨cp1, hp1, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v true D K
    obtain ⟨tp1, htp1⟩ := hp1.toEvalT 211
    obtain ⟨cm1, hm1, _⟩ :=
      memList_spec n o (projL o v true K D) (insQ o acc (projL o v false K D))
    obtain ⟨tm1, htm1⟩ := hm1.toEvalT 16
    exact ⟨_, _, _, _, SubRun.caseCons (a := encL K) (b := encLL rest) rfl
      (SubRun.letA (w' := Val.bool false) rfl
        (SubRun.inBody (vals := [encL D, encL K, Val.vtx v, Val.bool false]) rfl htp0
          (SubRun.inBody (vals := [encL (projL o v false K D), encLL acc]) rfl hti0
            (SubRun.inBody (vals := [Val.vtx v, encL K]) rfl htm
              (SubRun.ifF rfl
                (SubRun.letA (w' := Val.bool true) rfl
                  (SubRun.inBody (vals := [encL D, encL K, Val.vtx v, Val.bool true]) rfl htp1
                    (SubRun.inCall (vals := [encL (projL o v true K D),
                        encLL (insQ o acc (projL o v false K D))]) rfl
                      (SubRun.here rfl rfl rfl htm1)))))))))⟩
  | K' :: Ks1, K, rest, acc => by
    obtain ⟨ih1, ih2⟩ := genKid_search_exists D v Ks1 K rest (genKidL o D v [K'] acc)
    have eg : genKidL o D v (K' :: Ks1) acc = genKidL o D v Ks1 (genKidL o D v [K'] acc) :=
      genKidL_append o D v [K'] Ks1 acc
    rw [eg]
    refine ⟨?_, fun hq => ?_⟩
    · obtain ⟨w, k, tr, pre, h⟩ := ih1
      obtain ⟨pre', h'⟩ := genKid_lift D v K' (Ks1 ++ K :: rest) acc h
      exact ⟨w, k, tr, pre', h'⟩
    · obtain ⟨w, k, tr, pre, h⟩ := ih2 hq
      obtain ⟨pre', h'⟩ := genKid_lift D v K' (Ks1 ++ K :: rest) acc h
      exact ⟨w, k, tr, pre', h'⟩

/-- Function 217 on the children `kids`: the lookups made by the invocations whose child
satisfies `q` are as many as the children that satisfy `q` (one per child). -/
theorem sumKids_lookups (q : Option ι → Bool) (a0 a1 a2 a3 a4 : Val ι n) :
    ∀ (kids : List ι) (r : Val ι n) (c : ℕ) (tr : List (EvA ι n)),
    EvalA n o prog 217 [a0, a1, a2, a3, a4, encL kids] (argsEnv [a0, a1, a2, a3, a4, encL kids])
      sumKidsBody r c tr → lookupsWith q tr = kidCount q kids
  | [], r, c, tr, h => by
    cases h with
    | caseNil hx hn => exact lw_noCalls q hn rfl
    | caseCons hx hk =>
      have hx' : (Val.nil : Val ι n) = _ := hx
      cases hx'
  | w :: t, r, c, tr, h => by
    cases h with
    | caseNil hx hn =>
      have hx' : Val.cons (Val.vtx w) (encL t) = _ := hx
      cases hx'
    | caseCons hx hk =>
      have hx' : Val.cons (Val.vtx w) (encL t) = _ := hx
      injection hx' with e1 e2
      subst e1
      subst e2
      cases hk with
      | @letC _ _ _ _ _ _ _ vals w8 _ c1 c2 tr1 tr2 hargs hc hb =>
        have ev : vals = [a0, a1, a2, a3, a4, encL t] := hargs.symm
        subst ev
        have ih := sumKids_lookups q a0 a1 a2 a3 a4 t _ _ _ hc
        cases hb with
        | letA ha9 hb9 =>
          cases hb9 with
          | letA ha10 hb10 =>
            cases hb10 with
            | @letC _ _ _ _ _ _ _ vals11 w11 _ c11 c11' tr11 tr11' hargs11 hc11 hb11 =>
              have z11 := lw_closed q (f := 210) self210_closed rfl rfl hc11
              cases hb11 with
              | letA ha12 hb12 =>
                cases hb12 with
                | @letC _ _ _ _ _ _ _ vals13 w13 _ c13 c13' tr13 tr13' hargs13 hc13 hb13 =>
                  have z13 := lw_closed q (f := 211) proj_closed rfl rfl hc13
                  cases hb13 with
                  | @letC _ _ _ _ _ _ _ vals14 w14 _ c14 c14' tr14 tr14' hargs14 hc14 hb14 =>
                    have z14 := lw_closed q (f := 210) self210_closed rfl rfl hc14
                    cases hb14 with
                    | @letC _ _ _ _ _ _ _ vals15 w15 _ c15 c15' tr15 tr15' hargs15 hc15 hb15 =>
                      have z15 := lw_closed q (f := 291) look_closed rfl rfl hc15
                      have zt := lw_noCalls q hb15 rfl
                      have fk : firstKid [a0, a1, a2, a3, a4, encL (w :: t)] = some w := rfl
                      rw [lw_call_ne q 217 217 (by decide), ih, lw_atom, lw_atom,
                        lw_call_ne q 217 210 (by decide), z11, lw_atom,
                        lw_call_ne q 217 211 (by decide), z13, lw_call_ne q 217 210 (by decide),
                        z14, lw_call_look, z15, zt, fk, kidCount_cons] <;> omega

/-- Function 218 at `v` for the set `K`: one run of function 217 on the children, and a second
one when `v ∉ K`. -/
theorem entry_lookups (q : Option ι → Bool) (a0 a1 a2 : Val ι n) (v : ι)
    (K kids : List ι) (r : Val ι n) (c : ℕ) (tr : List (EvA ι n))
    (h : EvalA n o prog 218 [a0, a1, a2, Val.vtx v, encL K, encL kids]
      (argsEnv [a0, a1, a2, Val.vtx v, encL K, encL kids]) entryBody r c tr) :
    lookupsWith q tr = (bif memQ o K v then 1 else 2) * kidCount q kids := by
  cases h with
  | @letA _ _ _ _ _ _ w6 _ _ _ ha6 hb6 =>
    have e6 : w6 = Val.bool false := (Option.some.inj ha6).symm
    subst e6
    cases hb6 with
    | @letC _ _ _ _ _ _ _ vals7 w7 _ c7 c7' tr7 tr7' hargs7 hc7 hb7 =>
      have ev7 : vals7 = [a0, a1, Val.vtx v, encL K, Val.bool false, encL kids] := hargs7.symm
      subst ev7
      have s7 := sumKids_lookups q a0 a1 (Val.vtx v) (encL K) (Val.bool false) kids _ _ _ hc7
      cases hb7 with
      | @letC _ _ _ _ _ _ _ vals8 w8 _ c8 c8' tr8 tr8' hargs8 hc8 hb8 =>
        have ev8 : vals8 = [Val.vtx v, encL K] := hargs8.symm
        subst ev8
        have z8 := lw_closed q (f := 4) self4_closed rfl rfl hc8
        have e8 : w8 = Val.bool (memQ o K v) := by
          obtain ⟨cm, hm, _⟩ := mem_spec n o v K
          exact ((Eval.det hm (evalA_erase hc8).toEval).1).symm
        subst e8
        cases hb8 with
        | ifT hx ht =>
          have hx' : Val.bool (memQ o K v) = Val.bool true := hx
          have hq : memQ o K v = true := Val.bool.inj hx'
          cases ht with
          | ret _ =>
            rw [lw_atom, lw_call_ne q 218 217 (by decide), s7, lw_call_ne q 218 4 (by decide), z8,
              lw_nil, hq, Bool.cond_true] <;> omega
        | ifF hx he =>
          have hx' : Val.bool (memQ o K v) = Val.bool false := hx
          have hq : memQ o K v = false := Val.bool.inj hx'
          cases he with
          | @letA _ _ _ _ _ _ w9 _ _ _ ha9 hb9 =>
            have e9 : w9 = Val.bool true := (Option.some.inj ha9).symm
            subst e9
            cases hb9 with
            | @letC _ _ _ _ _ _ _ vals10 w10 _ c10 c10' tr10 tr10' hargs10 hc10 hb10 =>
              have ev10 : vals10 = [a0, a1, Val.vtx v, encL K, Val.bool true, encL kids] :=
                hargs10.symm
              subst ev10
              have s10 :=
                sumKids_lookups q a0 a1 (Val.vtx v) (encL K) (Val.bool true) kids _ _ _ hc10
              have zt := lw_callers q (g := 218) self4_closed rfl (by decide) hb10 rfl
              rw [lw_atom, lw_call_ne q 218 217 (by decide), s7, lw_call_ne q 218 4 (by decide),
                z8, lw_atom, lw_call_ne q 218 217 (by decide), s10, zt, hq, Bool.cond_false] <;> omega

/-- Function 219 at `v` for the sets `Ks`: function 218 once per set. -/
theorem rowsFor_lookups (q : Option ι → Bool) (a0 a1 a2 : Val ι n) (v : ι)
    (kids : List ι) : ∀ (Ks : List (List ι)) (r : Val ι n) (c : ℕ) (tr : List (EvA ι n)),
    EvalA n o prog 219 [a0, a1, a2, Val.vtx v, encL kids, encLL Ks]
      (argsEnv [a0, a1, a2, Val.vtx v, encL kids, encLL Ks]) rowsForBody r c tr →
    lookupsWith q tr =
      (Ks.map (fun K => bif memQ o K v then 1 else 2)).sum * kidCount q kids
  | [], r, c, tr, h => by
    cases h with
    | caseNil hx hn =>
      cases hn with
      | ret _ =>
        rw [lw_nil]
        simp
    | caseCons hx hk =>
      have hx' : (Val.nil : Val ι n) = _ := hx
      cases hx'
  | K :: t, r, c, tr, h => by
    cases h with
    | caseNil hx hn =>
      have hx' : Val.cons (encL K) (encLL t) = _ := hx
      cases hx'
    | caseCons hx hk =>
      have hx' : Val.cons (encL K) (encLL t) = _ := hx
      injection hx' with e1 e2
      subst e1
      subst e2
      cases hk with
      | @letC _ _ _ _ _ _ _ vals8 w8 _ c8 c8' tr8 tr8' hargs8 hc8 hb8 =>
        have ev8 : vals8 = [a0, a1, a2, Val.vtx v, encL kids, encLL t] := hargs8.symm
        subst ev8
        have ih := rowsFor_lookups q a0 a1 a2 v kids t _ _ _ hc8
        cases hb8 with
        | @letC _ _ _ _ _ _ _ vals9 w9 _ c9 c9' tr9 tr9' hargs9 hc9 hb9 =>
          have ev9 : vals9 = [a0, a1, a2, Val.vtx v, encL K, encL kids] := hargs9.symm
          subst ev9
          have s9 := entry_lookups q a0 a1 a2 v K kids _ _ _ hc9
          have zt := lw_noCalls q hb9 rfl
          have em : (K :: t).map (fun K => bif memQ o K v then 1 else 2) =
              (bif memQ o K v then 1 else 2) :: t.map (fun K => bif memQ o K v then 1 else 2) :=
            rfl
          rw [lw_call_ne q 219 219 (by decide), ih, lw_call_ne q 219 218 (by decide), s9, zt, em,
            List.sum_cons]
          ring

/-- Function 217 on the children `kids`: each of its searches in a table is made by the
invocation for a child `u` and searches `projL v e K D_u` in the rows of `u` in `VT`. -/
theorem sumKids_ident (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι))) (v : ι)
    (K : List ι) (e : Bool) : ∀ (kids : List ι) (r : Val ι n) (c : ℕ) (tr : List (EvA ι n)),
    EvalA n o prog 217 [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL kids]
      (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL kids]) sumKidsBody r c tr →
    AllLook (fun x => ∃ u, u ∈ kids ∧ firstKid x.inv = some u ∧
      x.callArgs = [encL (projL o v e K (nodeD o F u)), encRowsN (assocL o u [] VT)]) tr
  | [], r, c, tr, h => by
    cases h with
    | caseNil hx hn => exact al_zero (lw_noCalls _ hn rfl)
    | caseCons hx hk =>
      have hx' : (Val.nil : Val ι n) = _ := hx
      cases hx'
  | w :: t, r, c, tr, h => by
    cases h with
    | caseNil hx hn =>
      have hx' : Val.cons (Val.vtx w) (encL t) = _ := hx
      cases hx'
    | caseCons hx hk =>
      have hx' : Val.cons (Val.vtx w) (encL t) = _ := hx
      injection hx' with e1 e2
      subst e1
      subst e2
      cases hk with
      | @letC _ _ _ _ _ _ _ vals w8 _ c1 c2 tr1 tr2 hargs hc hb =>
        have ev : vals = [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL t] := hargs.symm
        subst ev
        have ih := sumKids_ident F VT v K e t _ _ _ hc
        cases hb with
        | @letA _ _ _ _ _ _ w9 _ _ _ ha9 hb9 =>
          have e9 : w9 = Val.nil := (Option.some.inj ha9).symm
          subst e9
          cases hb9 with
          | @letA _ _ _ _ _ _ w10 _ _ _ ha10 hb10 =>
            have e10 : w10 = Val.pair Val.nil Val.nil := (Option.some.inj ha10).symm
            subst e10
            cases hb10 with
            | @letC _ _ _ _ _ _ _ vals11 w11 _ c11 c11' tr11 tr11' hargs11 hc11 hb11 =>
              have ev11 : vals11 = [encF F, Val.vtx w, Val.pair Val.nil Val.nil] := hargs11.symm
              subst ev11
              have e11 : w11 = encNP (assocL o w (([], []) : List ι × List ι) F) := by
                obtain ⟨ca, ha, _⟩ := assoc_spec (n := n) (o := o) prog_hasTables encNP w
                  (([], []) : List ι × List ι) F
                rw [← encF_eq] at ha
                exact ((Eval.det ha (evalA_erase hc11).toEval).1).symm
              subst e11
              have z11 := lw_closed (fun _ => true) (f := 210) self210_closed rfl rfl hc11
              cases hb11 with
              | @letA _ _ _ _ _ _ w12 _ _ _ ha12 hb12 =>
                have e12 : w12 = encL (nodeD o F w) := (Option.some.inj ha12).symm
                subst e12
                cases hb12 with
                | @letC _ _ _ _ _ _ _ vals13 w13 _ c13 c13' tr13 tr13' hargs13 hc13 hb13 =>
                  have ev13 : vals13 = [encL (nodeD o F w), encL K, Val.vtx v, Val.bool e] :=
                    hargs13.symm
                  subst ev13
                  have e13 : w13 = encL (projL o v e K (nodeD o F w)) := by
                    obtain ⟨cp, hp, _⟩ :=
                      proj_spec (n := n) (o := o) prog_hasTables v e (nodeD o F w) K
                    exact ((Eval.det hp (evalA_erase hc13).toEval).1).symm
                  subst e13
                  have z13 := lw_closed (fun _ => true) (f := 211) proj_closed rfl rfl hc13
                  cases hb13 with
                  | @letC _ _ _ _ _ _ _ vals14 w14 _ c14 c14' tr14 tr14' hargs14 hc14 hb14 =>
                    have ev14 : vals14 = [encVT VT, Val.vtx w, Val.nil] := hargs14.symm
                    subst ev14
                    have e14 : w14 = encRowsN (assocL o w [] VT) := by
                      obtain ⟨ca, ha, _⟩ := assoc_spec (n := n) (o := o) prog_hasTables encRowsN w
                        ([] : List (Row ι)) VT
                      exact ((Eval.det ha (evalA_erase hc14).toEval).1).symm
                    subst e14
                    have z14 := lw_closed (fun _ => true) (f := 210) self210_closed rfl rfl hc14
                    cases hb14 with
                    | @letC _ _ _ _ _ _ _ vals15 w15 _ c15 c15' tr15 tr15' hargs15 hc15 hb15 =>
                      have z15 := lw_closed (fun _ => true) (f := 291) look_closed rfl rfl hc15
                      have zt := lw_noCalls (fun _ => true) hb15 rfl
                      refine al_call_ne 217 217 (by decide) (al_mono ih ?_) (al_atom (al_atom
                        (al_call_ne 217 210 (by decide) (al_zero z11) (al_atom
                          (al_call_ne 217 211 (by decide) (al_zero z13)
                            (al_call_ne 217 210 (by decide) (al_zero z14)
                              (al_call_look ⟨w, List.mem_cons_self, rfl, hargs15.symm⟩
                                (al_zero z15) (al_zero zt))))))))
                      rintro x ⟨u, hu, h1, h2⟩
                      exact ⟨u, List.mem_cons_of_mem _ hu, h1, h2⟩

/-- Function 218 at `v` for the set `K`: each search in a table is that of function 217 with
`e = false` or `e = true`. -/
theorem entry_ident (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι)))
    (a2 : Val ι n) (v : ι) (K kids : List ι) (r : Val ι n) (c : ℕ) (tr : List (EvA ι n))
    (h : EvalA n o prog 218 [encF F, encVT VT, a2, Val.vtx v, encL K, encL kids]
      (argsEnv [encF F, encVT VT, a2, Val.vtx v, encL K, encL kids]) entryBody r c tr) :
    AllLook (fun x => ∃ u, u ∈ kids ∧ firstKid x.inv = some u ∧ ∃ e : Bool,
      x.callArgs = [encL (projL o v e K (nodeD o F u)), encRowsN (assocL o u [] VT)]) tr := by
  cases h with
  | @letA _ _ _ _ _ _ w6 _ _ _ ha6 hb6 =>
    have e6 : w6 = Val.bool false := (Option.some.inj ha6).symm
    subst e6
    cases hb6 with
    | @letC _ _ _ _ _ _ _ vals7 w7 _ c7 c7' tr7 tr7' hargs7 hc7 hb7 =>
      have ev7 : vals7 = [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids] :=
        hargs7.symm
      subst ev7
      have s7 := sumKids_ident F VT v K false kids _ _ _ hc7
      cases hb7 with
      | @letC _ _ _ _ _ _ _ vals8 w8 _ c8 c8' tr8 tr8' hargs8 hc8 hb8 =>
        have z8 := lw_closed (fun _ => true) (f := 4) self4_closed rfl rfl hc8
        cases hb8 with
        | ifT hx ht =>
          cases ht with
          | ret _ =>
            exact al_atom (al_call_ne 218 217 (by decide)
              (al_mono s7 (fun x ⟨u, hu, h1, h2⟩ => ⟨u, hu, h1, false, h2⟩))
              (al_call_ne 218 4 (by decide) (al_zero z8) (al_nil _)))
        | ifF hx he =>
          cases he with
          | @letA _ _ _ _ _ _ w9 _ _ _ ha9 hb9 =>
            have e9 : w9 = Val.bool true := (Option.some.inj ha9).symm
            subst e9
            cases hb9 with
            | @letC _ _ _ _ _ _ _ vals10 w10 _ c10 c10' tr10 tr10' hargs10 hc10 hb10 =>
              have ev10 : vals10 = [encF F, encVT VT, Val.vtx v, encL K, Val.bool true, encL kids] :=
                hargs10.symm
              subst ev10
              have s10 := sumKids_ident F VT v K true kids _ _ _ hc10
              have zt := lw_callers (fun _ => true) (g := 218) self4_closed rfl (by decide) hb10 rfl
              exact al_atom (al_call_ne 218 217 (by decide)
                (al_mono s7 (fun x ⟨u, hu, h1, h2⟩ => ⟨u, hu, h1, false, h2⟩))
                (al_call_ne 218 4 (by decide) (al_zero z8)
                  (al_atom (al_call_ne 218 217 (by decide)
                    (al_mono s10 (fun x ⟨u, hu, h1, h2⟩ => ⟨u, hu, h1, true, h2⟩))
                    (al_zero zt)))))

/-- Function 219 at `v` for the sets `Ks`: each search in a table is that of function 218 for
one of the sets. -/
theorem rowsFor_ident (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι)))
    (a2 : Val ι n) (v : ι) (kids : List ι) :
    ∀ (Ks : List (List ι)) (r : Val ι n) (c : ℕ) (tr : List (EvA ι n)),
    EvalA n o prog 219 [encF F, encVT VT, a2, Val.vtx v, encL kids, encLL Ks]
      (argsEnv [encF F, encVT VT, a2, Val.vtx v, encL kids, encLL Ks]) rowsForBody r c tr →
    AllLook (fun x => ∃ u, u ∈ kids ∧ firstKid x.inv = some u ∧ ∃ K, K ∈ Ks ∧ ∃ e : Bool,
      x.callArgs = [encL (projL o v e K (nodeD o F u)), encRowsN (assocL o u [] VT)]) tr
  | [], r, c, tr, h => by
    cases h with
    | caseNil hx hn =>
      cases hn with
      | ret _ => exact al_nil _
    | caseCons hx hk =>
      have hx' : (Val.nil : Val ι n) = _ := hx
      cases hx'
  | K :: t, r, c, tr, h => by
    cases h with
    | caseNil hx hn =>
      have hx' : Val.cons (encL K) (encLL t) = _ := hx
      cases hx'
    | caseCons hx hk =>
      have hx' : Val.cons (encL K) (encLL t) = _ := hx
      injection hx' with e1 e2
      subst e1
      subst e2
      cases hk with
      | @letC _ _ _ _ _ _ _ vals8 w8 _ c8 c8' tr8 tr8' hargs8 hc8 hb8 =>
        have ev8 : vals8 = [encF F, encVT VT, a2, Val.vtx v, encL kids, encLL t] := hargs8.symm
        subst ev8
        have ih := rowsFor_ident F VT a2 v kids t _ _ _ hc8
        cases hb8 with
        | @letC _ _ _ _ _ _ _ vals9 w9 _ c9 c9' tr9 tr9' hargs9 hc9 hb9 =>
          have ev9 : vals9 = [encF F, encVT VT, a2, Val.vtx v, encL K, encL kids] := hargs9.symm
          subst ev9
          have s9 := entry_ident F VT a2 v K kids _ _ _ hc9
          have zt := lw_noCalls (fun _ => true) hb9 rfl
          exact al_call_ne 219 219 (by decide)
            (al_mono ih (fun x ⟨u, hu, h1, K', hK', h2⟩ =>
              ⟨u, hu, h1, K', List.mem_cons_of_mem _ hK', h2⟩))
            (al_call_ne 219 218 (by decide)
              (al_mono s9 (fun x ⟨u, hu, h1, h2⟩ => ⟨u, hu, h1, K, List.mem_cons_self, h2⟩))
              (al_zero zt))

end Programs

end EHFPaper.Lang.CostTabE

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.CostStatementB

/-- paper.tex 1883-1886, 3642: the comparisons of each search of the generation procedure. -/
theorem generationComparisons_holds : generationComparisons := by
  intro V _ _ G _ U ord nd hU hw v hv u hu
  obtain ⟨Ks, k, tr, hrun, hKs, hcnt⟩ := firstPassSearches_holds G U ord nd hU hw v hv u hu
  have hrun' : EvalT (Fintype.card V) (oracleOf G) prog 213 (argsEnv (genArgs G U ord v u))
      genKidBody (encLL Ks) k tr := hrun
  have hM := width_keys G hw
  obtain ⟨_, _, _, _, keys, _⟩ := tables_math G nd hU ∅ hM
  have hv' : v ∈ ord := (mem_ord_of_U hU).mpr hv
  have ok := keys v hv'
  refine ⟨Ks, k, tr, hrun', hKs, hcnt,
    fun pre post e => CostTabE.subRun_complete hrun' 212 16 pre post e, ?_, ?_⟩
  · intro vs w k' tr' pre hs
    refine ⟨CostTabE.subRun_infix hs hrun', ?_⟩
    obtain ⟨Ks1, K, rest, hsplit, halt⟩ := CostTabE.genKid_searches (n := Fintype.card V)
      (o := oracleOf G) (sortSet (subtreeSet G ord u)) v
      (assocL (oracleOf G) v [] (tT G U ord)) [] pre hs
    have hK : K ∈ assocL (oracleOf G) v [] (tT G U ord) := by
      rw [hsplit]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨P, hP, eK⟩ := (ok.2 K).mp hK
    subst eK
    obtain ⟨nd1, mem1, len1, len2, _⟩ :=
      accumulatorBound_holds G U ord nd hU hw v hv u hu Ks1 (sortSet P :: rest) hsplit
    have hrun16 := CostTabE.subRun_run hs
    have obt0 : Obtained G U ord u (projection G U ord u P ∅) :=
      Obtained.child hP hu (Finset.empty_subset _)
    rcases halt with e | ⟨hq, e⟩
    · subst e
      exact ⟨_, _, Ks1, rest, P, rfl, hsplit, hP, Or.inl ⟨proj_false G U ord v u P, rfl⟩,
        nd1, mem1, CostTabE.memList_cmp _ _ _ _ _ hrun16, len1⟩
    · subst e
      have hvP : v ∉ P := by
        intro m
        rw [memQ_oracle] at hq
        have k2 := decide_eq_true (tab_mem_sortSet.mpr m)
        rw [hq] at k2
        exact Bool.false_ne_true k2
      refine ⟨_, _, Ks1, rest, P, rfl, hsplit, hP,
        Or.inr ⟨hvP, proj_true G nd hU hu P, by rw [proj_false G U ord v u P]⟩,
        nodup_insQ G _ nd1, ?_, CostTabE.memList_cmp _ _ _ _ _ hrun16, len2 _ _ rfl⟩
      intro K' hK'
      rcases (mem_insQ G _ _ _).mp hK' with h1 | h1
      · exact mem1 K' h1
      · exact ⟨_, obt0, by rw [h1, proj_false G U ord v u P]⟩
  · intro Ks1 rest P hsplit
    obtain ⟨e1, e2⟩ := CostTabE.genKid_search_exists (n := Fintype.card V) (o := oracleOf G)
      (sortSet (subtreeSet G ord u)) v Ks1 (sortSet P) rest []
    rw [← hsplit] at e1 e2
    refine ⟨?_, fun hvP => ?_⟩
    · rw [← proj_false G U ord v u P]
      exact e1
    · have hq : memQ (oracleOf G) (sortSet P) v = false := by
        rw [memQ_oracle]
        exact decide_eq_false (fun m => hvP (tab_mem_sortSet.mp m))
      rw [← proj_true G nd hU hu P, ← proj_false G U ord v u P]
      exact e2 hq

/-- paper.tex 1899: the lookups of the second pass for each child. -/
theorem secondPassSearchesPerChild_holds : secondPassSearchesPerChild := by
  intro V _ _ G _ U A ord nd hU hw npre t ndv hF
  obtain ⟨k, tr, hrun, _⟩ := secondPassSearches_holds G U A ord nd hU hw npre t ndv hF
  have hrun' : EvalT (Fintype.card V) (oracleOf G) prog 219 (argsEnv (rowsArgs G U A ord t ndv))
      rowsForBody (encRowsN (assocL (oracleOf G) ndv.1 [] (tVT G U A ord))) k tr := hrun
  refine ⟨k, tr, hrun', ?_, ?_⟩
  · obtain ⟨trA, hA, _⟩ := CostTabE.evalT_toEvalA hrun' (rowsArgs G U A ord t ndv)
    exact ⟨trA, hA⟩
  · intro r k' trA hA
    have etr : trA.map EvA.ev = tr := (EvalT.det (CostTabE.evalA_erase hA) hrun').2.2
    have hFo := tF_forest G nd hU
    have hmem : ndv ∈ tF G U ord := by
      rw [hF]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, kn, km⟩ := hFo.2 ndv hmem
    have hv' : ndv.1 ∈ ord := by
      have m : ndv.1 ∈ (tF G U ord).map (fun e => e.1) := List.mem_map.mpr ⟨ndv, hmem, rfl⟩
      rw [hFo.1] at m
      exact m
    have hM := width_keys G hw
    obtain ⟨_, _, _, _, keys, _⟩ := tables_math G nd hU A hM
    have lenK := keys_le G nd hU hM ndv.1 hv' _ (keys ndv.1 hv')
    have hc : ∀ q : Option V → Bool, lookupsWith q trA =
        ((assocL (oracleOf G) ndv.1 [] (tT G U ord)).map
          (fun K => bif memQ (oracleOf G) K ndv.1 then 1 else 2)).sum *
          CostTabE.kidCount q ndv.2.2 :=
      fun q => CostTabE.rowsFor_lookups q (encF (tF G U ord))
        (encVT (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t))
        (encL (sortSet A)) ndv.1 ndv.2.2 (assocL (oracleOf G) ndv.1 [] (tT G U ord)) _ _ _ hA
    have hS := CostTabE.sum_twice (oracleOf G) ndv.1 (assocL (oracleOf G) ndv.1 [] (tT G U ord))
    have hf : (assocL (oracleOf G) ndv.1 [] (tT G U ord)).filter
          (fun K => !memQ (oracleOf G) K ndv.1) =
        (assocL (oracleOf G) ndv.1 [] (tT G U ord)).filter (fun K => decide (ndv.1 ∉ K)) := by
      apply List.filter_congr
      intro K _
      simp [memQ_oracle]
    have per : ∀ u, u ∈ children G ord ndv.1 → childLookups u trA =
        (assocL (oracleOf G) ndv.1 [] (tT G U ord)).length +
          ((assocL (oracleOf G) ndv.1 [] (tT G U ord)).filter
            (fun K => decide (ndv.1 ∉ K))).length := by
      intro u hu
      have hu' : u ∈ ndv.2.2 := (km u).mpr hu
      have one : CostTabE.kidCount (fun w => decide (w = some u)) ndv.2.2 = 1 :=
        CostTabE.kidCount_one (fun w => decide (w = some u)) u (decide_eq_true rfl)
          (fun w hw => decide_eq_false (fun e => hw (Option.some.inj e))) ndv.2.2 kn hu'
      show lookupsWith (fun w => decide (w = some u)) trA = _
      rw [hc, one, Nat.mul_one, hS, hf]
    have hid := CostTabE.rowsFor_ident (tF G U ord)
      (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t) (encL (sortSet A)) ndv.1
      ndv.2.2 (assocL (oracleOf G) ndv.1 [] (tT G U ord)) _ _ _ hA
    have ok := keys ndv.1 hv'
    refine ⟨etr, ?_, fun u hu => ⟨per u hu, ?_⟩, ?_⟩
    · intro x hx ex
      obtain ⟨u, hu, h1, K, hK, e, h2⟩ := hid x hx ex
      have huc : u ∈ children G ord ndv.1 := (km u).mp hu
      obtain ⟨P, hP, eK⟩ := (ok.2 K).mp hK
      refine ⟨u, huc, h1, P, hP, ?_⟩
      rw [h2, nodeD_eq G hFo (child_mem_ord G huc), eK]
      cases e with
      | false => exact ⟨∅, Or.inl rfl, by rw [proj_false G U ord ndv.1 u P]⟩
      | true => exact ⟨{ndv.1}, Or.inr rfl, by rw [proj_true G nd hU huc P]⟩
    · rw [per u hu]
      have l1 := List.length_filter_le (fun K => decide (ndv.1 ∉ K))
        (assocL (oracleOf G) ndv.1 [] (tT G U ord))
      omega
    · have hch : children G ord ndv.1 = ndv.2.2.toFinset := by
        ext u
        rw [List.mem_toFinset]
        exact (km u).symm
      have hsum : ∑ u ∈ children G ord ndv.1, childLookups u trA =
          ndv.2.2.length * ((assocL (oracleOf G) ndv.1 [] (tT G U ord)).length +
            ((assocL (oracleOf G) ndv.1 [] (tT G U ord)).filter
              (fun K => decide (ndv.1 ∉ K))).length) := by
        rw [Finset.sum_congr rfl per, Finset.sum_const, smul_eq_mul, hch,
          List.toFinset_card_of_nodup kn]
      have htot : cnt (Ev.call 217 291) tr =
          ((assocL (oracleOf G) ndv.1 [] (tT G U ord)).length +
            ((assocL (oracleOf G) ndv.1 [] (tT G U ord)).filter
              (fun K => decide (ndv.1 ∉ K))).length) * ndv.2.2.length := by
        rw [← etr, ← CostTabE.lw_true_cnt, hc,
          CostTabE.kidCount_all (fun _ => true) (fun _ => rfl), hS, hf]
      exact hsum.trans ((Nat.mul_comm _ _).trans htot.symm)

end EHFPaper.Lang
