import Statements.CostTabA
import Statements.CostTrace

/-!
# Operation count of sec:time: the tables, counts of calls (paper.tex 1883-1899, 3642)

With the evaluation with events of `CostTrace` (`EvalT`), the number of calls of the search
functions in the functions of the tables, as totals over one call: function 291 makes at most as many
comparisons (calls of function 15) as the table has rows; function 213 makes at most
`2 |Ks|` searches (function 212 calling function 16) for a family `Ks`; function 217 makes
exactly `|kids|` searches (function 291); function 218 makes at most `2 |kids|` such searches,
and function 219 at most `|Ks| · 2 |kids|`. The count for a single child is
`secondPassSearchesPerChild` in `CostTabPropsB`.
All statements are about the program `prog` on an arbitrary oracle.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

namespace EHFPaper.Lang

/-- Functions 15 and 16. -/
def pMemL (f : ℕ) : Bool := f == 15 || f == 16

/-- Functions 211 and 222. -/
def pProj (f : ℕ) : Bool := f == 211 || f == 222

/-- Functions 15 and 291. -/
def pLook (f : ℕ) : Bool := f == 15 || f == 291

theorem self15_closed : ∀ f, pIs 15 f = true → Expr.callsOnly (pIs 15) (prog f) = true := by
  intro f hf
  have h2 : (f == 15) = true := hf
  have e : f = 15 := eq_of_beq h2
  subst e
  rfl

theorem self4_closed : ∀ f, pIs 4 f = true → Expr.callsOnly (pIs 4) (prog f) = true := by
  intro f hf
  have h2 : (f == 4) = true := hf
  have e : f = 4 := eq_of_beq h2
  subst e
  rfl

theorem self210_closed : ∀ f, pIs 210 f = true → Expr.callsOnly (pIs 210) (prog f) = true := by
  intro f hf
  have h2 : (f == 210) = true := hf
  have e : f = 210 := eq_of_beq h2
  subst e
  rfl

theorem memL_closed : ∀ f, pMemL f = true → Expr.callsOnly pMemL (prog f) = true := by
  intro f hf
  have h2 : (f == 15 || f == 16) = true := hf
  rw [Bool.or_eq_true] at h2
  rcases h2 with h | h
  · have e : f = 15 := eq_of_beq h
    subst e
    rfl
  · have e : f = 16 := eq_of_beq h
    subst e
    rfl

theorem proj_closed : ∀ f, pProj f = true → Expr.callsOnly pProj (prog f) = true := by
  intro f hf
  have h2 : (f == 211 || f == 222) = true := hf
  rw [Bool.or_eq_true] at h2
  rcases h2 with h | h
  · have e : f = 211 := eq_of_beq h
    subst e
    rfl
  · have e : f = 222 := eq_of_beq h
    subst e
    rfl

theorem look_closed : ∀ f, pLook f = true → Expr.callsOnly pLook (prog f) = true := by
  intro f hf
  have h2 : (f == 15 || f == 291) = true := hf
  rw [Bool.or_eq_true] at h2
  rcases h2 with h | h
  · have e : f = 15 := eq_of_beq h
    subst e
    rfl
  · have e : f = 291 := eq_of_beq h
    subst e
    rfl

section Generic

variable {ι : Type} {n : ℕ} {o : Oracle ι}

/-- A run of a function of a set closed under calls has no event of a function outside the
set. -/
theorem quiet {p : ℕ → Bool} (closed : ∀ f, p f = true → Expr.callsOnly p (prog f) = true)
    {f : ℕ} (pf : p f = true) {e : Ev} (he : p e.caller = false) {ρ : Env ι n} {v : Val ι n}
    {c : ℕ} (h : Eval n o prog ρ (prog f) v c) :
    ∃ tr, EvalT n o prog f ρ (prog f) v c tr ∧ cnt e tr = 0 := by
  obtain ⟨tr, ht⟩ := h.toEvalT f
  exact ⟨tr, ht, cnt_zero he tr (ht.callers closed pf (closed f pf))⟩

/-- The events of an expression without calls are made by the function it belongs to. -/
theorem evalT_atoms {P : Prog} {g : ℕ} {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ}
    {tr : List Ev} (h : EvalT n o P g ρ e v c tr) :
    Expr.callsOnly (fun _ => false) e = true → ∀ ev ∈ tr, pIs g ev.caller = true := by
  induction h with
  | ret _ =>
    intro _ ev hev
    exact absurd hev List.not_mem_nil
  | @letA g ρ x a body w v c tr ha hb ih =>
    intro he ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · rw [atomEv_caller g a ev h1]
      exact beq_self_eq_true g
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

/-- paper.tex 3642: one search in a table (function 291) compares the query with at most as
many stored sets as the table has rows (calls of function 15). -/
theorem look_trace (K : List ι) : ∀ rows : List (Row ι), ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 291 (argsEnv [encL K, encRowsN rows]) lookBody (encOpt (lookL o K rows)) c
      tr ∧ cnt (Ev.call 291 15) tr ≤ rows.length
  | [] => ⟨_, _, EvalT.caseNil rfl (EvalT.ret rfl), Nat.le_refl _⟩
  | row :: t => by
    obtain ⟨c1, tr1, h1, k1⟩ := look_trace K t
    obtain ⟨ce, he, _⟩ := eqList_spec n o K row.1
    obtain ⟨te, hte, ze⟩ := quiet (f := 15) (e := Ev.call 291 15) self15_closed rfl rfl he
    cases hq : eqQ o K row.1 with
    | true =>
      have ev : lookL o K (row :: t) = some row.2 := by
        simp only [lookL, hq, cond_true]
      rw [ev]
      rw [hq] at hte
      refine ⟨_, _, EvalT.caseCons (a := encRowN row) (b := encRowsN t) rfl
        (EvalT.letA (w := encL row.1) rfl
          (EvalT.letC (vals := [encL K, encL row.1]) rfl hte
            (EvalT.ifT rfl
              (EvalT.letA (w := encEnt row.2) rfl
                (EvalT.letA (w := Val.nil) rfl
                  (EvalT.letA (w := encOpt (some row.2)) rfl (EvalT.ret rfl))))))), ?_⟩
      show cnt (Ev.call 291 15) (Ev.call 291 15 :: (te ++ [])) ≤ t.length + 1
      rw [cnt_cons_self, cnt_append, ze, cnt_nil] <;> omega
    | false =>
      have ev : lookL o K (row :: t) = lookL o K t := by
        simp only [lookL, hq, cond_false]
      rw [ev]
      rw [hq] at hte
      refine ⟨_, _, EvalT.caseCons (a := encRowN row) (b := encRowsN t) rfl
        (EvalT.letA (w := encL row.1) rfl
          (EvalT.letC (vals := [encL K, encL row.1]) rfl hte
            (EvalT.ifF rfl
              (EvalT.letC (vals := [encL K, encRowsN t]) rfl h1 (EvalT.ret rfl))))), ?_⟩
      show cnt (Ev.call 291 15)
        (Ev.call 291 15 :: (te ++ (Ev.call 291 291 :: (tr1 ++ [])))) ≤ t.length + 1
      rw [cnt_cons_self, cnt_append, ze, cnt_cons_ne (by decide), cnt_append, cnt_nil] <;> omega

/-- Function 212 makes exactly one search in the family (one call of function 16). -/
theorem ins_trace (c : List ι) (acc : List (List ι)) : ∃ (k : ℕ) (tr : List Ev),
    EvalT n o prog 212 (argsEnv [encL c, encLL acc]) insBody (encLL (insQ o acc c)) k tr ∧
      cnt (Ev.call 212 16) tr ≤ 1 := by
  obtain ⟨cm, hm, _⟩ := memList_spec n o c acc
  obtain ⟨tm, htm, zm⟩ := quiet (f := 16) (e := Ev.call 212 16) memL_closed rfl rfl hm
  cases hq : memLQ o c acc with
  | true =>
    have ev : insQ o acc c = acc := by
      simp only [insQ, hq, cond_true]
    rw [ev]
    rw [hq] at htm
    refine ⟨_, _, EvalT.letC (vals := [encL c, encLL acc]) rfl htm
      (EvalT.ifT rfl (EvalT.ret rfl)), ?_⟩
    show cnt (Ev.call 212 16) (Ev.call 212 16 :: (tm ++ [])) ≤ 1
    rw [cnt_cons_self, cnt_append, zm, cnt_nil] <;> omega
  | false =>
    have ev : insQ o acc c = c :: acc := by
      simp only [insQ, hq, cond_false]
    rw [ev]
    rw [hq] at htm
    refine ⟨_, _, EvalT.letC (vals := [encL c, encLL acc]) rfl htm
      (EvalT.ifF rfl (EvalT.letA (w := encLL (c :: acc)) rfl (EvalT.ret rfl))), ?_⟩
    show cnt (Ev.call 212 16) (Ev.call 212 16 :: (tm ++ [])) ≤ 1
    rw [cnt_cons_self, cnt_append, zm, cnt_nil] <;> omega

/-- paper.tex 1899, first pass: on a family `Ks`, function 213 makes at most `2 |Ks|` searches
(calls of function 16 by function 212) in total. -/
theorem genKid_trace (D : List ι) (v : ι) : ∀ (Ks acc : List (List ι)),
    ∃ (c : ℕ) (tr : List Ev),
      EvalT n o prog 213 (argsEnv [encL D, Val.vtx v, encLL Ks, encLL acc]) genKidBody
        (encLL (genKidL o D v Ks acc)) c tr ∧ cnt (Ev.call 212 16) tr ≤ 2 * Ks.length
  | [], acc => ⟨_, _, EvalT.caseNil rfl (EvalT.ret rfl), Nat.zero_le _⟩
  | K :: t, acc => by
    obtain ⟨cp0, hp0, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v false D K
    obtain ⟨tp0, htp0, zp0⟩ := quiet (f := 211) (e := Ev.call 212 16) proj_closed rfl rfl hp0
    obtain ⟨ci0, ti0, hti0, ki0⟩ := ins_trace (n := n) (o := o) (projL o v false K D) acc
    obtain ⟨cm, hm, _⟩ := mem_spec n o v K
    obtain ⟨tm, htm, zm⟩ := quiet (f := 4) (e := Ev.call 212 16) self4_closed rfl rfl hm
    cases hq : memQ o K v with
    | true =>
      have ev : genKidL o D v (K :: t) acc =
          genKidL o D v t (insQ o acc (projL o v false K D)) := by
        simp only [genKidL, hq, cond_true]
      rw [ev]
      rw [hq] at htm
      obtain ⟨cr, trr, hr, kr⟩ := genKid_trace D v t (insQ o acc (projL o v false K D))
      refine ⟨_, _, EvalT.caseCons (a := encL K) (b := encLL t) rfl
        (EvalT.letA (w := Val.bool false) rfl
          (EvalT.letC (vals := [encL D, encL K, Val.vtx v, Val.bool false]) rfl htp0
            (EvalT.letC (vals := [encL (projL o v false K D), encLL acc]) rfl hti0
              (EvalT.letC (vals := [Val.vtx v, encL K]) rfl htm
                (EvalT.ifT rfl
                  (EvalT.letC (vals := [encL D, Val.vtx v, encLL t,
                      encLL (insQ o acc (projL o v false K D))]) rfl hr
                    (EvalT.ret rfl))))))), ?_⟩
      show cnt (Ev.call 212 16)
        (Ev.call 213 211 :: (tp0 ++ (Ev.call 213 212 :: (ti0 ++ (Ev.call 213 4 :: (tm ++
          (Ev.call 213 213 :: (trr ++ [])))))))) ≤ 2 * (t.length + 1)
      rw [cnt_cons_ne (by decide), cnt_append, zp0, cnt_cons_ne (by decide), cnt_append,
        cnt_cons_ne (by decide), cnt_append, zm, cnt_cons_ne (by decide), cnt_append, cnt_nil] <;> omega
    | false =>
      have ev : genKidL o D v (K :: t) acc =
          genKidL o D v t (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D)) := by
        simp only [genKidL, hq, cond_false]
      rw [ev]
      rw [hq] at htm
      obtain ⟨cp1, hp1, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v true D K
      obtain ⟨tp1, htp1, zp1⟩ := quiet (f := 211) (e := Ev.call 212 16) proj_closed rfl rfl hp1
      obtain ⟨ci1, ti1, hti1, ki1⟩ := ins_trace (n := n) (o := o) (projL o v true K D)
        (insQ o acc (projL o v false K D))
      obtain ⟨cr, trr, hr, kr⟩ := genKid_trace D v t
        (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D))
      refine ⟨_, _, EvalT.caseCons (a := encL K) (b := encLL t) rfl
        (EvalT.letA (w := Val.bool false) rfl
          (EvalT.letC (vals := [encL D, encL K, Val.vtx v, Val.bool false]) rfl htp0
            (EvalT.letC (vals := [encL (projL o v false K D), encLL acc]) rfl hti0
              (EvalT.letC (vals := [Val.vtx v, encL K]) rfl htm
                (EvalT.ifF rfl
                  (EvalT.letA (w := Val.bool true) rfl
                    (EvalT.letC (vals := [encL D, encL K, Val.vtx v, Val.bool true]) rfl htp1
                      (EvalT.letC (vals := [encL (projL o v true K D),
                          encLL (insQ o acc (projL o v false K D))]) rfl hti1
                        (EvalT.letC (vals := [encL D, Val.vtx v, encLL t,
                            encLL (insQ o (insQ o acc (projL o v false K D))
                              (projL o v true K D))]) rfl hr
                          (EvalT.ret rfl)))))))))), ?_⟩
      show cnt (Ev.call 212 16)
        (Ev.call 213 211 :: (tp0 ++ (Ev.call 213 212 :: (ti0 ++ (Ev.call 213 4 :: (tm ++
          (Ev.call 213 211 :: (tp1 ++ (Ev.call 213 212 :: (ti1 ++
            (Ev.call 213 213 :: (trr ++ [])))))))))))) ≤ 2 * (t.length + 1)
      rw [cnt_cons_ne (by decide), cnt_append, zp0, cnt_cons_ne (by decide), cnt_append,
        cnt_cons_ne (by decide), cnt_append, zm, cnt_cons_ne (by decide), cnt_append, zp1,
        cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append, cnt_nil] <;> omega

/-- paper.tex 1899, second pass: provided the sum it computes is at most `n`, function 217 makes
exactly `|kids|` searches (calls of function 291) in total. -/
theorem sumKids_trace (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι))) (v : ι)
    (K : List ι) (e : Bool) : ∀ kids : List ι, (sumKidsL o F VT v K e kids).1 ≤ n →
    ∃ (c : ℕ) (tr : List Ev),
      EvalT n o prog 217
        (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL kids]) sumKidsBody
        (encEnt (sumKidsL o F VT v K e kids)) c tr ∧ cnt (Ev.call 217 291) tr = kids.length
  | [], _ => ⟨_, _, EvalT.caseNil rfl
      (EvalT.letA (w := numOf 0) (evalZero _)
        (EvalT.letA (w := Val.bool true) rfl
          (EvalT.letA (w := encEnt (0, true)) rfl (EvalT.ret rfl)))), rfl⟩
  | u :: t, hb => by
    obtain ⟨ca, ha, _⟩ := assoc_spec (n := n) (o := o) prog_hasTables encNP u
      (([], []) : List ι × List ι) F
    rw [← encF_eq] at ha
    obtain ⟨ta, hta, za⟩ := quiet (f := 210) (e := Ev.call 217 291) self210_closed rfl rfl ha
    obtain ⟨cp, hp, _⟩ := proj_spec (n := n) (o := o) prog_hasTables v e (nodeD o F u) K
    obtain ⟨tp, htp, zp⟩ := quiet (f := 211) (e := Ev.call 217 291) proj_closed rfl rfl hp
    obtain ⟨cv, hv, _⟩ := assoc_spec (n := n) (o := o) prog_hasTables encRowsN u
      ([] : List (Row ι)) VT
    obtain ⟨tv, htv, zv⟩ := quiet (f := 210) (e := Ev.call 217 291) self210_closed rfl rfl hv
    obtain ⟨cl, hl, _⟩ := look_spec (n := n) (o := o) prog_hasTables
      (projL o v e K (nodeD o F u)) (assocL o u [] VT)
    obtain ⟨tl, htl, zl⟩ := quiet (f := 291) (e := Ev.call 217 291) look_closed rfl rfl hl
    cases hlk : lookL o (projL o v e K (nodeD o F u)) (assocL o u [] VT) with
    | none =>
      have ev : sumKidsL o F VT v K e (u :: t) = ((sumKidsL o F VT v K e t).1, false) := by
        simp only [sumKidsL, hlk]
      rw [ev] at hb ⊢
      rw [hlk] at htl
      obtain ⟨cr, trr, hr, kr⟩ := sumKids_trace F VT v K e t hb
      refine ⟨_, _, EvalT.caseCons (a := Val.vtx u) (b := encL t) rfl
        (EvalT.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL t]) rfl hr
          (EvalT.letA (w := Val.nil) rfl
            (EvalT.letA (w := encNP (([], []) : List ι × List ι)) rfl
              (EvalT.letC (vals := [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)])
                  rfl hta
                (EvalT.letA (w := encL (nodeD o F u)) rfl
                  (EvalT.letC (vals := [encL (nodeD o F u), encL K, Val.vtx v, Val.bool e])
                      rfl htp
                    (EvalT.letC (vals := [encVT VT, Val.vtx u, Val.nil]) rfl htv
                      (EvalT.letC (vals := [encL (projL o v e K (nodeD o F u)),
                          encRowsN (assocL o u [] VT)]) rfl htl
                        (EvalT.letA (w := numOf (sumKidsL o F VT v K e t).1) rfl
                          (EvalT.letA (w := Val.bool (sumKidsL o F VT v K e t).2) rfl
                            (EvalT.caseNil rfl
                              (EvalT.letA (w := Val.bool false) rfl
                                (EvalT.letA
                                  (w := encEnt ((sumKidsL o F VT v K e t).1, false)) rfl
                                  (EvalT.ret rfl)))))))))))))), ?_⟩
      show cnt (Ev.call 217 291)
        (Ev.call 217 217 :: (trr ++ (Ev.call 217 210 :: (ta ++ (Ev.call 217 211 :: (tp ++
          (Ev.call 217 210 :: (tv ++ (Ev.call 217 291 :: (tl ++ [])))))))))) = t.length + 1
      rw [cnt_cons_ne (by decide), cnt_append, kr, cnt_cons_ne (by decide), cnt_append, za,
        cnt_cons_ne (by decide), cnt_append, zp, cnt_cons_ne (by decide), cnt_append, zv,
        cnt_cons_self, cnt_append, zl, cnt_nil] <;> omega
    | some x =>
      obtain ⟨s, f⟩ := x
      cases f with
      | true =>
        have ev : sumKidsL o F VT v K e (u :: t) =
            (s + (sumKidsL o F VT v K e t).1, (sumKidsL o F VT v K e t).2) := by
          simp only [sumKidsL, hlk, Bool.true_and]
        rw [ev] at hb ⊢
        rw [hlk] at htl
        have hb' : s + (sumKidsL o F VT v K e t).1 ≤ n := hb
        obtain ⟨cr, trr, hr, kr⟩ := sumKids_trace F VT v K e t (by omega)
        refine ⟨_, _, EvalT.caseCons (a := Val.vtx u) (b := encL t) rfl
          (EvalT.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL t]) rfl hr
            (EvalT.letA (w := Val.nil) rfl
              (EvalT.letA (w := encNP (([], []) : List ι × List ι)) rfl
                (EvalT.letC (vals := [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)])
                    rfl hta
                  (EvalT.letA (w := encL (nodeD o F u)) rfl
                    (EvalT.letC (vals := [encL (nodeD o F u), encL K, Val.vtx v, Val.bool e])
                        rfl htp
                      (EvalT.letC (vals := [encVT VT, Val.vtx u, Val.nil]) rfl htv
                        (EvalT.letC (vals := [encL (projL o v e K (nodeD o F u)),
                            encRowsN (assocL o u [] VT)]) rfl htl
                          (EvalT.letA (w := numOf (sumKidsL o F VT v K e t).1) rfl
                            (EvalT.letA (w := Val.bool (sumKidsL o F VT v K e t).2) rfl
                              (EvalT.caseCons (a := encEnt (s, true)) (b := Val.nil) rfl
                                (EvalT.letA (w := numOf s) rfl
                                  (EvalT.letA (w := Val.bool true) rfl
                                    (EvalT.letA
                                      (w := numOf (s + (sumKidsL o F VT v K e t).1))
                                      (evalAddN rfl rfl hb')
                                      (EvalT.ifT rfl
                                        (EvalT.letA (w := encEnt
                                            (s + (sumKidsL o F VT v K e t).1,
                                              (sumKidsL o F VT v K e t).2)) rfl
                                          (EvalT.ret rfl))))))))))))))))), ?_⟩
        show cnt (Ev.call 217 291)
          (Ev.call 217 217 :: (trr ++ (Ev.call 217 210 :: (ta ++ (Ev.call 217 211 :: (tp ++
            (Ev.call 217 210 :: (tv ++ (Ev.call 217 291 :: (tl ++ [])))))))))) = t.length + 1
        rw [cnt_cons_ne (by decide), cnt_append, kr, cnt_cons_ne (by decide), cnt_append, za,
          cnt_cons_ne (by decide), cnt_append, zp, cnt_cons_ne (by decide), cnt_append, zv,
          cnt_cons_self, cnt_append, zl, cnt_nil] <;> omega
      | false =>
        have ev : sumKidsL o F VT v K e (u :: t) =
            (s + (sumKidsL o F VT v K e t).1, false) := by
          simp only [sumKidsL, hlk, Bool.false_and]
        rw [ev] at hb ⊢
        rw [hlk] at htl
        have hb' : s + (sumKidsL o F VT v K e t).1 ≤ n := hb
        obtain ⟨cr, trr, hr, kr⟩ := sumKids_trace F VT v K e t (by omega)
        refine ⟨_, _, EvalT.caseCons (a := Val.vtx u) (b := encL t) rfl
          (EvalT.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL t]) rfl hr
            (EvalT.letA (w := Val.nil) rfl
              (EvalT.letA (w := encNP (([], []) : List ι × List ι)) rfl
                (EvalT.letC (vals := [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)])
                    rfl hta
                  (EvalT.letA (w := encL (nodeD o F u)) rfl
                    (EvalT.letC (vals := [encL (nodeD o F u), encL K, Val.vtx v, Val.bool e])
                        rfl htp
                      (EvalT.letC (vals := [encVT VT, Val.vtx u, Val.nil]) rfl htv
                        (EvalT.letC (vals := [encL (projL o v e K (nodeD o F u)),
                            encRowsN (assocL o u [] VT)]) rfl htl
                          (EvalT.letA (w := numOf (sumKidsL o F VT v K e t).1) rfl
                            (EvalT.letA (w := Val.bool (sumKidsL o F VT v K e t).2) rfl
                              (EvalT.caseCons (a := encEnt (s, false)) (b := Val.nil) rfl
                                (EvalT.letA (w := numOf s) rfl
                                  (EvalT.letA (w := Val.bool false) rfl
                                    (EvalT.letA
                                      (w := numOf (s + (sumKidsL o F VT v K e t).1))
                                      (evalAddN rfl rfl hb')
                                      (EvalT.ifF rfl
                                        (EvalT.letA (w := Val.bool false) rfl
                                          (EvalT.letA (w := encEnt
                                              (s + (sumKidsL o F VT v K e t).1, false)) rfl
                                            (EvalT.ret rfl)))))))))))))))))), ?_⟩
        show cnt (Ev.call 217 291)
          (Ev.call 217 217 :: (trr ++ (Ev.call 217 210 :: (ta ++ (Ev.call 217 211 :: (tp ++
            (Ev.call 217 210 :: (tv ++ (Ev.call 217 291 :: (tl ++ [])))))))))) = t.length + 1
        rw [cnt_cons_ne (by decide), cnt_append, kr, cnt_cons_ne (by decide), cnt_append, za,
          cnt_cons_ne (by decide), cnt_append, zp, cnt_cons_ne (by decide), cnt_append, zv,
          cnt_cons_self, cnt_append, zl, cnt_nil] <;> omega

/-- The end of function 218 has no event. -/
theorem cont_traceT {P : Prog} {g : ℕ} {ρ : Env ι n} {s0 s1 : ℕ} {f0 f1 : Bool}
    (h16 : ρ 16 = numOf s0) (h13 : ρ 13 = numOf s1) (h17 : ρ 17 = Val.bool f0)
    (h18 : ρ 18 = Val.bool f1) (b0 : s0 ≤ n) (b1 : s1 ≤ n) :
    EvalT n o P g ρ entryCont (encEnt (contL s0 f0 s1 f1)) (contCost s0 s1) [] := by
  have lt : evalAtom o ρ (.nLt 16 13) = some (Val.bool (decide (s0 < s1))) :=
    evalLtN h16 h13 b0 b1
  by_cases h : s0 < s1
  · have ev : contL s0 f0 s1 f1 = (s1, f1) := by
      simp only [contL, if_pos h]
    have ec : contCost s0 s1 = 4 := by
      simp only [contCost, if_pos h]
    rw [ev, ec]
    exact EvalT.letA (w := Val.bool (decide (s0 < s1))) lt
      (EvalT.ifT (congrArg Val.bool (decide_eq_true h))
        (EvalT.letA (w := encEnt (s1, f1)) (evalPair h13 h18) (EvalT.ret rfl)))
  · have eq : evalAtom o (ρ.set 19 (Val.bool (decide (s0 < s1)))) (.nEq 16 13) =
        some (Val.bool (decide (s0 = s1))) := evalEqN h16 h13 b0 b1
    by_cases h2 : s0 = s1
    · have ec : contCost s0 s1 = 7 := by
        simp only [contCost, if_neg h, if_pos h2]
      rw [ec]
      cases f0 with
      | true =>
        have ev : contL s0 true s1 f1 = (s0, true) := by
          simp only [contL, if_neg h, if_pos h2, Bool.true_or]
        rw [ev]
        exact EvalT.letA (w := Val.bool (decide (s0 < s1))) lt
          (EvalT.ifF (congrArg Val.bool (decide_eq_false h))
            (EvalT.letA (w := Val.bool (decide (s0 = s1))) eq
              (EvalT.ifT (congrArg Val.bool (decide_eq_true h2))
                (EvalT.ifT h17
                  (EvalT.letA (w := encEnt (s0, true)) (evalPair h16 h17) (EvalT.ret rfl))))))
      | false =>
        have ev : contL s0 false s1 f1 = (s0, f1) := by
          simp only [contL, if_neg h, if_pos h2, Bool.false_or]
        rw [ev]
        exact EvalT.letA (w := Val.bool (decide (s0 < s1))) lt
          (EvalT.ifF (congrArg Val.bool (decide_eq_false h))
            (EvalT.letA (w := Val.bool (decide (s0 = s1))) eq
              (EvalT.ifT (congrArg Val.bool (decide_eq_true h2))
                (EvalT.ifF h17
                  (EvalT.letA (w := encEnt (s0, f1)) (evalPair h16 h18) (EvalT.ret rfl))))))
    · have ev : contL s0 f0 s1 f1 = (s0, f0) := by
        simp only [contL, if_neg h, if_neg h2]
      have ec : contCost s0 s1 = 6 := by
        simp only [contCost, if_neg h, if_neg h2]
      rw [ev, ec]
      exact EvalT.letA (w := Val.bool (decide (s0 < s1))) lt
        (EvalT.ifF (congrArg Val.bool (decide_eq_false h))
          (EvalT.letA (w := Val.bool (decide (s0 = s1))) eq
            (EvalT.ifF (congrArg Val.bool (decide_eq_false h2))
              (EvalT.letA (w := encEnt (s0, f0)) (evalPair h16 h17) (EvalT.ret rfl)))))

/-- Function 218 makes at most `2 |kids|` searches in total (in the at most two sums of
function 217), when `EntryOK` holds: the exclusion sum is at most `n` and, if `v` is not in `K`,
one plus the inclusion sum is at most `n`. -/
theorem entry_trace (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι))) (A : List ι)
    (v : ι) (K kids : List ι) (ok : EntryOK o n F VT v K kids) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 218 (argsEnv [encF F, encVT VT, encL A, Val.vtx v, encL K, encL kids])
      entryBody (encEnt (entryL o F VT A v K kids)) c tr ∧
      cnt (Ev.call 217 291) tr ≤ 2 * kids.length := by
  obtain ⟨c0, t0, h0, k0⟩ := sumKids_trace (n := n) (o := o) F VT v K false kids ok.1
  obtain ⟨cm, hm, _⟩ := mem_spec n o v K
  obtain ⟨tm, htm, zm⟩ := quiet (f := 4) (e := Ev.call 217 291) self4_closed rfl rfl hm
  cases hq : memQ o K v with
  | true =>
    have ev : entryL o F VT A v K kids = sumKidsL o F VT v K false kids := by
      simp only [entryL, hq, cond_true]
    rw [ev]
    rw [hq] at htm
    refine ⟨_, _, EvalT.letA (w := Val.bool false) rfl
      (EvalT.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
          rfl h0
        (EvalT.letC (vals := [Val.vtx v, encL K]) rfl htm (EvalT.ifT rfl (EvalT.ret rfl)))), ?_⟩
    show cnt (Ev.call 217 291) (Ev.call 218 217 :: (t0 ++ (Ev.call 218 4 :: (tm ++ [])))) ≤
      2 * kids.length
    rw [cnt_cons_ne (by decide), cnt_append, k0, cnt_cons_ne (by decide), cnt_append, zm,
      cnt_nil] <;> omega
  | false =>
    have hb1 := ok.2 hq
    rw [hq] at htm
    obtain ⟨c1, t1, h1, k1⟩ := sumKids_trace (n := n) (o := o) F VT v K true kids (by omega)
    obtain ⟨ca, hma, _⟩ := mem_spec n o v A
    obtain ⟨tma, htma, zma⟩ := quiet (f := 4) (e := Ev.call 217 291) self4_closed rfl rfl hma
    cases hqa : memQ o A v with
    | true =>
      have ev : entryL o F VT A v K kids =
          contL (sumKidsL o F VT v K false kids).1 (sumKidsL o F VT v K false kids).2
            (1 + (sumKidsL o F VT v K true kids).1) false := by
        simp only [entryL, hq, hqa, cond_true, cond_false]
      rw [ev]
      rw [hqa] at htma
      refine ⟨_, _, EvalT.letA (w := Val.bool false) rfl
        (EvalT.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
            rfl h0
          (EvalT.letC (vals := [Val.vtx v, encL K]) rfl htm
            (EvalT.ifF rfl
              (EvalT.letA (w := Val.bool true) rfl
                (EvalT.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool true,
                    encL kids]) rfl h1
                  (EvalT.letA (w := numOf 1) (evalOne _ (by omega))
                    (EvalT.letA (w := numOf (sumKidsL o F VT v K true kids).1) rfl
                      (EvalT.letA (w := numOf (1 + (sumKidsL o F VT v K true kids).1))
                          (evalAddN rfl rfl hb1)
                        (EvalT.letA (w := Val.bool (sumKidsL o F VT v K true kids).2) rfl
                          (EvalT.letC (vals := [Val.vtx v, encL A]) rfl htma
                            (EvalT.letA (w := numOf (sumKidsL o F VT v K false kids).1) rfl
                              (EvalT.letA (w := Val.bool (sumKidsL o F VT v K false kids).2)
                                  rfl
                                (EvalT.ifT rfl
                                  (EvalT.letA (w := Val.bool false) rfl
                                    (cont_traceT rfl rfl rfl rfl ok.1 hb1))))))))))))))), ?_⟩
      show cnt (Ev.call 217 291)
        (Ev.call 218 217 :: (t0 ++ (Ev.call 218 4 :: (tm ++ (Ev.call 218 217 :: (t1 ++
          (Ev.call 218 4 :: (tma ++ [])))))))) ≤ 2 * kids.length
      rw [cnt_cons_ne (by decide), cnt_append, k0, cnt_cons_ne (by decide), cnt_append, zm,
        cnt_cons_ne (by decide), cnt_append, k1, cnt_cons_ne (by decide), cnt_append, zma,
        cnt_nil] <;> omega
    | false =>
      have ev : entryL o F VT A v K kids =
          contL (sumKidsL o F VT v K false kids).1 (sumKidsL o F VT v K false kids).2
            (1 + (sumKidsL o F VT v K true kids).1) (sumKidsL o F VT v K true kids).2 := by
        simp only [entryL, hq, hqa, cond_false]
      rw [ev]
      rw [hqa] at htma
      refine ⟨_, _, EvalT.letA (w := Val.bool false) rfl
        (EvalT.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
            rfl h0
          (EvalT.letC (vals := [Val.vtx v, encL K]) rfl htm
            (EvalT.ifF rfl
              (EvalT.letA (w := Val.bool true) rfl
                (EvalT.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool true,
                    encL kids]) rfl h1
                  (EvalT.letA (w := numOf 1) (evalOne _ (by omega))
                    (EvalT.letA (w := numOf (sumKidsL o F VT v K true kids).1) rfl
                      (EvalT.letA (w := numOf (1 + (sumKidsL o F VT v K true kids).1))
                          (evalAddN rfl rfl hb1)
                        (EvalT.letA (w := Val.bool (sumKidsL o F VT v K true kids).2) rfl
                          (EvalT.letC (vals := [Val.vtx v, encL A]) rfl htma
                            (EvalT.letA (w := numOf (sumKidsL o F VT v K false kids).1) rfl
                              (EvalT.letA (w := Val.bool (sumKidsL o F VT v K false kids).2)
                                  rfl
                                (EvalT.ifF rfl
                                  (EvalT.letA
                                      (w := Val.bool (sumKidsL o F VT v K true kids).2) rfl
                                    (cont_traceT rfl rfl rfl rfl ok.1 hb1))))))))))))))), ?_⟩
      show cnt (Ev.call 217 291)
        (Ev.call 218 217 :: (t0 ++ (Ev.call 218 4 :: (tm ++ (Ev.call 218 217 :: (t1 ++
          (Ev.call 218 4 :: (tma ++ [])))))))) ≤ 2 * kids.length
      rw [cnt_cons_ne (by decide), cnt_append, k0, cnt_cons_ne (by decide), cnt_append, zm,
        cnt_cons_ne (by decide), cnt_append, k1, cnt_cons_ne (by decide), cnt_append, zma,
        cnt_nil] <;> omega

/-- paper.tex 1899, second pass: function 219 makes at most `|Ks| · 2 |kids|` searches (calls of
function 291 by function 217) in total, when `EntryOK` holds for every stored set. -/
theorem rowsFor_trace (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι)))
    (A : List ι) (v : ι) (kids : List ι) : ∀ Ks : List (List ι),
    (∀ K, K ∈ Ks → EntryOK o n F VT v K kids) → ∃ (c : ℕ) (tr : List Ev),
      EvalT n o prog 219
        (argsEnv [encF F, encVT VT, encL A, Val.vtx v, encL kids, encLL Ks]) rowsForBody
        (encRowsN (rowsForL o F VT A v kids Ks)) c tr ∧
      cnt (Ev.call 217 291) tr ≤ Ks.length * (2 * kids.length)
  | [], _ => ⟨_, _, EvalT.caseNil rfl (EvalT.ret rfl), Nat.zero_le _⟩
  | K :: t, hK => by
    obtain ⟨cr, trr, hr, kr⟩ := rowsFor_trace F VT A v kids t
      (fun K' h => hK K' (List.mem_cons_of_mem _ h))
    obtain ⟨ce, te, he, ke⟩ := entry_trace (n := n) (o := o) F VT A v K kids
      (hK K List.mem_cons_self)
    refine ⟨_, _, EvalT.caseCons (a := encL K) (b := encLL t) rfl
      (EvalT.letC (vals := [encF F, encVT VT, encL A, Val.vtx v, encL kids, encLL t]) rfl hr
        (EvalT.letC (vals := [encF F, encVT VT, encL A, Val.vtx v, encL K, encL kids]) rfl he
          (EvalT.letA (w := encRowN (K, entryL o F VT A v K kids)) rfl
            (EvalT.letA (w := encRowsN ((K, entryL o F VT A v K kids) ::
                rowsForL o F VT A v kids t)) rfl (EvalT.ret rfl))))), ?_⟩
    show cnt (Ev.call 217 291)
      (Ev.call 219 219 :: (trr ++ (Ev.call 219 218 :: (te ++ [])))) ≤
        (t.length + 1) * (2 * kids.length)
    have ar : (t.length + 1) * (2 * kids.length) =
        t.length * (2 * kids.length) + 2 * kids.length := by ring
    rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append, cnt_nil]
      <;> omega

end Generic

end EHFPaper.Lang
