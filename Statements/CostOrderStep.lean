import Statements.CostOrderMath
import Statements.CostTrace

/-!
# Operation count of sec:time: after a deletion (paper.tex 1826), number of searches (1766)

paper.tex 1826: after a deletion, the new components and their neighborhoods are found in
quadratic time. In the ordering procedure of `CostProgC` the components of `H[C \ {v}]` are
found by function 21 and put in the fixed order by function 303; the neighborhood `N_H(D)` of a
component is computed by function 301. `roundRecompute` states the step counts, for all graphs.
paper.tex 1766: the procedure makes at most one search before appending each vertex;
`searchCalls` bounds the number of searches of a run by its number of appends plus one, and
both numbers by `|U|`.
-/

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- paper.tex 1826: for a component `C ⊆ U` and a vertex `v`, with `u = |U|`: (1) functions 21
and 303 compute the components of `H[C \ {v}]`, each in the fixed order and in order of least
label, in at most `43 (u+1)^2` steps together; (2) function 301 computes the neighborhood
`N_H(D)` of a component `D` in at most `u (10 |D| + 15) + 2` steps; (3) the bounds of (2) for
all components add up to at most `27 (u+1)^2`. -/
def roundRecompute : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (U C : Finset V) (v : V), C ⊆ U →
    (∃ (comps : List (List V)) (k1 k2 : ℕ),
      Eval n (oracleOf G) prog
        (argsEnv [encL (sortSet (C.erase v)), encL (sortSet (C.erase v))]) compsBody
        (encLL comps) k1 ∧
      Eval n (oracleOf G) prog (argsEnv [encL (sortSet (C.erase v)), encLL comps]) sortEachBody
        (encLL ((scanPieces G (C.erase v)).map sortSet)) k2 ∧
      k1 + k2 ≤ 43 * (U.card + 1) ^ 2) ∧
    (∀ D, D ∈ scanPieces G (C.erase v) → ∃ k,
      Eval n (oracleOf G) prog (argsEnv [encL (sortSet U), encL (sortSet D)]) rimBody
        (encL (sortSet (rim G U D))) k ∧ k ≤ U.card * (10 * D.card + 15) + 2) ∧
    ((scanPieces G (C.erase v)).map (fun D => U.card * (10 * D.card + 15) + 2)).sum ≤
      27 * (U.card + 1) ^ 2

theorem sum_rim_bound {V : Type} (a : ℕ) : ∀ (L : List (Finset V)), (∀ D ∈ L, D.Nonempty) →
    (L.map (fun D => a * (10 * D.card + 15) + 2)).sum ≤
      (25 * a + 2) * (L.map Finset.card).sum
  | [], _ => by simp
  | D :: t, h => by
    have ih := sum_rim_bound a t (fun E hE => h E (List.mem_cons_of_mem _ hE))
    have hd : 1 ≤ D.card := Finset.card_pos.mpr (h D List.mem_cons_self)
    have m : a * 1 ≤ a * D.card := Nat.mul_le_mul_left a hd
    have e1 : a * (10 * D.card + 15) = 10 * (a * D.card) + 15 * a := by ring
    have e2 : (25 * a + 2) * (D.card + (t.map Finset.card).sum) =
        25 * (a * D.card) + 2 * D.card + (25 * a + 2) * (t.map Finset.card).sum := by ring
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    omega

/-- paper.tex 1826. -/
theorem roundRecompute_holds : roundRecompute := by
  intro V _ _ G _ n U C v sub
  have cu : (C.erase v).card ≤ U.card :=
    Finset.card_le_card ((Finset.erase_subset v C).trans sub)
  have len : (sortSet (C.erase v)).length = (C.erase v).card := Finset.length_sort (· ≤ ·)
  have sq : (U.card + 1) ^ 2 = U.card * U.card + 2 * U.card + 1 := by ring
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c1, h1, b1⟩ := comps_spec n (oracleOf G) U.card (sortSet (C.erase v))
      (sortSet (C.erase v)) (by rw [len]; exact cu)
    obtain ⟨c2, h2, b2⟩ := sortEach_spec n (oracleOf G) (sortSet (C.erase v))
      (compsL (oracleOf G) (sortSet (C.erase v)) (sortSet (C.erase v)))
    rw [sortEach_oracle] at h2
    have s1 := sumLen1_comps (oracleOf G) (sortSet (C.erase v)) (sortSet (C.erase v))
    have m1 : (sortSet (C.erase v)).length * (13 * U.card + 29) ≤
        U.card * (13 * U.card + 29) := Nat.mul_le_mul_right _ (by omega)
    have m2 : (sortSet (C.erase v)).length *
        (9 * sumLen1 (compsL (oracleOf G) (sortSet (C.erase v)) (sortSet (C.erase v)))) ≤
        U.card * (9 * (2 * U.card)) := Nat.mul_le_mul (by omega) (by omega)
    have e1 : U.card * (13 * U.card + 29) = 13 * (U.card * U.card) + 29 * U.card := by ring
    have e2 : U.card * (9 * (2 * U.card)) = 18 * (U.card * U.card) := by ring
    exact ⟨_, c1, c2, h1, h2, by omega⟩
  · intro D _
    obtain ⟨k, h, b⟩ := rim_spec n (oracleOf G) (sortSet D) (sortSet U)
    rw [rimL_oracle] at h
    have lu : (sortSet U).length = U.card := Finset.length_sort (· ≤ ·)
    have ld : (sortSet D).length = D.card := Finset.length_sort (· ≤ ·)
    rw [lu, ld] at b
    exact ⟨k, h, b⟩
  · obtain ⟨parts, pieces⟩ := scanPieces_spec G (C.erase v)
    have total := sum_rim_bound U.card (scanPieces G (C.erase v))
      (fun D hD => (pieces D hD).2.1.1)
    rw [parts_card G parts] at total
    have m : (25 * U.card + 2) * (C.erase v).card ≤ (25 * U.card + 2) * U.card :=
      Nat.mul_le_mul_left _ cu
    have e : (25 * U.card + 2) * U.card = 25 * (U.card * U.card) + 2 * U.card := by ring
    omega

/-! ## The number of searches of the ordering procedure (paper.tex 1766) -/

/-- paper.tex 1766, aggregate form: in every run of the ordering procedure (function 307) on the
sorted list of `U`, the number of calls of the search for a balanced separator (function 35)
by function 302 is at most one more than the number of calls of the appending function 305 by
function 306; both numbers are at most `|U|`; and when the run returns an ordering, the number
of appends is its length and bounds the number of searches. The order of these events (one
search before each append, and possibly one last search) is `searchCallsByRound`
(`CostCountB`). All graphs and all `U`. -/
def searchCalls : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
    EvalT (Fintype.card V) (oracleOf G) prog 307 (argsEnv [encL (sortSet U)]) (prog 307) v k tr →
      cnt (Ev.call 302 35) tr ≤ cnt (Ev.call 306 305) tr + 1 ∧
      cnt (Ev.call 306 305) tr ≤ U.card ∧
      cnt (Ev.call 302 35) tr ≤ U.card ∧
      ∀ ord : List V, v = encO (some ord) →
        cnt (Ev.call 306 305) tr = ord.length ∧ cnt (Ev.call 302 35) tr ≤ ord.length

/-- The functions 0-35, 300, 301, 303 and 304: they call neither function 302 nor
function 306. -/
def pLow (f : ℕ) : Bool := decide (f < 36) || f == 300 || f == 301 || f == 303 || f == 304

theorem low_closed : ∀ f, pLow f = true → Expr.callsOnly pLow (prog f) = true := by
  intro f hf
  have h2 : ((((decide (f < 36) || f == 300) || f == 301) || f == 303) || f == 304) = true := hf
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h2
  rcases h2 with (((h | h) | h) | h) | h
  · have h3 : f < 36 := of_decide_eq_true h
    interval_cases f <;> first | exact only_units _ _ | rfl
  · have e : f = 300 := eq_of_beq h
    subst e
    rfl
  · have e : f = 301 := eq_of_beq h
    subst e
    rfl
  · have e : f = 303 := eq_of_beq h
    subst e
    rfl
  · have e : f = 304 := eq_of_beq h
    subst e
    rfl

section Counts

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- A run of one of the functions of `pLow` has none of the two counted events. -/
theorem low_zero {ρ : Env ι n} {e : Expr} {v : Val ι n} {c : ℕ} (h : Eval n o prog ρ e v c)
    (f : ℕ) (hf : pLow f = true) (he : Expr.callsOnly pLow e = true) :
    ∃ tr, EvalT n o prog f ρ e v c tr ∧ cnt (Ev.call 302 35) tr = 0 ∧
      cnt (Ev.call 306 305) tr = 0 := by
  obtain ⟨tr, ht⟩ := Eval.toEvalT h f
  have z := EvalT.callers (p := pLow) low_closed ht hf he
  exact ⟨tr, ht, cnt_zero (p := pLow) rfl tr z, cnt_zero (p := pLow) rfl tr z⟩

/-- Function 302 calls function 35 exactly once. -/
theorem block_trace (U D : List ι) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 302 (argsEnv [encL U, encL D]) blockBody (encO (blockL o U D)) c tr ∧
      cnt (Ev.call 302 35) tr = 1 ∧ cnt (Ev.call 306 305) tr = 0 := by
  obtain ⟨c1, e1, _⟩ := rim_spec n o D U
  obtain ⟨c2, e2, _⟩ := app_spec n o D (rimL o U D)
  obtain ⟨c3, e3, _⟩ := keep_spec n o (D ++ rimL o U D) U
  obtain ⟨c4, e4, _⟩ := sep_spec n o (U.filter (memQ o (D ++ rimL o U D))) (rimL o U D)
  obtain ⟨t1, h1, x1, y1⟩ := low_zero n o e1 301 rfl rfl
  obtain ⟨t2, h2, x2, y2⟩ := low_zero n o e2 0 rfl rfl
  obtain ⟨t3, h3, x3, y3⟩ := low_zero n o e3 5 rfl rfl
  obtain ⟨t4, h4, x4, y4⟩ := low_zero n o e4 35 rfl rfl
  cases hs : sepL o (U.filter (memQ o (D ++ rimL o U D))) (rimL o U D) with
  | none =>
    have e : blockL o U D = none := by
      unfold blockL
      rw [hs] <;> rfl
    rw [e]
    rw [hs] at h4
    exact ⟨_, _, EvalT.letC (vals := [encL U, encL D]) rfl h1
      (EvalT.letC (vals := [encL D, encL (rimL o U D)]) rfl h2
        (EvalT.letC (vals := [encL U, encL (D ++ rimL o U D)]) rfl h3
          (EvalT.letC (vals := [encL (U.filter (memQ o (D ++ rimL o U D))),
              encL (rimL o U D)]) rfl h4
            (EvalT.caseNil rfl (EvalT.ret rfl))))),
      by simp [cnt_cons, cnt_append, cnt_nil, x1, x2, x3, x4],
      by simp [cnt_cons, cnt_append, cnt_nil, y1, y2, y3, y4]⟩
  | some Z =>
    have e : blockL o U D = some (retainL D (D.filter (memQ o Z))) := by
      unfold blockL
      rw [hs] <;> rfl
    rw [e]
    rw [hs] at h4
    obtain ⟨c5, e5, _⟩ := keep_spec n o Z D
    obtain ⟨t5, h5, x5, y5⟩ := low_zero n o e5 5 rfl rfl
    cases ht : D.filter (memQ o Z) with
    | nil =>
      rw [ht] at h5
      cases D with
      | nil =>
        exact ⟨_, _, EvalT.letC (vals := [encL U, encL []]) rfl h1
          (EvalT.letC (vals := [encL [], encL (rimL o U [])]) rfl h2
            (EvalT.letC (vals := [encL U, encL ([] ++ rimL o U [])]) rfl h3
              (EvalT.letC (vals := [encL (U.filter (memQ o ([] ++ rimL o U []))),
                  encL (rimL o U [])]) rfl h4
                (EvalT.caseCons (a := encL Z) (b := Val.nil) rfl
                  (EvalT.letC (vals := [encL [], encL Z]) rfl h5
                    (EvalT.caseNil rfl
                      (EvalT.caseNil rfl
                        (EvalT.letA (w := Val.cons Val.nil Val.nil) rfl
                          (EvalT.ret rfl))))))))),
          by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x2, x3, x4, x5],
          by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y2, y3, y4, y5]⟩
      | cons d D' =>
        exact ⟨_, _, EvalT.letC (vals := [encL U, encL (d :: D')]) rfl h1
          (EvalT.letC (vals := [encL (d :: D'), encL (rimL o U (d :: D'))]) rfl h2
            (EvalT.letC (vals := [encL U, encL ((d :: D') ++ rimL o U (d :: D'))]) rfl h3
              (EvalT.letC (vals := [encL (U.filter (memQ o ((d :: D') ++ rimL o U (d :: D')))),
                  encL (rimL o U (d :: D'))]) rfl h4
                (EvalT.caseCons (a := encL Z) (b := Val.nil) rfl
                  (EvalT.letC (vals := [encL (d :: D'), encL Z]) rfl h5
                    (EvalT.caseNil rfl
                      (EvalT.caseCons (a := Val.vtx d) (b := encL D') rfl
                        (EvalT.letA (w := encL [d]) rfl
                          (EvalT.letA (w := encO (some [d])) rfl (EvalT.ret rfl)))))))))),
          by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x2, x3, x4, x5],
          by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y2, y3, y4, y5]⟩
    | cons x w =>
      rw [ht] at h5
      exact ⟨_, _, EvalT.letC (vals := [encL U, encL D]) rfl h1
        (EvalT.letC (vals := [encL D, encL (rimL o U D)]) rfl h2
          (EvalT.letC (vals := [encL U, encL (D ++ rimL o U D)]) rfl h3
            (EvalT.letC (vals := [encL (U.filter (memQ o (D ++ rimL o U D))),
                encL (rimL o U D)]) rfl h4
              (EvalT.caseCons (a := encL Z) (b := Val.nil) rfl
                (EvalT.letC (vals := [encL D, encL Z]) rfl h5
                  (EvalT.caseCons (a := Val.vtx x) (b := encL w) rfl
                    (EvalT.letA (w := Val.nil) rfl
                      (EvalT.letA (w := encO (some (x :: w))) rfl (EvalT.ret rfl))))))))),
        by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x2, x3, x4, x5],
        by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y2, y3, y4, y5]⟩

/-- Function 305 has the counted events of its call of function 306. -/
theorem adv_trace (cl U C T : List ι) (v : ι) (rest : List (List ι × List ι))
    {c5 : ℕ} {t5 : List Ev}
    (h5 : EvalT n o prog 306 (argsEnv [encL cl, encL U, encQ (nextQ o C T v rest)]) orderBody
      (encO (orderL o cl U (nextQ o C T v rest))) c5 t5) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 305 (argsEnv [encL cl, encL U, encL C, encL T, Val.vtx v, encQ rest]) advBody
      (encO ((orderL o cl U (nextQ o C T v rest)).map (List.cons v))) c tr ∧
      cnt (Ev.call 302 35) tr = cnt (Ev.call 302 35) t5 ∧
      cnt (Ev.call 306 305) tr = cnt (Ev.call 306 305) t5 := by
  obtain ⟨c1, e1, _⟩ := keepNot_spec n o [v] C
  obtain ⟨c2, e2, _⟩ := comps_spec n o (C.filter (nmemQ o [v])).length
    (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])) (Nat.le_refl _)
  obtain ⟨c3, e3, _⟩ := sortEach_spec n o (C.filter (nmemQ o [v]))
    (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))
  obtain ⟨c4, e4, _⟩ := pairAll_spec n o T rest (sortEachL o (C.filter (nmemQ o [v]))
    (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v]))))
  obtain ⟨t1, h1, x1, y1⟩ := low_zero n o e1 26 rfl rfl
  obtain ⟨t2, h2, x2, y2⟩ := low_zero n o e2 21 rfl rfl
  obtain ⟨t3, h3, x3, y3⟩ := low_zero n o e3 303 rfl rfl
  obtain ⟨t4, h4, x4, y4⟩ := low_zero n o e4 304 rfl rfl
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
      by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x2, x3, x4],
      by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y2, y3, y4]⟩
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
      by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x2, x3, x4],
      by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y2, y3, y4]⟩

/-- The length of a successful result of a round that appends `v`. -/
theorem map_cons_some {v : ι} {r : Option (List ι)} {ord : List ι}
    (h : r.map (List.cons v) = some ord) : ∃ out, r = some out ∧ ord.length = out.length + 1 := by
  cases r with
  | none =>
    have h' : (none : Option (List ι)) = some ord := h
    cases h'
  | some out =>
    have h' : some (v :: out) = some ord := h
    cases h'
    exact ⟨out, rfl, rfl⟩

/-- Function 306: with `s` calls of function 35 and `a` calls of function 305, `s ≤ a + 1`,
both are at most the length of the clock, and on success `s ≤ a` and `a` is the length of the
result. -/
theorem order_trace : ∀ (clock U : List ι) (q : List (List ι × List ι)),
    ∃ (c : ℕ) (tr : List Ev),
      EvalT n o prog 306 (argsEnv [encL clock, encL U, encQ q]) orderBody
        (encO (orderL o clock U q)) c tr ∧
      cnt (Ev.call 302 35) tr ≤ cnt (Ev.call 306 305) tr + 1 ∧
      cnt (Ev.call 306 305) tr ≤ clock.length ∧
      cnt (Ev.call 302 35) tr ≤ clock.length ∧
      ∀ ord, orderL o clock U q = some ord →
        cnt (Ev.call 302 35) tr ≤ cnt (Ev.call 306 305) tr ∧
          cnt (Ev.call 306 305) tr = ord.length
  | [], U, [] => by
    have key : ∃ (c : ℕ) (tr : List Ev),
        EvalT n o prog 306 (argsEnv [encL [], encL U, encQ []]) orderBody
          (encO (orderL o [] U [])) c tr ∧
        cnt (Ev.call 302 35) tr = 0 ∧ cnt (Ev.call 306 305) tr = 0 :=
      ⟨_, _, EvalT.caseNil rfl (EvalT.letA (w := Val.cons Val.nil Val.nil) rfl (EvalT.ret rfl)),
        by simp [cnt_nil, atomEv], by simp [cnt_nil, atomEv]⟩
    obtain ⟨c, tr, h, s0, a0⟩ := key
    refine ⟨c, tr, h, by omega, by omega, by omega, ?_⟩
    intro ord hord
    have h' : (some [] : Option (List ι)) = some ord := hord
    cases h'
    exact ⟨by omega, a0⟩
  | k :: cl, U, [] => by
    have key : ∃ (c : ℕ) (tr : List Ev),
        EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ []]) orderBody
          (encO (orderL o (k :: cl) U [])) c tr ∧
        cnt (Ev.call 302 35) tr = 0 ∧ cnt (Ev.call 306 305) tr = 0 :=
      ⟨_, _, EvalT.caseNil rfl (EvalT.letA (w := Val.cons Val.nil Val.nil) rfl (EvalT.ret rfl)),
        by simp [cnt_nil, atomEv], by simp [cnt_nil, atomEv]⟩
    obtain ⟨c, tr, h, s0, a0⟩ := key
    refine ⟨c, tr, h, by omega, by omega, by omega, ?_⟩
    intro ord hord
    have h' : (some [] : Option (List ι)) = some ord := hord
    cases h'
    exact ⟨by omega, a0⟩
  | [], U, e :: rest => by
    have key : ∃ (c : ℕ) (tr : List Ev),
        EvalT n o prog 306 (argsEnv [encL [], encL U, encQ (e :: rest)]) orderBody
          (encO (orderL o [] U (e :: rest))) c tr ∧
        cnt (Ev.call 302 35) tr = 0 ∧ cnt (Ev.call 306 305) tr = 0 :=
      ⟨_, _, EvalT.caseCons (a := Val.pair (encL e.1) (encL e.2)) (b := encQ rest) rfl
        (EvalT.caseNil rfl (EvalT.ret rfl)), by simp [cnt_nil], by simp [cnt_nil]⟩
    obtain ⟨c, tr, h, s0, a0⟩ := key
    refine ⟨c, tr, h, by omega, by omega, by omega, ?_⟩
    intro ord hord
    have h' : (none : Option (List ι)) = some ord := hord
    cases h'
  | k :: cl, U, (C, T) :: rest => by
    obtain ⟨c1, e1, _⟩ := keep_spec n o T C
    obtain ⟨t1, h1, x1, y1⟩ := low_zero n o e1 5 rfl rfl
    have len : (k :: cl).length = cl.length + 1 := rfl
    cases hk : C.filter (memQ o T) with
    | cons v w =>
      rw [hk] at h1
      obtain ⟨c5, t5, h5, i1, i2, i3, i4⟩ := order_trace cl U (nextQ o C T v rest)
      obtain ⟨c3, t3, h3, x3, y3⟩ := adv_trace n o cl U C T v rest h5
      rw [orderL_keep o k cl U C T rest hk]
      have key : ∃ (c : ℕ) (tr : List Ev),
          EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ ((C, T) :: rest)]) orderBody
            (encO ((orderL o cl U (nextQ o C T v rest)).map (List.cons v))) c tr ∧
          cnt (Ev.call 302 35) tr = cnt (Ev.call 302 35) t5 ∧
          cnt (Ev.call 306 305) tr = cnt (Ev.call 306 305) t5 + 1 :=
        ⟨_, _, EvalT.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
          (EvalT.caseCons (a := Val.vtx k) (b := encL cl) rfl
            (EvalT.letA (w := encL C) rfl
              (EvalT.letA (w := encL T) rfl
                (EvalT.letC (vals := [encL C, encL T]) rfl h1
                  (EvalT.caseCons (a := Val.vtx v) (b := encL w) rfl
                    (EvalT.letC (vals := [encL cl, encL U, encL C, encL T, Val.vtx v, encQ rest])
                      rfl h3 (EvalT.ret rfl))))))),
          by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x3] <;> omega,
          by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y3] <;> omega⟩
      obtain ⟨c, tr, h, es, ea⟩ := key
      refine ⟨c, tr, h, by omega, by omega, by omega, ?_⟩
      intro ord hord
      obtain ⟨out, ho, hl⟩ := map_cons_some hord
      obtain ⟨j1, j2⟩ := i4 out ho
      exact ⟨by omega, by omega⟩
    | nil =>
      rw [hk] at h1
      obtain ⟨c4, t4, h4, x4, y4⟩ := block_trace n o U C
      cases hb : blockL o U C with
      | none =>
        rw [hb] at h4
        rw [orderL_none o k cl U C T rest hk hb]
        have key : ∃ (c : ℕ) (tr : List Ev),
            EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ ((C, T) :: rest)])
              orderBody (encO none) c tr ∧
            cnt (Ev.call 302 35) tr = 1 ∧ cnt (Ev.call 306 305) tr = 0 :=
          ⟨_, _, EvalT.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
            (EvalT.caseCons (a := Val.vtx k) (b := encL cl) rfl
              (EvalT.letA (w := encL C) rfl
                (EvalT.letA (w := encL T) rfl
                  (EvalT.letC (vals := [encL C, encL T]) rfl h1
                    (EvalT.caseNil rfl
                      (EvalT.letC (vals := [encL U, encL C]) rfl h4
                        (EvalT.caseNil rfl (EvalT.ret rfl)))))))),
            by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x4],
            by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y4]⟩
        obtain ⟨c, tr, h, es, ea⟩ := key
        refine ⟨c, tr, h, by omega, by omega, by omega, ?_⟩
        intro ord hord
        cases hord
      | some T' =>
        rw [hb] at h4
        obtain ⟨c6, e6, _⟩ := keep_spec n o T' C
        obtain ⟨t6, h6, x6, y6⟩ := low_zero n o e6 5 rfl rfl
        cases hk2 : C.filter (memQ o T') with
        | nil =>
          rw [hk2] at h6
          rw [orderL_stuck o k cl U C T rest hk hb hk2]
          have key : ∃ (c : ℕ) (tr : List Ev),
              EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ ((C, T) :: rest)])
                orderBody (encO none) c tr ∧
              cnt (Ev.call 302 35) tr = 1 ∧ cnt (Ev.call 306 305) tr = 0 :=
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
              by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x4, x6],
              by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y4, y6]⟩
          obtain ⟨c, tr, h, es, ea⟩ := key
          refine ⟨c, tr, h, by omega, by omega, by omega, ?_⟩
          intro ord hord
          cases hord
        | cons v w =>
          rw [hk2] at h6
          obtain ⟨c5, t5, h5, i1, i2, i3, i4⟩ := order_trace cl U (nextQ o C T' v rest)
          obtain ⟨c3, t3, h3, x3, y3⟩ := adv_trace n o cl U C T' v rest h5
          rw [orderL_fresh o k cl U C T rest hk hb hk2]
          have key : ∃ (c : ℕ) (tr : List Ev),
              EvalT n o prog 306 (argsEnv [encL (k :: cl), encL U, encQ ((C, T) :: rest)])
                orderBody
                (encO ((orderL o cl U (nextQ o C T' v rest)).map (List.cons v))) c tr ∧
              cnt (Ev.call 302 35) tr = cnt (Ev.call 302 35) t5 + 1 ∧
              cnt (Ev.call 306 305) tr = cnt (Ev.call 306 305) t5 + 1 :=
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
              by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x4, x6, x3] <;> omega,
              by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y4, y6, y3] <;> omega⟩
          obtain ⟨c, tr, h, es, ea⟩ := key
          refine ⟨c, tr, h, by omega, by omega, by omega, ?_⟩
          intro ord hord
          obtain ⟨out, ho, hl⟩ := map_cons_some hord
          obtain ⟨j1, j2⟩ := i4 out ho
          exact ⟨by omega, by omega⟩

/-- Function 307: the counts of its call of function 306. -/
theorem proc_trace (U : List ι) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 307 (argsEnv [encL U]) procBody (encO (procL o U)) c tr ∧
      cnt (Ev.call 302 35) tr ≤ cnt (Ev.call 306 305) tr + 1 ∧
      cnt (Ev.call 306 305) tr ≤ U.length ∧
      cnt (Ev.call 302 35) tr ≤ U.length ∧
      ∀ ord, procL o U = some ord →
        cnt (Ev.call 302 35) tr ≤ cnt (Ev.call 306 305) tr ∧
          cnt (Ev.call 306 305) tr = ord.length := by
  obtain ⟨c1, e1, _⟩ := comps_spec n o U.length U U (Nat.le_refl _)
  obtain ⟨c2, e2, _⟩ := sortEach_spec n o U (compsL o U U)
  obtain ⟨c3, e3, _⟩ := pairAll_spec n o [] [] (sortEachL o U (compsL o U U))
  obtain ⟨t1, h1, x1, y1⟩ := low_zero n o e1 21 rfl rfl
  obtain ⟨t2, h2, x2, y2⟩ := low_zero n o e2 303 rfl rfl
  obtain ⟨t3, h3, x3, y3⟩ := low_zero n o e3 304 rfl rfl
  obtain ⟨c4, t4, h4, i1, i2, i3, i4⟩ := order_trace n o U U
    (pairAllL (sortEachL o U (compsL o U U)) [] [])
  have key : ∃ (c : ℕ) (tr : List Ev),
      EvalT n o prog 307 (argsEnv [encL U]) procBody (encO (procL o U)) c tr ∧
      cnt (Ev.call 302 35) tr = cnt (Ev.call 302 35) t4 ∧
      cnt (Ev.call 306 305) tr = cnt (Ev.call 306 305) t4 :=
    ⟨_, _, EvalT.letC (vals := [encL U, encL U]) rfl h1
      (EvalT.letC (vals := [encL U, encLL (compsL o U U)]) rfl h2
        (EvalT.letA (w := Val.nil) rfl
          (EvalT.letC (vals := [encLL (sortEachL o U (compsL o U U)), encL [], encQ []]) rfl h3
            (EvalT.letC (vals := [encL U, encL U,
                encQ (pairAllL (sortEachL o U (compsL o U U)) [] [])]) rfl h4
              (EvalT.ret rfl))))),
      by simp [cnt_cons, cnt_append, cnt_nil, atomEv, x1, x2, x3],
      by simp [cnt_cons, cnt_append, cnt_nil, atomEv, y1, y2, y3]⟩
  obtain ⟨c, tr, h, es, ea⟩ := key
  refine ⟨c, tr, h, by omega, by omega, by omega, ?_⟩
  intro ord hord
  obtain ⟨j1, j2⟩ := i4 ord hord
  exact ⟨by omega, by omega⟩

/-- Lists with the same code have the same length. -/
theorem encL_length : ∀ a b : List ι, (encL a : Val ι n) = encL b → a.length = b.length
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h' : (Val.nil : Val ι n) = Val.cons (Val.vtx b) (encL t) := h
    cases h'
  | a :: s, [], h => by
    have h' : (Val.cons (Val.vtx a) (encL s) : Val ι n) = Val.nil := h
    cases h'
  | a :: s, b :: t, h => by
    have h' : (Val.cons (Val.vtx a) (encL s) : Val ι n) = Val.cons (Val.vtx b) (encL t) := h
    have ih := encL_length s t (Val.cons.inj h').2
    show s.length + 1 = t.length + 1
    omega

end Counts

/-- paper.tex 1766. -/
theorem searchCalls_holds : searchCalls := by
  intro V _ _ G _ U v k tr hrun
  obtain ⟨c0, tr0, h0, i1, i2, i3, i4⟩ :=
    proc_trace (Fintype.card V) (oracleOf G) (sortSet U)
  obtain ⟨ev, _, et⟩ := h0.det hrun
  have hl : (sortSet U).length = U.card := Finset.length_sort (· ≤ ·)
  rw [hl] at i2 i3
  rw [← et]
  refine ⟨i1, i2, i3, ?_⟩
  intro ord hv
  rw [hv] at ev
  cases hp : procL (oracleOf G) (sortSet U) with
  | none =>
    rw [hp] at ev
    have ev' : (Val.nil : Val V (Fintype.card V)) = Val.cons (encL ord) Val.nil := ev
    cases ev'
  | some out =>
    rw [hp] at ev
    have ev' : (Val.cons (encL out) Val.nil : Val V (Fintype.card V)) =
        Val.cons (encL ord) Val.nil := ev
    have ll := encL_length (Fintype.card V) out ord (Val.cons.inj ev').1
    obtain ⟨j1, j2⟩ := i4 out hp
    exact ⟨by omega, by omega⟩

end EHFPaper.Lang
