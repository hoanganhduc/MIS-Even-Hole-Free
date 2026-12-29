import Statements.CostSepBound

/-!
# Operation count of sec:time: the ordering procedure (paper.tex 960-986, 1766-1828)

The list functions computed by functions 300-307 of `prog` (`CostProgC`), and, for an
arbitrary oracle, the evaluation of these functions with the number of steps. The relation to
`OrderRun`, `ProcedureOrder` and to failing runs is in `CostOrderMath`.
-/

namespace EHFPaper.Lang

/-- The test of function 300: is `v` adjacent to some member of the list? -/
def anyAdjQ {ι : Type} (o : Oracle ι) (v : ι) : List ι → Bool
  | [] => false
  | a :: t => o.adj v a || anyAdjQ o v t

/-- The test of function 301. -/
def rimQ {ι : Type} (o : Oracle ι) (D : List ι) (u : ι) : Bool := !memQ o D u && anyAdjQ o u D

/-- Function 301: the members of `U` outside `D` with a neighbor in `D`. -/
def rimL {ι : Type} (o : Oracle ι) (U D : List ι) : List ι := U.filter (rimQ o D)

/-- The last step of function 302: `T0` if it is nonempty, and the first member of `D`
otherwise. -/
def retainL {ι : Type} (D T0 : List ι) : List ι :=
  match T0 with
  | [] =>
    match D with
    | [] => []
    | d :: _ => [d]
  | _ :: _ => T0

/-- Function 302 (paper.tex 960-970): the new set `T` for the component `D`, from the search on
`J = H[D ∪ B]` with `B` the members of `U` outside `D` adjacent to `D`; `none` if the search
fails. -/
def blockL {ι : Type} (o : Oracle ι) (U D : List ι) : Option (List ι) :=
  (sepL o (U.filter (memQ o (D ++ rimL o U D))) (rimL o U D)).map
    (fun Z => retainL D (D.filter (memQ o Z)))

/-- Function 303: for each list `R` of `comps`, the members of `ref` that occur in `R`. -/
def sortEachL {ι : Type} (o : Oracle ι) (ref : List ι) (comps : List (List ι)) : List (List ι) :=
  comps.map (fun R => ref.filter (memQ o R))

/-- Function 304: each list of `comps` paired with `T`, followed by `rest`. -/
def pairAllL {ι : Type} (comps : List (List ι)) (T : List ι) (rest : List (List ι × List ι)) :
    List (List ι × List ι) :=
  comps.map (fun R => (R, T)) ++ rest

/-- The list of pairs after the vertex `v` of the first pair `(C, T)` has been appended. -/
def nextQ {ι : Type} (o : Oracle ι) (C T : List ι) (v : ι) (rest : List (List ι × List ι)) :
    List (List ι × List ι) :=
  pairAllL (sortEachL o (C.filter (nmemQ o [v]))
    (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))) T rest

/-- Function 306: the rounds of the procedure, at most one round per member of the first list
(the clock); it stops with the ordering when the list of pairs is empty. `none` is failure: the
search fails, the new set misses `C`, or the clock runs out before the list of pairs is empty. -/
def orderL {ι : Type} (o : Oracle ι) :
    List ι → List ι → List (List ι × List ι) → Option (List ι)
  | [], _, [] => some []
  | _ :: _, _, [] => some []
  | [], _, _ :: _ => none
  | _ :: cl, U, (C, T) :: rest =>
    match C.filter (memQ o T) with
    | v :: _ => (orderL o cl U (nextQ o C T v rest)).map (List.cons v)
    | [] =>
      match blockL o U C with
      | none => none
      | some T' =>
        match C.filter (memQ o T') with
        | [] => none
        | v :: _ => (orderL o cl U (nextQ o C T' v rest)).map (List.cons v)

/-- Function 307: the procedure on the list `U`, started from the components of `U` paired with
the empty set, with `U` as the clock. -/
def procL {ι : Type} (o : Oracle ι) (U : List ι) : Option (List ι) :=
  orderL o U U (pairAllL (sortEachL o U (compsL o U U)) [] [])

/-- A list of pairs of lists of vertices as a value. -/
def encQ {ι : Type} {n : ℕ} : List (List ι × List ι) → Val ι n
  | [] => .nil
  | e :: t => .cons (.pair (encL e.1) (encL e.2)) (encQ t)

/-- The bound for function 302 when all lists have at most `N` members. -/
def blockB (N : ℕ) : ℕ := 25 * (N * N) + 40 * N + sepB N N + 40

/-- The bound for function 305 without the continuation. -/
def advB (N : ℕ) : ℕ := 31 * (N * N) + 67 * N + 40

/-- The bound for one round of function 306. -/
def roundB (N : ℕ) : ℕ := 10 * (N * N) + 18 * N + blockB N + advB N + 30

/-- The bound for function 307 on a list of `N` vertices. -/
def procB (N : ℕ) : ℕ := N * roundB N + 31 * (N * N) + 70 * N + 30

theorem orderL_nil {ι : Type} (o : Oracle ι) (clock U : List ι) : orderL o clock U [] = some [] := by
  cases clock <;> rfl

theorem orderL_keep {ι : Type} (o : Oracle ι) (k : ι) (cl U C T : List ι)
    (rest : List (List ι × List ι)) {v : ι} {w : List ι} (h : C.filter (memQ o T) = v :: w) :
    orderL o (k :: cl) U ((C, T) :: rest) =
      (orderL o cl U (nextQ o C T v rest)).map (List.cons v) := by
  simp only [orderL, h]

theorem orderL_none {ι : Type} (o : Oracle ι) (k : ι) (cl U C T : List ι)
    (rest : List (List ι × List ι)) (h : C.filter (memQ o T) = [])
    (hb : blockL o U C = none) : orderL o (k :: cl) U ((C, T) :: rest) = none := by
  simp only [orderL, h, hb]

theorem orderL_stuck {ι : Type} (o : Oracle ι) (k : ι) (cl U C T : List ι)
    (rest : List (List ι × List ι)) {T' : List ι} (h : C.filter (memQ o T) = [])
    (hb : blockL o U C = some T') (h' : C.filter (memQ o T') = []) :
    orderL o (k :: cl) U ((C, T) :: rest) = none := by
  simp only [orderL, h, hb, h']

theorem orderL_fresh {ι : Type} (o : Oracle ι) (k : ι) (cl U C T : List ι)
    (rest : List (List ι × List ι)) {T' : List ι} {v : ι} {w : List ι}
    (h : C.filter (memQ o T) = []) (hb : blockL o U C = some T')
    (h' : C.filter (memQ o T') = v :: w) :
    orderL o (k :: cl) U ((C, T) :: rest) =
      (orderL o cl U (nextQ o C T' v rest)).map (List.cons v) := by
  simp only [orderL, h, hb, h']

theorem len_le_sumLen1 {ι : Type} : ∀ (L : List (List ι)), L.length ≤ sumLen1 L
  | [] => Nat.le_refl _
  | R :: t => by
    have ih := len_le_sumLen1 t
    show t.length + 1 ≤ (R.length + 1) + sumLen1 t
    omega

theorem retainL_len {ι : Type} (D T0 : List ι) (h : T0.length ≤ D.length) :
    (retainL D T0).length ≤ D.length := by
  cases T0 with
  | nil =>
    cases D with
    | nil => exact Nat.le_refl _
    | cons d t => exact Nat.succ_le_succ (Nat.zero_le _)
  | cons a t => exact h

theorem blockL_len {ι : Type} (o : Oracle ι) (U D T : List ι) (h : blockL o U D = some T) :
    T.length ≤ D.length := by
  unfold blockL at h
  cases hs : sepL o (U.filter (memQ o (D ++ rimL o U D))) (rimL o U D) with
  | none =>
    rw [hs] at h
    exact absurd h (by simp)
  | some Z =>
    rw [hs] at h
    have e : retainL D (D.filter (memQ o Z)) = T := Option.some.inj h
    rw [← e]
    exact retainL_len D _ (List.length_filter_le _ _)

theorem enumL_lenO {ι : Type} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit) :
    ∀ (F : List (List ι)) (cl : List Unit) (ch : List (List ι)) (best : Option (List ι)),
      lenO best ≤ J.length → lenO (enumL (evQ o J B kcl1) cl F ch best) ≤ J.length
  | [], [], ch, best, h => evQ_len o J B kcl1 ch best h
  | [], _ :: _, _, _, h => h
  | C :: Ft, [], ch, best, h => evQ_len o J B kcl1 ch best h
  | C :: Ft, k :: cl, ch, best, h =>
    enumL_lenO o J B kcl1 Ft (k :: cl) ch _ (enumL_lenO o J B kcl1 Ft cl (C :: ch) best h)

theorem sepL_len {ι : Type} (o : Oracle ι) (J B Z : List ι) (h : sepL o J B = some Z) :
    Z.length ≤ J.length := by
  have j := enumL_lenO o J B (List.replicate (10074 + 1) ()) (famL o J)
    (minU (List.replicate 10074 ()) (famL o J)) [] none (Nat.zero_le _)
  have e : lenO (sepL o J B) = Z.length := by rw [h] <;> rfl
  rw [← e]
  exact j

theorem sepB_mono {s s' b b' : ℕ} (hs : s ≤ s') (hb : b ≤ b') : sepB s b ≤ sepB s' b' := by
  unfold sepB evBound poolB
  gcongr

theorem nextQ_len {ι : Type} (o : Oracle ι) (N : ℕ) (C T : List ι) (v : ι)
    (rest : List (List ι × List ι)) (hC : C.length ≤ N) (hT : T.length ≤ N)
    (hrest : ∀ e ∈ rest, e.1.length ≤ N ∧ e.2.length ≤ N) :
    ∀ e ∈ nextQ o C T v rest, e.1.length ≤ N ∧ e.2.length ≤ N := by
  intro e he
  unfold nextQ pairAllL at he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp h
    unfold sortEachL at hR
    obtain ⟨R0, _, rfl⟩ := List.mem_map.mp hR
    refine ⟨?_, hT⟩
    have l1 := List.length_filter_le (memQ o R0) (C.filter (nmemQ o [v]))
    have l2 := List.length_filter_le (nmemQ o [v]) C
    show ((C.filter (nmemQ o [v])).filter (memQ o R0)).length ≤ N
    omega
  · exact hrest e h

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Function 300. -/
theorem anyAdj_spec (v : ι) : ∀ (D : List ι), ∃ c,
    Eval n o prog (argsEnv [Val.vtx v, encL D]) anyAdjBody (Val.bool (anyAdjQ o v D)) c ∧
      c ≤ 5 * D.length + 3
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)), by simp⟩
  | a :: t => by
    obtain ⟨c1, h1, b1⟩ := anyAdj_spec v t
    cases he : o.adj v a with
    | true =>
      have e : anyAdjQ o v (a :: t) = true := by simp [anyAdjQ, he]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letA (w := Val.bool (o.adj v a)) rfl
          (Eval.ifT (congrArg Val.bool he) (Eval.ret (congrArg Val.bool he)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : anyAdjQ o v (a :: t) = anyAdjQ o v t := by simp [anyAdjQ, he]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letA (w := Val.bool (o.adj v a)) rfl
          (Eval.ifF (congrArg Val.bool he)
            (Eval.letC (vals := [Val.vtx v, encL t]) rfl h1 (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 301. -/
theorem rim_spec (D : List ι) : ∀ (U : List ι), ∃ c,
    Eval n o prog (argsEnv [encL U, encL D]) rimBody (encL (rimL o U D)) c ∧
      c ≤ U.length * (10 * D.length + 15) + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | u :: t => by
    obtain ⟨c1, h1, b1⟩ := rim_spec D t
    obtain ⟨c2, h2, b2⟩ := mem_spec n o u D
    obtain ⟨c3, h3, b3⟩ := anyAdj_spec n o u D
    have ar : (t.length + 1) * (10 * D.length + 15) =
        t.length * (10 * D.length + 15) + (10 * D.length + 15) := by ring
    cases hm : memQ o D u with
    | true =>
      have e : rimL o (u :: t) D = rimL o t D :=
        List.filter_cons_of_neg (by simp [rimQ, hm])
      rw [e]
      rw [hm] at h2
      refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
        (Eval.letC (vals := [encL t, encL D]) rfl h1
          (Eval.letC (vals := [Val.vtx u, encL D]) rfl h2
            (Eval.ifT rfl (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      rw [hm] at h2
      cases ha : anyAdjQ o u D with
      | true =>
        have e : rimL o (u :: t) D = u :: rimL o t D :=
          List.filter_cons_of_pos (by simp [rimQ, hm, ha])
        rw [e]
        rw [ha] at h3
        refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
          (Eval.letC (vals := [encL t, encL D]) rfl h1
            (Eval.letC (vals := [Val.vtx u, encL D]) rfl h2
              (Eval.ifF rfl
                (Eval.letC (vals := [Val.vtx u, encL D]) rfl h3
                  (Eval.ifT rfl
                    (Eval.letA (w := encL (u :: rimL o t D)) rfl (Eval.ret rfl))))))), ?_⟩
        simp only [List.length_cons]
        omega
      | false =>
        have e : rimL o (u :: t) D = rimL o t D :=
          List.filter_cons_of_neg (by simp [rimQ, hm, ha])
        rw [e]
        rw [ha] at h3
        refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
          (Eval.letC (vals := [encL t, encL D]) rfl h1
            (Eval.letC (vals := [Val.vtx u, encL D]) rfl h2
              (Eval.ifF rfl
                (Eval.letC (vals := [Val.vtx u, encL D]) rfl h3
                  (Eval.ifF rfl (Eval.ret rfl)))))), ?_⟩
        simp only [List.length_cons]
        omega

/-- Function 302 (paper.tex 960-970), for lists of at most `N` members. -/
theorem block_spec (N : ℕ) (U D : List ι) (hU : U.length ≤ N) (hD : D.length ≤ N) : ∃ c,
    Eval n o prog (argsEnv [encL U, encL D]) blockBody (encO (blockL o U D)) c ∧
      c ≤ blockB N := by
  obtain ⟨c1, h1, b1⟩ := rim_spec n o D U
  obtain ⟨c2, h2, b2⟩ := app_spec n o D (rimL o U D)
  obtain ⟨c3, h3, b3⟩ := keep_spec n o (D ++ rimL o U D) U
  obtain ⟨c4, h4, b4⟩ := sep_spec n o (U.filter (memQ o (D ++ rimL o U D))) (rimL o U D)
  have lB : (rimL o U D).length ≤ N := (List.length_filter_le _ _).trans hU
  have lJ : (U.filter (memQ o (D ++ rimL o U D))).length ≤ N :=
    (List.length_filter_le _ _).trans hU
  have lDB : (D ++ rimL o U D).length = D.length + (rimL o U D).length := List.length_append
  have m1 : U.length * (10 * D.length + 15) ≤ N * (10 * N + 15) :=
    Nat.mul_le_mul hU (by omega)
  have m3 : U.length * (5 * (D ++ rimL o U D).length + 9) ≤ N * (10 * N + 9) :=
    Nat.mul_le_mul hU (by omega)
  have m4 := sepB_mono lJ lB
  have e1 : N * (10 * N + 15) = 10 * (N * N) + 15 * N := by ring
  have e3 : N * (10 * N + 9) = 10 * (N * N) + 9 * N := by ring
  have e5 : N * (5 * N + 9) = 5 * (N * N) + 9 * N := by ring
  have hbB : blockB N = 25 * (N * N) + 40 * N + sepB N N + 40 := rfl
  cases hs : sepL o (U.filter (memQ o (D ++ rimL o U D))) (rimL o U D) with
  | none =>
    have e : blockL o U D = none := by
      unfold blockL
      rw [hs] <;> rfl
    rw [e]
    rw [hs] at h4
    refine ⟨_, Eval.letC (vals := [encL U, encL D]) rfl h1
      (Eval.letC (vals := [encL D, encL (rimL o U D)]) rfl h2
        (Eval.letC (vals := [encL U, encL (D ++ rimL o U D)]) rfl h3
          (Eval.letC (vals := [encL (U.filter (memQ o (D ++ rimL o U D))),
              encL (rimL o U D)]) rfl h4
            (Eval.caseNil rfl (Eval.ret rfl))))), ?_⟩
    omega
  | some Z =>
    have e : blockL o U D = some (retainL D (D.filter (memQ o Z))) := by
      unfold blockL
      rw [hs] <;> rfl
    rw [e]
    rw [hs] at h4
    obtain ⟨c5, h5, b5⟩ := keep_spec n o Z D
    have lZ : Z.length ≤ N := (sepL_len o _ _ Z hs).trans lJ
    have m5 : D.length * (5 * Z.length + 9) ≤ N * (5 * N + 9) :=
      Nat.mul_le_mul hD (by omega)
    cases ht : D.filter (memQ o Z) with
    | nil =>
      rw [ht] at h5
      cases D with
      | nil =>
        refine ⟨_, Eval.letC (vals := [encL U, encL []]) rfl h1
          (Eval.letC (vals := [encL [], encL (rimL o U [])]) rfl h2
            (Eval.letC (vals := [encL U, encL ([] ++ rimL o U [])]) rfl h3
              (Eval.letC (vals := [encL (U.filter (memQ o ([] ++ rimL o U []))),
                  encL (rimL o U [])]) rfl h4
                (Eval.caseCons (a := encL Z) (b := Val.nil) rfl
                  (Eval.letC (vals := [encL [], encL Z]) rfl h5
                    (Eval.caseNil rfl
                      (Eval.caseNil rfl
                        (Eval.letA (w := Val.cons Val.nil Val.nil) rfl (Eval.ret rfl))))))))), ?_⟩
        omega
      | cons d D' =>
        refine ⟨_, Eval.letC (vals := [encL U, encL (d :: D')]) rfl h1
          (Eval.letC (vals := [encL (d :: D'), encL (rimL o U (d :: D'))]) rfl h2
            (Eval.letC (vals := [encL U, encL ((d :: D') ++ rimL o U (d :: D'))]) rfl h3
              (Eval.letC (vals := [encL (U.filter (memQ o ((d :: D') ++ rimL o U (d :: D')))),
                  encL (rimL o U (d :: D'))]) rfl h4
                (Eval.caseCons (a := encL Z) (b := Val.nil) rfl
                  (Eval.letC (vals := [encL (d :: D'), encL Z]) rfl h5
                    (Eval.caseNil rfl
                      (Eval.caseCons (a := Val.vtx d) (b := encL D') rfl
                        (Eval.letA (w := encL [d]) rfl
                          (Eval.letA (w := encO (some [d])) rfl (Eval.ret rfl)))))))))), ?_⟩
        omega
    | cons x w =>
      rw [ht] at h5
      refine ⟨_, Eval.letC (vals := [encL U, encL D]) rfl h1
        (Eval.letC (vals := [encL D, encL (rimL o U D)]) rfl h2
          (Eval.letC (vals := [encL U, encL (D ++ rimL o U D)]) rfl h3
            (Eval.letC (vals := [encL (U.filter (memQ o (D ++ rimL o U D))),
                encL (rimL o U D)]) rfl h4
              (Eval.caseCons (a := encL Z) (b := Val.nil) rfl
                (Eval.letC (vals := [encL D, encL Z]) rfl h5
                  (Eval.caseCons (a := Val.vtx x) (b := encL w) rfl
                    (Eval.letA (w := Val.nil) rfl
                      (Eval.letA (w := encO (some (x :: w))) rfl (Eval.ret rfl))))))))), ?_⟩
      omega

/-- Function 303. -/
theorem sortEach_spec (ref : List ι) : ∀ (comps : List (List ι)), ∃ c,
    Eval n o prog (argsEnv [encL ref, encLL comps]) sortEachBody
      (encLL (sortEachL o ref comps)) c ∧
      c ≤ ref.length * (9 * sumLen1 comps) + 7 * sumLen1 comps + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), Nat.le_add_left 2 _⟩
  | R :: t => by
    obtain ⟨c1, h1, b1⟩ := sortEach_spec ref t
    obtain ⟨c2, h2, b2⟩ := keep_spec n o R ref
    refine ⟨_, Eval.caseCons (a := encL R) (b := encLL t) rfl
      (Eval.letC (vals := [encL ref, encLL t]) rfl h1
        (Eval.letC (vals := [encL ref, encL R]) rfl h2
          (Eval.letA (w := encLL (sortEachL o ref (R :: t))) rfl (Eval.ret rfl)))), ?_⟩
    have e : ref.length * (9 * (R.length + 1 + sumLen1 t)) =
        ref.length * (5 * R.length + 9) + ref.length * (4 * R.length) +
          ref.length * (9 * sumLen1 t) := by ring
    show _ ≤ ref.length * (9 * (R.length + 1 + sumLen1 t)) +
      7 * (R.length + 1 + sumLen1 t) + 2
    omega

/-- Function 304. -/
theorem pairAll_spec (T : List ι) (rest : List (List ι × List ι)) :
    ∀ (comps : List (List ι)), ∃ c,
      Eval n o prog (argsEnv [encLL comps, encL T, encQ rest]) pairAllBody
        (encQ (pairAllL comps T rest)) c ∧ c ≤ 5 * comps.length + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | R :: t => by
    obtain ⟨c1, h1, b1⟩ := pairAll_spec T rest t
    refine ⟨_, Eval.caseCons (a := encL R) (b := encLL t) rfl
      (Eval.letC (vals := [encLL t, encL T, encQ rest]) rfl h1
        (Eval.letA (w := Val.pair (encL R) (encL T)) rfl
          (Eval.letA (w := encQ (pairAllL (R :: t) T rest)) rfl (Eval.ret rfl)))), ?_⟩
    simp only [List.length_cons]
    omega

/-- Function 305, given the evaluation of the continuation (function 306). -/
theorem adv_step (N : ℕ) (cl U C T : List ι) (v : ι) (rest : List (List ι × List ι))
    (hC : C.length ≤ N) {X : ℕ}
    (hrec : ∃ c, Eval n o prog (argsEnv [encL cl, encL U, encQ (nextQ o C T v rest)]) orderBody
      (encO (orderL o cl U (nextQ o C T v rest))) c ∧ c ≤ X) : ∃ c,
    Eval n o prog (argsEnv [encL cl, encL U, encL C, encL T, Val.vtx v, encQ rest]) advBody
      (encO ((orderL o cl U (nextQ o C T v rest)).map (List.cons v))) c ∧ c ≤ X + advB N := by
  have hC' : (C.filter (nmemQ o [v])).length ≤ N := (List.length_filter_le _ _).trans hC
  obtain ⟨c1, h1, b1⟩ := keepNot_spec n o [v] C
  obtain ⟨c2, h2, b2⟩ := comps_spec n o N (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])) hC'
  obtain ⟨c3, h3, b3⟩ := sortEach_spec n o (C.filter (nmemQ o [v]))
    (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))
  obtain ⟨c4, h4, b4⟩ := pairAll_spec n o T rest (sortEachL o (C.filter (nmemQ o [v]))
    (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v]))))
  obtain ⟨c5, h5, b5⟩ := hrec
  have s1 := sumLen1_comps o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v]))
  have s2 := len_le_sumLen1 (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))
  have l4 : (sortEachL o (C.filter (nmemQ o [v]))
      (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))).length =
      (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v]))).length := List.length_map _
  have b1' : c1 ≤ 14 * N + 2 := by
    simp only [List.length_cons, List.length_nil] at b1
    omega
  have m2 : (C.filter (nmemQ o [v])).length * (13 * N + 29) ≤ N * (13 * N + 29) :=
    Nat.mul_le_mul_right _ hC'
  have m3 : (C.filter (nmemQ o [v])).length *
      (9 * sumLen1 (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))) ≤
      N * (9 * (2 * N)) := Nat.mul_le_mul hC' (by omega)
  have e2 : N * (13 * N + 29) = 13 * (N * N) + 29 * N := by ring
  have e3 : N * (9 * (2 * N)) = 18 * (N * N) := by ring
  have hbA : advB N = 31 * (N * N) + 67 * N + 40 := rfl
  cases hr : orderL o cl U (nextQ o C T v rest) with
  | none =>
    rw [hr] at h5
    refine ⟨_, Eval.letA (w := Val.nil) rfl
      (Eval.letA (w := encL [v]) rfl
        (Eval.letC (vals := [encL C, encL [v]]) rfl h1
          (Eval.letC (vals := [encL (C.filter (nmemQ o [v])),
              encL (C.filter (nmemQ o [v]))]) rfl h2
            (Eval.letC (vals := [encL (C.filter (nmemQ o [v])),
                encLL (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))]) rfl h3
              (Eval.letC (vals := [encLL (sortEachL o (C.filter (nmemQ o [v]))
                  (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))),
                  encL T, encQ rest]) rfl h4
                (Eval.letC (vals := [encL cl, encL U, encQ (nextQ o C T v rest)]) rfl h5
                  (Eval.caseNil rfl (Eval.ret rfl)))))))), ?_⟩
    omega
  | some out =>
    rw [hr] at h5
    refine ⟨_, Eval.letA (w := Val.nil) rfl
      (Eval.letA (w := encL [v]) rfl
        (Eval.letC (vals := [encL C, encL [v]]) rfl h1
          (Eval.letC (vals := [encL (C.filter (nmemQ o [v])),
              encL (C.filter (nmemQ o [v]))]) rfl h2
            (Eval.letC (vals := [encL (C.filter (nmemQ o [v])),
                encLL (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))]) rfl h3
              (Eval.letC (vals := [encLL (sortEachL o (C.filter (nmemQ o [v]))
                  (compsL o (C.filter (nmemQ o [v])) (C.filter (nmemQ o [v])))),
                  encL T, encQ rest]) rfl h4
                (Eval.letC (vals := [encL cl, encL U, encQ (nextQ o C T v rest)]) rfl h5
                  (Eval.caseCons (a := encL out) (b := Val.nil) rfl
                    (Eval.letA (w := encL (v :: out)) rfl
                      (Eval.letA (w := encO (some (v :: out))) rfl (Eval.ret rfl)))))))))), ?_⟩
    omega

/-- Function 306 (paper.tex 974-986): the rounds of the ordering procedure, when `U` and both
lists of every pair in the list of pairs have at most `N` members, in at most
`|clock| · roundB N + 4` steps. -/
theorem order_spec (N : ℕ) : ∀ (clock U : List ι) (q : List (List ι × List ι)),
    U.length ≤ N → (∀ e ∈ q, e.1.length ≤ N ∧ e.2.length ≤ N) → ∃ c,
      Eval n o prog (argsEnv [encL clock, encL U, encQ q]) orderBody
        (encO (orderL o clock U q)) c ∧ c ≤ clock.length * roundB N + 4
  | [], U, [], _, _ =>
    ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.cons Val.nil Val.nil) rfl (Eval.ret rfl)),
      Nat.le_add_left 3 _⟩
  | k :: cl, U, [], _, _ =>
    ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.cons Val.nil Val.nil) rfl (Eval.ret rfl)),
      Nat.le_add_left 3 _⟩
  | [], U, e :: rest, _, _ =>
    ⟨_, Eval.caseCons (a := Val.pair (encL e.1) (encL e.2)) (b := encQ rest) rfl
      (Eval.caseNil rfl (Eval.ret rfl)), Nat.le_add_left 3 _⟩
  | k :: cl, U, (C, T) :: rest, hU, hq => by
    have hC : C.length ≤ N := (hq (C, T) List.mem_cons_self).1
    have hT : T.length ≤ N := (hq (C, T) List.mem_cons_self).2
    have hrest : ∀ e ∈ rest, e.1.length ≤ N ∧ e.2.length ≤ N :=
      fun e he => hq e (List.mem_cons_of_mem _ he)
    obtain ⟨c1, h1, b1⟩ := keep_spec n o T C
    have m1 : C.length * (5 * T.length + 9) ≤ N * (5 * N + 9) :=
      Nat.mul_le_mul hC (by omega)
    have e5 : N * (5 * N + 9) = 5 * (N * N) + 9 * N := by ring
    have hbR : roundB N = 10 * (N * N) + 18 * N + blockB N + advB N + 30 := rfl
    have ar : (cl.length + 1) * roundB N = cl.length * roundB N + roundB N := by ring
    cases hk : C.filter (memQ o T) with
    | cons v w =>
      rw [hk] at h1
      obtain ⟨c3, h3, b3⟩ := adv_step n o N cl U C T v rest hC
        (order_spec N cl U (nextQ o C T v rest) hU (nextQ_len o N C T v rest hC hT hrest))
      rw [orderL_keep o k cl U C T rest hk]
      refine ⟨_, Eval.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
        (Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
          (Eval.letA (w := encL C) rfl
            (Eval.letA (w := encL T) rfl
              (Eval.letC (vals := [encL C, encL T]) rfl h1
                (Eval.caseCons (a := Val.vtx v) (b := encL w) rfl
                  (Eval.letC (vals := [encL cl, encL U, encL C, encL T, Val.vtx v, encQ rest])
                    rfl h3 (Eval.ret rfl))))))), ?_⟩
      simp only [List.length_cons]
      omega
    | nil =>
      rw [hk] at h1
      obtain ⟨c4, h4, b4⟩ := block_spec n o N U C hU hC
      cases hb : blockL o U C with
      | none =>
        rw [hb] at h4
        rw [orderL_none o k cl U C T rest hk hb]
        refine ⟨_, Eval.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
          (Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
            (Eval.letA (w := encL C) rfl
              (Eval.letA (w := encL T) rfl
                (Eval.letC (vals := [encL C, encL T]) rfl h1
                  (Eval.caseNil rfl
                    (Eval.letC (vals := [encL U, encL C]) rfl h4
                      (Eval.caseNil rfl (Eval.ret rfl)))))))), ?_⟩
        simp only [List.length_cons]
        omega
      | some T' =>
        rw [hb] at h4
        have hT' : T'.length ≤ N := (blockL_len o U C T' hb).trans hC
        obtain ⟨c5, h5, b5⟩ := keep_spec n o T' C
        have m5 : C.length * (5 * T'.length + 9) ≤ N * (5 * N + 9) :=
          Nat.mul_le_mul hC (by omega)
        cases hk2 : C.filter (memQ o T') with
        | nil =>
          rw [hk2] at h5
          rw [orderL_stuck o k cl U C T rest hk hb hk2]
          refine ⟨_, Eval.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
            (Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
              (Eval.letA (w := encL C) rfl
                (Eval.letA (w := encL T) rfl
                  (Eval.letC (vals := [encL C, encL T]) rfl h1
                    (Eval.caseNil rfl
                      (Eval.letC (vals := [encL U, encL C]) rfl h4
                        (Eval.caseCons (a := encL T') (b := Val.nil) rfl
                          (Eval.letC (vals := [encL C, encL T']) rfl h5
                            (Eval.caseNil rfl (Eval.ret rfl)))))))))), ?_⟩
          simp only [List.length_cons]
          omega
        | cons v w =>
          rw [hk2] at h5
          obtain ⟨c3, h3, b3⟩ := adv_step n o N cl U C T' v rest hC
            (order_spec N cl U (nextQ o C T' v rest) hU
              (nextQ_len o N C T' v rest hC hT' hrest))
          rw [orderL_fresh o k cl U C T rest hk hb hk2]
          refine ⟨_, Eval.caseCons (a := Val.pair (encL C) (encL T)) (b := encQ rest) rfl
            (Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
              (Eval.letA (w := encL C) rfl
                (Eval.letA (w := encL T) rfl
                  (Eval.letC (vals := [encL C, encL T]) rfl h1
                    (Eval.caseNil rfl
                      (Eval.letC (vals := [encL U, encL C]) rfl h4
                        (Eval.caseCons (a := encL T') (b := Val.nil) rfl
                          (Eval.letC (vals := [encL C, encL T']) rfl h5
                            (Eval.caseCons (a := Val.vtx v) (b := encL w) rfl
                              (Eval.letC (vals := [encL cl, encL U, encL C, encL T', Val.vtx v,
                                  encQ rest]) rfl h3 (Eval.ret rfl))))))))))), ?_⟩
          simp only [List.length_cons]
          omega

/-- Function 307 (paper.tex 974-986, 1766-1828): the ordering procedure on a list of vertices,
in at most `procB |U|` steps. -/
theorem proc_spec (U : List ι) : ∃ c,
    Eval n o prog (argsEnv [encL U]) procBody (encO (procL o U)) c ∧ c ≤ procB U.length := by
  obtain ⟨c1, h1, b1⟩ := comps_spec n o U.length U U (Nat.le_refl _)
  obtain ⟨c2, h2, b2⟩ := sortEach_spec n o U (compsL o U U)
  obtain ⟨c3, h3, b3⟩ := pairAll_spec n o [] [] (sortEachL o U (compsL o U U))
  have lens : ∀ e ∈ pairAllL (sortEachL o U (compsL o U U)) [] [],
      e.1.length ≤ U.length ∧ e.2.length ≤ U.length := by
    intro e he
    unfold pairAllL at he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp h
      unfold sortEachL at hR
      obtain ⟨R0, _, rfl⟩ := List.mem_map.mp hR
      show (U.filter (memQ o R0)).length ≤ U.length ∧ ([] : List ι).length ≤ U.length
      exact ⟨List.length_filter_le _ _, Nat.zero_le _⟩
    · exact absurd h (by simp)
  obtain ⟨c4, h4, b4⟩ := order_spec n o U.length U U
    (pairAllL (sortEachL o U (compsL o U U)) [] []) (Nat.le_refl _) lens
  have s1 := sumLen1_comps o U U
  have s2 := len_le_sumLen1 (compsL o U U)
  have l3 : (sortEachL o U (compsL o U U)).length = (compsL o U U).length := List.length_map _
  have m2 : U.length * (9 * sumLen1 (compsL o U U)) ≤ U.length * (9 * (2 * U.length)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e1 : U.length * (13 * U.length + 29) = 13 * (U.length * U.length) + 29 * U.length := by
    ring
  have e2 : U.length * (9 * (2 * U.length)) = 18 * (U.length * U.length) := by ring
  have hbP : procB U.length =
      U.length * roundB U.length + 31 * (U.length * U.length) + 70 * U.length + 30 := rfl
  refine ⟨_, Eval.letC (vals := [encL U, encL U]) rfl h1
    (Eval.letC (vals := [encL U, encLL (compsL o U U)]) rfl h2
      (Eval.letA (w := Val.nil) rfl
        (Eval.letC (vals := [encLL (sortEachL o U (compsL o U U)), encL [], encQ []]) rfl h3
          (Eval.letC (vals := [encL U, encL U,
              encQ (pairAllL (sortEachL o U (compsL o U U)) [] [])]) rfl h4
            (Eval.ret rfl))))), ?_⟩
  omega

end Generic

end EHFPaper.Lang
