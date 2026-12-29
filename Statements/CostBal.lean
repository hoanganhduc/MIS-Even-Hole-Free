import Statements.CostComp

/-!
# Operation count of sec:time: the test of Eq. (3) for one candidate (paper.tex 949-957, 1803-1811)

Functions 22-28 of the program. `passes_spec`: function 28 tests one candidate `Z` in at most
`|J| (5 |Z| + 9) + |J| (13 |J| + 29) + 2 |J| (5 |B| + 19) + (5 h + 16) (2 |J|)^q + 12` steps,
where `q` is the number of links of the list `kcl` and `h ≥ q`: the components of `J - Z` in
quadratic time, and inside each component the independent sets of `B` with `q` vertices.
`passQ_iff`: with `q = k + 1` the test answers `true` exactly when every component `R` of
`J - Z` has `α(B ∩ R) ≤ k`, which is the second part of `EHFPaper.BalancedFor`. All statements
hold on every graph.
-/

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## The list functions computed by the program -/

/-- Is `a` adjacent to no member of the list? -/
def antiQ {ι : Type} (o : Oracle ι) (a : ι) : List ι → Bool
  | [] => true
  | b :: t => !o.adj a b && antiQ o a t

/-- Is there an independent choice of `|cl|` members of `xs` with no neighbor in `ch`? -/
def indepQ {ι : Type} (o : Oracle ι) : List Unit → List ι → List ι → Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | k :: cl, a :: t, ch =>
    (antiQ o a ch && indepQ o cl t (a :: ch)) || indepQ o (k :: cl) t ch

theorem indepQ_nil {ι : Type} (o : Oracle ι) (xs ch : List ι) : indepQ o [] xs ch = true := by
  cases xs <;> rfl

/-- Does not occur in `zs`. -/
def nmemQ {ι : Type} (o : Oracle ι) (zs : List ι) (v : ι) : Bool := !memQ o zs v

/-- The test of function 27. -/
def balQ {ι : Type} (o : Oracle ι) (B : List ι) (kcl : List Unit) : List (List ι) → Bool
  | [] => true
  | R :: t => !indepQ o kcl (R.filter (memQ o B)) [] && balQ o B kcl t

/-- The test of function 28. -/
def passQ {ι : Type} (o : Oracle ι) (J B Z : List ι) (kcl : List Unit) : Bool :=
  balQ o B kcl (compsL o (J.filter (nmemQ o Z)) (J.filter (nmemQ o Z)))

/-- The total length of the lists of a family, plus one for each list. -/
def sumLen1 {ι : Type} : List (List ι) → ℕ
  | [] => 0
  | R :: t => (R.length + 1) + sumLen1 t

/-! ## Arithmetic -/

theorem pow_step (p q : ℕ) : (p + 1) ^ q + (p + 1) ^ (q + 1) ≤ (p + 1 + 1) ^ (q + 1) := by
  have h : (p + 1) ^ q ≤ (p + 1 + 1) ^ q := Nat.pow_le_pow_left (by omega) q
  calc (p + 1) ^ q + (p + 1) ^ (q + 1) = (p + 1 + 1) * (p + 1) ^ q := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ q := Nat.mul_le_mul_left _ h
    _ = (p + 1 + 1) ^ (q + 1) := by ring

/-- For `q ≥ 1`, `x^q + y^q ≤ (x+y)^q`. -/
theorem pow_add_le (x y : ℕ) : ∀ (m : ℕ), x ^ (m + 1) + y ^ (m + 1) ≤ (x + y) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := pow_add_le x y m
    have e : (x + y) * (x ^ (m + 1) + y ^ (m + 1)) =
        x ^ (m + 1 + 1) + y ^ (m + 1 + 1) + (x * y ^ (m + 1) + y * x ^ (m + 1)) := by ring
    calc x ^ (m + 1 + 1) + y ^ (m + 1 + 1) ≤ (x + y) * (x ^ (m + 1) + y ^ (m + 1)) := by omega
      _ ≤ (x + y) * (x + y) ^ (m + 1) := Nat.mul_le_mul_left _ ih
      _ = (x + y) ^ (m + 1 + 1) := by ring

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-! ## Evaluation of functions 22-28 on an arbitrary oracle -/

/-- Function 22, in at most `5 |ch| + 3` steps. -/
theorem anti_spec (a : ι) : ∀ (ch : List ι), ∃ c,
    Eval n o prog (argsEnv [Val.vtx a, encL ch]) antiBody (Val.bool (antiQ o a ch)) c ∧
      c ≤ 5 * ch.length + 3
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl)), by simp⟩
  | y :: t => by
    obtain ⟨c1, h1, b1⟩ := anti_spec a t
    cases hb : o.adj a y with
    | true =>
      have e : antiQ o a (y :: t) = false := by simp [antiQ, hb]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
        (Eval.letA (w := Val.bool (o.adj a y)) rfl
          (Eval.ifT (congrArg Val.bool hb)
            (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : antiQ o a (y :: t) = antiQ o a t := by simp [antiQ, hb]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
        (Eval.letA (w := Val.bool (o.adj a y)) rfl
          (Eval.ifF (congrArg Val.bool hb)
            (Eval.letC (vals := [Val.vtx a, encL t]) rfl h1 (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 23 computes `indepQ`. With `|ch| + |cl| ≤ h`, the number of steps `c` satisfies
`c + (5h+12) ≤ (5h+16) (|xs|+1)^|cl|`: the recursion visits at most that many partial
choices, the unsuccessful ones included (paper.tex 1811). -/
theorem hasIndep_spec (h : ℕ) : ∀ (cl : List Unit) (xs ch : List ι),
    ch.length + cl.length ≤ h → ∃ c,
      Eval n o prog (argsEnv [encU cl, encL xs, encL ch]) hasIndepBody
        (Val.bool (indepQ o cl xs ch)) c ∧
      c + (5 * h + 12) ≤ (5 * h + 16) * (xs.length + 1) ^ cl.length
  | [], xs, ch, _ => by
    rw [indepQ_nil]
    refine ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl)), ?_⟩
    show 1 + 1 + 1 + (5 * h + 12) ≤ (5 * h + 16) * (xs.length + 1) ^ 0
    simp only [Nat.pow_zero, Nat.mul_one]
    omega
  | k :: cl, [], ch, _ => by
    refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
      (Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl))), ?_⟩
    show 1 + 1 + 1 + 1 + (5 * h + 12) ≤ (5 * h + 16) * (0 + 1) ^ (cl.length + 1)
    simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one]
    omega
  | k :: cl, a :: t, ch, hh => by
    obtain ⟨ca, hca, bca⟩ := anti_spec n o a ch
    obtain ⟨c2, h2, b2⟩ := hasIndep_spec h (k :: cl) t ch hh
    simp only [List.length_cons] at hh b2
    have pw := pow_step t.length cl.length
    have hmul := Nat.mul_le_mul_left (5 * h + 16) pw
    rw [Nat.mul_add] at hmul
    have hx1 : 1 ≤ (t.length + 1) ^ cl.length := Nat.one_le_pow _ _ (by omega)
    have hx := Nat.mul_le_mul_left (5 * h + 16) hx1
    rw [Nat.mul_one] at hx
    have hy1 : 1 ≤ (t.length + 1) ^ (cl.length + 1) := Nat.one_le_pow _ _ (by omega)
    have hy := Nat.mul_le_mul_left (5 * h + 16) hy1
    rw [Nat.mul_one] at hy
    cases hanti : antiQ o a ch with
    | false =>
      have e : indepQ o (k :: cl) (a :: t) ch = indepQ o (k :: cl) t ch := by
        simp [indepQ, hanti]
      rw [e]
      rw [hanti] at hca
      refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
        (Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
          (Eval.letC (vals := [Val.vtx a, encL ch]) rfl hca
            (Eval.ifF rfl
              (Eval.letC (vals := [encU (k :: cl), encL t, encL ch]) rfl h2 (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega
    | true =>
      obtain ⟨c1, h1, b1⟩ := hasIndep_spec h cl t (a :: ch)
        (by simp only [List.length_cons]; omega)
      rw [hanti] at hca
      cases hi : indepQ o cl t (a :: ch) with
      | true =>
        have e : indepQ o (k :: cl) (a :: t) ch = true := by simp [indepQ, hanti, hi]
        rw [e]
        rw [hi] at h1
        refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
          (Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
            (Eval.letC (vals := [Val.vtx a, encL ch]) rfl hca
              (Eval.ifT rfl
                (Eval.letA (w := encL (a :: ch)) rfl
                  (Eval.letC (vals := [encU cl, encL t, encL (a :: ch)]) rfl h1
                    (Eval.ifT rfl (Eval.ret rfl))))))), ?_⟩
        simp only [List.length_cons]
        omega
      | false =>
        have e : indepQ o (k :: cl) (a :: t) ch = indepQ o (k :: cl) t ch := by
          simp [indepQ, hanti, hi]
        rw [e]
        rw [hi] at h1
        refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
          (Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
            (Eval.letC (vals := [Val.vtx a, encL ch]) rfl hca
              (Eval.ifT rfl
                (Eval.letA (w := encL (a :: ch)) rfl
                  (Eval.letC (vals := [encU cl, encL t, encL (a :: ch)]) rfl h1
                    (Eval.ifF rfl
                      (Eval.letC (vals := [encU (k :: cl), encL t, encL ch]) rfl h2
                        (Eval.ret rfl)))))))), ?_⟩
        simp only [List.length_cons]
        omega

theorem rep_shift : ∀ (j : ℕ) (us : List Unit),
    List.replicate (j + 1) () ++ us = List.replicate j () ++ (() :: us)
  | 0, _ => rfl
  | j + 1, us => by
    show () :: (List.replicate (j + 1) () ++ us) = () :: (List.replicate j () ++ (() :: us))
    rw [rep_shift j us]

/-- The steps `unitsGo j` put `j` links in front of the list in variable 0. -/
theorem unitsGo_spec (P : Prog) : ∀ (j : ℕ) (ρ : Env ι n) (us : List Unit),
    ρ 0 = encU us → ρ 1 = Val.nil →
      Eval n o P ρ (unitsGo j) (encU (List.replicate j () ++ us)) (j + 1)
  | 0, _, _, h0, _ => Eval.ret h0
  | j + 1, ρ, us, h0, h1 => by
    have step := unitsGo_spec P j (ρ.set 0 (Val.cons (ρ 1) (ρ 0))) (() :: us)
      (by show Val.cons (ρ 1) (ρ 0) = encU (() :: us); rw [h0, h1]; rfl)
      (by show ρ 1 = Val.nil; exact h1)
    rw [rep_shift j us]
    exact Eval.letA (w := Val.cons (ρ 1) (ρ 0)) rfl step

/-- Functions 24 and 25: a list of `k` links in `k + 3` steps. -/
theorem units_spec (P : Prog) (k : ℕ) :
    Eval n o P (argsEnv []) (unitsBody k) (encU (List.replicate k ())) (k + 1 + 1 + 1) := by
  have h := unitsGo_spec n o P k
    (((argsEnv ([] : List (Val ι n))).set 1 Val.nil).set 0 Val.nil) [] rfl rfl
  rw [List.append_nil] at h
  exact Eval.letA (w := Val.nil) rfl (Eval.letA (w := Val.nil) rfl h)

/-- Function 26, in at most `|xs| (5 |zs| + 9) + 2` steps. -/
theorem keepNot_spec (zs : List ι) : ∀ (xs : List ι), ∃ c,
    Eval n o prog (argsEnv [encL xs, encL zs]) keepNotBody (encL (xs.filter (nmemQ o zs))) c ∧
      c ≤ xs.length * (5 * zs.length + 9) + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | v :: t => by
    obtain ⟨c1, h1, b1⟩ := keepNot_spec zs t
    obtain ⟨c2, h2, b2⟩ := mem_spec n o v zs
    have ar : (t.length + 1) * (5 * zs.length + 9) =
        t.length * (5 * zs.length + 9) + (5 * zs.length + 9) := by ring
    cases hm : memQ o zs v with
    | true =>
      have e : (v :: t).filter (nmemQ o zs) = t.filter (nmemQ o zs) :=
        List.filter_cons_of_neg (by simp [nmemQ, hm])
      rw [e]
      rw [hm] at h2
      refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL t) rfl
        (Eval.letC (vals := [encL t, encL zs]) rfl h1
          (Eval.letC (vals := [Val.vtx v, encL zs]) rfl h2 (Eval.ifT rfl (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : (v :: t).filter (nmemQ o zs) = v :: t.filter (nmemQ o zs) :=
        List.filter_cons_of_pos (by simp [nmemQ, hm])
      rw [e]
      rw [hm] at h2
      refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL t) rfl
        (Eval.letC (vals := [encL t, encL zs]) rfl h1
          (Eval.letC (vals := [Val.vtx v, encL zs]) rfl h2
            (Eval.ifF rfl
              (Eval.letA (w := encL (v :: t.filter (nmemQ o zs))) rfl (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 27 computes `balQ`. With `q + 1` links in `kcl` and `q + 1 ≤ h`, it takes at most
`s (5 |B| + 19) + (5h+16) s^(q+1) + 3` steps, where `s` is the total length of the components
plus their number. -/
theorem balComps_spec (B : List ι) (q h : ℕ) (hq : q + 1 ≤ h) :
    ∀ (comps : List (List ι)), ∃ c,
      Eval n o prog (argsEnv [encLL comps, encL B, encU (List.replicate (q + 1) ())])
        balCompsBody (Val.bool (balQ o B (List.replicate (q + 1) ()) comps)) c ∧
      c ≤ sumLen1 comps * (5 * B.length + 19) + (5 * h + 16) * sumLen1 comps ^ (q + 1) + 3
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl)), by
      show 1 + 1 + 1 ≤ 0 * (5 * B.length + 19) + (5 * h + 16) * 0 ^ (q + 1) + 3
      omega⟩
  | R :: t => by
    obtain ⟨c1, h1, b1⟩ := balComps_spec B q h hq t
    obtain ⟨ck, hk, bk⟩ := keep_spec n o B R
    obtain ⟨ci, hi, bi⟩ := hasIndep_spec n o h (List.replicate (q + 1) ())
      (R.filter (memQ o B)) [] (by simp only [List.length_nil, List.length_replicate]; omega)
    rw [List.length_replicate] at bi
    have hlen := List.length_filter_le (memQ o B) R
    have hp : ((R.filter (memQ o B)).length + 1) ^ (q + 1) ≤ (R.length + 1) ^ (q + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have hpm := Nat.mul_le_mul_left (5 * h + 16) hp
    have sup := pow_add_le (R.length + 1) (sumLen1 t) q
    have supm := Nat.mul_le_mul_left (5 * h + 16) sup
    rw [Nat.mul_add] at supm
    have e1 : (R.length + 1 + sumLen1 t) * (5 * B.length + 19) =
        R.length * (5 * B.length + 9) + R.length * 10 + (5 * B.length + 19) +
          sumLen1 t * (5 * B.length + 19) := by ring
    cases hind : indepQ o (List.replicate (q + 1) ()) (R.filter (memQ o B)) [] with
    | true =>
      have e : balQ o B (List.replicate (q + 1) ()) (R :: t) = false := by simp [balQ, hind]
      rw [e]
      rw [hind] at hi
      refine ⟨_, Eval.caseCons (a := encL R) (b := encLL t) rfl
        (Eval.letC (vals := [encL R, encL B]) rfl hk
          (Eval.letA (w := Val.nil) rfl
            (Eval.letC (vals := [encU (List.replicate (q + 1) ()), encL (R.filter (memQ o B)),
                encL []]) rfl hi
              (Eval.ifT rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)))))), ?_⟩
      show _ ≤ (R.length + 1 + sumLen1 t) * (5 * B.length + 19) +
        (5 * h + 16) * (R.length + 1 + sumLen1 t) ^ (q + 1) + 3
      omega
    | false =>
      have e : balQ o B (List.replicate (q + 1) ()) (R :: t) =
          balQ o B (List.replicate (q + 1) ()) t := by simp [balQ, hind]
      rw [e]
      rw [hind] at hi
      refine ⟨_, Eval.caseCons (a := encL R) (b := encLL t) rfl
        (Eval.letC (vals := [encL R, encL B]) rfl hk
          (Eval.letA (w := Val.nil) rfl
            (Eval.letC (vals := [encU (List.replicate (q + 1) ()), encL (R.filter (memQ o B)),
                encL []]) rfl hi
              (Eval.ifF rfl
                (Eval.letC (vals := [encLL t, encL B, encU (List.replicate (q + 1) ())]) rfl h1
                  (Eval.ret rfl)))))), ?_⟩
      show _ ≤ (R.length + 1 + sumLen1 t) * (5 * B.length + 19) +
        (5 * h + 16) * (R.length + 1 + sumLen1 t) ^ (q + 1) + 3
      omega

/-- The components computed from a list have total length plus number at most twice the
length of the list. -/
theorem sumLen1_comps : ∀ (clock rem : List ι), sumLen1 (compsL o clock rem) ≤ 2 * rem.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | _ :: cl, v :: t => by
    obtain ⟨l1, _, _⟩ := searchL_len o (v :: t) [v] t []
    have l3 : ([v] : List ι).length ≤
        (searchL o t (t.filter (adjQ o v) ++ []) (t.filter (nadjQ o v)) [v]).1.length :=
      (searchL_len o t (t.filter (adjQ o v) ++ []) (t.filter (nadjQ o v)) [v]).2.2
    have l3' : 1 ≤ (searchL o (v :: t) [v] t []).1.length := l3
    have ih := sumLen1_comps cl (searchL o (v :: t) [v] t []).2
    simp only [List.length_cons, List.length_nil] at l1
    show ((searchL o (v :: t) [v] t []).1.length + 1) +
      sumLen1 (compsL o cl (searchL o (v :: t) [v] t []).2) ≤ 2 * (t.length + 1)
    omega

/-- Function 28: the test of one candidate (paper.tex 1803-1811). -/
theorem passes_spec (J B Z : List ι) (q h : ℕ) (hq : q + 1 ≤ h) : ∃ c,
    Eval n o prog (argsEnv [encL J, encL B, encL Z, encU (List.replicate (q + 1) ())])
      passesBody (Val.bool (passQ o J B Z (List.replicate (q + 1) ()))) c ∧
    c ≤ J.length * (5 * Z.length + 9) + J.length * (13 * J.length + 29) +
      2 * J.length * (5 * B.length + 19) + (5 * h + 16) * (2 * J.length) ^ (q + 1) + 12 := by
  obtain ⟨c1, h1, b1⟩ := keepNot_spec n o Z J
  have hrem := List.length_filter_le (nmemQ o Z) J
  obtain ⟨c2, h2, b2⟩ := comps_spec n o (J.filter (nmemQ o Z)).length
    (J.filter (nmemQ o Z)) (J.filter (nmemQ o Z)) (Nat.le_refl _)
  obtain ⟨c3, h3, b3⟩ := balComps_spec n o B q h hq
    (compsL o (J.filter (nmemQ o Z)) (J.filter (nmemQ o Z)))
  have hs := sumLen1_comps o (J.filter (nmemQ o Z)) (J.filter (nmemQ o Z))
  have hs2 : sumLen1 (compsL o (J.filter (nmemQ o Z)) (J.filter (nmemQ o Z))) ≤ 2 * J.length := by
    omega
  have m1 : (J.filter (nmemQ o Z)).length * (13 * (J.filter (nmemQ o Z)).length + 29) ≤
      J.length * (13 * J.length + 29) := Nat.mul_le_mul hrem (by omega)
  have m2 : sumLen1 (compsL o (J.filter (nmemQ o Z)) (J.filter (nmemQ o Z))) *
      (5 * B.length + 19) ≤ 2 * J.length * (5 * B.length + 19) := Nat.mul_le_mul_right _ hs2
  have m3 : (5 * h + 16) *
      sumLen1 (compsL o (J.filter (nmemQ o Z)) (J.filter (nmemQ o Z))) ^ (q + 1) ≤
      (5 * h + 16) * (2 * J.length) ^ (q + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs2 _)
  refine ⟨_, Eval.letC (vals := [encL J, encL Z]) rfl h1
    (Eval.letC (vals := [encL (J.filter (nmemQ o Z)), encL (J.filter (nmemQ o Z))]) rfl h2
      (Eval.letC (vals := [encLL (compsL o (J.filter (nmemQ o Z)) (J.filter (nmemQ o Z))),
          encL B, encU (List.replicate (q + 1) ())]) rfl h3 (Eval.ret rfl))), ?_⟩
  omega

end Generic

/-! ## The test is Eq. (3) -/

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem antiQ_oracle (a : V) : ∀ (ch : List V),
    antiQ (oracleOf G) a ch = true ↔ ∀ c, c ∈ ch → ¬ G.Adj a c
  | [] => by simp [antiQ]
  | b :: t => by simp [antiQ, oracleOf_adj, antiQ_oracle a t]

/-- `indepQ` finds exactly the sublists of the required length that are independent and have
no neighbor in `ch`. -/
theorem indepQ_iff : ∀ (cl : List Unit) (xs ch : List V),
    indepQ (oracleOf G) cl xs ch = true ↔
      ∃ I : List V, I.Sublist xs ∧ I.length = cl.length ∧
        (∀ a, a ∈ I → ∀ c, c ∈ ch → ¬ G.Adj a c) ∧ I.Pairwise (fun a b => ¬ G.Adj b a)
  | [], xs, ch => by
    constructor
    · intro _
      exact ⟨[], List.nil_sublist _, rfl, fun a ha => absurd ha (by simp), List.Pairwise.nil⟩
    · intro _
      exact indepQ_nil _ xs ch
  | k :: cl, [], ch => by
    constructor
    · intro h
      exact absurd h (by simp [indepQ])
    · rintro ⟨I, hs, hl, _⟩
      have e : I = [] := List.eq_nil_of_sublist_nil hs
      rw [e] at hl
      simp at hl
  | k :: cl, a :: t, ch => by
    have e : indepQ (oracleOf G) (k :: cl) (a :: t) ch =
        ((antiQ (oracleOf G) a ch && indepQ (oracleOf G) cl t (a :: ch)) ||
          indepQ (oracleOf G) (k :: cl) t ch) := rfl
    rw [e, Bool.or_eq_true, Bool.and_eq_true, antiQ_oracle, indepQ_iff cl t (a :: ch),
      indepQ_iff (k :: cl) t ch]
    constructor
    · rintro (⟨h1, I, hs, hl, hc, hp⟩ | ⟨I, hs, hl, hc, hp⟩)
      · refine ⟨a :: I, hs.cons₂ a, by simp [hl], ?_, ?_⟩
        · intro x hx c hc'
          rcases List.mem_cons.mp hx with h2 | h2
          · rw [h2]
            exact h1 c hc'
          · exact hc x h2 c (List.mem_cons_of_mem _ hc')
        · exact List.pairwise_cons.mpr ⟨fun b hb => hc b hb a List.mem_cons_self, hp⟩
      · exact ⟨I, hs.cons a, hl, hc, hp⟩
    · rintro ⟨I, hs, hl, hc, hp⟩
      rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, hr, hrs⟩
      · exact Or.inr ⟨I, h1, hl, hc, hp⟩
      · left
        rw [hr] at hl hc hp
        obtain ⟨p1, p2⟩ := List.pairwise_cons.mp hp
        refine ⟨fun c hc' => hc a List.mem_cons_self c hc', r, hrs, by simpa using hl, ?_, p2⟩
        intro x hx c hc'
        rcases List.mem_cons.mp hc' with h2 | h2
        · rw [h2]
          exact p1 x hx
        · exact hc x (List.mem_cons_of_mem _ hx) c h2

theorem pairwise_of_all {R : V → V → Prop} : ∀ (l : List V),
    (∀ a, a ∈ l → ∀ b, b ∈ l → R a b) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: t, h => List.pairwise_cons.mpr
      ⟨fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem _ hb),
        pairwise_of_all t (fun x hx y hy =>
          h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩

theorem all_of_pairwise {R : V → V → Prop} (symm : ∀ a b, R a b → R b a) : ∀ (l : List V),
    l.Pairwise R → ∀ x, x ∈ l → ∀ y, y ∈ l → x ≠ y → R x y
  | [], _, x, hx, _, _, _ => absurd hx (by simp)
  | a :: t, hp, x, hx, y, hy, hne => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]
      exact p1 y h2
    · rw [h2]
      exact symm _ _ (p1 x h1)
    · exact all_of_pairwise symm t p2 x h1 y h2 hne

/-- On a list without repetition, `indepQ` with no forbidden vertices decides whether the set
of the list contains an independent set with `|cl|` vertices. -/
theorem indep_finset {L : List V} (nd : L.Nodup) (cl : List Unit) :
    indepQ (oracleOf G) cl L [] = true ↔
      ∃ F : Finset V, F ⊆ L.toFinset ∧ F.card = cl.length ∧ Independent G F := by
  rw [indepQ_iff]
  constructor
  · rintro ⟨I, hs, hl, _, hp⟩
    have ndI : I.Nodup := nd.sublist hs
    refine ⟨I.toFinset, fun x hx => List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp hx)),
      by rw [List.toFinset_card_of_nodup ndI, hl], ?_⟩
    intro x hx y hy
    by_cases e : x = y
    · rw [e]
      exact G.irrefl
    · exact all_of_pairwise (R := fun a b => ¬ G.Adj b a) (fun a b h adj => h adj.symm) I hp
        y (List.mem_toFinset.mp hy) x (List.mem_toFinset.mp hx) (Ne.symm e)
  · rintro ⟨F, hsub, hcard, hind⟩
    have e : (L.filter (fun x => decide (x ∈ F))).toFinset = F := by
      ext x
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩⟩
    refine ⟨L.filter (fun x => decide (x ∈ F)), List.filter_sublist, ?_,
      fun a _ c hc => absurd hc (by simp), ?_⟩
    · rw [← List.toFinset_card_of_nodup (nd.filter _), e, hcard]
    · apply pairwise_of_all
      intro a ha b hb
      have ha' : a ∈ F := by
        have j := (List.mem_filter.mp ha).2
        simpa using j
      have hb' : b ∈ F := by
        have j := (List.mem_filter.mp hb).2
        simpa using j
      exact hind b hb' a ha'

/-- `α(U) ≤ k` exactly when `U` contains no independent set with `k + 1` vertices. -/
theorem alpha_le_iff (U : Finset V) (k : ℕ) :
    alpha G U ≤ k ↔ ¬ ∃ F : Finset V, F ⊆ U ∧ F.card = k + 1 ∧ Independent G F := by
  constructor
  · rintro h ⟨F, hs, hc, hi⟩
    have j := card_le_alpha G hs hi
    omega
  · intro h
    apply alpha_le G
    intro I hI hind
    by_contra hlt
    have hlt' : k + 1 ≤ I.card := by omega
    obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq hlt'
    exact h ⟨F, hF.trans hI, hFc, fun x hx y hy => hind x (hF hx) y (hF hy)⟩

theorem count_split (u w : V) : ∀ (un : List V),
    (un.filter (adjQ (oracleOf G) u)).count w + (un.filter (nadjQ (oracleOf G) u)).count w =
      un.count w
  | [] => rfl
  | a :: t => by
    have iht := count_split u w t
    cases ha : (oracleOf G).adj u a with
    | true =>
      rw [List.filter_cons_of_pos (by simp [adjQ, ha] : adjQ (oracleOf G) u a = true),
        List.filter_cons_of_neg (by simp [nadjQ, ha] : ¬ nadjQ (oracleOf G) u a = true)]
      simp only [List.count_cons]
      omega
    | false =>
      rw [List.filter_cons_of_neg (by simp [adjQ, ha] : ¬ adjQ (oracleOf G) u a = true),
        List.filter_cons_of_pos (by simp [nadjQ, ha] : nadjQ (oracleOf G) u a = true)]
      simp only [List.count_cons]
      omega

/-- In the search no vertex is counted more often in the scanned list than it occurs in the
three lists together. -/
theorem searchL_count (w : V) : ∀ (clock fr un re : List V),
    (searchL (oracleOf G) clock fr un re).1.count w ≤ fr.count w + un.count w + re.count w
  | [], fr, un, re => by
    show re.count w ≤ fr.count w + un.count w + re.count w
    omega
  | _ :: _, [], un, re => by
    show re.count w ≤ ([] : List V).count w + un.count w + re.count w
    omega
  | _ :: cl, u :: fr, un, re => by
    have ih := searchL_count w cl (un.filter (adjQ (oracleOf G) u) ++ fr)
      (un.filter (nadjQ (oracleOf G) u)) (u :: re)
    have hsplit := count_split G u w un
    simp only [List.count_append, List.count_cons] at ih ⊢
    show (searchL (oracleOf G) cl (un.filter (adjQ (oracleOf G) u) ++ fr)
      (un.filter (nadjQ (oracleOf G) u)) (u :: re)).1.count w ≤ _
    omega

/-- The components computed from a list without repetition have no repetition. -/
theorem comps_nodup : ∀ (clock rem : List V), rem.Nodup →
    ∀ C, C ∈ compsL (oracleOf G) clock rem → C.Nodup
  | [], _, _, C, hC => absurd hC (by simp [compsL])
  | _ :: _, [], _, C, hC => absurd hC (by simp [compsL])
  | _ :: cl, v :: t, nd, C, hC => by
    have hC' : C ∈ (searchL (oracleOf G) (v :: t) [v] t []).1 ::
        compsL (oracleOf G) cl (searchL (oracleOf G) (v :: t) [v] t []).2 := hC
    rcases List.mem_cons.mp hC' with h1 | h1
    · rw [h1]
      apply List.nodup_iff_count_le_one.mpr
      intro w
      have j := searchL_count G w (v :: t) [v] t []
      have j2 := List.nodup_iff_count_le_one.mp nd w
      simp only [List.count_cons, List.count_nil] at j j2
      omega
    · have sub : (searchL (oracleOf G) (v :: t) [v] t []).2.Sublist t := by
        have hl := split_length (oracleOf G) v t
        have key : ∀ (clock fr un re : List V),
            (searchL (oracleOf G) clock fr un re).2.Sublist un := by
          intro clock
          induction clock with
          | nil => intro fr un re; exact List.Sublist.refl _
          | cons k cl' ihc =>
            intro fr un re
            cases fr with
            | nil => exact List.Sublist.refl _
            | cons u fr' =>
              exact (ihc (un.filter (adjQ (oracleOf G) u) ++ fr')
                (un.filter (nadjQ (oracleOf G) u)) (u :: re)).trans List.filter_sublist
        exact key (v :: t) [v] t []
      exact comps_nodup cl _ ((List.nodup_cons.mp nd).2.sublist sub) C h1

theorem balQ_iff (B : List V) (kcl : List Unit) : ∀ (comps : List (List V)),
    balQ (oracleOf G) B kcl comps = true ↔
      ∀ C, C ∈ comps → indepQ (oracleOf G) kcl (C.filter (memQ (oracleOf G) B)) [] = false
  | [] => by simp [balQ]
  | R :: t => by simp [balQ, balQ_iff B kcl t]

/-- Eq. (3), paper.tex 949-953 and 956: with `k + 1` links, the test of function 28 on the
vertex set `J` listed without repetition answers `true` exactly when every component `R` of
`J - Z` satisfies `α(B ∩ R) ≤ k`. -/
theorem passQ_iff (Jl Bl Zl : List V) (ndJ : Jl.Nodup) (k : ℕ) :
    passQ (oracleOf G) Jl Bl Zl (List.replicate (k + 1) ()) = true ↔
      ∀ R : Finset V, Piece G (Jl.toFinset \ Zl.toFinset) R → alpha G (Bl.toFinset ∩ R) ≤ k := by
  have ndr : (Jl.filter (nmemQ (oracleOf G) Zl)).Nodup := ndJ.filter _
  have er : (Jl.filter (nmemQ (oracleOf G) Zl)).toFinset = Jl.toFinset \ Zl.toFinset := by
    ext v
    rw [List.mem_toFinset, List.mem_filter, Finset.mem_sdiff, List.mem_toFinset,
      List.mem_toFinset]
    unfold nmemQ
    rw [memQ_oracle]
    simp
  have pieces := comps_pieces G (Jl.filter (nmemQ (oracleOf G) Zl))
    (Jl.filter (nmemQ (oracleOf G) Zl)) ndr (Nat.le_refl _)
  rw [er] at pieces
  have ndc := comps_nodup G (Jl.filter (nmemQ (oracleOf G) Zl))
    (Jl.filter (nmemQ (oracleOf G) Zl)) ndr
  have one : ∀ C, C ∈ compsL (oracleOf G) (Jl.filter (nmemQ (oracleOf G) Zl))
      (Jl.filter (nmemQ (oracleOf G) Zl)) →
      (indepQ (oracleOf G) (List.replicate (k + 1) ()) (C.filter (memQ (oracleOf G) Bl)) [] =
        false ↔ alpha G (Bl.toFinset ∩ C.toFinset) ≤ k) := by
    intro C hC
    have ndL : (C.filter (memQ (oracleOf G) Bl)).Nodup := (ndc C hC).filter _
    have eL : (C.filter (memQ (oracleOf G) Bl)).toFinset = Bl.toFinset ∩ C.toFinset := by
      ext v
      rw [List.mem_toFinset, List.mem_filter, Finset.mem_inter, List.mem_toFinset,
        List.mem_toFinset, memQ_oracle, decide_eq_true_iff]
      exact and_comm
    rw [alpha_le_iff, ← eL, ← Bool.not_eq_true]
    have key := indep_finset G ndL (List.replicate (k + 1) ())
    rw [List.length_replicate] at key
    exact not_congr key
  unfold passQ
  rw [balQ_iff]
  constructor
  · intro h R hR
    obtain ⟨C, hC, e⟩ := (pieces R).mp hR
    rw [← e]
    exact (one C hC).mp (h C hC)
  · intro h C hC
    exact (one C hC).mpr (h C.toFinset ((pieces C.toFinset).mpr ⟨C, hC, rfl⟩))

end Graph

end EHFPaper.Lang
