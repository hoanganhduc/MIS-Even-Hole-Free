import Statements.CostPool
import Statements.CostBal

/-!
# Operation count of sec:time: the search for a balanced separator (paper.tex 955-958, 1797-1820)

Functions 29-35 of the program on an arbitrary oracle: what they compute as list functions
and in how many steps. `sep_spec`: function 35 returns the encoding of `sepL o J B` in at most
`sepB |J| |B|` steps. The enumeration takes or skips each member of the family, unsuccessful
partial choices included, and evaluates each complete choice once with function 34 (its union, the
test of Eq. (3) and the comparison with the best union so far); with `m` members to choose and `E`
a bound for one such evaluation (`evBound`), `enum_spec` bounds its steps `c` by
`c + 7 ≤ (E + 10) (|F|+1)^m`. The agreement of `sepL` with `EHFPaper.search` is in `CostSep`.
-/

namespace EHFPaper.Lang

/-! ## The list functions computed by the program -/

/-- Does `v` occur in one of the lists? -/
def anyMemQ {ι : Type} (o : Oracle ι) (v : ι) : List (List ι) → Bool
  | [] => false
  | C :: t => memQ o C v || anyMemQ o v t

/-- The test of function 30. -/
def unionQ {ι : Type} (o : Oracle ι) (Cs : List (List ι)) (v : ι) : Bool := anyMemQ o v Cs

/-- `lexR o ys xs`: is `xs` lexicographically less than `ys`, a proper prefix first? -/
def lexR {ι : Type} (o : Oracle ι) : List ι → List ι → Bool
  | [], _ => false
  | _ :: _, [] => true
  | b :: t, a :: s => isLt (o.cmp a b) || (!isLt (o.cmp b a) && lexR o t s)

/-- A list of links as long as the shorter of the two lists. -/
def minU {α : Type} : List Unit → List α → List Unit
  | [], _ => []
  | _ :: _, [] => []
  | _ :: c, _ :: f => () :: minU c f

/-- One candidate of the search as a function on the best union so far. -/
def evQ {ι : Type} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit) (ch : List (List ι))
    (best : Option (List ι)) : Option (List ι) :=
  bif passQ o J B (J.filter (unionQ o ch)) kcl1 then
    match best with
    | none => some (J.filter (unionQ o ch))
    | some Zb => bif lexR o Zb (J.filter (unionQ o ch)) then some (J.filter (unionQ o ch))
        else some Zb
  else best

/-- The enumeration of function 33 with an arbitrary treatment `ev` of a complete choice. -/
def enumL {ι : Type} (ev : List (List ι) → Option (List ι) → Option (List ι)) :
    List Unit → List (List ι) → List (List ι) → Option (List ι) → Option (List ι)
  | [], _, ch, best => ev ch best
  | _ :: _, [], _, best => best
  | k :: cl, C :: Ft, ch, best => enumL ev (k :: cl) Ft ch (enumL ev cl Ft (C :: ch) best)

theorem enumL_nil {ι : Type} (ev : List (List ι) → Option (List ι) → Option (List ι))
    (F ch : List (List ι)) (best : Option (List ι)) : enumL ev [] F ch best = ev ch best := by
  cases F <;> rfl

/-- The search of function 35 as a list function, with `K = 10074`: among the unions of exactly
`min(K, |famL o J|)` members of `famL o J` that pass the test of Eq. (3) (on sets of `K + 1`
vertices of `B`), the least one under the comparison `lexR o`; `none` if no union passes. For the
oracle of `G` and `J` in the fixed order without repetition, this is the lexicographically least
passing union (`sepL_eq`). -/
def sepL {ι : Type} (o : Oracle ι) (J B : List ι) : Option (List ι) :=
  enumL (evQ o J B (List.replicate (10074 + 1) ()))
    (minU (List.replicate 10074 ()) (famL o J)) (famL o J) [] none

/-- The length of the stored list. -/
def lenO {ι : Type} : Option (List ι) → ℕ
  | none => 0
  | some Z => Z.length

/-- The bound for one candidate: `j = |J|`, `b = |B|`, members of at most `k` vertices, at
most `q0` chosen members, `q + 1` vertices in the independent sets, and `h ≥ q + 1`. -/
def evBound (j b k q0 q h : ℕ) : ℕ :=
  j * (q0 * (5 * k + 8) + 9) + j * (5 * j + 9) + j * (13 * j + 29) +
    2 * j * (5 * b + 19) + (5 * h + 16) * (2 * j) ^ (q + 1) + 8 * j + 40

/-- The bound for one search: `s = |J|`, `b = |B|`. -/
def sepB (s b : ℕ) : ℕ :=
  s * (poolB s + 4) + 6 * 10074 + 20200 +
    (evBound s b s 10074 10074 10075 + 10) * ((s + 1) ^ 2 + 1) ^ 10074

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-! ## Evaluation of functions 29-35 on an arbitrary oracle -/

/-- Function 29, in at most `|Cs| (5 k + 8) + 3` steps. -/
theorem memAny_spec (v : ι) (k : ℕ) : ∀ (Cs : List (List ι)), (∀ C ∈ Cs, C.length ≤ k) → ∃ c,
    Eval n o prog (argsEnv [Val.vtx v, encLL Cs]) memAnyBody (Val.bool (anyMemQ o v Cs)) c ∧
      c ≤ Cs.length * (5 * k + 8) + 3
  | [], _ => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)), by simp⟩
  | C :: t, hk => by
    obtain ⟨c1, h1, b1⟩ := memAny_spec v k t (fun D hD => hk D (List.mem_cons_of_mem _ hD))
    obtain ⟨cm, hm, bm⟩ := mem_spec n o v C
    have hC : C.length ≤ k := hk C List.mem_cons_self
    have ar : (t.length + 1) * (5 * k + 8) = t.length * (5 * k + 8) + (5 * k + 8) := by ring
    cases hq : memQ o C v with
    | true =>
      have e : anyMemQ o v (C :: t) = true := by simp [anyMemQ, hq]
      rw [e]
      rw [hq] at hm
      refine ⟨_, Eval.caseCons (a := encL C) (b := encLL t) rfl
        (Eval.letC (vals := [Val.vtx v, encL C]) rfl hm (Eval.ifT rfl (Eval.ret rfl))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : anyMemQ o v (C :: t) = anyMemQ o v t := by simp [anyMemQ, hq]
      rw [e]
      rw [hq] at hm
      refine ⟨_, Eval.caseCons (a := encL C) (b := encLL t) rfl
        (Eval.letC (vals := [Val.vtx v, encL C]) rfl hm
          (Eval.ifF rfl (Eval.letC (vals := [Val.vtx v, encLL t]) rfl h1 (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 30, in at most `|J| (|Cs| (5 k + 8) + 9) + 2` steps. -/
theorem unionOf_spec (Cs : List (List ι)) (k : ℕ) (hk : ∀ C ∈ Cs, C.length ≤ k) :
    ∀ (J : List ι), ∃ c,
      Eval n o prog (argsEnv [encL J, encLL Cs]) unionOfBody (encL (J.filter (unionQ o Cs))) c ∧
      c ≤ J.length * (Cs.length * (5 * k + 8) + 9) + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | v :: t => by
    obtain ⟨c1, h1, b1⟩ := unionOf_spec Cs k hk t
    obtain ⟨cm, hm, bm⟩ := memAny_spec n o v k Cs hk
    have ar : (t.length + 1) * (Cs.length * (5 * k + 8) + 9) =
        t.length * (Cs.length * (5 * k + 8) + 9) + (Cs.length * (5 * k + 8) + 9) := by ring
    cases hq : anyMemQ o v Cs with
    | true =>
      have e : (v :: t).filter (unionQ o Cs) = v :: t.filter (unionQ o Cs) :=
        List.filter_cons_of_pos (by simp [unionQ, hq])
      rw [e]
      rw [hq] at hm
      refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL t) rfl
        (Eval.letC (vals := [encL t, encLL Cs]) rfl h1
          (Eval.letC (vals := [Val.vtx v, encLL Cs]) rfl hm
            (Eval.ifT rfl
              (Eval.letA (w := encL (v :: t.filter (unionQ o Cs))) rfl (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : (v :: t).filter (unionQ o Cs) = t.filter (unionQ o Cs) :=
        List.filter_cons_of_neg (by simp [unionQ, hq])
      rw [e]
      rw [hq] at hm
      refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL t) rfl
        (Eval.letC (vals := [encL t, encLL Cs]) rfl h1
          (Eval.letC (vals := [Val.vtx v, encLL Cs]) rfl hm (Eval.ifF rfl (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 31, in at most `8 |ys| + 3` steps. -/
theorem lexLt_spec : ∀ (ys xs : List ι), ∃ c,
    Eval n o prog (argsEnv [encL xs, encL ys]) lexLtBody (Val.bool (lexR o ys xs)) c ∧
      c ≤ 8 * ys.length + 3
  | [], xs => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)), by simp⟩
  | y :: t, [] => by
    refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
      (Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl))), ?_⟩
    simp only [List.length_cons]
    omega
  | y :: t, a :: s => by
    obtain ⟨c1, h1, b1⟩ := lexLt_spec t s
    cases hab : isLt (o.cmp a y) with
    | true =>
      have e : lexR o (y :: t) (a :: s) = true := by simp [lexR, hab]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
        (Eval.caseCons (a := Val.vtx a) (b := encL s) rfl
          (Eval.letA (w := Val.bool (isLt (o.cmp a y))) rfl
            (Eval.ifT (congrArg Val.bool hab) (Eval.ret (congrArg Val.bool hab))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      cases hba : isLt (o.cmp y a) with
      | true =>
        have e : lexR o (y :: t) (a :: s) = false := by simp [lexR, hab, hba]
        rw [e]
        refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
          (Eval.caseCons (a := Val.vtx a) (b := encL s) rfl
            (Eval.letA (w := Val.bool (isLt (o.cmp a y))) rfl
              (Eval.ifF (congrArg Val.bool hab)
                (Eval.letA (w := Val.bool (isLt (o.cmp y a))) rfl
                  (Eval.ifT (congrArg Val.bool hba)
                    (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl))))))), ?_⟩
        simp only [List.length_cons]
        omega
      | false =>
        have e : lexR o (y :: t) (a :: s) = lexR o t s := by simp [lexR, hab, hba]
        rw [e]
        refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
          (Eval.caseCons (a := Val.vtx a) (b := encL s) rfl
            (Eval.letA (w := Val.bool (isLt (o.cmp a y))) rfl
              (Eval.ifF (congrArg Val.bool hab)
                (Eval.letA (w := Val.bool (isLt (o.cmp y a))) rfl
                  (Eval.ifF (congrArg Val.bool hba)
                    (Eval.letC (vals := [encL s, encL t]) rfl h1 (Eval.ret rfl))))))), ?_⟩
        simp only [List.length_cons]
        omega

/-- Function 32, in at most `6 |kcl| + 3` steps. -/
theorem minClock_spec : ∀ (kcl : List Unit) (F : List (List ι)), ∃ c,
    Eval n o prog (argsEnv [encU kcl, encLL F]) minClockBody (encU (minU kcl F)) c ∧
      c ≤ 6 * kcl.length + 3
  | [], F => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | k :: cl, [] => by
    refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
      (Eval.caseNil rfl (Eval.ret rfl)), ?_⟩
    simp only [List.length_cons]
    omega
  | k :: cl, C :: f => by
    obtain ⟨c1, h1, b1⟩ := minClock_spec cl f
    refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
      (Eval.caseCons (a := encL C) (b := encLL f) rfl
        (Eval.letC (vals := [encU cl, encLL f]) rfl h1
          (Eval.letA (w := Val.nil) rfl
            (Eval.letA (w := encU (() :: minU cl f)) rfl (Eval.ret rfl))))), ?_⟩
    simp only [List.length_cons]
    omega

theorem minU_len {α : Type} : ∀ (kcl : List Unit) (F : List α),
    (minU kcl F).length ≤ kcl.length ∧ (minU kcl F).length ≤ F.length ∧
      (kcl.length ≤ F.length → (minU kcl F).length = kcl.length) ∧
      (F.length ≤ kcl.length → (minU kcl F).length = F.length)
  | [], F => ⟨Nat.le_refl _, Nat.zero_le _, fun _ => rfl, fun h => by
      show 0 = F.length
      have h' : F.length ≤ 0 := h
      omega⟩
  | _ :: cl, [] => ⟨Nat.zero_le _, Nat.le_refl _, fun h => by
      exfalso
      simp only [List.length_cons, List.length_nil] at h
      omega, fun _ => rfl⟩
  | _ :: cl, _ :: f => by
    obtain ⟨h1, h2, h3, h4⟩ := minU_len cl f
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · show (minU cl f).length + 1 ≤ cl.length + 1
      omega
    · show (minU cl f).length + 1 ≤ f.length + 1
      omega
    · show (minU cl f).length + 1 = cl.length + 1
      simp only [List.length_cons] at h
      have j := h3 (by omega)
      omega
    · show (minU cl f).length + 1 = f.length + 1
      simp only [List.length_cons] at h
      have j := h4 (by omega)
      omega

theorem evQ_len (J B : List ι) (kcl1 : List Unit) (ch : List (List ι)) (best : Option (List ι))
    (hb : lenO best ≤ J.length) : lenO (evQ o J B kcl1 ch best) ≤ J.length := by
  have hf := List.length_filter_le (unionQ o ch) J
  unfold evQ
  cases passQ o J B (J.filter (unionQ o ch)) kcl1 with
  | false => exact hb
  | true =>
    cases best with
    | none => exact hf
    | some Zb =>
      show lenO (bif lexR o Zb (J.filter (unionQ o ch)) then some (J.filter (unionQ o ch))
        else some Zb) ≤ J.length
      cases lexR o Zb (J.filter (unionQ o ch)) with
      | false => exact hb
      | true => exact hf

/-- Function 34: one candidate, in at most `evBound` steps. -/
theorem evalCand_spec (J B : List ι) (q h : ℕ) (hq : q + 1 ≤ h) (k q0 : ℕ)
    (ch : List (List ι)) (best : Option (List ι)) (hk : ∀ C ∈ ch, C.length ≤ k)
    (hch : ch.length ≤ q0) (hb : lenO best ≤ J.length) : ∃ c,
    Eval n o prog
      (argsEnv [encLL ch, encL J, encL B, encU (List.replicate (q + 1) ()), encO best])
      evalCandBody (encO (evQ o J B (List.replicate (q + 1) ()) ch best)) c ∧
    c ≤ evBound J.length B.length k q0 q h := by
  obtain ⟨cu, hu, bu⟩ := unionOf_spec n o ch k hk J
  obtain ⟨cp, hp, bp⟩ := passes_spec n o J B (J.filter (unionQ o ch)) q h hq
  have hf := List.length_filter_le (unionQ o ch) J
  have m1 : J.length * (ch.length * (5 * k + 8) + 9) ≤ J.length * (q0 * (5 * k + 8) + 9) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hch) _)
  have m2 : J.length * (5 * (J.filter (unionQ o ch)).length + 9) ≤
      J.length * (5 * J.length + 9) := Nat.mul_le_mul_left _ (by omega)
  unfold evBound
  cases hpass : passQ o J B (J.filter (unionQ o ch)) (List.replicate (q + 1) ()) with
  | false =>
    have e : evQ o J B (List.replicate (q + 1) ()) ch best = best := by
      unfold evQ
      rw [hpass] <;> rfl
    rw [e]
    rw [hpass] at hp
    refine ⟨_, Eval.letC (vals := [encL J, encLL ch]) rfl hu
      (Eval.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
          encU (List.replicate (q + 1) ())]) rfl hp (Eval.ifF rfl (Eval.ret rfl))), ?_⟩
    omega
  | true =>
    rw [hpass] at hp
    cases best with
    | none =>
      have e : evQ o J B (List.replicate (q + 1) ()) ch none = some (J.filter (unionQ o ch)) := by
        unfold evQ
        rw [hpass] <;> rfl
      rw [e]
      refine ⟨_, Eval.letC (vals := [encL J, encLL ch]) rfl hu
        (Eval.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
            encU (List.replicate (q + 1) ())]) rfl hp
          (Eval.ifT rfl
            (Eval.caseNil rfl
              (Eval.letA (w := Val.nil) rfl
                (Eval.letA (w := encO (some (J.filter (unionQ o ch)))) rfl (Eval.ret rfl)))))), ?_⟩
      omega
    | some Zb =>
      have hb' : Zb.length ≤ J.length := hb
      obtain ⟨cl, hl, bl⟩ := lexLt_spec n o Zb (J.filter (unionQ o ch))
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
        refine ⟨_, Eval.letC (vals := [encL J, encLL ch]) rfl hu
          (Eval.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
              encU (List.replicate (q + 1) ())]) rfl hp
            (Eval.ifT rfl
              (Eval.caseCons (a := encL Zb) (b := Val.nil) rfl
                (Eval.letC (vals := [encL (J.filter (unionQ o ch)), encL Zb]) rfl hl
                  (Eval.ifT rfl
                    (Eval.letA (w := Val.nil) rfl
                      (Eval.letA (w := encO (some (J.filter (unionQ o ch)))) rfl
                        (Eval.ret rfl)))))))), ?_⟩
        omega
      | false =>
        have e : evQ o J B (List.replicate (q + 1) ()) ch (some Zb) = some Zb := by
          unfold evQ
          rw [hpass]
          show (bif lexR o Zb (J.filter (unionQ o ch)) then some (J.filter (unionQ o ch))
            else some Zb) = _
          rw [hlex] <;> rfl
        rw [e]
        rw [hlex] at hl
        refine ⟨_, Eval.letC (vals := [encL J, encLL ch]) rfl hu
          (Eval.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
              encU (List.replicate (q + 1) ())]) rfl hp
            (Eval.ifT rfl
              (Eval.caseCons (a := encL Zb) (b := Val.nil) rfl
                (Eval.letC (vals := [encL (J.filter (unionQ o ch)), encL Zb]) rfl hl
                  (Eval.ifF rfl (Eval.ret rfl)))))), ?_⟩
        omega

/-- Function 33: the enumeration. With `E` a bound for one candidate, the number of steps `c`
satisfies `c + 7 ≤ (E + 10) (|F|+1)^|cl|` (paper.tex 1797: the subfamilies examined). -/
theorem enum_spec (J B : List ι) (q h : ℕ) (hq : q + 1 ≤ h) (k q0 : ℕ) :
    ∀ (cl : List Unit) (F ch : List (List ι)) (best : Option (List ι)),
      (∀ C ∈ ch, C.length ≤ k) → (∀ C ∈ F, C.length ≤ k) → ch.length + cl.length ≤ q0 →
      lenO best ≤ J.length → ∃ c,
        Eval n o prog
          (argsEnv [encU cl, encLL F, encLL ch, encL J, encL B,
            encU (List.replicate (q + 1) ()), encO best])
          enumSubBody (encO (enumL (evQ o J B (List.replicate (q + 1) ())) cl F ch best)) c ∧
        c + 7 ≤ (evBound J.length B.length k q0 q h + 10) * (F.length + 1) ^ cl.length ∧
        lenO (enumL (evQ o J B (List.replicate (q + 1) ())) cl F ch best) ≤ J.length
  | [], F, ch, best, hk, _, hc, hb => by
    obtain ⟨ce, he, be⟩ := evalCand_spec n o J B q h hq k q0 ch best hk
      (by simp only [List.length_nil] at hc; omega) hb
    rw [enumL_nil]
    refine ⟨_, Eval.caseNil rfl
      (Eval.letC (vals := [encLL ch, encL J, encL B, encU (List.replicate (q + 1) ()),
        encO best]) rfl he (Eval.ret rfl)), ?_, evQ_len o J B _ ch best hb⟩
    show ce + 1 + 1 + 1 + 7 ≤ (evBound J.length B.length k q0 q h + 10) * (F.length + 1) ^ 0
    simp only [Nat.pow_zero, Nat.mul_one]
    omega
  | u :: cl, [], ch, best, _, _, _, hb => by
    refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
      (Eval.caseNil rfl (Eval.ret rfl)), ?_, hb⟩
    show 1 + 1 + 1 + 7 ≤ (evBound J.length B.length k q0 q h + 10) * (0 + 1) ^ (cl.length + 1)
    simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one]
    omega
  | u :: cl, C :: Ft, ch, best, hk, hF, hc, hb => by
    simp only [List.length_cons] at hc
    obtain ⟨c1, h1, b1, l1⟩ := enum_spec J B q h hq k q0 cl Ft (C :: ch) best
      (fun D hD => by
        rcases List.mem_cons.mp hD with e | e
        · rw [e]
          exact hF C List.mem_cons_self
        · exact hk D e)
      (fun D hD => hF D (List.mem_cons_of_mem _ hD))
      (by simp only [List.length_cons]; omega) hb
    obtain ⟨c2, h2, b2, l2⟩ := enum_spec J B q h hq k q0 (u :: cl) Ft ch
      (enumL (evQ o J B (List.replicate (q + 1) ())) cl Ft (C :: ch) best)
      hk (fun D hD => hF D (List.mem_cons_of_mem _ hD))
      (by simp only [List.length_cons]; omega) l1
    simp only [List.length_cons] at b2
    have pw := pow_step Ft.length cl.length
    have hmul := Nat.mul_le_mul_left (evBound J.length B.length k q0 q h + 10) pw
    rw [Nat.mul_add] at hmul
    refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
      (Eval.caseCons (a := encL C) (b := encLL Ft) rfl
        (Eval.letA (w := encLL (C :: ch)) rfl
          (Eval.letC (vals := [encU cl, encLL Ft, encLL (C :: ch), encL J, encL B,
              encU (List.replicate (q + 1) ()), encO best]) rfl h1
            (Eval.letC (vals := [encU (u :: cl), encLL Ft, encLL ch, encL J, encL B,
                encU (List.replicate (q + 1) ()),
                encO (enumL (evQ o J B (List.replicate (q + 1) ())) cl Ft (C :: ch) best)])
              rfl h2 (Eval.ret rfl))))), ?_, l2⟩
    simp only [List.length_cons]
    omega

/-- Function 35: the search for a balanced separator (paper.tex 1797-1820). -/
theorem sep_spec (J B : List ι) : ∃ c,
    Eval n o prog (argsEnv [encL J, encL B]) sepSearchBody (encO (sepL o J B)) c ∧
      c ≤ sepB J.length B.length := by
  obtain ⟨cf, hf, bf⟩ := fam_spec n o J
  have hu1 := units_spec n o prog 10074
  have hu2 := units_spec n o prog (10074 + 1)
  obtain ⟨cm, hm, bm⟩ := minClock_spec n o (List.replicate 10074 ()) (famL o J)
  rw [List.length_replicate] at bm
  obtain ⟨hl1, _, _, _⟩ := minU_len (List.replicate 10074 ()) (famL o J)
  rw [List.length_replicate] at hl1
  obtain ⟨ce, he, be, _⟩ := enum_spec n o J B 10074 10075 (Nat.le_refl _) J.length 10074
    (minU (List.replicate 10074 ()) (famL o J)) (famL o J) [] none
    (fun C hC => absurd hC (by simp)) (famL_mem_len o J)
    (by simp only [List.length_nil]; omega) (Nat.zero_le _)
  have hF := famL_len_sq o J
  have p1 : ((famL o J).length + 1) ^ (minU (List.replicate 10074 ()) (famL o J)).length ≤
      ((J.length + 1) ^ 2 + 1) ^ (minU (List.replicate 10074 ()) (famL o J)).length :=
    Nat.pow_le_pow_left (by omega) _
  have p2 : ((J.length + 1) ^ 2 + 1) ^ (minU (List.replicate 10074 ()) (famL o J)).length ≤
      ((J.length + 1) ^ 2 + 1) ^ 10074 := Nat.pow_le_pow_right (by omega) hl1
  have p3 := Nat.mul_le_mul_left (evBound J.length B.length J.length 10074 10074 10075 + 10)
    (Nat.le_trans p1 p2)
  refine ⟨_, Eval.letC (vals := [encL J]) rfl hf
    (Eval.letC (vals := []) rfl hu1
      (Eval.letC (vals := []) rfl hu2
        (Eval.letC (vals := [encU (List.replicate 10074 ()), encLL (famL o J)]) rfl hm
          (Eval.letA (w := Val.nil) rfl
            (Eval.letC (vals := [encU (minU (List.replicate 10074 ()) (famL o J)),
                encLL (famL o J), encLL [], encL J, encL B,
                encU (List.replicate (10074 + 1) ()), encO none]) rfl he (Eval.ret rfl)))))), ?_⟩
  unfold sepB
  omega

end Generic

end EHFPaper.Lang
