import Statements.CostMain
import Statements.CostTrace

/-!
# Operation count of sec:time: counts of events in the runs

Proofs of the statements `eventCounts`, `searchAdjacency`, `candidateCalls`,
`minimumComparisons` and `fixedOrder` of `CostStatements` (paper.tex 1725, 1749-1751, 1797,
1819-1820). The runs of functions 2, 3, 6 and 33, 34, 35 are rebuilt with their lists of
events (`EvalT`, `CostTrace`); the runs of the functions that they call come from the earlier
modules through `Eval.toEvalT`, and `EvalT.callers` shows that they contain none of the
counted events. `EvalT.det` carries each count to every run.
-/

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Function 2 on a list `xs`: exactly `|xs|` adjacency tests. -/
theorem split_trace (u : ι) : ∀ xs : List ι, ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 2 (argsEnv [encL xs, Val.vtx u]) splitBody
      (Val.pair (encL (xs.filter (adjQ o u))) (encL (xs.filter (nadjQ o u)))) c tr ∧
      cnt (Ev.adj 2) tr = xs.length
  | [] => ⟨_, _, EvalT.caseNil rfl
      (EvalT.letA (w := Val.nil) rfl
        (EvalT.letA (w := Val.pair Val.nil Val.nil) rfl (EvalT.ret rfl))), by rfl⟩
  | a :: t => by
    obtain ⟨c1, tr1, h1, k1⟩ := split_trace u t
    cases ha : o.adj u a with
    | true =>
      have e1 : (a :: t).filter (adjQ o u) = a :: t.filter (adjQ o u) :=
        List.filter_cons_of_pos (by simp [adjQ, ha])
      have e2 : (a :: t).filter (nadjQ o u) = t.filter (nadjQ o u) :=
        List.filter_cons_of_neg (by simp [nadjQ, ha])
      rw [e1, e2]
      refine ⟨_, _, EvalT.caseCons (a := Val.vtx a) (b := encL t) rfl
        (EvalT.letC (vals := [encL t, Val.vtx u]) rfl h1
          (EvalT.letA (w := encL (t.filter (adjQ o u))) rfl
            (EvalT.letA (w := encL (t.filter (nadjQ o u))) rfl
              (EvalT.letA (w := Val.bool (o.adj u a)) rfl
                (EvalT.ifT (congrArg Val.bool ha)
                  (EvalT.letA (w := encL (a :: t.filter (adjQ o u))) rfl
                    (EvalT.letA (w := Val.pair (encL (a :: t.filter (adjQ o u)))
                        (encL (t.filter (nadjQ o u)))) rfl
                      (EvalT.ret rfl)))))))), ?_⟩
      show cnt (Ev.adj 2) (Ev.call 2 2 :: (tr1 ++ [Ev.adj 2])) = t.length + 1
      rw [cnt_cons_ne (by decide), cnt_append, k1, cnt_cons_self, cnt_nil] <;> rfl
    | false =>
      have e1 : (a :: t).filter (adjQ o u) = t.filter (adjQ o u) :=
        List.filter_cons_of_neg (by simp [adjQ, ha])
      have e2 : (a :: t).filter (nadjQ o u) = a :: t.filter (nadjQ o u) :=
        List.filter_cons_of_pos (by simp [nadjQ, ha])
      rw [e1, e2]
      refine ⟨_, _, EvalT.caseCons (a := Val.vtx a) (b := encL t) rfl
        (EvalT.letC (vals := [encL t, Val.vtx u]) rfl h1
          (EvalT.letA (w := encL (t.filter (adjQ o u))) rfl
            (EvalT.letA (w := encL (t.filter (nadjQ o u))) rfl
              (EvalT.letA (w := Val.bool (o.adj u a)) rfl
                (EvalT.ifF (congrArg Val.bool ha)
                  (EvalT.letA (w := encL (a :: t.filter (nadjQ o u))) rfl
                    (EvalT.letA (w := Val.pair (encL (t.filter (adjQ o u)))
                        (encL (a :: t.filter (nadjQ o u)))) rfl
                      (EvalT.ret rfl)))))))), ?_⟩
      show cnt (Ev.adj 2) (Ev.call 2 2 :: (tr1 ++ [Ev.adj 2])) = t.length + 1
      rw [cnt_cons_ne (by decide), cnt_append, k1, cnt_cons_self, cnt_nil] <;> rfl

/-- Function 3: at most one scan per link of the clock, and the scans make at most
`(number of scans) * |un|` adjacency tests. -/
theorem search_trace : ∀ (clock fr un re : List ι), ∃ (res : List ι) (c : ℕ) (tr : List Ev),
    EvalT n o prog 3 (argsEnv [encL clock, encL fr, encL un, encL re]) searchBody
      (encL res) c tr ∧
      cnt (Ev.call 3 2) tr ≤ clock.length ∧
      cnt (Ev.adj 2) tr ≤ cnt (Ev.call 3 2) tr * un.length
  | [], fr, un, re =>
    ⟨re, _, _, EvalT.caseNil rfl (EvalT.ret rfl), by exact Nat.le_refl 0,
      by exact Nat.zero_le _⟩
  | k :: cl, [], un, re =>
    ⟨re, _, _, EvalT.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (EvalT.caseNil rfl (EvalT.ret rfl)), by exact Nat.zero_le _, by exact Nat.zero_le _⟩
  | k :: cl, v :: ft, un, re => by
    obtain ⟨cs, trs, hs, ks⟩ := split_trace n o v un
    obtain ⟨ca, ha, _⟩ := app_spec n o (un.filter (adjQ o v)) ft
    obtain ⟨tra, hta⟩ := Eval.toEvalT ha 0
    have za := EvalT.callers (p := pIs 0) self0_closed hta rfl rfl
    have zs := EvalT.callers (p := pIs 2) self2_closed hs rfl rfl
    obtain ⟨res, cr, trr, hr, kr1, kr2⟩ := search_trace cl (un.filter (adjQ o v) ++ ft)
      (un.filter (nadjQ o v)) (v :: re)
    have hle := List.length_filter_le (nadjQ o v) un
    have a1 : cnt (Ev.adj 2) tra = 0 := cnt_zero (p := pIs 0) rfl tra za
    have a2 : cnt (Ev.call 3 2) tra = 0 := cnt_zero (p := pIs 0) rfl tra za
    have s2 : cnt (Ev.call 3 2) trs = 0 := cnt_zero (p := pIs 2) rfl trs zs
    have eP : cnt (Ev.call 3 2)
        (Ev.call 3 2 :: (trs ++ (Ev.call 3 0 :: (tra ++ (Ev.call 3 3 :: (trr ++ [])))))) =
        cnt (Ev.call 3 2) trr + 1 := by
      rw [cnt_cons_self, cnt_append, cnt_cons_ne (by decide), cnt_append,
        cnt_cons_ne (by decide), cnt_append, cnt_nil, s2, a2] <;> omega
    have eA : cnt (Ev.adj 2)
        (Ev.call 3 2 :: (trs ++ (Ev.call 3 0 :: (tra ++ (Ev.call 3 3 :: (trr ++ [])))))) =
        un.length + cnt (Ev.adj 2) trr := by
      rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
        cnt_cons_ne (by decide), cnt_append, cnt_nil, ks, a1] <;> omega
    refine ⟨res, _, _, EvalT.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (EvalT.caseCons (a := Val.vtx v) (b := encL ft) rfl
        (EvalT.letC (vals := [encL un, Val.vtx v]) rfl hs
          (EvalT.letA (w := encL (un.filter (adjQ o v))) rfl
            (EvalT.letA (w := encL (un.filter (nadjQ o v))) rfl
              (EvalT.letC (vals := [encL (un.filter (adjQ o v)), encL ft]) rfl hta
                (EvalT.letA (w := encL (v :: re)) rfl
                  (EvalT.letC (vals := [encL cl, encL (un.filter (adjQ o v) ++ ft),
                      encL (un.filter (nadjQ o v)), encL (v :: re)]) rfl hr
                    (EvalT.ret rfl)))))))), ?_, ?_⟩
    · show cnt (Ev.call 3 2)
        (Ev.call 3 2 :: (trs ++ (Ev.call 3 0 :: (tra ++ (Ev.call 3 3 :: (trr ++ [])))))) ≤
        cl.length + 1
      rw [eP] <;> omega
    · show cnt (Ev.adj 2)
        (Ev.call 3 2 :: (trs ++ (Ev.call 3 0 :: (tra ++ (Ev.call 3 3 :: (trr ++ [])))))) ≤
        cnt (Ev.call 3 2)
          (Ev.call 3 2 :: (trs ++ (Ev.call 3 0 :: (tra ++ (Ev.call 3 3 :: (trr ++ [])))))) *
          un.length
      rw [eA, eP]
      have m := Nat.mul_le_mul_left (cnt (Ev.call 3 2) trr) hle
      have e : (cnt (Ev.call 3 2) trr + 1) * un.length =
          cnt (Ev.call 3 2) trr * un.length + un.length := by ring
      rw [e] <;> omega

/-- Function 6 on a list `S`: the search processes at most `|S|` vertices, and the scans make
at most `(number of processed vertices + 1) * |S|` adjacency tests. -/
theorem union_trace (S : List ι) (x r : ι) : ∃ (res : List ι) (c : ℕ) (tr : List Ev),
    EvalT n o prog 6 (argsEnv [encL S, Val.vtx x, Val.vtx r]) unionBody (encL res) c tr ∧
      cnt (Ev.call 3 2) tr ≤ S.length ∧
      cnt (Ev.adj 2) tr ≤ (cnt (Ev.call 3 2) tr + 1) * S.length := by
  obtain ⟨c1, h1, _⟩ := ext_spec n o x S
  obtain ⟨tr1, t1⟩ := Eval.toEvalT h1 1
  have z1 := EvalT.callers (p := pIs 1) self1_closed t1 rfl rfl
  obtain ⟨c2, tr2, t2, k2⟩ := split_trace n o r (S.filter (extQ o x))
  have z2 := EvalT.callers (p := pIs 2) self2_closed t2 rfl rfl
  obtain ⟨res, c3, tr3, t3, p3, q3⟩ := search_trace n o (S.filter (extQ o x))
    ((S.filter (extQ o x)).filter (adjQ o r)) ((S.filter (extQ o x)).filter (nadjQ o r)) []
  obtain ⟨c4, h4, _⟩ := keep_spec n o res (S.filter (extQ o x))
  obtain ⟨tr4, t4⟩ := Eval.toEvalT h4 5
  have z4 := EvalT.callers (p := pKeep) keep_closed t4 rfl rfl
  have hE := List.length_filter_le (extQ o x) S
  have hU := List.length_filter_le (nadjQ o r) (S.filter (extQ o x))
  have a1 : cnt (Ev.adj 2) tr1 = 0 := cnt_zero (p := pIs 1) rfl tr1 z1
  have b1 : cnt (Ev.call 3 2) tr1 = 0 := cnt_zero (p := pIs 1) rfl tr1 z1
  have b2 : cnt (Ev.call 3 2) tr2 = 0 := cnt_zero (p := pIs 2) rfl tr2 z2
  have a4 : cnt (Ev.adj 2) tr4 = 0 := cnt_zero (p := pKeep) rfl tr4 z4
  have b4 : cnt (Ev.call 3 2) tr4 = 0 := cnt_zero (p := pKeep) rfl tr4 z4
  have eP : cnt (Ev.call 3 2)
      (Ev.call 6 1 :: (tr1 ++ (Ev.call 6 2 :: (tr2 ++ (Ev.call 6 3 :: (tr3 ++
        (Ev.call 6 5 :: (tr4 ++ [])))))))) = cnt (Ev.call 3 2) tr3 := by
    rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
      cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append, cnt_nil,
      b1, b2, b4] <;> omega
  have eA : cnt (Ev.adj 2)
      (Ev.call 6 1 :: (tr1 ++ (Ev.call 6 2 :: (tr2 ++ (Ev.call 6 3 :: (tr3 ++
        (Ev.call 6 5 :: (tr4 ++ [])))))))) =
      (S.filter (extQ o x)).length + cnt (Ev.adj 2) tr3 := by
    rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
      cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append, cnt_nil,
      a1, k2, a4] <;> omega
  refine ⟨_, _, _, EvalT.letC (vals := [encL S, Val.vtx x]) rfl t1
    (EvalT.letC (vals := [encL (S.filter (extQ o x)), Val.vtx r]) rfl t2
      (EvalT.letA (w := encL ((S.filter (extQ o x)).filter (adjQ o r))) rfl
        (EvalT.letA (w := encL ((S.filter (extQ o x)).filter (nadjQ o r))) rfl
          (EvalT.letA (w := Val.nil) rfl
            (EvalT.letC (vals := [encL (S.filter (extQ o x)),
                encL ((S.filter (extQ o x)).filter (adjQ o r)),
                encL ((S.filter (extQ o x)).filter (nadjQ o r)), encL []]) rfl t3
              (EvalT.letC (vals := [encL (S.filter (extQ o x)), encL res]) rfl t4
                (EvalT.ret rfl))))))), ?_, ?_⟩
  · show cnt (Ev.call 3 2)
      (Ev.call 6 1 :: (tr1 ++ (Ev.call 6 2 :: (tr2 ++ (Ev.call 6 3 :: (tr3 ++
        (Ev.call 6 5 :: (tr4 ++ [])))))))) ≤ S.length
    rw [eP] <;> omega
  · show cnt (Ev.adj 2)
      (Ev.call 6 1 :: (tr1 ++ (Ev.call 6 2 :: (tr2 ++ (Ev.call 6 3 :: (tr3 ++
        (Ev.call 6 5 :: (tr4 ++ [])))))))) ≤
      (cnt (Ev.call 3 2)
        (Ev.call 6 1 :: (tr1 ++ (Ev.call 6 2 :: (tr2 ++ (Ev.call 6 3 :: (tr3 ++
          (Ev.call 6 5 :: (tr4 ++ [])))))))) + 1) * S.length
    rw [eA, eP]
    have m1 := Nat.mul_le_mul_left (cnt (Ev.call 3 2) tr3) (Nat.le_trans hU hE)
    have e : (cnt (Ev.call 3 2) tr3 + 1) * S.length =
        cnt (Ev.call 3 2) tr3 * S.length + S.length := by ring
    rw [e] <;> omega

theorem filter_single_len {α : Type} (p : α → Bool) (a : α) :
    ([a].filter p).length = (bif p a then 1 else 0) := by
  cases h : p a with
  | true => rw [List.filter_cons_of_pos h] <;> rfl
  | false => rw [List.filter_cons_of_neg (by simp [h])] <;> rfl

/-- Function 34: if every member of `ch` has length at most `k`, some evaluation of function 34
on these arguments contains no call of function 34 by function 33 and at most one call of the
comparison (function 31) by function 34, made only when the candidate passes. -/
theorem evalCand_trace (J B : List ι) (q k : ℕ) (ch : List (List ι)) (best : Option (List ι))
    (hk : ∀ C ∈ ch, C.length ≤ k) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 34
      (argsEnv [encLL ch, encL J, encL B, encU (List.replicate (q + 1) ()), encO best])
      evalCandBody (encO (evQ o J B (List.replicate (q + 1) ()) ch best)) c tr ∧
    cnt (Ev.call 33 34) tr = 0 ∧
    cnt (Ev.call 34 31) tr ≤
      (bif passQ o J B (J.filter (unionQ o ch)) (List.replicate (q + 1) ()) then 1 else 0) := by
  obtain ⟨cu, hu, _⟩ := unionOf_spec n o ch k hk J
  obtain ⟨cp, hp, _⟩ := passes_spec n o J B (J.filter (unionQ o ch)) q (q + 1) (Nat.le_refl _)
  obtain ⟨tru, tu⟩ := Eval.toEvalT hu 30
  obtain ⟨trp, tp⟩ := Eval.toEvalT hp 28
  have zu := EvalT.callers (p := pBelow 31) below31_closed tu rfl rfl
  have zp := EvalT.callers (p := pBelow 31) below31_closed tp rfl rfl
  have u1 : cnt (Ev.call 33 34) tru = 0 := cnt_zero (p := pBelow 31) rfl tru zu
  have u2 : cnt (Ev.call 34 31) tru = 0 := cnt_zero (p := pBelow 31) rfl tru zu
  have p1 : cnt (Ev.call 33 34) trp = 0 := cnt_zero (p := pBelow 31) rfl trp zp
  have p2 : cnt (Ev.call 34 31) trp = 0 := cnt_zero (p := pBelow 31) rfl trp zp
  have f1 : cnt (Ev.call 33 34) (Ev.call 34 30 :: (tru ++ (Ev.call 34 28 :: (trp ++ [])))) =
      0 := by
    rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append, cnt_nil,
      u1, p1] <;> rfl
  have f2 : cnt (Ev.call 34 31) (Ev.call 34 30 :: (tru ++ (Ev.call 34 28 :: (trp ++ [])))) =
      0 := by
    rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append, cnt_nil,
      u2, p2] <;> rfl
  cases hpass : passQ o J B (J.filter (unionQ o ch)) (List.replicate (q + 1) ()) with
  | false =>
    have e : evQ o J B (List.replicate (q + 1) ()) ch best = best := by
      unfold evQ
      rw [hpass] <;> rfl
    rw [e]
    rw [hpass] at tp
    refine ⟨_, _, EvalT.letC (vals := [encL J, encLL ch]) rfl tu
      (EvalT.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
          encU (List.replicate (q + 1) ())]) rfl tp (EvalT.ifF rfl (EvalT.ret rfl))), ?_, ?_⟩
    · exact f1
    · show cnt (Ev.call 34 31) (Ev.call 34 30 :: (tru ++ (Ev.call 34 28 :: (trp ++ [])))) ≤ 0
      rw [f2] <;> exact Nat.le_refl 0
  | true =>
    rw [hpass] at tp
    cases best with
    | none =>
      have e : evQ o J B (List.replicate (q + 1) ()) ch none = some (J.filter (unionQ o ch)) := by
        unfold evQ
        rw [hpass] <;> rfl
      rw [e]
      refine ⟨_, _, EvalT.letC (vals := [encL J, encLL ch]) rfl tu
        (EvalT.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
            encU (List.replicate (q + 1) ())]) rfl tp
          (EvalT.ifT rfl
            (EvalT.caseNil rfl
              (EvalT.letA (w := Val.nil) rfl
                (EvalT.letA (w := encO (some (J.filter (unionQ o ch)))) rfl
                  (EvalT.ret rfl)))))), ?_, ?_⟩
      · exact f1
      · show cnt (Ev.call 34 31) (Ev.call 34 30 :: (tru ++ (Ev.call 34 28 :: (trp ++ [])))) ≤ 1
        rw [f2]
        exact Nat.zero_le 1
    | some Zb =>
      obtain ⟨cl, hl, _⟩ := lexLt_spec n o Zb (J.filter (unionQ o ch))
      obtain ⟨trl, tl⟩ := Eval.toEvalT hl 31
      have zl := EvalT.callers (p := pIs 31) self31_closed tl rfl rfl
      have l1 : cnt (Ev.call 33 34) trl = 0 := cnt_zero (p := pIs 31) rfl trl zl
      have l2 : cnt (Ev.call 34 31) trl = 0 := cnt_zero (p := pIs 31) rfl trl zl
      have g1 : cnt (Ev.call 33 34)
          (Ev.call 34 30 :: (tru ++ (Ev.call 34 28 :: (trp ++ (Ev.call 34 31 :: (trl ++ [])))))) =
          0 := by
        rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
          cnt_cons_ne (by decide), cnt_append, cnt_nil, u1, p1, l1] <;> rfl
      have g2 : cnt (Ev.call 34 31)
          (Ev.call 34 30 :: (tru ++ (Ev.call 34 28 :: (trp ++ (Ev.call 34 31 :: (trl ++ [])))))) =
          1 := by
        rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
          cnt_cons_self, cnt_append, cnt_nil, u2, p2, l2] <;> rfl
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
        rw [hlex] at tl
        refine ⟨_, _, EvalT.letC (vals := [encL J, encLL ch]) rfl tu
          (EvalT.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
              encU (List.replicate (q + 1) ())]) rfl tp
            (EvalT.ifT rfl
              (EvalT.caseCons (a := encL Zb) (b := Val.nil) rfl
                (EvalT.letC (vals := [encL (J.filter (unionQ o ch)), encL Zb]) rfl tl
                  (EvalT.ifT rfl
                    (EvalT.letA (w := Val.nil) rfl
                      (EvalT.letA (w := encO (some (J.filter (unionQ o ch)))) rfl
                        (EvalT.ret rfl)))))))), ?_, ?_⟩
        · exact g1
        · show cnt (Ev.call 34 31) (Ev.call 34 30 :: (tru ++ (Ev.call 34 28 :: (trp ++
            (Ev.call 34 31 :: (trl ++ [])))))) ≤ 1
          rw [g2] <;> exact Nat.le_refl 1
      | false =>
        have e : evQ o J B (List.replicate (q + 1) ()) ch (some Zb) = some Zb := by
          unfold evQ
          rw [hpass]
          show (bif lexR o Zb (J.filter (unionQ o ch)) then some (J.filter (unionQ o ch))
            else some Zb) = _
          rw [hlex] <;> rfl
        rw [e]
        rw [hlex] at tl
        refine ⟨_, _, EvalT.letC (vals := [encL J, encLL ch]) rfl tu
          (EvalT.letC (vals := [encL J, encL B, encL (J.filter (unionQ o ch)),
              encU (List.replicate (q + 1) ())]) rfl tp
            (EvalT.ifT rfl
              (EvalT.caseCons (a := encL Zb) (b := Val.nil) rfl
                (EvalT.letC (vals := [encL (J.filter (unionQ o ch)), encL Zb]) rfl tl
                  (EvalT.ifF rfl (EvalT.ret rfl)))))), ?_, ?_⟩
        · exact g1
        · show cnt (Ev.call 34 31) (Ev.call 34 30 :: (tru ++ (Ev.call 34 28 :: (trp ++
            (Ev.call 34 31 :: (trl ++ [])))))) ≤ 1
          rw [g2] <;> exact Nat.le_refl 1

/-- Function 33: one call of function 34 for each complete choice, and at most one call of
the comparison for each complete choice that passes. -/
theorem enum_trace (J B : List ι) (q k : ℕ) :
    ∀ (cl : List Unit) (F ch : List (List ι)) (best : Option (List ι)),
      (∀ C ∈ ch, C.length ≤ k) → (∀ C ∈ F, C.length ≤ k) → ∃ (c : ℕ) (tr : List Ev),
        EvalT n o prog 33
          (argsEnv [encU cl, encLL F, encLL ch, encL J, encL B,
            encU (List.replicate (q + 1) ()), encO best])
          enumSubBody (encO (enumL (evQ o J B (List.replicate (q + 1) ())) cl F ch best)) c tr ∧
        cnt (Ev.call 33 34) tr = (selsL cl F ch).length ∧
        cnt (Ev.call 34 31) tr ≤ ((selsL cl F ch).filter (fun s =>
          passQ o J B (J.filter (unionQ o s)) (List.replicate (q + 1) ()))).length
  | [], F, ch, best, hk, _ => by
    obtain ⟨ce, tre, he, e1, e2⟩ := evalCand_trace n o J B q k ch best hk
    have x1 : cnt (Ev.call 33 34) (Ev.call 33 34 :: (tre ++ [])) = 1 := by
      rw [cnt_cons_self, cnt_append, cnt_nil, e1] <;> rfl
    have x2 : cnt (Ev.call 34 31) (Ev.call 33 34 :: (tre ++ [])) = cnt (Ev.call 34 31) tre := by
      rw [cnt_cons_ne (by decide), cnt_append, cnt_nil] <;> omega
    rw [enumL_nil, selsL_nil]
    refine ⟨_, _, EvalT.caseNil rfl
      (EvalT.letC (vals := [encLL ch, encL J, encL B, encU (List.replicate (q + 1) ()),
        encO best]) rfl he (EvalT.ret rfl)), ?_, ?_⟩
    · exact x1
    · show cnt (Ev.call 34 31) (Ev.call 33 34 :: (tre ++ [])) ≤ _
      rw [x2, filter_single_len]
      exact e2
  | u :: cl, [], ch, best, _, _ => by
    refine ⟨_, _, EvalT.caseCons (a := Val.nil) (b := encU cl) rfl
      (EvalT.caseNil rfl (EvalT.ret rfl)), ?_, ?_⟩
    · rfl
    · exact Nat.zero_le _
  | u :: cl, C :: Ft, ch, best, hk, hF => by
    obtain ⟨c1, tr1, h1, a1, b1⟩ := enum_trace J B q k cl Ft (C :: ch) best
      (fun D hD => by
        rcases List.mem_cons.mp hD with e | e
        · rw [e]
          exact hF C List.mem_cons_self
        · exact hk D e)
      (fun D hD => hF D (List.mem_cons_of_mem _ hD))
    obtain ⟨c2, tr2, h2, a2, b2⟩ := enum_trace J B q k (u :: cl) Ft ch
      (enumL (evQ o J B (List.replicate (q + 1) ())) cl Ft (C :: ch) best)
      hk (fun D hD => hF D (List.mem_cons_of_mem _ hD))
    have x1 : cnt (Ev.call 33 34) (Ev.call 33 33 :: (tr1 ++ (Ev.call 33 33 :: (tr2 ++ [])))) =
        cnt (Ev.call 33 34) tr1 + cnt (Ev.call 33 34) tr2 := by
      rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append, cnt_nil] <;> omega
    have x2 : cnt (Ev.call 34 31) (Ev.call 33 33 :: (tr1 ++ (Ev.call 33 33 :: (tr2 ++ [])))) =
        cnt (Ev.call 34 31) tr1 + cnt (Ev.call 34 31) tr2 := by
      rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append, cnt_nil] <;> omega
    refine ⟨_, _, EvalT.caseCons (a := Val.nil) (b := encU cl) rfl
      (EvalT.caseCons (a := encL C) (b := encLL Ft) rfl
        (EvalT.letA (w := encLL (C :: ch)) rfl
          (EvalT.letC (vals := [encU cl, encLL Ft, encLL (C :: ch), encL J, encL B,
              encU (List.replicate (q + 1) ()), encO best]) rfl h1
            (EvalT.letC (vals := [encU (u :: cl), encLL Ft, encLL ch, encL J, encL B,
                encU (List.replicate (q + 1) ()),
                encO (enumL (evQ o J B (List.replicate (q + 1) ())) cl Ft (C :: ch) best)])
              rfl h2 (EvalT.ret rfl))))), ?_, ?_⟩
    · show cnt (Ev.call 33 34) (Ev.call 33 33 :: (tr1 ++ (Ev.call 33 33 :: (tr2 ++ [])))) =
        (selsL cl Ft (C :: ch) ++ selsL (u :: cl) Ft ch).length
      rw [x1, List.length_append, a1, a2]
    · show cnt (Ev.call 34 31) (Ev.call 33 33 :: (tr1 ++ (Ev.call 33 33 :: (tr2 ++ [])))) ≤
        ((selsL cl Ft (C :: ch) ++ selsL (u :: cl) Ft ch).filter (fun s =>
          passQ o J B (J.filter (unionQ o s)) (List.replicate (q + 1) ()))).length
      rw [x2, List.filter_append, List.length_append]
      exact Nat.add_le_add b1 b2

/-- Function 35 from the runs of the functions that it calls: its events of the two counted
kinds are those of the enumeration. -/
theorem sep_assemble {vJ vB vF va vb vm v : Val ι n} {cf ca cb cm ce : ℕ}
    {trf tra trb trm tre : List Ev}
    (tf : EvalT n o prog 19 (argsEnv [vJ]) (prog 19) vF cf trf)
    (ta : EvalT n o prog 24 (argsEnv []) (prog 24) va ca tra)
    (tb : EvalT n o prog 25 (argsEnv []) (prog 25) vb cb trb)
    (tm : EvalT n o prog 32 (argsEnv [va, vF]) (prog 32) vm cm trm)
    (te : EvalT n o prog 33 (argsEnv [vm, vF, Val.nil, vJ, vB, vb, Val.nil]) (prog 33) v ce tre)
    (zf : ∀ ev ∈ trf, pBelow 31 ev.caller = true)
    (za : ∀ ev ∈ tra, pBelow 31 ev.caller = true)
    (zb : ∀ ev ∈ trb, pBelow 31 ev.caller = true)
    (zm : ∀ ev ∈ trm, pIs 32 ev.caller = true) :
    ∃ (c : ℕ) (tr : List Ev), EvalT n o prog 35 (argsEnv [vJ, vB]) sepSearchBody v c tr ∧
      cnt (Ev.call 33 34) tr = cnt (Ev.call 33 34) tre ∧
      cnt (Ev.call 34 31) tr = cnt (Ev.call 34 31) tre := by
  have f1 : cnt (Ev.call 33 34) trf = 0 := cnt_zero (p := pBelow 31) rfl trf zf
  have f2 : cnt (Ev.call 34 31) trf = 0 := cnt_zero (p := pBelow 31) rfl trf zf
  have a1 : cnt (Ev.call 33 34) tra = 0 := cnt_zero (p := pBelow 31) rfl tra za
  have a2 : cnt (Ev.call 34 31) tra = 0 := cnt_zero (p := pBelow 31) rfl tra za
  have b1 : cnt (Ev.call 33 34) trb = 0 := cnt_zero (p := pBelow 31) rfl trb zb
  have b2 : cnt (Ev.call 34 31) trb = 0 := cnt_zero (p := pBelow 31) rfl trb zb
  have m1 : cnt (Ev.call 33 34) trm = 0 := cnt_zero (p := pIs 32) rfl trm zm
  have m2 : cnt (Ev.call 34 31) trm = 0 := cnt_zero (p := pIs 32) rfl trm zm
  have x1 : cnt (Ev.call 33 34)
      (Ev.call 35 19 :: (trf ++ (Ev.call 35 24 :: (tra ++ (Ev.call 35 25 :: (trb ++
        (Ev.call 35 32 :: (trm ++ (Ev.call 35 33 :: (tre ++ [])))))))))) =
      cnt (Ev.call 33 34) tre := by
    rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
      cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
      cnt_cons_ne (by decide), cnt_append, cnt_nil, f1, a1, b1, m1] <;> omega
  have x2 : cnt (Ev.call 34 31)
      (Ev.call 35 19 :: (trf ++ (Ev.call 35 24 :: (tra ++ (Ev.call 35 25 :: (trb ++
        (Ev.call 35 32 :: (trm ++ (Ev.call 35 33 :: (tre ++ [])))))))))) =
      cnt (Ev.call 34 31) tre := by
    rw [cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
      cnt_cons_ne (by decide), cnt_append, cnt_cons_ne (by decide), cnt_append,
      cnt_cons_ne (by decide), cnt_append, cnt_nil, f2, a2, b2, m2] <;> omega
  exact ⟨_, _, EvalT.letC (vals := [vJ]) rfl tf
    (EvalT.letC (vals := []) rfl ta
      (EvalT.letC (vals := []) rfl tb
        (EvalT.letC (vals := [va, vF]) rfl tm
          (EvalT.letA (w := Val.nil) rfl
            (EvalT.letC (vals := [vm, vF, Val.nil, vJ, vB, vb, Val.nil]) rfl te
              (EvalT.ret rfl)))))), x1, x2⟩

/-- Function 35: as many calls of function 34 as complete choices, and at most as many
comparisons with the least list so far as passing choices. -/
theorem sep_trace (J B : List ι) : ∃ (c : ℕ) (tr : List Ev),
    EvalT n o prog 35 (argsEnv [encL J, encL B]) sepSearchBody (encO (sepL o J B)) c tr ∧
      cnt (Ev.call 33 34) tr =
        (selsL (minU (List.replicate 10074 ()) (famL o J)) (famL o J) []).length ∧
      cnt (Ev.call 34 31) tr ≤
        ((selsL (minU (List.replicate 10074 ()) (famL o J)) (famL o J) []).filter (fun s =>
          passQ o J B (J.filter (unionQ o s)) (List.replicate (10074 + 1) ()))).length := by
  obtain ⟨cf, hf, _⟩ := fam_spec n o J
  have hu1 := units_spec n o prog 10074
  have hu2 := units_spec n o prog (10074 + 1)
  obtain ⟨cm, hm, _⟩ := minClock_spec n o (List.replicate 10074 ()) (famL o J)
  obtain ⟨ce, tre, he, e1, e2⟩ := enum_trace n o J B 10074 J.length
    (minU (List.replicate 10074 ()) (famL o J)) (famL o J) [] none
    (fun C hC => absurd hC List.not_mem_nil) (famL_mem_len o J)
  obtain ⟨trf, tf⟩ := Eval.toEvalT hf 19
  obtain ⟨tra, ta⟩ := Eval.toEvalT hu1 24
  obtain ⟨trb, tb⟩ := Eval.toEvalT hu2 25
  obtain ⟨trm, tm⟩ := Eval.toEvalT hm 32
  have zf := EvalT.callers (p := pBelow 31) below31_closed tf rfl rfl
  have za := EvalT.callers (p := pBelow 31) below31_closed ta rfl (only_units _ _)
  have zb := EvalT.callers (p := pBelow 31) below31_closed tb rfl (only_units _ _)
  have zm := EvalT.callers (p := pIs 32) self32_closed tm rfl rfl
  obtain ⟨c, tr, h, g1, g2⟩ := sep_assemble n o tf ta tb tm he zf za zb zm
  refine ⟨c, tr, h, g1.trans e1, ?_⟩
  rw [g2]
  exact e2

end Generic

/-! ## The statements of `CostStatements` -/

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Runs with events are runs; the event list is unique and no longer than the run. -/
theorem eventCounts_holds : CostStatement.eventCounts := by
  unfold CostStatement.eventCounts
  intro V _ _ G _ f args v k
  refine ⟨evalT_iff f, ?_⟩
  intro tr tr' v' k' h h'
  obtain ⟨e1, e2, e3⟩ := h.det h'
  exact ⟨e1, e2, e3, h.trace_le⟩

/-- paper.tex 1749-1751. -/
theorem searchAdjacency_holds : CostStatement.searchAdjacency := by
  unfold CostStatement.searchAdjacency
  intro V _ _ G _
  refine ⟨?_, ?_, ?_⟩
  · intro xs u v k tr hrun
    obtain ⟨c0, tr0, h0, k0⟩ := split_trace (Fintype.card V) (oracleOf G) u xs
    obtain ⟨_, _, et⟩ := h0.det hrun
    rw [← et]
    exact k0
  · intro clock fr un re v k tr hrun
    obtain ⟨res, c0, tr0, h0, p0, q0⟩ :=
      search_trace (Fintype.card V) (oracleOf G) clock fr un re
    obtain ⟨_, _, et⟩ := h0.det hrun
    rw [← et]
    exact ⟨p0, q0⟩
  · intro S x r v k tr hrun
    obtain ⟨res, c0, tr0, h0, p0, q0⟩ :=
      union_trace (Fintype.card V) (oracleOf G) (sortSet S) x r
    obtain ⟨_, _, et⟩ := h0.det hrun
    have hl : (sortSet S).length = S.card := Finset.length_sort (· ≤ ·)
    rw [hl] at p0 q0
    rw [← et]
    exact ⟨p0, q0, Finset.card_le_univ S⟩

/-- paper.tex 1797. -/
theorem candidateCalls_holds : CostStatement.candidateCalls := by
  unfold CostStatement.candidateCalls
  intro V _ _ G _ J Bl v k tr hrun
  obtain ⟨c0, tr0, h0, a0, _⟩ := sep_trace (Fintype.card V) (oracleOf G) (sortSet J) Bl
  obtain ⟨_, _, et⟩ := h0.det hrun
  have hev := (@candidateEvaluations_holds V _ _ G _ J).1
  have e : cnt (Ev.call 33 34) tr0 =
      ((cliqueFamily G J).powersetCard (min paperK (cliqueFamily G J).card)).card :=
    a0.trans hev
  rw [← et]
  refine ⟨e, ?_⟩
  rw [e]
  exact @subfamilyCount_holds V _ _ G _ J (Fintype.card V) (Finset.card_le_univ J)

/-- paper.tex 1819-1820. -/
theorem minimumComparisons_holds : CostStatement.minimumComparisons := by
  unfold CostStatement.minimumComparisons
  intro V _ _ G _ J Bl
  constructor
  · intro s hs
    have ff := famFacts G J
    have hcard := FamFacts.card G ff
    obtain ⟨_, _, m3, m4⟩ := minU_len (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J))
    rw [List.length_replicate] at m3 m4
    have hcl : (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J))).length =
        min paperK (cliqueFamily G J).card := by
      rw [hcard]
      show _ = min 10074 (famL (oracleOf G) (sortSet J)).length
      by_cases hle : 10074 ≤ (famL (oracleOf G) (sortSet J)).length
      · rw [m3 hle, Nat.min_eq_left hle]
      · have hle' : (famL (oracleOf G) (sortSet J)).length ≤ 10074 := by omega
        rw [m4 hle', Nat.min_eq_right hle']
    obtain ⟨Zs, hZs, hz⟩ := (FamFacts.cands G ff
      (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J))) hcl
      ((sortSet J).filter (unionQ (oracleOf G) s))).mp ⟨s, hs, rfl⟩
    have eZ : (sortSet Zs).toFinset = Zs := Finset.sort_toFinset Zs (· ≤ ·)
    rw [← hz, eZ]
    exact pass_iff G J Bl Zs (cand_sub G ff Zs hZs)
  · intro v k tr hrun
    obtain ⟨c0, tr0, h0, _, b0⟩ := sep_trace (Fintype.card V) (oracleOf G) (sortSet J) Bl
    obtain ⟨_, _, et⟩ := h0.det hrun
    rw [← et]
    exact b0

/-- paper.tex 1725. -/
theorem fixedOrder_holds : CostStatement.fixedOrder := by
  unfold CostStatement.fixedOrder
  intro V _ _ G _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S
    exact ⟨Finset.pairwise_sort S (· ≤ ·), Finset.sort_nodup S (· ≤ ·),
      Finset.sort_toFinset S (· ≤ ·)⟩
  · intro S x r v k hrun
    obtain ⟨c0, h0, _⟩ := union_spec G (Fintype.card V) S x r
    exact ((Eval.det h0 hrun).1).symm
  · intro J v k hrun
    obtain ⟨c0, h0, _⟩ := fam_spec (Fintype.card V) (oracleOf G) (sortSet J)
    have ff := famFacts G J
    exact ⟨_, ((Eval.det h0 hrun).1).symm, fun l hl => sortSet_of_sublist (ff.sub l hl),
      ff.mem⟩
  · intro J Bl v k hrun
    obtain ⟨c0, h0, _⟩ := sep_set_spec G (Fintype.card V) J Bl
    exact ((Eval.det h0 hrun).1).symm
  · intro R v k hrun
    obtain ⟨c0, h0, _⟩ := comps_spec (Fintype.card V) (oracleOf G) (sortSet R).length
      (sortSet R) (sortSet R) (Nat.le_refl _)
    have pieces := comps_pieces G (sortSet R) (sortSet R)
      (Finset.sort_nodup R (· ≤ ·)) (Nat.le_refl _)
    have eT : (sortSet R).toFinset = R := Finset.sort_toFinset R (· ≤ ·)
    rw [eT] at pieces
    exact ⟨_, ((Eval.det h0 hrun).1).symm,
      comps_nodup G (sortSet R) (sortSet R) (Finset.sort_nodup R (· ≤ ·)), pieces⟩
  · intro q Jl Bl Zl nd
    obtain ⟨c0, h0, b0⟩ := passes_spec (Fintype.card V) (oracleOf G) Jl Bl Zl q (q + 1)
      (Nat.le_refl _)
    exact ⟨_, c0, h0, passQ_iff G Jl Bl Zl nd q, b0⟩

end Graph

end EHFPaper.Lang
