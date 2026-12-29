import Statements.CostTabC
import Statements.CostTabT

/-!
# Operation count of sec:time: proofs of the statements of `CostTabProps`
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.CostStatementB

section Generic

variable {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog}

theorem rowsForL_keys (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι)))
    (A : List ι) (v : ι) (kids : List ι) : ∀ Ks : List (List ι),
    (rowsForL o F VT A v kids Ks).map (fun row => row.1) = Ks
  | [] => rfl
  | K :: t => congrArg (List.cons K) (rowsForL_keys F VT A v kids t)

/-- Function 218 beyond the two sums over the children: at most `5 |K| + 5 |A| + 28` steps. -/
theorem entry_core (hP : HasTables P) (F : List (ι × List ι × List ι))
    (VT : List (ι × List (Row ι))) (A : List ι) (v : ι) (K kids : List ι) (r0 r1 : ℕ × Bool)
    (c0 c1 : ℕ)
    (h0 : Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
      sumKidsBody (encEnt r0) c0)
    (b0 : r0.1 ≤ n)
    (h1 : memQ o K v = false →
      Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool true, encL kids])
        sumKidsBody (encEnt r1) c1 ∧ 1 + r1.1 ≤ n) : ∃ c,
    Eval n o P (argsEnv [encF F, encVT VT, encL A, Val.vtx v, encL K, encL kids]) entryBody
      (encEnt (bif memQ o K v then r0
        else contL r0.1 r0.2 (1 + r1.1) (bif memQ o A v then false else r1.2))) c ∧
      c ≤ c0 + c1 + 5 * K.length + 5 * A.length + 28 := by
  have h0' : Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool false,
      encL kids]) (P 217) (encEnt r0) c0 := by
    rw [hP.sumKids]
    exact h0
  obtain ⟨cm, hm, bm⟩ := mem_spec n o v K
  have hm' := call4 hP hm
  cases hq : memQ o K v with
  | true =>
    rw [hq] at hm'
    refine ⟨_, Eval.letA (w := Val.bool false) rfl
      (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
          rfl h0'
        (Eval.letC (vals := [Val.vtx v, encL K]) rfl hm' (Eval.ifT rfl (Eval.ret rfl)))), ?_⟩
    omega
  | false =>
    obtain ⟨h1e, hb1⟩ := h1 hq
    rw [hq] at hm'
    have h1' : Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool true,
        encL kids]) (P 217) (encEnt r1) c1 := by
      rw [hP.sumKids]
      exact h1e
    obtain ⟨ca, hma, bma⟩ := mem_spec n o v A
    have hma' := call4 hP hma
    have cc := contCost_le r0.1 (1 + r1.1)
    cases hqa : memQ o A v with
    | true =>
      rw [hqa] at hma'
      refine ⟨_, Eval.letA (w := Val.bool false) rfl
        (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
            rfl h0'
          (Eval.letC (vals := [Val.vtx v, encL K]) rfl hm'
            (Eval.ifF rfl
              (Eval.letA (w := Val.bool true) rfl
                (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool true,
                    encL kids]) rfl h1'
                  (Eval.letA (w := numOf 1) (evalOne _ (by omega))
                    (Eval.letA (w := numOf r1.1) rfl
                      (Eval.letA (w := numOf (1 + r1.1)) (evalAddN rfl rfl hb1)
                        (Eval.letA (w := Val.bool r1.2) rfl
                          (Eval.letC (vals := [Val.vtx v, encL A]) rfl hma'
                            (Eval.letA (w := numOf r0.1) rfl
                              (Eval.letA (w := Val.bool r0.2) rfl
                                (Eval.ifT rfl
                                  (Eval.letA (w := Val.bool false) rfl
                                    (cont_spec hP rfl rfl rfl rfl b0 hb1))))))))))))))), ?_⟩
      omega
    | false =>
      rw [hqa] at hma'
      refine ⟨_, Eval.letA (w := Val.bool false) rfl
        (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
            rfl h0'
          (Eval.letC (vals := [Val.vtx v, encL K]) rfl hm'
            (Eval.ifF rfl
              (Eval.letA (w := Val.bool true) rfl
                (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool true,
                    encL kids]) rfl h1'
                  (Eval.letA (w := numOf 1) (evalOne _ (by omega))
                    (Eval.letA (w := numOf r1.1) rfl
                      (Eval.letA (w := numOf (1 + r1.1)) (evalAddN rfl rfl hb1)
                        (Eval.letA (w := Val.bool r1.2) rfl
                          (Eval.letC (vals := [Val.vtx v, encL A]) rfl hma'
                            (Eval.letA (w := numOf r0.1) rfl
                              (Eval.letA (w := Val.bool r0.2) rfl
                                (Eval.ifF rfl
                                  (Eval.letA (w := Val.bool r1.2) rfl
                                    (cont_spec hP rfl rfl rfl rfl b0 hb1))))))))))))))), ?_⟩
      omega

end Generic

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rows_at (F : List (V × List V × List V)) (T : List (V × List (List V))) (A : List V) :
    ∀ nsuf : List (V × List V × List V), (nsuf.map (fun e => e.1)).Nodup →
      ∀ nd, nd ∈ nsuf →
        (assocL (oracleOf G) nd.1 [] (backwardL (oracleOf G) F T A nsuf)).map (fun row => row.1) =
          assocL (oracleOf G) nd.1 [] T
  | [], _, _, h => absurd h (by simp)
  | ndv :: t, hnd, nd, h => by
    have step : backwardL (oracleOf G) F T A (ndv :: t) =
        (ndv.1, rowsForL (oracleOf G) F (backwardL (oracleOf G) F T A t) A ndv.1 ndv.2.2
          (assocL (oracleOf G) ndv.1 [] T)) :: backwardL (oracleOf G) F T A t := rfl
    rw [step]
    rw [List.map_cons] at hnd
    obtain ⟨fresh, ndt⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp h with e | h1
    · rw [e, assocL_self, rowsForL_keys]
    · have ne : nd.1 ≠ ndv.1 := by
        intro e
        apply fresh
        rw [← e]
        exact List.mem_map.mpr ⟨nd, h1, rfl⟩
      rw [assocL_other G ne]
      exact rows_at F T A t ndt nd h1

theorem look_unique : ∀ rows : List (Row V), (rows.map (fun row => row.1)).Nodup →
    ∀ row, row ∈ rows → lookL (oracleOf G) row.1 rows = some row.2
  | [], _, _, h => absurd h (by simp)
  | r :: t, hnd, row, h => by
    rw [List.map_cons] at hnd
    obtain ⟨fresh, ndt⟩ := List.nodup_cons.mp hnd
    by_cases e : row.1 = r.1
    · have hq : eqQ (oracleOf G) row.1 r.1 = true := by
        rw [eqQ_oracle]
        exact decide_eq_true e
      have ev : lookL (oracleOf G) row.1 (r :: t) = some r.2 := by
        simp only [lookL, hq, cond_true]
      rw [ev]
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]
      · exfalso
        apply fresh
        rw [← e]
        exact List.mem_map.mpr ⟨row, h1, rfl⟩
    · have hq : eqQ (oracleOf G) row.1 r.1 = false := by
        rw [eqQ_oracle]
        exact decide_eq_false e
      have ev : lookL (oracleOf G) row.1 (r :: t) = lookL (oracleOf G) row.1 t := by
        simp only [lookL, hq, cond_false]
      rw [ev]
      rcases List.mem_cons.mp h with h1 | h1
      · exact absurd (by rw [h1]) e
      · exact look_unique t ndt row h1

theorem width_keys {U : Finset V} {ord : List V}
    (hw : ∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) :
    ∀ v, v ∈ U → (forbiddenFamily G U ord v).card ≤ (Fintype.card V + 1) ^ paperL := by
  intro v hv
  obtain ⟨k1, k2⟩ := keyCountGlobal_holds G U ord v (hw v hv)
  exact k1.trans k2

end Graph

theorem tab_edge_arith (n M a k : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) (bk : k ≤ a * kidC n M + 2) :
    k ≤ 49 * (M * ((n + 1) * (M + 1))) := by
  have e : kidC n M = 47 * n + 33 + 12 * (n * M) + 18 * M := by
    unfold kidC pjC insC
    ring
  have x : (n + 1) * (M + 1) = n * M + n + M + 1 := by ring
  have m1 : a * kidC n M ≤ M * kidC n M := Nat.mul_le_mul_right _ ha
  have m2 : M * kidC n M ≤ M * (47 * ((n + 1) * (M + 1))) := Nat.mul_le_mul_left M (by omega)
  have e2 : M * (47 * ((n + 1) * (M + 1))) = 47 * (M * ((n + 1) * (M + 1))) := by ring
  have one : 1 * 1 ≤ M * ((n + 1) * (M + 1)) := Nat.mul_le_mul hM (by omega)
  omega

theorem tab_total_arith (n M S u : ℕ) (s : S ≤ u * M) (hu : u ≤ n) (h1 : 1 ≤ n) :
    S * (28 * (n + 1)) ≤ 2 * 28 * n ^ 2 * M := by
  have s2 : S ≤ n * M := s.trans (Nat.mul_le_mul_right M hu)
  have m : S * (28 * (n + 1)) ≤ (n * M) * (28 * (2 * n)) := Nat.mul_le_mul s2 (by omega)
  have e : (n * M) * (28 * (2 * n)) = 2 * 28 * n ^ 2 * M := by ring
  omega

/-- paper.tex 1877: forming a set `P_u(E)`. -/
theorem projectionStep_holds : projectionStep := by
  refine ⟨23, ?_⟩
  intro V _ _ G _ U ord v u P e nd hU hu
  obtain ⟨k, h, bk⟩ := proj_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables v e
    (sortSet (subtreeSet G ord u)) (sortSet P)
  have l1 := length_sortSet_le (subtreeSet G ord u)
  have l2 := length_sortSet_le P
  cases e with
  | false =>
    rw [proj_false G U ord v u P] at h
    exact ⟨k, h, by omega⟩
  | true =>
    rw [proj_true G nd hU hu P] at h
    exact ⟨k, h, by omega⟩

/-- paper.tex 1883-1886: the invariant of the tables. -/
theorem tableInvariant_holds : tableInvariant := by
  intro V _ _ G _ U A ord nd hU hw
  have hM := width_keys G hw
  obtain ⟨small, fwd, tlen, back, keys, look⟩ := tables_math G nd hU A hM
  have hFo := tF_forest G nd hU
  obtain ⟨cf, hf, _⟩ := forward_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables
    (Fintype.card V) ((Fintype.card V + 1) ^ paperL) (2 * Fintype.card V) (tF G U ord) small
    (tF G U ord) (initL (tRs G ord)) fwd
  obtain ⟨cb, hb, _⟩ := backward_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables
    (Fintype.card V) ((Fintype.card V + 1) ^ paperL) (2 * Fintype.card V) (tF G U ord)
    (tT G U ord) (sortSet A) small tlen (length_sortSet_le A) (tF G U ord) small.1 back
  refine ⟨⟨cf, hf⟩, ⟨cb, hb⟩, ?_⟩
  intro v hv
  have hv' : v ∈ ord := (mem_ord_of_U hU).mpr hv
  obtain ⟨ndv, hndv, e1⟩ := forest_node G hFo hv'
  have ndF : ((tF G U ord).map (fun e => e.1)).Nodup := by
    rw [hFo.1]
    exact nd
  have rk := rows_at G (tF G U ord) (tT G U ord) (sortSet A) (tF G U ord) ndF ndv hndv
  rw [e1] at rk
  have rk' : (assocL (oracleOf G) v [] (tVT G U A ord)).map (fun row => row.1) =
      assocL (oracleOf G) v [] (tT G U ord) := rk
  have ok := keys v hv'
  refine ⟨by rw [rk']; exact ok.1, fun K => by rw [rk']; exact ok.2 K, ?_, ?_⟩
  · intro row hrow
    have hK : row.1 ∈ assocL (oracleOf G) v [] (tT G U ord) := by
      rw [← rk']
      exact List.mem_map.mpr ⟨row, hrow, rfl⟩
    obtain ⟨Q, hQ, eK⟩ := (ok.2 _).mp hK
    refine ⟨Q, eK, ?_⟩
    have st : storedEntry G U ord A v Q = some (computedTables G U ord A v Q) := by
      unfold storedEntry
      exact if_pos hQ
    have l1 := (tables_stored G nd hU A hM hv' Q).2 _ st
    have l2 := look_unique G _ (by rw [rk']; exact ok.1) row hrow
    rw [eK] at l2
    rw [st]
    exact l1.symm.trans l2
  · have len := congrArg List.length rk'
    rw [List.length_map] at len
    rw [len]
    exact keys_le G nd hU hM v hv' _ ok

/-- paper.tex 1883-1884: one search of the generation procedure. -/
theorem generationSearch_holds : generationSearch := by
  refine ⟨9, ?_⟩
  intro V _ _ G _ cand acc hc
  obtain ⟨k, h, bk⟩ := ins_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables cand acc
  rw [insQ_oracle] at h
  refine ⟨k, h, ?_⟩
  have m : acc.length * (6 * cand.length + 9) ≤ acc.length * (9 * (Fintype.card V + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : 9 * (Fintype.card V + 1) * (acc.length + 1) =
      acc.length * (9 * (Fintype.card V + 1)) + 9 * (Fintype.card V + 1) := by ring
  omega

/-- paper.tex 1872, 1899: at most two sets per member of `P_v`. -/
theorem searchesPerEdge_holds : searchesPerEdge := by
  intro V _ _ G _ U ord v hw
  obtain ⟨k1, k2⟩ := keyCountGlobal_holds G U ord v hw
  have each : ∀ P, P ∈ forbiddenFamily G U ord v → (({v} \ P).powerset).card ≤ 2 := by
    intro P _
    rw [Finset.card_powerset]
    have c1 : (({v} : Finset V) \ P).card ≤ 1 := by
      have k := Finset.card_le_card (Finset.sdiff_subset (s := ({v} : Finset V)) (t := P))
      rw [Finset.card_singleton] at k
      exact k
    have k := Nat.pow_le_pow_right (show 0 < 2 by omega) c1
    omega
  have s := Finset.sum_le_card_nsmul (forbiddenFamily G U ord v)
    (fun P => (({v} \ P).powerset).card) 2 each
  rw [smul_eq_mul] at s
  have t := k1.trans k2
  omega

/-- paper.tex 1867-1899: the first pass along one edge of the forest. -/
theorem edgeGeneration_holds : edgeGeneration := by
  refine ⟨49, ?_⟩
  intro V _ _ G _ U ord nd hU hw v hv u hu
  have hM := width_keys G hw
  obtain ⟨_, _, _, _, keys, _⟩ := tables_math G nd hU ∅ hM
  have hv' : v ∈ ord := (mem_ord_of_U hU).mpr hv
  have uo : u ∈ ord := child_mem_ord G hu
  have ok := keys v hv'
  have key := genKid_keys G nd hU hv' hu ok
  have kl := keys_le G nd hU hM
  have hKs : ∀ K, K ∈ assocL (oracleOf G) v [] (tT G U ord) → K.length ≤ Fintype.card V := by
    intro K hK
    obtain ⟨Q, _, eK⟩ := (ok.2 K).mp hK
    rw [eK]
    exact length_sortSet_le Q
  obtain ⟨k, h, bk⟩ := genKid_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables
    (Fintype.card V) ((Fintype.card V + 1) ^ paperL) (sortSet (subtreeSet G ord u)) v
    (length_sortSet_le _) (assocL (oracleOf G) v [] (tT G U ord)) [] hKs (kl u uo _ key)
  refine ⟨_, k, h, key.1, key.2, ?_⟩
  exact tab_edge_arith _ _ _ _ (Nat.one_le_pow _ _ (Nat.succ_pos _)) (kl v hv' _ ok) bk

/-- paper.tex 1908: initialization and comparison of the choices. -/
theorem initAndChoices_holds : initAndChoices := by
  refine ⟨28, ?_⟩
  intro V _ _ G _
  refine ⟨?_, ?_, ?_⟩
  · intro rs hrs
    obtain ⟨k, h, bk⟩ := init_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables rs
    exact ⟨k, h, by omega⟩
  · intro F VT A K kids v r0 r1 k0 k1 hA hK h0 b0 h1
    have h1' : memQ (oracleOf G) K v = false →
        Eval (Fintype.card V) (oracleOf G) prog
          (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool true, encL kids])
          sumKidsBody (encEnt r1) k1 ∧ 1 + r1.1 ≤ Fintype.card V := by
      intro hq
      rw [memQ_oracle] at hq
      exact h1 (of_decide_eq_false hq)
    obtain ⟨k, h, bk⟩ := entry_core (n := Fintype.card V) (o := oracleOf G) prog_hasTables F VT A
      v K kids r0 r1 k0 k1 h0 b0 h1'
    simp only [memQ_oracle, Bool.cond_decide] at h
    exact ⟨k, h, by omega⟩
  · intro U ord hw h1
    have hM := width_keys G hw
    have s := Finset.sum_le_card_nsmul U (fun v => (forbiddenFamily G U ord v).card)
      ((Fintype.card V + 1) ^ paperL) hM
    rw [smul_eq_mul] at s
    have cU : U.card ≤ Fintype.card V := Finset.card_le_univ U
    exact tab_total_arith _ _ _ _ s cU h1

/-! ## The values of the forest functions, the passes along one edge, the split -/

section Generic2

variable {ι : Type} {o : Oracle ι}

theorem backOK_suffix {N M n : ℕ} (F : List (ι × List ι × List ι))
    (T : List (ι × List (List ι))) (A : List ι) : ∀ (npre s : List (ι × List ι × List ι)),
    BackOK o N M n F T A (npre ++ s) → BackOK o N M n F T A s
  | [], _, h => h
  | _ :: l, s, h => backOK_suffix F T A l s h.1

end Generic2

section Graph2

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rows_skip (F : List (V × List V × List V)) (T : List (V × List (List V))) (A : List V)
    (w : V) (s : List (V × List V × List V)) : ∀ npre : List (V × List V × List V),
    (∀ e, e ∈ npre → e.1 ≠ w) →
      assocL (oracleOf G) w [] (backwardL (oracleOf G) F T A (npre ++ s)) =
        assocL (oracleOf G) w [] (backwardL (oracleOf G) F T A s)
  | [], _ => rfl
  | a :: l, h => by
    have step : backwardL (oracleOf G) F T A ((a :: l) ++ s) =
        (a.1, rowsForL (oracleOf G) F (backwardL (oracleOf G) F T A (l ++ s)) A a.1 a.2.2
          (assocL (oracleOf G) a.1 [] T)) :: backwardL (oracleOf G) F T A (l ++ s) := rfl
    have ne : w ≠ a.1 := fun e => h a List.mem_cons_self e.symm
    rw [step, assocL_other G ne]
    exact rows_skip F T A w s l (fun e he => h e (List.mem_cons_of_mem _ he))

end Graph2

theorem tab_first_arith (n M a k : ℕ) (ha : a ≤ M) (bk : k ≤ a * kidC n M + 2) :
    k ≤ 2 * M * (47 * (n + 1) * (M + 1)) + M * (47 * (n + 1)) + 47 := by
  have e : M * kidC n M = 47 * (n * M) + 33 * M + 12 * (n * (M * M)) + 18 * (M * M) := by
    unfold kidC pjC insC
    ring
  have x : 2 * M * (47 * (n + 1) * (M + 1)) =
      94 * (n * (M * M)) + 94 * (n * M) + 94 * (M * M) + 94 * M := by ring
  have y : M * (47 * (n + 1)) = 47 * (n * M) + 47 * M := by ring
  have m1 : a * kidC n M ≤ M * kidC n M := Nat.mul_le_mul_right _ ha
  omega

theorem tab_sumC_le (n M : ℕ) :
    sumC n M ≤ 46 * (n + 1) * (M + 1) + 46 * (n + 1) := by
  have e : sumC n M = 33 * n + 28 + 6 * (n * M) + 12 * M := by
    unfold sumC pjC lkC
    ring
  have x : 46 * (n + 1) * (M + 1) = 46 * (n * M) + 46 * n + 46 * M + 46 := by ring
  omega

theorem tab_second_arith (n M a k cw : ℕ) (ha : a ≤ M) (bw : cw ≤ a * (entC n M k + 6) + 2) :
    cw ≤ k * (2 * M * (46 * (n + 1) * (M + 1) + 46 * (n + 1))) + M * (46 * (n + 1)) + 46 := by
  have m1 : a * (entC n M k + 6) ≤ M * (entC n M k + 6) := Nat.mul_le_mul_right _ ha
  have m2 : M * (entC n M k + 6) = k * (2 * (M * sumC n M)) + M * (10 * n + 46) := by
    unfold entC
    ring
  have m3 : M * sumC n M ≤ M * (46 * (n + 1) * (M + 1) + 46 * (n + 1)) :=
    Nat.mul_le_mul_left M (tab_sumC_le n M)
  have m4 : k * (2 * (M * sumC n M)) ≤
      k * (2 * (M * (46 * (n + 1) * (M + 1) + 46 * (n + 1)))) :=
    Nat.mul_le_mul_left k (by omega)
  have m5 : k * (2 * (M * (46 * (n + 1) * (M + 1) + 46 * (n + 1)))) =
      k * (2 * M * (46 * (n + 1) * (M + 1) + 46 * (n + 1))) := by ring
  have m6 : M * (10 * n + 46) ≤ M * (46 * (n + 1)) := Nat.mul_le_mul_left M (by omega)
  omega

theorem tab_split_arith (n M : ℕ) (h1 : 1 ≤ n) (hM : n + 1 ≤ M) :
    tabBound n M ≤
      n * (2 * M * (700 * (n + 1) * (M + 1)) + M * (700 * (n + 1))) +
        n * (2 * M * (700 * (n + 1) * (M + 1) + 700 * (n + 1))) + 700 * n ^ 2 * M := by
  have hnM : n ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have a1 : n * n ≤ n * M := Nat.mul_le_mul_left n hnM
  have a2 : n * 1 ≤ n * M := Nat.mul_le_mul_left n hM1
  have a4 : 1 * 1 ≤ n * M := Nat.mul_le_mul h1 hM1
  have t1 : n * (n * n) ≤ n * (n * M) := Nat.mul_le_mul_left n a1
  have t2 : n * 1 ≤ n * (n * M) := Nat.mul_le_mul_left n (by omega)
  have t3 : n * n ≤ n * (n * M) := Nat.mul_le_mul_left n (by omega)
  have t4 : 1 * (n * M) ≤ n * (n * M) := Nat.mul_le_mul_right _ h1
  have k1 : M * kidC n M ≤ 2 * M * (700 * (n + 1) * (M + 1)) + M * (700 * (n + 1)) := by
    have e : M * kidC n M = 47 * (n * M) + 33 * M + 12 * (n * (M * M)) + 18 * (M * M) := by
      unfold kidC pjC insC
      ring
    have x : 2 * M * (700 * (n + 1) * (M + 1)) =
        1400 * (n * (M * M)) + 1400 * (n * M) + 1400 * (M * M) + 1400 * M := by ring
    have y : M * (700 * (n + 1)) = 700 * (n * M) + 700 * M := by ring
    omega
  have k2 : 2 * (M * sumC n M) ≤ 2 * M * (700 * (n + 1) * (M + 1) + 700 * (n + 1)) := by
    have m3 : M * sumC n M ≤ M * (46 * (n + 1) * (M + 1) + 46 * (n + 1)) :=
      Nat.mul_le_mul_left M (tab_sumC_le n M)
    have m4 : M * (46 * (n + 1) * (M + 1) + 46 * (n + 1)) ≤
        M * (700 * (n + 1) * (M + 1) + 700 * (n + 1)) := by
      apply Nat.mul_le_mul_left
      have u1 : 46 * (n + 1) * (M + 1) ≤ 700 * (n + 1) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have e : 2 * M * (700 * (n + 1) * (M + 1) + 700 * (n + 1)) =
        2 * (M * (700 * (n + 1) * (M + 1) + 700 * (n + 1))) := by ring
    omega
  have s1 : n * nodeKC n M = n * (6 * n + 14) + n * (M * kidC n M) := by
    unfold nodeKC
    ring
  have s2 : n * (M * kidC n M) ≤
      n * (2 * M * (700 * (n + 1) * (M + 1)) + M * (700 * (n + 1))) :=
    Nat.mul_le_mul_left n k1
  have s3 : n * (2 * (M * sumC n M)) ≤
      n * (2 * M * (700 * (n + 1) * (M + 1) + 700 * (n + 1))) := Nat.mul_le_mul_left n k2
  have r1 : n * (nodeCost n + 5) = 75 * (n * (n * n)) + 150 * (n * n) + 80 * n := by
    unfold nodeCost
    ring
  have r2 : 41 * (n + 1) ^ 2 = 41 * (n * n) + 82 * n + 41 := by ring
  have r3 : n * (6 * (2 * n) + 13) = 12 * (n * n) + 13 * n := by ring
  have r4 : n * (6 * n + 14) = 6 * (n * n) + 14 * n := by ring
  have r5 : n * (6 * (2 * n) + 15 + M * (10 * n + 46)) =
      12 * (n * n) + 15 * n + 10 * (n * (n * M)) + 46 * (n * M) := by ring
  have r6 : n * (6 * n + 12 * M + 16) = 6 * (n * n) + 12 * (n * M) + 16 * n := by ring
  have fin : 700 * n ^ 2 * M = 700 * (n * (n * M)) := by ring
  rw [fin]
  unfold tabBound
  omega

/-- paper.tex 1836, 1069: the values of the forest functions. -/
theorem forestValues_holds : forestValues := by
  intro V _ _ G _ U ord nd hU
  have ordLen : ord.length ≤ Fintype.card V := List.Nodup.length_le_card nd
  obtain ⟨k1, h1, _⟩ := forest_spec (n := Fintype.card V) (o := oracleOf G) prog_hasForest
    (Fintype.card V) (sortSet U) (length_sortSet_le U) ord ordLen
  obtain ⟨k2, h2, _⟩ := roots_spec (n := Fintype.card V) (o := oracleOf G) prog_hasForest
    (Fintype.card V) ord ordLen
  obtain ⟨k3, h3, _⟩ := init_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables
    (tRs G ord)
  exact ⟨⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩, tF_forest G nd hU⟩

/-- paper.tex 1899: the first pass along one edge. -/
theorem edgeFirstPass_holds : edgeFirstPass := by
  refine ⟨47, ?_⟩
  intro V _ _ G _ U ord nd hU hw v hv u hu
  have hM := width_keys G hw
  obtain ⟨_, _, _, _, keys, _⟩ := tables_math G nd hU ∅ hM
  have hv' : v ∈ ord := (mem_ord_of_U hU).mpr hv
  have uo : u ∈ ord := child_mem_ord G hu
  have ok := keys v hv'
  have key := genKid_keys G nd hU hv' hu ok
  have kl := keys_le G nd hU hM
  have hKs : ∀ K, K ∈ assocL (oracleOf G) v [] (tT G U ord) → K.length ≤ Fintype.card V := by
    intro K hK
    obtain ⟨Q, _, eK⟩ := (ok.2 K).mp hK
    rw [eK]
    exact length_sortSet_le Q
  obtain ⟨k, h, bk⟩ := genKid_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables
    (Fintype.card V) ((Fintype.card V + 1) ^ paperL) (sortSet (subtreeSet G ord u)) v
    (length_sortSet_le _) (assocL (oracleOf G) v [] (tT G U ord)) [] hKs (kl u uo _ key)
  exact ⟨_, k, h, key.1, key.2, tab_first_arith _ _ _ _ (kl v hv' _ ok) bk⟩

/-- paper.tex 1899: the second pass at one vertex, with the table that function 220 passes. -/
theorem edgeSecondPass_holds : edgeSecondPass := by
  refine ⟨46, ?_⟩
  intro V _ _ G _ U A ord nd hU hw npre t ndv hF
  have hM := width_keys G hw
  obtain ⟨small, _, _, back, _, _⟩ := tables_math G nd hU A hM
  have hFo := tF_forest G nd hU
  have ordSplit : ord = npre.map (fun e => e.1) ++ ndv.1 :: t.map (fun e => e.1) := by
    rw [← hFo.1, hF]
    simp
  have fresh := (split_fresh nd ordSplit).1
  have back' : BackOK (oracleOf G) (Fintype.card V) ((Fintype.card V + 1) ^ paperL)
      (Fintype.card V) (tF G U ord) (tT G U ord) (sortSet A) (npre ++ ndv :: t) :=
    (congrArg (fun x => BackOK (oracleOf G) (Fintype.card V) ((Fintype.card V + 1) ^ paperL)
      (Fintype.card V) (tF G U ord) (tT G U ord) (sortSet A) x) hF).mp back
  have backS : BackOK (oracleOf G) (Fintype.card V) ((Fintype.card V + 1) ^ paperL)
      (Fintype.card V) (tF G U ord) (tT G U ord) (sortSet A) (ndv :: t) :=
    backOK_suffix _ _ _ npre (ndv :: t) back'
  obtain ⟨backT, lenK, hK⟩ := backS
  have tLen : t.length ≤ Fintype.card V := by
    have l := small.1
    rw [hF] at l
    simp only [List.length_append, List.length_cons] at l
    omega
  have hV := backward_small (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t tLen backT
  obtain ⟨cw, hw', bw⟩ := rowsFor_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables
    (Fintype.card V) ((Fintype.card V + 1) ^ paperL) (tF G U ord)
    (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t) (sortSet A) ndv.1 ndv.2.2
    small hV (length_sortSet_le A) (assocL (oracleOf G) ndv.1 [] (tT G U ord)) hK
  have rowsEq : assocL (oracleOf G) ndv.1 [] (tVT G U A ord) =
      rowsForL (oracleOf G) (tF G U ord)
        (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t) (sortSet A) ndv.1
        ndv.2.2 (assocL (oracleOf G) ndv.1 [] (tT G U ord)) := by
    have e : tVT G U A ord = backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A)
        (npre ++ ndv :: t) :=
      congrArg (fun x => backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) x) hF
    rw [e, rows_skip G _ _ _ ndv.1 (ndv :: t) npre
      (fun e he h => fresh (by rw [← h]; exact List.mem_map.mpr ⟨e, he, rfl⟩))]
    exact assocL_self G ndv.1 [] _ _
  rw [rowsEq]
  exact ⟨cw, hw', tab_second_arith _ _ _ _ _ lenK bw⟩

/-- paper.tex 1899-1910: the total of function 290, split as in the text. -/
theorem passesSplit_holds : passesSplit := by
  refine ⟨700, ?_⟩
  intro V _ _ G _ U A ord nd hU hw h1
  have hM := width_keys G hw
  obtain ⟨b, k, h, ans, bk⟩ := tables_run G prog_hasTables nd hU A hM
  refine ⟨b, k, h, ans, bk.trans ?_⟩
  have hL : 1 ≤ paperL := by
    unfold paperL
    omega
  have hpow : Fintype.card V + 1 ≤ (Fintype.card V + 1) ^ paperL := by
    have k := Nat.pow_le_pow_right (Nat.succ_pos (Fintype.card V)) hL
    rw [Nat.pow_one] at k
    exact k
  exact tab_split_arith _ _ h1 hpow

/-! ## The accumulator of the generation (paper.tex 1883-1886) -/

theorem genKidL_append {ι : Type} (o : Oracle ι) (D : List ι) (v : ι) :
    ∀ (Ks1 Ks2 acc : List (List ι)),
      genKidL o D v (Ks1 ++ Ks2) acc = genKidL o D v Ks2 (genKidL o D v Ks1 acc)
  | [], _, _ => rfl
  | K :: t, Ks2, acc => by
    cases hq : memQ o K v with
    | true =>
      have e1 : genKidL o D v ((K :: t) ++ Ks2) acc =
          genKidL o D v (t ++ Ks2) (insQ o acc (projL o v false K D)) := by
        show genKidL o D v (K :: (t ++ Ks2)) acc = _
        simp only [genKidL, hq, cond_true]
      have e2 : genKidL o D v (K :: t) acc =
          genKidL o D v t (insQ o acc (projL o v false K D)) := by
        simp only [genKidL, hq, cond_true]
      rw [e1, e2]
      exact genKidL_append o D v t Ks2 _
    | false =>
      have e1 : genKidL o D v ((K :: t) ++ Ks2) acc =
          genKidL o D v (t ++ Ks2)
            (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D)) := by
        show genKidL o D v (K :: (t ++ Ks2)) acc = _
        simp only [genKidL, hq, cond_false]
      have e2 : genKidL o D v (K :: t) acc =
          genKidL o D v t (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D)) := by
        simp only [genKidL, hq, cond_false]
      rw [e1, e2]
      exact genKidL_append o D v t Ks2 _

theorem genKidL_first {ι : Type} (o : Oracle ι) (D : List ι) (v : ι) (K : List ι)
    (rest acc : List (List ι)) :
    (insQ o acc (projL o v false K D)).length ≤ (genKidL o D v (K :: rest) acc).length := by
  cases hq : memQ o K v with
  | true =>
    have e : genKidL o D v (K :: rest) acc =
        genKidL o D v rest (insQ o acc (projL o v false K D)) := by
      simp only [genKidL, hq, cond_true]
    rw [e]
    exact genKidL_len o D v rest _
  | false =>
    have e : genKidL o D v (K :: rest) acc =
        genKidL o D v rest (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D)) := by
      simp only [genKidL, hq, cond_false]
    rw [e]
    exact (insQ_len o _ _).trans (genKidL_len o D v rest _)

/-- paper.tex 1883-1886: the accumulator of the generation. -/
theorem accumulatorBound_holds : accumulatorBound := by
  intro V _ _ G _ U ord nd hU hw v hv u hu Ks1 Ks2 hsplit
  have hM := width_keys G hw
  obtain ⟨_, _, _, _, keys, _⟩ := tables_math G nd hU ∅ hM
  have hv' : v ∈ ord := (mem_ord_of_U hU).mpr hv
  have uo : u ∈ ord := child_mem_ord G hu
  have ok := keys v hv'
  have key := genKid_keys G nd hU hv' hu ok
  have kl := keys_le G nd hU hM
  have full : genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v
        (assocL (oracleOf G) v [] (tT G U ord)) [] =
      genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks2
        (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 []) := by
    rw [hsplit]
    exact genKidL_append _ _ _ Ks1 Ks2 []
  have lenFull := kl u uo _ key
  have hKs : ∀ K, K ∈ Ks2 → K.length ≤ Fintype.card V := by
    intro K hK
    have m : K ∈ assocL (oracleOf G) v [] (tT G U ord) := by
      rw [hsplit]
      exact List.mem_append_right _ hK
    obtain ⟨Q, _, eK⟩ := (ok.2 K).mp m
    rw [eK]
    exact length_sortSet_le Q
  refine ⟨nodup_genKid G _ v Ks1 [] List.nodup_nil, ?_, ?_, ?_, ?_⟩
  · intro K hK
    have m : K ∈ genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v
        (assocL (oracleOf G) v [] (tT G U ord)) [] := by
      rw [full, mem_genKid]
      exact Or.inl hK
    exact (key.2 K).mp m
  · have l := genKidL_len (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks2
      (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [])
    rw [← full] at l
    exact l.trans lenFull
  · intro K rest e
    have l := genKidL_first (oracleOf G) (sortSet (subtreeSet G ord u)) v K rest
      (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [])
    rw [← e, ← full] at l
    exact l.trans lenFull
  · have lenFull' : (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks2
        (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [])).length ≤
        (Fintype.card V + 1) ^ paperL := by
      rw [← full]
      exact lenFull
    obtain ⟨k, h, _⟩ := genKid_spec (n := Fintype.card V) (o := oracleOf G) prog_hasTables
      (Fintype.card V) ((Fintype.card V + 1) ^ paperL) (sortSet (subtreeSet G ord u)) v
      (length_sortSet_le _) Ks2 _ hKs lenFull'
    rw [← full] at h
    exact ⟨k, h⟩

/-! ## Counts of calls (paper.tex 1899, 3642) -/

/-- paper.tex 1899: the searches of the first pass along one edge. -/
theorem firstPassSearches_holds : firstPassSearches := by
  intro V _ _ G _ U ord nd hU hw v hv u hu
  have hM := width_keys G hw
  obtain ⟨_, _, _, _, keys, _⟩ := tables_math G nd hU ∅ hM
  have hv' : v ∈ ord := (mem_ord_of_U hU).mpr hv
  have ok := keys v hv'
  have key := genKid_keys G nd hU hv' hu ok
  have lenK := keys_le G nd hU hM v hv' _ ok
  obtain ⟨k, tr, h, kc⟩ := genKid_trace (n := Fintype.card V) (o := oracleOf G)
    (sortSet (subtreeSet G ord u)) v (assocL (oracleOf G) v [] (tT G U ord)) []
  exact ⟨_, k, tr, h, key.2, by omega⟩

/-- paper.tex 1899: the searches of the second pass at one vertex. -/
theorem secondPassSearches_holds : secondPassSearches := by
  intro V _ _ G _ U A ord nd hU hw npre t ndv hF
  have hM := width_keys G hw
  obtain ⟨small, _, _, back, _, _⟩ := tables_math G nd hU A hM
  have hFo := tF_forest G nd hU
  have ordSplit : ord = npre.map (fun e => e.1) ++ ndv.1 :: t.map (fun e => e.1) := by
    rw [← hFo.1, hF]
    simp
  have fresh := (split_fresh nd ordSplit).1
  have back' : BackOK (oracleOf G) (Fintype.card V) ((Fintype.card V + 1) ^ paperL)
      (Fintype.card V) (tF G U ord) (tT G U ord) (sortSet A) (npre ++ ndv :: t) :=
    (congrArg (fun x => BackOK (oracleOf G) (Fintype.card V) ((Fintype.card V + 1) ^ paperL)
      (Fintype.card V) (tF G U ord) (tT G U ord) (sortSet A) x) hF).mp back
  have backS : BackOK (oracleOf G) (Fintype.card V) ((Fintype.card V + 1) ^ paperL)
      (Fintype.card V) (tF G U ord) (tT G U ord) (sortSet A) (ndv :: t) :=
    backOK_suffix _ _ _ npre (ndv :: t) back'
  obtain ⟨backT, lenK, hK⟩ := backS
  have tLen : t.length ≤ Fintype.card V := by
    have l := small.1
    rw [hF] at l
    simp only [List.length_append, List.length_cons] at l
    omega
  have hV := backward_small (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t tLen backT
  obtain ⟨cw, tr, hw', kc⟩ := rowsFor_trace (n := Fintype.card V) (o := oracleOf G)
    (tF G U ord) (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t) (sortSet A)
    ndv.1 ndv.2.2 (assocL (oracleOf G) ndv.1 [] (tT G U ord)) (fun K h => (hK K h).2)
  have rowsEq : assocL (oracleOf G) ndv.1 [] (tVT G U A ord) =
      rowsForL (oracleOf G) (tF G U ord)
        (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t) (sortSet A) ndv.1
        ndv.2.2 (assocL (oracleOf G) ndv.1 [] (tT G U ord)) := by
    have e : tVT G U A ord = backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A)
        (npre ++ ndv :: t) :=
      congrArg (fun x => backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) x) hF
    rw [e, rows_skip G _ _ _ ndv.1 (ndv :: t) npre
      (fun e he h => fresh (by rw [← h]; exact List.mem_map.mpr ⟨e, he, rfl⟩))]
    exact assocL_self G ndv.1 [] _ _
  rw [rowsEq]
  refine ⟨cw, tr, hw', ?_⟩
  have m := Nat.mul_le_mul_right (2 * ndv.2.2.length) lenK
  have e : (Fintype.card V + 1) ^ paperL * (2 * ndv.2.2.length) =
      ndv.2.2.length * (2 * (Fintype.card V + 1) ^ paperL) := by ring
  omega

/-- paper.tex 3642: the comparisons of one search. -/
theorem searchComparisons_holds : searchComparisons := by
  intro V _ _ G _ U A ord nd hU hw v hv K
  obtain ⟨k, tr, h, kc⟩ := look_trace (n := Fintype.card V) (o := oracleOf G) K
    (assocL (oracleOf G) v [] (tVT G U A ord))
  exact ⟨k, tr, h, kc, ((tableInvariant_holds G U A ord nd hU hw).2.2 v hv).2.2.2⟩

end EHFPaper.Lang
