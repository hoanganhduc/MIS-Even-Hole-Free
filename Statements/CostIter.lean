import Statements.CostOrderMath
import Statements.CostPick
import Statements.PaperAlgorithm

/-!
# Operation count of sec:time: one iteration of the main loop (paper.tex 835-847, 1937)

Function 310 of `prog` (`iterBody`, `CostProgC`): the choice of the pair, the set `U(x,r)`,
the ordering procedure, the tables and the deletion. On an even-hole-free graph the ordering
procedure does not fail on the chosen set, the result of the iteration is the list of
`S \ {z}` for a round `Step G S (S \ {z})` of the main loop, and the iteration takes
`O(n^2 (n+1)^(2L))` steps. The tables (function 290) enter through the hypothesis
`TablesSpec`; Theorem 4.10, Eq. (11) and Lemma 4.5 enter as the statements `Statement.order`,
`Statement.archive`, `Statement.noHubSubset`.
-/

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- The specification of function 290 that the iteration uses (the body of
`CostStatement.tablePasses` with the constant `cT`): for an ordering `ord` of `U` with
`α(B_v) ≤ L` for every vertex `v`, the function returns the flag `tableAnswer G U ord A` in at
most `cT n^2 (n+1)^(2L)` steps, `n = |V(G)| ≥ 1`. -/
def TablesSpec (cT : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U → A ⊆ U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) → 1 ≤ Fintype.card V →
      ∃ (b : Bool) (k : ℕ),
        Eval (Fintype.card V) (oracleOf G) prog
          (argsEnv [encL (sortSet U), encL (sortSet A), encL ord]) (prog 290) (Val.bool b) k ∧
        (b = true ↔ tableAnswer G U ord A) ∧
        k ≤ cT * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL)

/-- The constant of the iteration bound without the tables. -/
def iterC : ℕ := 4 * (158 + (6 * 10074 + 20324 + 195) + sepC 10074)

/-! ## Arithmetic -/

theorem pow_dom (n a e : ℕ) (h1 : 1 ≤ n) (h2 : 2 ≤ a) (h3 : a ≤ e + 2) :
    (n + 1) ^ a ≤ 4 * (n ^ 2 * (n + 1) ^ e) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = 2 + d := ⟨a - 2, by omega⟩
  rw [pow_add]
  have s : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by
    have p := Nat.pow_le_pow_left (show n + 1 ≤ 2 * n by omega) 2
    have e2 : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
    omega
  have t : (n + 1) ^ d ≤ (n + 1) ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  calc (n + 1) ^ 2 * (n + 1) ^ d ≤ (4 * n ^ 2) * (n + 1) ^ e := Nat.mul_le_mul s t
    _ = 4 * (n ^ 2 * (n + 1) ^ e) := Nat.mul_assoc _ _ _

theorem iter_sum {a4 a2 a7 aK X c1 c2 c3 c46 T cT C7 SC : ℕ}
    (h4 : a4 ≤ 4 * X) (h2 : a2 ≤ 4 * X) (h7 : a7 ≤ 4 * X) (hK : aK ≤ 4 * X)
    (b1 : c1 ≤ 81 * a4) (b2 : c2 ≤ 41 * a2) (b3 : c3 ≤ C7 * a7 + SC * aK)
    (b46 : c46 ≤ 36 * a2) (bT : T ≤ cT * X) :
    c1 + c2 + c3 + c46 + T ≤ (cT + 4 * (158 + C7 + SC)) * X := by
  have m7 := Nat.mul_le_mul_left C7 h7
  have mK := Nat.mul_le_mul_left SC hK
  have e : (cT + 4 * (158 + C7 + SC)) * X =
      cT * X + 158 * (4 * X) + C7 * (4 * X) + SC * (4 * X) := by ring
  omega

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## The ordering procedure is deterministic and does not fail on hub-free sets -/

/-- The run of the ordering procedure from a list of pairs is unique. -/
theorem orderRun_det {U : Finset V} {q : List (Finset V × Finset V)} {out : List V}
    (run : OrderRun G U q out) : ∀ out', OrderRun G U q out' → out = out' := by
  induction run with
  | done =>
    intro out' run'
    cases run'
    rfl
  | keep meet run ih =>
    intro out' run'
    cases run' with
    | keep meet2 run2 => rw [ih _ run2]
    | fresh miss _ _ _ =>
      rw [miss] at meet
      exact absurd meet Finset.not_nonempty_empty
  | fresh miss found meet run ih =>
    intro out' run'
    cases run' with
    | keep meet2 _ =>
      rw [miss] at meet2
      exact absurd meet2 Finset.not_nonempty_empty
    | fresh _ found2 meet2 run2 =>
      have e := Option.some.inj (found.symm.trans found2)
      subst e
      rw [ih _ run2]

/-- A round of the main loop from `S` is unique. -/
theorem step_unique {S S1 S2 : Finset V} (s1 : Step G S S1) (s2 : Step G S S2) : S1 = S2 := by
  cases s1 with
  | deleteFirst pair order yes =>
    cases s2 with
    | deleteFirst pair2 order2 yes2 =>
      obtain ⟨ex, _⟩ := Alg.chosen_unique G pair pair2
      rw [ex]
    | deleteSecond pair2 order2 no2 =>
      obtain ⟨ex, er⟩ := Alg.chosen_unique G pair pair2
      subst ex
      subst er
      have eo := orderRun_det G order _ order2
      subst eo
      exact absurd yes no2
  | deleteSecond pair order no =>
    cases s2 with
    | deleteFirst pair2 order2 yes2 =>
      obtain ⟨ex, er⟩ := Alg.chosen_unique G pair pair2
      subst ex
      subst er
      have eo := orderRun_det G order _ order2
      subst eo
      exact absurd yes2 no
    | deleteSecond pair2 order2 no2 =>
      obtain ⟨_, er⟩ := Alg.chosen_unique G pair pair2
      rw [er]

/-- On a hub-free vertex set of an even-hole-free graph, function 307 returns an ordering: the
procedure has a run (Theorem 4.10), and a failing run would exclude it. -/
theorem proc_succeeds (hOrder : Statement.order) (ehf : EvenHoleFree G) (n : ℕ) (U : Finset V)
    (free : HubFree G U) : ∃ (c : ℕ) (ord : List V),
    Eval n (oracleOf G) prog (argsEnv [encL (sortSet U)]) procBody (encO (some ord)) c ∧
      c ≤ procB U.card ∧ ProcedureOrder G U ord := by
  obtain ⟨c, res, h, b, ok, bad⟩ := proc_run G n U
  cases res with
  | none =>
    exfalso
    obtain ⟨pre, s, fails, _⟩ := bad rfl
    obtain ⟨ord, run⟩ := (@hOrder V _ _ G _ ehf U free).1
    exact orderFails_not_run G fails ord run
  | some ord => exact ⟨c, ord, h, b, ok ord rfl⟩

/-! ## One iteration -/

/-- paper.tex 835-847 and 1937: one iteration of the main loop on an even-hole-free graph with
`n ≥ 1` vertices (function 310 on the list of the current vertex set `S`) takes at most
`(cT + iterC) n^2 (n+1)^(2L)` steps. If `G[S]` has no edge the result is the empty list.
Otherwise, for the chosen pair `(x, r)` and the ordering `ord` of `U(x,r)` produced by the
procedure, the result is the one-member list of the list of `S \ {z}`, where `z = x` if the
tables answer yes and `z = r` otherwise, and `Step G S (S \ {z})` is a round of the main
loop. -/
theorem iter_run (cT : ℕ) (hT : TablesSpec cT) (hNoHub : Statement.noHubSubset)
    (hOrder : Statement.order) (hArch : Statement.archive) (ehf : EvenHoleFree G)
    (S : Finset V) (hn : 1 ≤ Fintype.card V) :
    ∃ (res : Val V (Fintype.card V)) (k : ℕ),
      Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL (sortSet S)]) iterBody res k ∧
      k ≤ (cT + iterC) * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL) ∧
      (((∀ x, x ∈ S → ∀ r, r ∈ S → ¬ G.Adj x r) ∧ res = Val.nil) ∨
        ∃ (x r z : V) (ord : List V), IsChosenPair G S x r ∧
          ProcedureOrder G (unionIn G S x r) ord ∧
          ((tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r) ∧ z = x) ∨
            (¬ tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r) ∧ z = r)) ∧
          Step G S (S.erase z) ∧
          res = Val.cons (encL (sortSet (S.erase z))) Val.nil) := by
  obtain ⟨c1, h1, b1⟩ := pick_spec G (Fintype.card V) S
  have sn : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have d4 := pow_dom (Fintype.card V) 4 (2 * paperL) hn (by omega) (by unfold paperL; omega)
  have d2 := pow_dom (Fintype.card V) 2 (2 * paperL) hn (by omega) (by omega)
  have d7 := pow_dom (Fintype.card V) 7 (2 * paperL) hn (by omega) (by unfold paperL; omega)
  have p4 : (S.card + 1) ^ 4 ≤ (Fintype.card V + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have p2 : (S.card + 1) ^ 2 ≤ (Fintype.card V + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have b1' : c1 ≤ 81 * (Fintype.card V + 1) ^ 4 := b1.trans (Nat.mul_le_mul_left 81 p4)
  have fin : (cT + iterC) * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL) =
      (cT + 4 * (158 + (6 * 10074 + 20324 + 195) + sepC 10074)) *
        (Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL)) := by
    unfold iterC
    exact Nat.mul_assoc _ _ _
  cases hp : pickPure G S with
  | none =>
    rw [hp] at h1
    refine ⟨Val.nil, _, Eval.letC (vals := [encL (sortSet S)]) rfl h1
      (Eval.caseNil rfl (Eval.ret rfl)), ?_, Or.inl ⟨pickPure_none G S hp, rfl⟩⟩
    rw [fin]
    have d2' : 3 ≤ 36 * (Fintype.card V + 1) ^ 2 := by
      have : 1 ≤ (Fintype.card V + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have key2 := iter_sum (c2 := 0) (c3 := 0) (c46 := 3) (T := 0) (cT := cT)
      (C7 := 6 * 10074 + 20324 + 195) (SC := sepC 10074) (aK := 0) d4 d2 d7 (Nat.zero_le _)
      b1' (Nat.zero_le _) (Nat.zero_le _) d2' (Nat.zero_le _)
    omega
  | some pr =>
    obtain ⟨x, r⟩ := pr
    rw [hp] at h1
    have pair := pickPure_some G S x r hp
    have free := Alg.chosen_hubFree hNoHub G ehf pair
    obtain ⟨c2, h2, b2⟩ := union_spec G (Fintype.card V) S x r
    obtain ⟨c3, ord, h3, b3, run⟩ :=
      proc_succeeds G hOrder ehf (Fintype.card V) (unionIn G S x r) free
    obtain ⟨⟨nd, toF⟩, _⟩ := (@hOrder V _ _ G _ ehf (unionIn G S x r) free).2 ord run
    have width := (@hArch V _ _ G _ ehf (unionIn G S x r) ord free run).1
    obtain ⟨c4, h4, b4⟩ := split_spec (Fintype.card V) (oracleOf G) r
      (sortSet (unionIn G S x r))
    have eA : (sortSet (unionIn G S x r)).filter (adjQ (oracleOf G) r) =
        sortSet (unionIn G S x r ∩ nbhd G r) := by
      apply sortSet_filter
      intro u
      rw [Finset.mem_inter, mem_nbhd G]
      unfold adjQ
      rw [oracleOf_adj, decide_eq_true_iff]
    rw [eA] at h4
    obtain ⟨b, c5, h5, hb, b5⟩ := @hT V _ _ G _ (unionIn G S x r)
      (unionIn G S x r ∩ nbhd G r) ord nd toF Finset.inter_subset_left
      (fun v hv => width v hv) hn
    have un : (unionIn G S x r).card ≤ S.card := Finset.card_le_card (unionIn_sub G S x r)
    have lenU : (sortSet (unionIn G S x r)).length = (unionIn G S x r).card :=
      Finset.length_sort (· ≤ ·)
    have lenS : (sortSet S).length = S.card := Finset.length_sort (· ≤ ·)
    have b2' : c2 ≤ 41 * (Fintype.card V + 1) ^ 2 := b2.trans (Nat.mul_le_mul_left 41 p2)
    have pu : (unionIn G S x r).card + 1 ≤ Fintype.card V + 1 := by omega
    have b3' : c3 ≤ (6 * 10074 + 20324 + 195) * (Fintype.card V + 1) ^ 7 +
        sepC 10074 * ((Fintype.card V + 1) ^ (10074 + 2) * (Fintype.card V + 1) ^ (2 * 10074)) :=
      (b3.trans (procB_le _)).trans (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pu 7))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left pu _)
          (Nat.pow_le_pow_left pu _))))
    have dK : (Fintype.card V + 1) ^ (10074 + 2) * (Fintype.card V + 1) ^ (2 * 10074) ≤
        4 * (Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL)) := by
      rw [← pow_add]
      exact pow_dom (Fintype.card V) _ (2 * paperL) hn (by omega) (by unfold paperL; omega)
    have b5' : c5 ≤ cT * (Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL)) := by
      rw [← Nat.mul_assoc]
      exact b5
    have sq : (Fintype.card V + 1) ^ 2 =
        Fintype.card V * Fintype.card V + 2 * Fintype.card V + 1 := by ring
    have finish : ∀ (z : V) (c6 : ℕ), c6 ≤ (sortSet S).length * (5 * [z].length + 9) + 2 →
        c1 + c2 + c3 + c4 + c5 + c6 + 20 ≤
          (cT + iterC) * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL) := by
      intro z c6 b6
      simp only [List.length_cons, List.length_nil] at b6
      rw [fin]
      have b46 : c4 + c6 + 20 ≤ 36 * (Fintype.card V + 1) ^ 2 := by omega
      have key := iter_sum d4 d2 d7 dK b1' b2' b3' b46 b5'
      omega
    cases b with
    | true =>
      have yes : tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r) := hb.mp rfl
      obtain ⟨c6, h6, b6⟩ := keepNot_spec (Fintype.card V) (oracleOf G) [x] (sortSet S)
      rw [filter_erase] at h6
      refine ⟨_, _, Eval.letC (vals := [encL (sortSet S)]) rfl h1
        (Eval.caseCons (a := Val.pair (Val.vtx x) (Val.vtx r)) (b := Val.nil) rfl
          (Eval.letA (w := Val.vtx x) rfl
            (Eval.letA (w := Val.vtx r) rfl
              (Eval.letC (vals := [encL (sortSet S), Val.vtx x, Val.vtx r]) rfl h2
                (Eval.letC (vals := [encL (sortSet (unionIn G S x r))]) rfl h3
                  (Eval.caseCons (a := encL ord) (b := Val.nil) rfl
                    (Eval.letC (vals := [encL (sortSet (unionIn G S x r)), Val.vtx r]) rfl h4
                      (Eval.letA (w := encL (sortSet (unionIn G S x r ∩ nbhd G r))) rfl
                        (Eval.letC (vals := [encL (sortSet (unionIn G S x r)),
                            encL (sortSet (unionIn G S x r ∩ nbhd G r)), encL ord]) rfl h5
                          (Eval.letA (w := Val.nil) rfl
                            (Eval.ifT rfl
                              (Eval.letA (w := encL [x]) rfl
                                (Eval.letC (vals := [encL (sortSet S), encL [x]]) rfl h6
                                  (Eval.letA
                                    (w := Val.cons (encL (sortSet (S.erase x))) Val.nil) rfl
                                    (Eval.ret rfl))))))))))))))), ?_,
        Or.inr ⟨x, r, x, ord, pair, run, Or.inl ⟨yes, rfl⟩,
          Step.deleteFirst pair run yes, rfl⟩⟩
      have := finish x c6 b6
      omega
    | false =>
      have no : ¬ tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r) :=
        fun h => absurd (hb.mpr h) (by simp)
      obtain ⟨c6, h6, b6⟩ := keepNot_spec (Fintype.card V) (oracleOf G) [r] (sortSet S)
      rw [filter_erase] at h6
      refine ⟨_, _, Eval.letC (vals := [encL (sortSet S)]) rfl h1
        (Eval.caseCons (a := Val.pair (Val.vtx x) (Val.vtx r)) (b := Val.nil) rfl
          (Eval.letA (w := Val.vtx x) rfl
            (Eval.letA (w := Val.vtx r) rfl
              (Eval.letC (vals := [encL (sortSet S), Val.vtx x, Val.vtx r]) rfl h2
                (Eval.letC (vals := [encL (sortSet (unionIn G S x r))]) rfl h3
                  (Eval.caseCons (a := encL ord) (b := Val.nil) rfl
                    (Eval.letC (vals := [encL (sortSet (unionIn G S x r)), Val.vtx r]) rfl h4
                      (Eval.letA (w := encL (sortSet (unionIn G S x r ∩ nbhd G r))) rfl
                        (Eval.letC (vals := [encL (sortSet (unionIn G S x r)),
                            encL (sortSet (unionIn G S x r ∩ nbhd G r)), encL ord]) rfl h5
                          (Eval.letA (w := Val.nil) rfl
                            (Eval.ifF rfl
                              (Eval.letA (w := encL [r]) rfl
                                (Eval.letC (vals := [encL (sortSet S), encL [r]]) rfl h6
                                  (Eval.letA
                                    (w := Val.cons (encL (sortSet (S.erase r))) Val.nil) rfl
                                    (Eval.ret rfl))))))))))))))), ?_,
        Or.inr ⟨x, r, r, ord, pair, run, Or.inr ⟨no, rfl⟩,
          Step.deleteSecond pair run no, rfl⟩⟩
      have := finish r c6 b6
      omega

end Graph

end EHFPaper.Lang
