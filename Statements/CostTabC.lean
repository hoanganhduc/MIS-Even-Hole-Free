import Statements.CostTabB
import Statements.PaperAlgoFacts

/-!
# Operation count of sec:time: the tables of Sec. 3.3, the bound (paper.tex 1844-1910)

`tables_run`: in every program that contains the table functions (`HasTables`), for every
graph, every vertex set `U`, every list `ord` of its vertices without repetition and every bound
`M` on the sizes of the families `P_v`, function 290 returns the answer `tableAnswer` in at most
`tabBound n M` steps, `n = |V(G)|`.

`tabBound_le`: `tabBound n M ≤ 1000 n^2 M^2` when `1 ≤ n < M`.

`tablePasses_width`: under the width invariant `α(B_v) ≤ L` for every vertex `v` of `U` (the
conclusion of thm:order), the bound is `1000 n^2 (n+1)^(2L)` for `n ≥ 1`.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- The bound for function 290 on a graph with `n` vertices when every family has at most `M`
sets: the forest, the roots, the families of the roots, the first pass, the second pass, the
test at the roots. -/
def tabBound (n M : ℕ) : ℕ :=
  n * (nodeCost n + 5) + 41 * (n + 1) ^ 2 + 7 * n + n * (6 * (2 * n) + 13) + n * nodeKC n M +
    n * (6 * (2 * n) + 15 + M * (10 * n + 46)) + n * (2 * (M * sumC n M)) +
    n * (6 * n + 12 * M + 16) + 20

theorem tabBound_le (n M : ℕ) (h1 : 1 ≤ n) (hM : n + 1 ≤ M) :
    tabBound n M ≤ 1000 * n ^ 2 * M ^ 2 := by
  have hnM : n ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have a1 : n * n ≤ n * M := Nat.mul_le_mul_left n hnM
  have a2 : n * 1 ≤ n * M := Nat.mul_le_mul_left n hM1
  have a3 : 1 * M ≤ n * M := Nat.mul_le_mul_right M h1
  have a4 : 1 * 1 ≤ n * M := Nat.mul_le_mul h1 hM1
  have b1 : 1 * (n * M) ≤ M * (n * M) := Nat.mul_le_mul_right _ hM1
  have x1 : 1 * (M * (n * M)) ≤ n * (M * (n * M)) := Nat.mul_le_mul_right _ h1
  have a5 : n * 2 ≤ n * M := Nat.mul_le_mul_left n (by omega)
  have p1 : pjC n ≤ 19 * (n * M) := by
    unfold pjC
    omega
  have p2 : insC n M ≤ 22 * (n * M) := by
    have e : insC n M = 6 * (n * M) + 9 * M + 7 := by
      unfold insC
      ring
    omega
  have p3 : kidC n M ≤ 102 * (n * M) := by
    have e : kidC n M = 2 * pjC n + 2 * insC n M + 5 * n + 15 := rfl
    omega
  have p4 : nodeKC n M ≤ 122 * (M * (n * M)) := by
    have e : nodeKC n M = 6 * n + M * kidC n M + 14 := rfl
    have m : M * kidC n M ≤ M * (102 * (n * M)) := Nat.mul_le_mul_left M p3
    have e2 : M * (102 * (n * M)) = 102 * (M * (n * M)) := by ring
    omega
  have p5 : lkC n M ≤ 20 * (n * M) := by
    have e : lkC n M = 6 * (n * M) + 12 * M + 2 := by
      unfold lkC
      ring
    omega
  have p6 : sumC n M ≤ 75 * (n * M) := by
    have e : sumC n M = 12 * n + pjC n + lkC n M + 24 := rfl
    omega
  have p7 : M * sumC n M ≤ 75 * (M * (n * M)) := by
    have m : M * sumC n M ≤ M * (75 * (n * M)) := Nat.mul_le_mul_left M p6
    have e2 : M * (75 * (n * M)) = 75 * (M * (n * M)) := by ring
    omega
  have p8 : nodeCost n ≤ 300 * (n * M) := by
    have e : nodeCost n = 75 * (n * n) + 150 * n + 75 := by
      unfold nodeCost
      ring
    omega
  have t1 : n * (nodeCost n + 5) ≤ 305 * (n * (M * (n * M))) := by
    have m : n * (nodeCost n + 5) ≤ n * (305 * (M * (n * M))) :=
      Nat.mul_le_mul_left n (by omega)
    have e2 : n * (305 * (M * (n * M))) = 305 * (n * (M * (n * M))) := by ring
    omega
  have t2 : 41 * (n + 1) ^ 2 ≤ 164 * (n * (M * (n * M))) := by
    have e : 41 * (n + 1) ^ 2 = 41 * (n * n) + 82 * n + 41 := by ring
    omega
  have t4 : n * (6 * (2 * n) + 13) ≤ 25 * (n * (M * (n * M))) := by
    have e : n * (6 * (2 * n) + 13) = 12 * (n * n) + 13 * n := by ring
    omega
  have t5 : n * nodeKC n M ≤ 122 * (n * (M * (n * M))) := by
    have m : n * nodeKC n M ≤ n * (122 * (M * (n * M))) := Nat.mul_le_mul_left n p4
    have e2 : n * (122 * (M * (n * M))) = 122 * (n * (M * (n * M))) := by ring
    omega
  have t6 : n * (6 * (2 * n) + 15 + M * (10 * n + 46)) ≤ 83 * (n * (M * (n * M))) := by
    have e : n * (6 * (2 * n) + 15 + M * (10 * n + 46)) =
        12 * (n * n) + 15 * n + 10 * (n * (n * M)) + 46 * (n * M) := by ring
    have m : n * (n * M) ≤ n * (M * (n * M)) := Nat.mul_le_mul_left n (by omega)
    omega
  have t7 : n * (2 * (M * sumC n M)) ≤ 150 * (n * (M * (n * M))) := by
    have m : n * (2 * (M * sumC n M)) ≤ n * (2 * (75 * (M * (n * M)))) :=
      Nat.mul_le_mul_left n (by omega)
    have e2 : n * (2 * (75 * (M * (n * M)))) = 150 * (n * (M * (n * M))) := by ring
    omega
  have t8 : n * (6 * n + 12 * M + 16) ≤ 34 * (n * (M * (n * M))) := by
    have e : n * (6 * n + 12 * M + 16) = 6 * (n * n) + 12 * (n * M) + 16 * n := by ring
    omega
  have fin : 1000 * n ^ 2 * M ^ 2 = 1000 * (n * (M * (n * M))) := by ring
  rw [fin]
  unfold tabBound
  omega

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- paper.tex 1899-1910 in terms of the actual sizes: for every graph, every list `ord` of the
vertices of `U` without repetition and every bound `M` on the sizes of the families `P_v`,
function 290 returns whether `tableAnswer` holds, in at most `tabBound n M` steps. -/
theorem tables_run {P : Prog} (hP : HasTables P) {U : Finset V} {ord : List V}
    (nd : ord.Nodup) (hU : ord.toFinset = U) (A : Finset V) {M : ℕ}
    (hM : ∀ v, v ∈ U → (forbiddenFamily G U ord v).card ≤ M) : ∃ (b : Bool) (k : ℕ),
    Eval (Fintype.card V) (oracleOf G) P
        (argsEnv [encL (sortSet U), encL (sortSet A), encL ord]) tablesBody (Val.bool b) k ∧
      (b = true ↔ tableAnswer G U ord A) ∧ k ≤ tabBound (Fintype.card V) M := by
  obtain ⟨small, fwd, tlen, back, _, _⟩ := tables_math G nd hU A hM
  have ordLen : ord.length ≤ Fintype.card V := List.Nodup.length_le_card nd
  obtain ⟨c, h, bc⟩ := tables_spec (n := Fintype.card V) (o := oracleOf G) hP (Fintype.card V) M
    (2 * Fintype.card V) (sortSet U) (sortSet A) ord (length_sortSet_le U) ordLen
    (length_sortSet_le A) small fwd tlen back
  refine ⟨_, c, h, tables_answer_iff G nd hU A hM, ?_⟩
  have kl := tF_kl_sum G nd hU
  have klE : ((forestL (oracleOf G) (sortSet U) ord).map (fun nd => nd.2.2.length)).sum ≤
      Fintype.card V := kl
  have m1 := Nat.mul_le_mul_right (nodeCost (Fintype.card V) + 5) ordLen
  have m2 := Nat.mul_le_mul_right (6 * (2 * Fintype.card V) + 13) ordLen
  have m3 := Nat.mul_le_mul_right (nodeKC (Fintype.card V) M) klE
  have m4 := Nat.mul_le_mul_right
    (6 * (2 * Fintype.card V) + 15 + M * (10 * Fintype.card V + 46)) ordLen
  have m5 := Nat.mul_le_mul_right (2 * (M * sumC (Fintype.card V) M)) klE
  have m6 := Nat.mul_le_mul_right (6 * Fintype.card V + 12 * M + 16) ordLen
  unfold tabBound
  generalize 41 * (Fintype.card V + 1) ^ 2 = R at *
  omega

/-- paper.tex 1899-1910: under the width invariant `α(B_v) ≤ L` for every vertex of `U` and for
`n ≥ 1`, function 290 (forest, families, both passes and the test at the roots) takes at most
`1000 n^2 (n+1)^(2L)` steps, and the answer is `tableAnswer`. All graphs with such an
ordering. -/
theorem tablePasses_width {P : Prog} (hP : HasTables P) {U : Finset V} {ord : List V}
    (nd : ord.Nodup) (hU : ord.toFinset = U) (A : Finset V)
    (hw : ∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) (h1 : 1 ≤ Fintype.card V) :
    ∃ (b : Bool) (k : ℕ),
      Eval (Fintype.card V) (oracleOf G) P
          (argsEnv [encL (sortSet U), encL (sortSet A), encL ord]) tablesBody (Val.bool b) k ∧
        (b = true ↔ tableAnswer G U ord A) ∧
        k ≤ 1000 * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL) := by
  have hM : ∀ v, v ∈ U →
      (forbiddenFamily G U ord v).card ≤ (Fintype.card V + 1) ^ paperL := by
    intro v hv
    obtain ⟨k1, k2⟩ := keyCountGlobal_holds G U ord v (hw v hv)
    exact k1.trans k2
  obtain ⟨b, k, h, ans, bk⟩ := tables_run G hP nd hU A hM
  refine ⟨b, k, h, ans, bk.trans ?_⟩
  have hL : 1 ≤ paperL := by
    unfold paperL
    omega
  have hpow : Fintype.card V + 1 ≤ (Fintype.card V + 1) ^ paperL := by
    have k := Nat.pow_le_pow_right (Nat.succ_pos (Fintype.card V)) hL
    rw [Nat.pow_one] at k
    exact k
  have e : ((Fintype.card V + 1) ^ paperL) ^ 2 = (Fintype.card V + 1) ^ (2 * paperL) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [← e]
  exact tabBound_le _ _ h1 hpow

end Graph

end EHFPaper.Lang
