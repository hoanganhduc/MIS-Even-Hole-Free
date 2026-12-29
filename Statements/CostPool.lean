import Statements.CostUnion
import Mathlib.Tactic.GCongr

/-!
# Operation count of sec:time: the family of cliques (paper.tex 925-935, 1776-1790)

Functions 11-19 of the program. `fam_spec`: function 19 returns the list `famL o J` in at most
`124 (|J|+1)^6` steps; `poolStep_spec` with `poolB_le`: processing one vertex takes at most
`120 (m+1)^5` steps when at most `m` vertices have been processed. `famL_len`: the family has
at most `1 + s(s+1)/2` members after `s` vertices. `famL_rep`: the list is a listing without
repetition of `EHFPaper.cliqueFamilyOfList`. All statements hold on every graph.
-/

namespace EHFPaper.Lang

open EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## The list functions computed by the program -/

/-- Is `v` adjacent to every member of the list? -/
def allAdjQ {ι : Type} (o : Oracle ι) (v : ι) : List ι → Bool
  | [] => true
  | a :: t => o.adj v a && allAdjQ o v t

/-- Rule (1) of paper.tex 930 on one member of the family. -/
def growQ {ι : Type} (o : Oracle ι) (v : ι) (C : List ι) : List ι :=
  bif allAdjQ o v C then v :: C else C

/-- Adjacent to both `v` and `u`. -/
def commonQ {ι : Type} (o : Oracle ι) (v u a : ι) : Bool := o.adj v a && o.adj u a

/-- Rule (2) of paper.tex 931-932 for the vertices `u` of a list. -/
def seedsL {ι : Type} (o : Oracle ι) (v : ι) (ys : List ι) : List ι → List (List ι)
  | [] => []
  | u :: t =>
    bif o.adj v u then seedsL o v ys t
    else (v :: ys.filter (commonQ o v u)) :: seedsL o v ys t

/-- Equality of two lists by comparisons of their members. -/
def eqQ {ι : Type} (o : Oracle ι) : List ι → List ι → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: s, b :: t => isEq (o.cmp a b) && eqQ o s t

/-- Occurrence of a list in a family. -/
def memLQ {ι : Type} (o : Oracle ι) (l : List ι) : List (List ι) → Bool
  | [] => false
  | C :: t => eqQ o l C || memLQ o l t

/-- Rule (3) of paper.tex 933 for one set: put it in front unless it occurs already. -/
def insQ {ι : Type} (o : Oracle ι) (acc : List (List ι)) (l : List ι) : List (List ι) :=
  bif memLQ o l acc then acc else l :: acc

/-- Processing the vertex `v` after the vertices `ys` with the family `F`. -/
def stepL {ι : Type} (o : Oracle ι) (v : ι) (ys : List ι) (F : List (List ι)) :
    List (List ι) :=
  (seedsL o v ys ys).foldl (insQ o) ((F.map (growQ o v)).foldl (insQ o) [[]])

/-- The family of paper.tex 925-935 as a list, the last member of the input processed first. -/
def famL {ι : Type} (o : Oracle ι) : List ι → List (List ι)
  | [] => [[]]
  | v :: ys => stepL o v ys (famL o ys)

/-- The bound for processing one vertex when at most `m` vertices have been processed. -/
def poolB (m : ℕ) : ℕ :=
  (m + 1) ^ 2 * (5 * m + 12) + m * (8 * m + 10) +
    ((m + 1) ^ 2 + m) * (((m + 1) ^ 2 + m + 1) * (6 * (m + 1) + 9) + 9) + 20

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-! ## Evaluation of functions 11-19 on an arbitrary oracle -/

/-- Function 11, in at most `5 |C| + 3` steps. -/
theorem allAdj_spec (v : ι) : ∀ (C : List ι), ∃ c,
    Eval n o prog (argsEnv [Val.vtx v, encL C]) allAdjBody (Val.bool (allAdjQ o v C)) c ∧
      c ≤ 5 * C.length + 3
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl)), by simp⟩
  | a :: t => by
    obtain ⟨c1, h1, b1⟩ := allAdj_spec v t
    cases ha : o.adj v a with
    | true =>
      have e : allAdjQ o v (a :: t) = allAdjQ o v t := by simp [allAdjQ, ha]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letA (w := Val.bool (o.adj v a)) rfl
          (Eval.ifT (congrArg Val.bool ha)
            (Eval.letC (vals := [Val.vtx v, encL t]) rfl h1 (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : allAdjQ o v (a :: t) = false := by simp [allAdjQ, ha]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letA (w := Val.bool (o.adj v a)) rfl
          (Eval.ifF (congrArg Val.bool ha) (Eval.ret (congrArg Val.bool ha)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 12, in at most `|F| (5 k + 12) + 2` steps when every member has at most `k`
vertices. -/
theorem growAll_spec (v : ι) (k : ℕ) : ∀ (F : List (List ι)), (∀ C ∈ F, C.length ≤ k) → ∃ c,
    Eval n o prog (argsEnv [Val.vtx v, encLL F]) growAllBody (encLL (F.map (growQ o v))) c ∧
      c ≤ F.length * (5 * k + 12) + 2
  | [], _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | C :: t, hF => by
    obtain ⟨c1, h1, b1⟩ := growAll_spec v k t (fun D hD => hF D (List.mem_cons_of_mem _ hD))
    obtain ⟨ca, ha, ba⟩ := allAdj_spec n o v C
    have hk : C.length ≤ k := hF C List.mem_cons_self
    have ar : (t.length + 1) * (5 * k + 12) = t.length * (5 * k + 12) + (5 * k + 12) := by ring
    cases hall : allAdjQ o v C with
    | true =>
      have e : growQ o v C = v :: C := by simp [growQ, hall]
      rw [List.map_cons, e]
      rw [hall] at ha
      refine ⟨_, Eval.caseCons (a := encL C) (b := encLL t) rfl
        (Eval.letC (vals := [Val.vtx v, encLL t]) rfl h1
          (Eval.letC (vals := [Val.vtx v, encL C]) rfl ha
            (Eval.ifT rfl
              (Eval.letA (w := encL (v :: C)) rfl
                (Eval.letA (w := encLL ((v :: C) :: t.map (growQ o v))) rfl
                  (Eval.ret rfl)))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : growQ o v C = C := by simp [growQ, hall]
      rw [List.map_cons, e]
      rw [hall] at ha
      refine ⟨_, Eval.caseCons (a := encL C) (b := encLL t) rfl
        (Eval.letC (vals := [Val.vtx v, encLL t]) rfl h1
          (Eval.letC (vals := [Val.vtx v, encL C]) rfl ha
            (Eval.ifF rfl
              (Eval.letA (w := encLL (C :: t.map (growQ o v))) rfl (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 13, in at most `8 |ys| + 2` steps. -/
theorem common_spec (v u : ι) : ∀ (ys : List ι), ∃ c,
    Eval n o prog (argsEnv [Val.vtx v, Val.vtx u, encL ys]) commonBody
      (encL (ys.filter (commonQ o v u))) c ∧ c ≤ 8 * ys.length + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | a :: t => by
    obtain ⟨c1, h1, b1⟩ := common_spec v u t
    cases hv : o.adj v a with
    | true =>
      cases hu : o.adj u a with
      | true =>
        have e : (a :: t).filter (commonQ o v u) = a :: t.filter (commonQ o v u) :=
          List.filter_cons_of_pos (by simp [commonQ, hv, hu])
        rw [e]
        refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
          (Eval.letC (vals := [Val.vtx v, Val.vtx u, encL t]) rfl h1
            (Eval.letA (w := Val.bool (o.adj v a)) rfl
              (Eval.ifT (congrArg Val.bool hv)
                (Eval.letA (w := Val.bool (o.adj u a)) rfl
                  (Eval.ifT (congrArg Val.bool hu)
                    (Eval.letA (w := encL (a :: t.filter (commonQ o v u))) rfl
                      (Eval.ret rfl))))))), ?_⟩
        simp only [List.length_cons]
        omega
      | false =>
        have e : (a :: t).filter (commonQ o v u) = t.filter (commonQ o v u) :=
          List.filter_cons_of_neg (by simp [commonQ, hv, hu])
        rw [e]
        refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
          (Eval.letC (vals := [Val.vtx v, Val.vtx u, encL t]) rfl h1
            (Eval.letA (w := Val.bool (o.adj v a)) rfl
              (Eval.ifT (congrArg Val.bool hv)
                (Eval.letA (w := Val.bool (o.adj u a)) rfl
                  (Eval.ifF (congrArg Val.bool hu) (Eval.ret rfl)))))), ?_⟩
        simp only [List.length_cons]
        omega
    | false =>
      have e : (a :: t).filter (commonQ o v u) = t.filter (commonQ o v u) :=
        List.filter_cons_of_neg (by simp [commonQ, hv])
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letC (vals := [Val.vtx v, Val.vtx u, encL t]) rfl h1
          (Eval.letA (w := Val.bool (o.adj v a)) rfl
            (Eval.ifF (congrArg Val.bool hv) (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 14, in at most `|us| (8 |ys| + 10) + 2` steps. -/
theorem seeds_spec (v : ι) (ys : List ι) : ∀ (us : List ι), ∃ c,
    Eval n o prog (argsEnv [Val.vtx v, encL us, encL ys]) seedsBody
      (encLL (seedsL o v ys us)) c ∧ c ≤ us.length * (8 * ys.length + 10) + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | u :: t => by
    obtain ⟨c1, h1, b1⟩ := seeds_spec v ys t
    have ar : (t.length + 1) * (8 * ys.length + 10) =
        t.length * (8 * ys.length + 10) + (8 * ys.length + 10) := by ring
    cases ha : o.adj v u with
    | true =>
      have e : seedsL o v ys (u :: t) = seedsL o v ys t := by simp [seedsL, ha]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
        (Eval.letC (vals := [Val.vtx v, encL t, encL ys]) rfl h1
          (Eval.letA (w := Val.bool (o.adj v u)) rfl
            (Eval.ifT (congrArg Val.bool ha) (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : seedsL o v ys (u :: t) =
          (v :: ys.filter (commonQ o v u)) :: seedsL o v ys t := by simp [seedsL, ha]
      obtain ⟨cc, hc, bc⟩ := common_spec n o v u ys
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
        (Eval.letC (vals := [Val.vtx v, encL t, encL ys]) rfl h1
          (Eval.letA (w := Val.bool (o.adj v u)) rfl
            (Eval.ifF (congrArg Val.bool ha)
              (Eval.letC (vals := [Val.vtx v, Val.vtx u, encL ys]) rfl hc
                (Eval.letA (w := encL (v :: ys.filter (commonQ o v u))) rfl
                  (Eval.letA (w := encLL ((v :: ys.filter (commonQ o v u)) :: seedsL o v ys t))
                    rfl (Eval.ret rfl))))))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 15, in at most `6 |xs| + 4` steps. -/
theorem eqList_spec : ∀ (xs ys : List ι), ∃ c,
    Eval n o prog (argsEnv [encL xs, encL ys]) eqListBody (Val.bool (eqQ o xs ys)) c ∧
      c ≤ 6 * xs.length + 4
  | [], [] => ⟨_, Eval.caseNil rfl (Eval.caseNil rfl
      (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl))), by simp⟩
  | [], y :: t => ⟨_, Eval.caseNil rfl (Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
      (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl))), by simp⟩
  | a :: s, [] => ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL s) rfl (Eval.caseNil rfl
      (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl))), by simp⟩
  | a :: s, y :: t => by
    obtain ⟨c1, h1, b1⟩ := eqList_spec s t
    cases he : isEq (o.cmp a y) with
    | true =>
      have e : eqQ o (a :: s) (y :: t) = eqQ o s t := by simp [eqQ, he]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL s) rfl
        (Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
          (Eval.letA (w := Val.bool (isEq (o.cmp a y))) rfl
            (Eval.ifT (congrArg Val.bool he)
              (Eval.letC (vals := [encL s, encL t]) rfl h1 (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : eqQ o (a :: s) (y :: t) = false := by simp [eqQ, he]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL s) rfl
        (Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
          (Eval.letA (w := Val.bool (isEq (o.cmp a y))) rfl
            (Eval.ifF (congrArg Val.bool he) (Eval.ret (congrArg Val.bool he))))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 16, in at most `|F| (6 |l| + 9) + 3` steps. -/
theorem memList_spec (l : List ι) : ∀ (F : List (List ι)), ∃ c,
    Eval n o prog (argsEnv [encL l, encLL F]) memListBody (Val.bool (memLQ o l F)) c ∧
      c ≤ F.length * (6 * l.length + 9) + 3
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)), by simp⟩
  | C :: t => by
    obtain ⟨c1, h1, b1⟩ := memList_spec l t
    obtain ⟨ce, heq, be⟩ := eqList_spec n o l C
    have ar : (t.length + 1) * (6 * l.length + 9) =
        t.length * (6 * l.length + 9) + (6 * l.length + 9) := by ring
    cases he : eqQ o l C with
    | true =>
      have e : memLQ o l (C :: t) = true := by simp [memLQ, he]
      rw [e]
      rw [he] at heq
      refine ⟨_, Eval.caseCons (a := encL C) (b := encLL t) rfl
        (Eval.letC (vals := [encL l, encL C]) rfl heq (Eval.ifT rfl (Eval.ret rfl))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : memLQ o l (C :: t) = memLQ o l t := by simp [memLQ, he]
      rw [e]
      rw [he] at heq
      refine ⟨_, Eval.caseCons (a := encL C) (b := encLL t) rfl
        (Eval.letC (vals := [encL l, encL C]) rfl heq
          (Eval.ifF rfl (Eval.letC (vals := [encL l, encLL t]) rfl h1 (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 17, in at most `|cands| (M (6 k + 9) + 9) + 2` steps when the candidates have at
most `k` vertices each and the two lists have at most `M` members together. -/
theorem insertAll_spec (k M : ℕ) : ∀ (cands acc : List (List ι)),
    (∀ l ∈ cands, l.length ≤ k) → acc.length + cands.length ≤ M → ∃ c,
      Eval n o prog (argsEnv [encLL cands, encLL acc]) insertAllBody
        (encLL (cands.foldl (insQ o) acc)) c ∧
      c ≤ cands.length * (M * (6 * k + 9) + 9) + 2
  | [], acc, _, _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | l :: t, acc, hk, hM => by
    obtain ⟨cm, hmem, bm⟩ := memList_spec n o l acc
    have hl : l.length ≤ k := hk l List.mem_cons_self
    simp only [List.length_cons] at hM
    have hmul : acc.length * (6 * l.length + 9) ≤ M * (6 * k + 9) :=
      Nat.mul_le_mul (by omega) (by omega)
    have ar : (t.length + 1) * (M * (6 * k + 9) + 9) =
        t.length * (M * (6 * k + 9) + 9) + (M * (6 * k + 9) + 9) := by ring
    cases hm : memLQ o l acc with
    | true =>
      have e : insQ o acc l = acc := by simp [insQ, hm]
      obtain ⟨c1, h1, b1⟩ := insertAll_spec k M t acc
        (fun l' h' => hk l' (List.mem_cons_of_mem _ h')) (by omega)
      rw [List.foldl_cons, e]
      rw [hm] at hmem
      refine ⟨_, Eval.caseCons (a := encL l) (b := encLL t) rfl
        (Eval.letC (vals := [encL l, encLL acc]) rfl hmem
          (Eval.ifT rfl (Eval.letC (vals := [encLL t, encLL acc]) rfl h1 (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : insQ o acc l = l :: acc := by simp [insQ, hm]
      obtain ⟨c1, h1, b1⟩ := insertAll_spec k M t (l :: acc)
        (fun l' h' => hk l' (List.mem_cons_of_mem _ h'))
        (by simp only [List.length_cons]; omega)
      rw [List.foldl_cons, e]
      rw [hm] at hmem
      refine ⟨_, Eval.caseCons (a := encL l) (b := encLL t) rfl
        (Eval.letC (vals := [encL l, encLL acc]) rfl hmem
          (Eval.ifF rfl
            (Eval.letA (w := encLL (l :: acc)) rfl
              (Eval.letC (vals := [encLL t, encLL (l :: acc)]) rfl h1 (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega

/-! ## Sizes -/

theorem insQ_length (acc : List (List ι)) (l : List ι) :
    (insQ o acc l).length ≤ acc.length + 1 := by
  unfold insQ
  cases memLQ o l acc <;> simp

theorem foldl_ins_length : ∀ (cands acc : List (List ι)),
    (cands.foldl (insQ o) acc).length ≤ acc.length + cands.length
  | [], acc => by simp
  | l :: t, acc => by
    have ih := foldl_ins_length t (insQ o acc l)
    have h1 := insQ_length o acc l
    rw [List.foldl_cons]
    simp only [List.length_cons]
    omega

/-- A member of the list after insertions was there before or is one of the candidates. -/
theorem foldl_ins_sub : ∀ (cands acc : List (List ι)) (l : List ι),
    l ∈ cands.foldl (insQ o) acc → l ∈ acc ∨ l ∈ cands
  | [], acc, l, h => Or.inl h
  | c :: t, acc, l, h => by
    rw [List.foldl_cons] at h
    rcases foldl_ins_sub t (insQ o acc c) l h with h1 | h1
    · unfold insQ at h1
      cases hm : memLQ o c acc with
      | true =>
        rw [hm] at h1
        exact Or.inl h1
      | false =>
        rw [hm] at h1
        rcases List.mem_cons.mp h1 with h2 | h2
        · exact Or.inr (by rw [h2]; exact List.mem_cons_self)
        · exact Or.inl h2
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem seedsL_length (v : ι) (ys : List ι) : ∀ (us : List ι),
    (seedsL o v ys us).length ≤ us.length
  | [] => by simp [seedsL]
  | u :: t => by
    have ih := seedsL_length v ys t
    cases ha : o.adj v u <;> simp [seedsL, ha] <;> omega

theorem seedsL_mem_len (v : ι) (ys : List ι) : ∀ (us : List ι) (l : List ι),
    l ∈ seedsL o v ys us → l.length ≤ ys.length + 1
  | [], l, h => by simp [seedsL] at h
  | u :: t, l, h => by
    cases ha : o.adj v u with
    | true =>
      have e : seedsL o v ys (u :: t) = seedsL o v ys t := by simp [seedsL, ha]
      rw [e] at h
      exact seedsL_mem_len v ys t l h
    | false =>
      have e : seedsL o v ys (u :: t) =
          (v :: ys.filter (commonQ o v u)) :: seedsL o v ys t := by simp [seedsL, ha]
      rw [e] at h
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]
        have j := List.length_filter_le (commonQ o v u) ys
        simp only [List.length_cons]
        omega
      · exact seedsL_mem_len v ys t l h1

theorem growQ_length (v : ι) (C : List ι) : (growQ o v C).length ≤ C.length + 1 := by
  unfold growQ
  cases allAdjQ o v C <;> simp

/-- Processing one vertex adds at most `|ys| + 1` members (paper.tex 1467). -/
theorem stepL_length (v : ι) (ys : List ι) (F : List (List ι)) :
    (stepL o v ys F).length ≤ F.length + ys.length + 1 := by
  have h1 := foldl_ins_length o (F.map (growQ o v)) [[]]
  have h2 := foldl_ins_length o (seedsL o v ys ys) ((F.map (growQ o v)).foldl (insQ o) [[]])
  have h3 := seedsL_length o v ys ys
  rw [List.length_map] at h1
  simp only [List.length_cons, List.length_nil] at h1
  unfold stepL
  omega

/-- lem:pool (paper.tex 1456-1457), the count: after `s` vertices the family has at most
`1 + s(s+1)/2` members. -/
theorem famL_len : ∀ (J : List ι), 2 * (famL o J).length ≤ 2 + J.length * (J.length + 1)
  | [] => by simp [famL]
  | v :: ys => by
    have ih := famL_len ys
    have h := stepL_length o v ys (famL o ys)
    have e : (ys.length + 1) * (ys.length + 1 + 1) =
        ys.length * (ys.length + 1) + 2 * (ys.length + 1) := by ring
    show 2 * (stepL o v ys (famL o ys)).length ≤ 2 + (ys.length + 1) * (ys.length + 1 + 1)
    omega

/-- paper.tex 1776: at every stage the family has at most `(s+1)^2` members. -/
theorem famL_len_sq (J : List ι) : (famL o J).length ≤ (J.length + 1) ^ 2 := by
  have h := famL_len o J
  have e : (J.length + 1) ^ 2 = J.length * (J.length + 1) + J.length + 1 := by ring
  omega

/-- Every member of the family has at most as many vertices as have been processed. -/
theorem famL_mem_len : ∀ (J : List ι) (l : List ι), l ∈ famL o J → l.length ≤ J.length
  | [], l, h => by
    have e : l = [] := by simpa [famL] using h
    subst e
    exact Nat.le_refl _
  | v :: ys, l, h => by
    have h' : l ∈ (seedsL o v ys ys).foldl (insQ o)
        (((famL o ys).map (growQ o v)).foldl (insQ o) [[]]) := h
    simp only [List.length_cons]
    rcases foldl_ins_sub o _ _ l h' with h1 | h1
    · rcases foldl_ins_sub o _ _ l h1 with h2 | h2
      · have e : l = [] := by simpa using h2
        rw [e]
        exact Nat.zero_le _
      · obtain ⟨C, hC, e⟩ := List.mem_map.mp h2
        have j := famL_mem_len ys C hC
        have g := growQ_length o v C
        rw [← e]
        omega
    · exact seedsL_mem_len o v ys ys l h1

/-! ## Functions 18 and 19 -/

/-- Function 18 computes `stepL`: processing one vertex, within the stated step bound when
`ys` and every member of `F` have at most `k` vertices. -/
theorem poolStep_spec (v : ι) (ys : List ι) (F : List (List ι)) (k : ℕ)
    (hF : ∀ C ∈ F, C.length ≤ k) (hys : ys.length ≤ k) : ∃ c,
    Eval n o prog (argsEnv [Val.vtx v, encL ys, encLL F]) poolStepBody
      (encLL (stepL o v ys F)) c ∧
      c ≤ F.length * (5 * k + 12) + ys.length * (8 * ys.length + 10) +
        (F.length + ys.length) * ((F.length + ys.length + 1) * (6 * (k + 1) + 9) + 9) + 20 := by
  obtain ⟨cg, hg, bg⟩ := growAll_spec n o v k F hF
  obtain ⟨cs, hs, bs⟩ := seeds_spec n o v ys ys
  obtain ⟨c3, h3, b3⟩ := insertAll_spec n o (k + 1) (F.length + ys.length + 1)
    (F.map (growQ o v)) [[]]
    (fun l hl => by
      obtain ⟨C, hC, e⟩ := List.mem_map.mp hl
      have g := growQ_length o v C
      have j := hF C hC
      rw [← e]
      omega)
    (by rw [List.length_map]; simp only [List.length_cons, List.length_nil]; omega)
  have hlen1 := foldl_ins_length o (F.map (growQ o v)) [[]]
  have hlen2 := seedsL_length o v ys ys
  rw [List.length_map] at hlen1
  simp only [List.length_cons, List.length_nil] at hlen1
  obtain ⟨c4, h4, b4⟩ := insertAll_spec n o (k + 1) (F.length + ys.length + 1)
    (seedsL o v ys ys) ((F.map (growQ o v)).foldl (insQ o) [[]])
    (fun l hl => by
      have j := seedsL_mem_len o v ys ys l hl
      omega)
    (by omega)
  rw [List.length_map] at b3
  have m4 : (seedsL o v ys ys).length * ((F.length + ys.length + 1) * (6 * (k + 1) + 9) + 9) ≤
      ys.length * ((F.length + ys.length + 1) * (6 * (k + 1) + 9) + 9) :=
    Nat.mul_le_mul_right _ hlen2
  have ar : (F.length + ys.length) * ((F.length + ys.length + 1) * (6 * (k + 1) + 9) + 9) =
      F.length * ((F.length + ys.length + 1) * (6 * (k + 1) + 9) + 9) +
        ys.length * ((F.length + ys.length + 1) * (6 * (k + 1) + 9) + 9) := by ring
  refine ⟨_, Eval.letC (vals := [Val.vtx v, encLL F]) rfl hg
    (Eval.letC (vals := [Val.vtx v, encL ys, encL ys]) rfl hs
      (Eval.letA (w := Val.nil) rfl
        (Eval.letA (w := encLL [[]]) rfl
          (Eval.letC (vals := [encLL (F.map (growQ o v)), encLL [[]]]) rfl h3
            (Eval.letC (vals := [encLL (seedsL o v ys ys),
                encLL ((F.map (growQ o v)).foldl (insQ o) [[]])]) rfl h4 (Eval.ret rfl)))))), ?_⟩
  omega

theorem poolB_mono {a b : ℕ} (h : a ≤ b) : poolB a ≤ poolB b := by
  unfold poolB
  gcongr

/-- The bound of `poolStep_spec` is at most `poolB m` when the family has at most `(m+1)^2`
members and at most `m` vertices have been processed. -/
theorem poolStep_bound (f y k m : ℕ) (hf : f ≤ (m + 1) ^ 2) (hy : y ≤ m) (hk : k ≤ m) :
    f * (5 * k + 12) + y * (8 * y + 10) +
      (f + y) * ((f + y + 1) * (6 * (k + 1) + 9) + 9) + 20 ≤ poolB m := by
  unfold poolB
  gcongr

/-- paper.tex 1781-1785: processing one vertex takes O(n^5) steps: `poolB m ≤ 120 (m+1)^5`. -/
theorem poolB_le (m : ℕ) : poolB m ≤ 120 * (m + 1) ^ 5 := by
  have sq : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
  have h1 : 5 * m + 12 ≤ 12 * (m + 1) := by omega
  have h2 : m ≤ m + 1 := by omega
  have h3 : 8 * m + 10 ≤ 10 * (m + 1) := by omega
  have h4 : (m + 1) ^ 2 + m ≤ 2 * (m + 1) ^ 2 := by omega
  have h5 : (m + 1) ^ 2 + m + 1 ≤ 2 * (m + 1) ^ 2 := by omega
  have h6 : 6 * (m + 1) + 9 ≤ 15 * (m + 1) := by omega
  have step : poolB m ≤ (m + 1) ^ 2 * (12 * (m + 1)) + (m + 1) * (10 * (m + 1)) +
      (2 * (m + 1) ^ 2) * ((2 * (m + 1) ^ 2) * (15 * (m + 1)) + 9) + 20 := by
    unfold poolB
    gcongr
  have e : (m + 1) ^ 2 * (12 * (m + 1)) + (m + 1) * (10 * (m + 1)) +
      (2 * (m + 1) ^ 2) * ((2 * (m + 1) ^ 2) * (15 * (m + 1)) + 9) + 20 =
      60 * (m + 1) ^ 5 + 12 * (m + 1) ^ 3 + 28 * (m + 1) ^ 2 + 20 := by ring
  have p3 : (m + 1) ^ 3 ≤ (m + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p2 : (m + 1) ^ 2 ≤ (m + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p0 : 1 ≤ (m + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  omega

/-- Function 19: the family for the list `J`, in at most `|J| (poolB |J| + 4) + 4` steps. -/
theorem fam_spec : ∀ (J : List ι), ∃ c,
    Eval n o prog (argsEnv [encL J]) famBody (encLL (famL o J)) c ∧
      c ≤ J.length * (poolB J.length + 4) + 4
  | [] => ⟨_, Eval.caseNil rfl
      (Eval.letA (w := Val.nil) rfl (Eval.letA (w := encLL [[]]) rfl (Eval.ret rfl))), by simp⟩
  | v :: ys => by
    obtain ⟨c1, h1, b1⟩ := fam_spec ys
    obtain ⟨c2, h2, b2⟩ := poolStep_spec n o v ys (famL o ys) ys.length
      (famL_mem_len o ys) (Nat.le_refl _)
    have hb := poolStep_bound (famL o ys).length ys.length ys.length ys.length
      (famL_len_sq o ys) (Nat.le_refl _) (Nat.le_refl _)
    have hm := poolB_mono (Nat.le_add_right ys.length 1)
    have m1 : ys.length * (poolB ys.length + 4) ≤ ys.length * (poolB (ys.length + 1) + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have ar : (ys.length + 1) * (poolB (ys.length + 1) + 4) =
        ys.length * (poolB (ys.length + 1) + 4) + (poolB (ys.length + 1) + 4) := by ring
    refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL ys) rfl
      (Eval.letC (vals := [encL ys]) rfl h1
        (Eval.letC (vals := [Val.vtx v, encL ys, encLL (famL o ys)]) rfl h2
          (Eval.ret rfl))), ?_⟩
    simp only [List.length_cons]
    omega

/-- paper.tex 1790: constructing the family takes O(n^6) steps. -/
theorem fam_cost_le (m c : ℕ) (h : c ≤ m * (poolB m + 4) + 4) : c ≤ 124 * (m + 1) ^ 6 := by
  have hp := poolB_le m
  have p0 : 1 ≤ (m + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have m1 : m * (poolB m + 4) ≤ m * (124 * (m + 1) ^ 5) := Nat.mul_le_mul_left _ (by omega)
  have e1 : (m + 1) ^ 6 = m * (m + 1) ^ 5 + (m + 1) ^ 5 := by ring
  have e2 : m * (124 * (m + 1) ^ 5) = 124 * (m * (m + 1) ^ 5) := by ring
  omega

end Generic

/-! ## The list is the family of the paper -/

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem eqQ_oracle : ∀ (xs ys : List V), eqQ (oracleOf G) xs ys = decide (xs = ys)
  | [], [] => by simp [eqQ]
  | [], _ :: _ => by simp [eqQ]
  | _ :: _, [] => by simp [eqQ]
  | a :: s, b :: t => by simp [eqQ, oracleOf_isEq, eqQ_oracle s t]

theorem memLQ_oracle (l : List V) : ∀ (F : List (List V)),
    memLQ (oracleOf G) l F = decide (l ∈ F)
  | [] => by simp [memLQ]
  | C :: t => by simp [memLQ, eqQ_oracle, memLQ_oracle l t]

theorem insQ_oracle (acc : List (List V)) (l : List V) :
    insQ (oracleOf G) acc l = if l ∈ acc then acc else l :: acc := by
  unfold insQ
  rw [memLQ_oracle]
  by_cases h : l ∈ acc <;> simp [h]

theorem ins_mem : ∀ (cands acc : List (List V)) (l : List V),
    l ∈ cands.foldl (insQ (oracleOf G)) acc ↔ l ∈ acc ∨ l ∈ cands
  | [], acc, l => by simp
  | c :: t, acc, l => by
    rw [List.foldl_cons, ins_mem t, insQ_oracle]
    by_cases h : c ∈ acc
    · rw [if_pos h, List.mem_cons]
      have k : l = c → l ∈ acc := fun e => by rw [e]; exact h
      tauto
    · rw [if_neg h, List.mem_cons, List.mem_cons]
      tauto

theorem ins_nodup : ∀ (cands acc : List (List V)), acc.Nodup →
    (cands.foldl (insQ (oracleOf G)) acc).Nodup
  | [], _, h => h
  | c :: t, acc, h => by
    rw [List.foldl_cons, insQ_oracle]
    by_cases hc : c ∈ acc
    · rw [if_pos hc]
      exact ins_nodup t acc h
    · rw [if_neg hc]
      exact ins_nodup t (c :: acc) (List.nodup_cons.mpr ⟨hc, h⟩)

theorem allAdjQ_oracle (v : V) : ∀ (C : List V),
    allAdjQ (oracleOf G) v C = true ↔ ∀ x ∈ C, G.Adj v x
  | [] => by simp [allAdjQ]
  | a :: t => by simp [allAdjQ, oracleOf_adj, allAdjQ_oracle v t]

theorem grow_toFinset (v : V) (C : List V) :
    (growQ (oracleOf G) v C).toFinset = poolGrow G v C.toFinset := by
  unfold growQ poolGrow
  by_cases h : ∀ x ∈ C, G.Adj v x
  · have ha : allAdjQ (oracleOf G) v C = true := (allAdjQ_oracle G v C).mpr h
    have h' : ∀ x ∈ C.toFinset, G.Adj v x := fun x hx => h x (List.mem_toFinset.mp hx)
    rw [ha, if_pos h']
    exact List.toFinset_cons
  · have ha : allAdjQ (oracleOf G) v C = false :=
      Bool.eq_false_iff.mpr (fun k => h ((allAdjQ_oracle G v C).mp k))
    have h' : ¬ ∀ x ∈ C.toFinset, G.Adj v x :=
      fun k => h (fun x hx => k x (List.mem_toFinset.mpr hx))
    rw [ha, if_neg h']
    rfl

theorem mem_seedsL (v : V) (ys : List V) : ∀ (us : List V) (l : List V),
    l ∈ seedsL (oracleOf G) v ys us ↔
      ∃ u, u ∈ us ∧ ¬ G.Adj v u ∧ l = v :: ys.filter (commonQ (oracleOf G) v u)
  | [], l => by simp [seedsL]
  | u :: t, l => by
    have ih := mem_seedsL v ys t l
    by_cases h : G.Adj v u
    · have e : seedsL (oracleOf G) v ys (u :: t) = seedsL (oracleOf G) v ys t := by
        simp [seedsL, oracleOf_adj, h]
      rw [e, ih]
      constructor
      · rintro ⟨w, hw, hn, el⟩
        exact ⟨w, List.mem_cons_of_mem _ hw, hn, el⟩
      · rintro ⟨w, hw, hn, el⟩
        rcases List.mem_cons.mp hw with k | k
        · rw [k] at hn
          exact absurd h hn
        · exact ⟨w, k, hn, el⟩
    · have e : seedsL (oracleOf G) v ys (u :: t) =
          (v :: ys.filter (commonQ (oracleOf G) v u)) :: seedsL (oracleOf G) v ys t := by
        simp [seedsL, oracleOf_adj, h]
      rw [e, List.mem_cons, ih]
      constructor
      · rintro (k | ⟨w, hw, hn, el⟩)
        · exact ⟨u, List.mem_cons_self, h, k⟩
        · exact ⟨w, List.mem_cons_of_mem _ hw, hn, el⟩
      · rintro ⟨w, hw, hn, el⟩
        rcases List.mem_cons.mp hw with k | k
        · left
          rw [el, k]
        · right
          exact ⟨w, k, hn, el⟩

theorem seed_toFinset (v u : V) (ys : List V) :
    (v :: ys.filter (commonQ (oracleOf G) v u)).toFinset = poolSeed G ys.toFinset v u := by
  ext x
  simp [poolSeed, commonQ, oracleOf_adj]

/-- A list of lists that lists a family of sets: no repetition, every member a sublist of
`ys`, and the same sets. -/
abbrev FamRep (ls : List (List V)) (ys : List V) (F : Finset (Finset V)) : Prop :=
  ls.Nodup ∧ (∀ l, l ∈ ls → l.Sublist ys) ∧ ∀ X : Finset V, X ∈ F ↔ ∃ l, l ∈ ls ∧ l.toFinset = X

/-- paper.tex 925-935: the list computed by function 19 lists the family
`cliqueFamilyOfList G ys` of `PaperDefs`, on every graph. -/
theorem famL_rep : ∀ (ys : List V), FamRep (famL (oracleOf G) ys) ys (cliqueFamilyOfList G ys)
  | [] => by
    refine ⟨List.nodup_singleton _, fun l hl => ?_, fun X => ?_⟩
    · have e : l = [] := by simpa [famL] using hl
      subst e
      exact List.Sublist.refl _
    · show X ∈ ({∅} : Finset (Finset V)) ↔ ∃ l, l ∈ [([] : List V)] ∧ l.toFinset = X
      constructor
      · intro h
        exact ⟨[], List.mem_cons_self, by rw [Finset.mem_singleton.mp h]; exact List.toFinset_nil⟩
      · rintro ⟨l, hl, e⟩
        have el : l = [] := by simpa using hl
        rw [← e, el]
        simp
  | v :: ys => by
    obtain ⟨nd, sub, mem⟩ := famL_rep ys
    have hmem : ∀ l, l ∈ famL (oracleOf G) (v :: ys) ↔
        l = [] ∨ l ∈ (famL (oracleOf G) ys).map (growQ (oracleOf G) v) ∨
          l ∈ seedsL (oracleOf G) v ys ys := by
      intro l
      show l ∈ (seedsL (oracleOf G) v ys ys).foldl (insQ (oracleOf G))
        (((famL (oracleOf G) ys).map (growQ (oracleOf G) v)).foldl (insQ (oracleOf G)) [[]]) ↔ _
      rw [ins_mem, ins_mem]
      simp only [List.mem_singleton]
      tauto
    refine ⟨?_, ?_, ?_⟩
    · exact ins_nodup G _ _ (ins_nodup G _ _ (List.nodup_singleton _))
    · intro l hl
      rcases (hmem l).mp hl with h | h | h
      · rw [h]
        exact List.nil_sublist _
      · obtain ⟨C, hC, e⟩ := List.mem_map.mp h
        rw [← e]
        unfold growQ
        cases allAdjQ (oracleOf G) v C
        · exact (sub C hC).cons v
        · exact (sub C hC).cons₂ v
      · obtain ⟨u, _, _, e⟩ := (mem_seedsL G v ys ys l).mp h
        rw [e]
        exact List.filter_sublist.cons₂ v
    · intro X
      show X ∈ insert ∅ ((cliqueFamilyOfList G ys).image (poolGrow G v) ∪
        (ys.toFinset.filter (fun u => ¬ G.Adj v u)).image (poolSeed G ys.toFinset v)) ↔ _
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (h | ⟨Y, hY, e⟩ | ⟨u, hu, e⟩)
        · exact ⟨[], (hmem []).mpr (Or.inl rfl), by rw [h]; exact List.toFinset_nil⟩
        · obtain ⟨C, hC, eC⟩ := (mem Y).mp hY
          exact ⟨growQ (oracleOf G) v C,
            (hmem _).mpr (Or.inr (Or.inl (List.mem_map.mpr ⟨C, hC, rfl⟩))),
            by rw [grow_toFinset, eC, e]⟩
        · obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
          exact ⟨v :: ys.filter (commonQ (oracleOf G) v u),
            (hmem _).mpr (Or.inr (Or.inr ((mem_seedsL G v ys ys _).mpr
              ⟨u, List.mem_toFinset.mp hu1, hu2, rfl⟩))),
            by rw [seed_toFinset, e]⟩
      · rintro ⟨l, hl, e⟩
        rcases (hmem l).mp hl with h | h | h
        · left
          rw [← e, h]
          exact List.toFinset_nil
        · right
          left
          obtain ⟨C, hC, eC⟩ := List.mem_map.mp h
          exact ⟨C.toFinset, (mem _).mpr ⟨C, hC, rfl⟩, by rw [← e, ← eC, grow_toFinset]⟩
        · right
          right
          obtain ⟨u, hu, hn, el⟩ := (mem_seedsL G v ys ys l).mp h
          exact ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, hn⟩,
            by rw [← e, el, seed_toFinset]⟩

/-- paper.tex 935: on the vertex set `J` listed in the fixed order, the list computed by
function 19 lists the family `𝒞(J)` (`EHFPaper.cliqueFamily`). -/
theorem fam_family (J : Finset V) :
    FamRep (famL (oracleOf G) (sortSet J)) (sortSet J) (cliqueFamily G J) :=
  famL_rep G (sortSet J)

/-- paper.tex 1790 with the constant: on the vertex set `J` listed in the fixed order,
function 19 returns the listing of `𝒞(J)` in at most `124 (|J|+1)^6` steps, on every graph. -/
theorem fam_set_spec (n : ℕ) (J : Finset V) : ∃ c,
    Eval n (oracleOf G) prog (argsEnv [encL (sortSet J)]) famBody
      (encLL (famL (oracleOf G) (sortSet J))) c ∧ c ≤ 124 * (J.card + 1) ^ 6 := by
  obtain ⟨c, h, b⟩ := fam_spec n (oracleOf G) (sortSet J)
  have hlen : (sortSet J).length = J.card := Finset.length_sort (· ≤ ·)
  rw [hlen] at b
  exact ⟨c, h, fam_cost_le J.card c b⟩

end Graph

end EHFPaper.Lang
