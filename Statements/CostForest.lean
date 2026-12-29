import Statements.PaperDefs
import Statements.CostComp
import Statements.CostExt

/-!
# Operation count of sec:time: the forest of Sec. 3.3 (paper.tex 1836)

Functions 200-204 of the program (bodies in `CostProgB`): for every vertex `v` of the ordering,
the set `D_v` and the children of `v`; the roots. The lemmas are proved for every program that
has the bodies of `prog` at the numbers 0-35 and these bodies at the numbers 200-204
(`HasForest`); `prog` is such a program (`prog_hasForest`), and the results `forest_cost`,
`roots_cost` are stated for `prog`.

For `v = v_i` the program searches the graph induced by `v_i, …, v_s` from `v` (function 20),
lists `D_v` in the fixed order, lists `D_v \ {v}` in the order of the ordering, finds its
components (function 21) and takes the start vertex of each search, which is the first vertex
of the component in the ordering.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace EHFPaper.Lang

open EHFExchange EHFMinimumEdge EHFAvoidance

/-- The program has the bodies of `prog` at the numbers 0-35 and the functions of the forest
at the numbers 200-204. -/
structure HasForest (P : Prog) : Prop where
  base : ∀ f, f < 36 → P f = prog f
  last : P 200 = lastBody
  lasts : P 201 = lastsBody
  node : P 202 = nodeBody
  forest : P 203 = forestBody
  roots : P 204 = rootsBody

/-- The program of the algorithm contains the functions of the forest. -/
theorem prog_hasForest : HasForest prog := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The functions on lists -/

/-- The last member of a list, as a list with at most one member. -/
def lastL {ι : Type} : List ι → List ι
  | [] => []
  | [a] => [a]
  | _ :: b :: t => lastL (b :: t)

/-- The last members of the lists of a family. -/
def lastsL {ι : Type} : List (List ι) → List ι
  | [] => []
  | C :: r => lastL C ++ lastsL r

/-- The vertices reached from `v` in the graph induced by `v :: rest`. -/
def reL {ι : Type} (o : Oracle ι) (v : ι) (rest : List ι) : List ι :=
  (searchL o (v :: rest) [v] rest []).1

/-- The members of `rest` reached from `v`. -/
def restDL {ι : Type} (o : Oracle ι) (v : ι) (rest : List ι) : List ι :=
  rest.filter (memQ o (reL o v rest))

/-- The start vertices of the searches for the components of `restDL`. -/
def kidsL {ι : Type} (o : Oracle ι) (v : ι) (rest : List ι) : List ι :=
  lastsL (compsL o (restDL o v rest) (restDL o v rest))

/-- The triple that function 202 computes. -/
def nodeL {ι : Type} (o : Oracle ι) (U : List ι) (v : ι) (rest : List ι) :
    ι × List ι × List ι :=
  (v, U.filter (memQ o (reL o v rest)), kidsL o v rest)

/-- The list that function 203 computes. -/
def forestL {ι : Type} (o : Oracle ι) (U : List ι) : List ι → List (ι × List ι × List ι)
  | [] => []
  | v :: rest => nodeL o U v rest :: forestL o U rest

/-- A triple (vertex, list, list) as a value. -/
def encNode {ι : Type} {n : ℕ} (e : ι × List ι × List ι) : Val ι n :=
  .pair (.vtx e.1) (.pair (encL e.2.1) (encL e.2.2))

/-- A list of triples as a value. -/
def encF {ι : Type} {n : ℕ} : List (ι × List ι × List ι) → Val ι n
  | [] => .nil
  | e :: t => .cons (encNode e) (encF t)

/-- The bound for function 202 on lists with at most `N` members. -/
def nodeCost (N : ℕ) : ℕ := 75 * (N + 1) ^ 2

section Lists

variable {ι : Type}

theorem lastL_cases : ∀ C : List ι, lastL C = [] ∨ ∃ a, lastL C = [a]
  | [] => Or.inl rfl
  | [a] => Or.inr ⟨a, rfl⟩
  | _ :: b :: t => lastL_cases (b :: t)

theorem lastL_snoc (u : ι) : ∀ pre : List ι, lastL (pre ++ [u]) = [u]
  | [] => rfl
  | [_] => rfl
  | _ :: b :: q => lastL_snoc u (b :: q)

theorem lastL_sub : ∀ (C : List ι) (w : ι), w ∈ lastL C → w ∈ C
  | [], _, h => h
  | [_], _, h => h
  | _ :: b :: t, w, h => List.mem_cons_of_mem _ (lastL_sub (b :: t) w h)

theorem mem_lastsL {u : ι} : ∀ {Cs : List (List ι)}, u ∈ lastsL Cs ↔ ∃ C ∈ Cs, u ∈ lastL C
  | [] => by simp [lastsL]
  | C :: r => by
    show u ∈ lastL C ++ lastsL r ↔ _
    rw [List.mem_append, mem_lastsL (Cs := r)]
    simp

variable (o : Oracle ι)

/-- The scanned list only grows at the front. -/
theorem searchL_suffix : ∀ (clock fr un re : List ι),
    ∃ pre, (searchL o clock fr un re).1 = pre ++ re
  | [], _, _, _ => ⟨[], rfl⟩
  | _ :: _, [], _, _ => ⟨[], rfl⟩
  | k :: cl, u :: fr, un, re => by
    obtain ⟨pre, e⟩ := searchL_suffix cl (un.filter (adjQ o u) ++ fr)
      (un.filter (nadjQ o u)) (u :: re)
    refine ⟨pre ++ [u], ?_⟩
    have e' : (searchL o (k :: cl) (u :: fr) un re).1 = pre ++ u :: re := e
    exact e'.trans (by simp)

/-- A scanned vertex comes from one of the three lists. -/
theorem searchL_mem : ∀ (clock fr un re : List ι) (x : ι),
    x ∈ (searchL o clock fr un re).1 → x ∈ fr ∨ x ∈ un ∨ x ∈ re
  | [], _, _, _, _, h => Or.inr (Or.inr h)
  | _ :: _, [], _, _, _, h => Or.inr (Or.inr h)
  | _ :: cl, u :: fr, un, re, x, h => by
    have h' : x ∈ (searchL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u))
        (u :: re)).1 := h
    rcases searchL_mem cl _ _ _ x h' with h1 | h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact Or.inr (Or.inl (List.mem_of_mem_filter h2))
      · exact Or.inl (List.mem_cons_of_mem _ h2)
    · exact Or.inr (Or.inl (List.mem_of_mem_filter h1))
    · rcases List.mem_cons.mp h1 with h2 | h2
      · refine Or.inl ?_
        rw [h2]
        exact List.mem_cons_self
      · exact Or.inr (Or.inr h2)

/-- The vertices not reached form a sublist of the unreached list. -/
theorem searchL_sub : ∀ (clock fr un re : List ι), ((searchL o clock fr un re).2).Sublist un
  | [], _, un, _ => List.Sublist.refl un
  | _ :: _, [], un, _ => List.Sublist.refl un
  | _ :: cl, u :: fr, un, re => by
    have h := searchL_sub cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u)) (u :: re)
    exact h.trans List.filter_sublist

/-- The members of a component list are members of the list. -/
theorem compsL_mem : ∀ (clock rem : List ι) (C : List ι), C ∈ compsL o clock rem →
    ∀ w, w ∈ C → w ∈ rem
  | [], _, _, h => absurd h (by simp [compsL])
  | _ :: _, [], _, h => absurd h (by simp [compsL])
  | _ :: cl, v :: t, C, h => by
    have h' : C ∈ (searchL o (v :: t) [v] t []).1 ::
        compsL o cl (searchL o (v :: t) [v] t []).2 := h
    intro w hw
    rcases List.mem_cons.mp h' with e | h2
    · rw [e] at hw
      rcases searchL_mem o _ _ _ _ w hw with h3 | h3 | h3
      · rw [List.mem_singleton.mp h3]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h3
      · simp at h3
    · exact List.mem_cons_of_mem _
        ((searchL_sub o (v :: t) [v] t []).subset (compsL_mem cl _ C h2 w hw))

/-- The component lists together have at most as many members as the list, and there are at
most as many of them. -/
theorem compsL_size : ∀ (clock rem : List ι),
    ((compsL o clock rem).map List.length).sum ≤ rem.length ∧
      (compsL o clock rem).length ≤ rem.length
  | [], _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | _ :: _, [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _ :: cl, v :: t => by
    obtain ⟨h1, h2, _⟩ := searchL_len o (v :: t) [v] t []
    obtain ⟨i1, i2⟩ := compsL_size cl (searchL o (v :: t) [v] t []).2
    simp only [List.length_cons, List.length_nil] at h1
    constructor
    · show (searchL o (v :: t) [v] t []).1.length +
        ((compsL o cl (searchL o (v :: t) [v] t []).2).map List.length).sum ≤ t.length + 1
      omega
    · show (compsL o cl (searchL o (v :: t) [v] t []).2).length + 1 ≤ t.length + 1
      omega

/-- The start vertices of the searches are pairwise distinct. -/
theorem lasts_comps_nodup : ∀ (clock rem : List ι), rem.Nodup →
    (lastsL (compsL o clock rem)).Nodup
  | [], _, _ => List.nodup_nil
  | _ :: _, [], _ => List.nodup_nil
  | k :: cl, v :: t, nd => by
    obtain ⟨pre, ep⟩ := searchL_suffix o t (t.filter (adjQ o v) ++ []) (t.filter (nadjQ o v)) [v]
    have e1 : (searchL o (v :: t) [v] t []).1 = pre ++ [v] := ep
    have sub := searchL_sub o (v :: t) [v] t []
    have step : lastsL (compsL o (k :: cl) (v :: t)) =
        v :: lastsL (compsL o cl (searchL o (v :: t) [v] t []).2) :=
      (congrArg (fun x => lastL x ++ lastsL (compsL o cl (searchL o (v :: t) [v] t []).2)) e1).trans
        (congrArg (fun x => x ++ lastsL (compsL o cl (searchL o (v :: t) [v] t []).2))
          (lastL_snoc v pre))
    rw [step]
    refine List.nodup_cons.mpr
      ⟨?_, lasts_comps_nodup cl _ ((List.nodup_cons.mp nd).2.sublist sub)⟩
    intro hv
    obtain ⟨C, hC, hvC⟩ := mem_lastsL.mp hv
    exact (List.nodup_cons.mp nd).1 (sub.subset (compsL_mem o cl _ C hC v (lastL_sub C v hvC)))

end Lists

/-! ## Evaluation on an arbitrary oracle -/

section Generic

variable {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog}

/-- Function 200 computes `lastL`, in at most `4 |C| + 2` steps. -/
theorem last_spec (hP : HasForest P) : ∀ C : List ι, ∃ c,
    Eval n o P (argsEnv [encL C]) lastBody (encL (lastL C)) c ∧ c ≤ 4 * C.length + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | [a] => ⟨_, Eval.caseCons (a := Val.vtx a) (b := Val.nil) rfl
      (Eval.caseNil rfl (Eval.letA (w := Val.nil) rfl
        (Eval.letA (w := encL [a]) rfl (Eval.ret rfl)))), by simp⟩
  | a :: b :: t => by
    obtain ⟨c1, h1, b1⟩ := last_spec hP (b :: t)
    have h1' : Eval n o P (argsEnv [encL (b :: t)]) (P 200) (encL (lastL (b :: t))) c1 := by
      rw [hP.last]
      exact h1
    refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL (b :: t)) rfl
      (Eval.caseCons (a := Val.vtx b) (b := encL t) rfl
        (Eval.letC (vals := [encL (b :: t)]) rfl h1' (Eval.ret rfl))), ?_⟩
    simp only [List.length_cons] at b1 ⊢
    omega

/-- Function 201 computes `lastsL`, in at most `4 Σ|C| + 8 |Cs| + 2` steps. -/
theorem lasts_spec (hP : HasForest P) : ∀ Cs : List (List ι), ∃ c,
    Eval n o P (argsEnv [encLL Cs]) lastsBody (encL (lastsL Cs)) c ∧
      c ≤ 4 * (Cs.map List.length).sum + 8 * Cs.length + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | C :: r => by
    obtain ⟨c1, h1, b1⟩ := lasts_spec hP r
    obtain ⟨c2, h2, b2⟩ := last_spec (n := n) (o := o) hP C
    have h1' : Eval n o P (argsEnv [encLL r]) (P 201) (encL (lastsL r)) c1 := by
      rw [hP.lasts]
      exact h1
    have h2' : Eval n o P (argsEnv [encL C]) (P 200) (encL (lastL C)) c2 := by
      rw [hP.last]
      exact h2
    rcases lastL_cases C with e | ⟨a, e⟩
    · have er : lastsL (C :: r) = lastsL r := congrArg (fun x => x ++ lastsL r) e
      rw [er]
      rw [e] at h2'
      refine ⟨_, Eval.caseCons (a := encL C) (b := encLL r) rfl
        (Eval.letC (vals := [encLL r]) rfl h1'
          (Eval.letC (vals := [encL C]) rfl h2'
            (Eval.caseNil rfl (Eval.ret rfl)))), ?_⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · have er : lastsL (C :: r) = a :: lastsL r := congrArg (fun x => x ++ lastsL r) e
      rw [er]
      rw [e] at h2'
      refine ⟨_, Eval.caseCons (a := encL C) (b := encLL r) rfl
        (Eval.letC (vals := [encLL r]) rfl h1'
          (Eval.letC (vals := [encL C]) rfl h2'
            (Eval.caseCons (a := Val.vtx a) (b := Val.nil) rfl
              (Eval.letA (w := encL (a :: lastsL r)) rfl (Eval.ret rfl))))), ?_⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem node_arith (N r u s d m k c1 c2 c3 c4 c5 : ℕ) (hr : r ≤ N) (hu : u ≤ N) (hs : s ≤ N)
    (hd : d ≤ N) (hm : m ≤ N) (hk : k ≤ N) (b1 : c1 ≤ r * (13 * N + 15) + 4)
    (b2 : c2 ≤ u * (5 * r + 9) + 2) (b3 : c3 ≤ s * (5 * r + 9) + 2)
    (b4 : c4 ≤ d * (13 * N + 29) + 3) (b5 : c5 ≤ 4 * m + 8 * k + 2) :
    c1 + c2 + c3 + c4 + c5 + 12 ≤ nodeCost N := by
  have e1 : r * (13 * N + 15) ≤ N * (13 * N + 15) := Nat.mul_le_mul_right _ hr
  have e2 : u * (5 * r + 9) ≤ N * (5 * N + 9) := Nat.mul_le_mul hu (by omega)
  have e3 : s * (5 * r + 9) ≤ N * (5 * N + 9) := Nat.mul_le_mul hs (by omega)
  have e4 : d * (13 * N + 29) ≤ N * (13 * N + 29) := Nat.mul_le_mul_right _ hd
  have x1 : N * (13 * N + 15) = 13 * (N * N) + 15 * N := by ring
  have x2 : N * (5 * N + 9) = 5 * (N * N) + 9 * N := by ring
  have x4 : N * (13 * N + 29) = 13 * (N * N) + 29 * N := by ring
  have sq : nodeCost N = 75 * (N * N) + 150 * N + 75 := by
    unfold nodeCost
    ring
  rw [x1] at e1
  rw [x2] at e2 e3
  rw [x4] at e4
  rw [sq]
  generalize N * N = A at *
  omega

/-- Function 202 computes `nodeL`, in at most `75 (N+1)^2` steps when both lists have at most
`N` members. -/
theorem node_spec (hP : HasForest P) (N : ℕ) (U : List ι) (v : ι) (rest : List ι)
    (hU : U.length ≤ N) (hs : rest.length + 1 ≤ N) : ∃ c,
    Eval n o P (argsEnv [encL U, encL (v :: rest)]) nodeBody (encNode (nodeL o U v rest)) c ∧
      c ≤ nodeCost N := by
  obtain ⟨c1, h1, b1⟩ := searchP_spec n o N (v :: rest) [v] rest [] (by omega)
  obtain ⟨l1, l2, _⟩ := searchL_len o (v :: rest) [v] rest []
  obtain ⟨c2, h2, b2⟩ := keep_spec n o (reL o v rest) U
  obtain ⟨c3, h3, b3⟩ := keep_spec n o (reL o v rest) rest
  have lenD : (restDL o v rest).length ≤ rest.length := List.length_filter_le _ _
  obtain ⟨c4, h4, b4⟩ := comps_spec n o N (restDL o v rest) (restDL o v rest) (by omega)
  obtain ⟨c5, h5, b5⟩ := lasts_spec (n := n) (o := o) hP
    (compsL o (restDL o v rest) (restDL o v rest))
  obtain ⟨s1, s2⟩ := compsL_size o (restDL o v rest) (restDL o v rest)
  have h1' : Eval n o P (argsEnv [encL (v :: rest), encL [v], encL rest, encL []]) (P 20)
      (Val.pair (encL (reL o v rest)) (encL (searchL o (v :: rest) [v] rest []).2)) c1 :=
    lift_call hP.base (f := 20) (by decide) h1
  have h2' : Eval n o P (argsEnv [encL U, encL (reL o v rest)]) (P 5)
      (encL (U.filter (memQ o (reL o v rest)))) c2 :=
    lift_call hP.base (f := 5) (by decide) h2
  have h3' : Eval n o P (argsEnv [encL rest, encL (reL o v rest)]) (P 5)
      (encL (restDL o v rest)) c3 :=
    lift_call hP.base (f := 5) (by decide) h3
  have h4' : Eval n o P (argsEnv [encL (restDL o v rest), encL (restDL o v rest)]) (P 21)
      (encLL (compsL o (restDL o v rest) (restDL o v rest))) c4 :=
    lift_call hP.base (f := 21) (by decide) h4
  have h5' : Eval n o P (argsEnv [encLL (compsL o (restDL o v rest) (restDL o v rest))])
      (P 201) (encL (kidsL o v rest)) c5 := by
    rw [hP.lasts]
    exact h5
  refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL rest) rfl
    (Eval.letA (w := Val.nil) rfl
      (Eval.letA (w := encL [v]) rfl
        (Eval.letC (vals := [encL (v :: rest), encL [v], encL rest, encL []]) rfl h1'
          (Eval.letA (w := encL (reL o v rest)) rfl
            (Eval.letC (vals := [encL U, encL (reL o v rest)]) rfl h2'
              (Eval.letC (vals := [encL rest, encL (reL o v rest)]) rfl h3'
                (Eval.letC (vals := [encL (restDL o v rest), encL (restDL o v rest)]) rfl h4'
                  (Eval.letC
                    (vals := [encLL (compsL o (restDL o v rest) (restDL o v rest))]) rfl h5'
                    (Eval.letA (w := Val.pair (encL (U.filter (memQ o (reL o v rest))))
                        (encL (kidsL o v rest))) rfl
                      (Eval.letA (w := encNode (nodeL o U v rest)) rfl
                        (Eval.ret rfl))))))))))), ?_⟩
  have lr : (reL o v rest).length ≤ N := by
    have e : (reL o v rest).length = (searchL o (v :: rest) [v] rest []).1.length := rfl
    simp only [List.length_cons, List.length_nil] at l1
    omega
  have b1' : c1 ≤ (reL o v rest).length * (13 * N + 15) + 4 := by
    have e : (reL o v rest).length = (searchL o (v :: rest) [v] rest []).1.length := rfl
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at b1
    rw [e]
    exact b1
  have t := node_arith N (reL o v rest).length U.length rest.length (restDL o v rest).length
    ((compsL o (restDL o v rest) (restDL o v rest)).map List.length).sum
    (compsL o (restDL o v rest) (restDL o v rest)).length c1 c2 c3 c4 c5 lr hU (by omega)
    (by omega) (by omega) (by omega) b1' b2 b3 b4 b5
  omega

/-- Function 203 computes `forestL`, in at most `|suf| (nodeCost N + 5) + 2` steps. -/
theorem forest_spec (hP : HasForest P) (N : ℕ) (U : List ι) (hU : U.length ≤ N) :
    ∀ suf : List ι, suf.length ≤ N → ∃ c,
      Eval n o P (argsEnv [encL U, encL suf]) forestBody (encF (forestL o U suf)) c ∧
        c ≤ suf.length * (nodeCost N + 5) + 2
  | [], _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | v :: rest, hs => by
    simp only [List.length_cons] at hs
    obtain ⟨c1, h1, b1⟩ := node_spec (n := n) (o := o) hP N U v rest hU hs
    obtain ⟨c2, h2, b2⟩ := forest_spec hP N U hU rest (by omega)
    have h1' : Eval n o P (argsEnv [encL U, encL (v :: rest)]) (P 202)
        (encNode (nodeL o U v rest)) c1 := by
      rw [hP.node]
      exact h1
    have h2' : Eval n o P (argsEnv [encL U, encL rest]) (P 203) (encF (forestL o U rest)) c2 := by
      rw [hP.forest]
      exact h2
    refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL rest) rfl
      (Eval.letC (vals := [encL U, encL (v :: rest)]) rfl h1'
        (Eval.letC (vals := [encL U, encL rest]) rfl h2'
          (Eval.letA (w := encF (forestL o U (v :: rest))) rfl (Eval.ret rfl)))), ?_⟩
    simp only [List.length_cons]
    have ar : (rest.length + 1) * (nodeCost N + 5) =
        rest.length * (nodeCost N + 5) + (nodeCost N + 5) := by ring
    omega

/-- Function 204 computes the start vertices of the component searches of the list, in at most
`41 (N+1)^2` steps when the list has at most `N` members. -/
theorem roots_spec (hP : HasForest P) (N : ℕ) (ord : List ι) (hN : ord.length ≤ N) : ∃ c,
    Eval n o P (argsEnv [encL ord]) rootsBody (encL (lastsL (compsL o ord ord))) c ∧
      c ≤ 41 * (N + 1) ^ 2 := by
  obtain ⟨c1, h1, b1⟩ := comps_spec n o N ord ord hN
  obtain ⟨c2, h2, b2⟩ := lasts_spec (n := n) (o := o) hP (compsL o ord ord)
  obtain ⟨s1, s2⟩ := compsL_size o ord ord
  have h1' : Eval n o P (argsEnv [encL ord, encL ord]) (P 21) (encLL (compsL o ord ord)) c1 :=
    lift_call hP.base (f := 21) (by decide) h1
  have h2' : Eval n o P (argsEnv [encLL (compsL o ord ord)]) (P 201)
      (encL (lastsL (compsL o ord ord))) c2 := by
    rw [hP.lasts]
    exact h2
  refine ⟨_, Eval.letC (vals := [encL ord, encL ord]) rfl h1'
    (Eval.letC (vals := [encLL (compsL o ord ord)]) rfl h2' (Eval.ret rfl)), ?_⟩
  have e1 : ord.length * (13 * N + 29) ≤ N * (13 * N + 29) := Nat.mul_le_mul_right _ hN
  have x1 : N * (13 * N + 29) = 13 * (N * N) + 29 * N := by ring
  have sq : 41 * (N + 1) ^ 2 = 41 * (N * N) + 82 * N + 41 := by ring
  rw [x1] at e1
  rw [sq]
  generalize N * N = A at *
  omega

end Generic

/-! ## The mathematical content -/

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem dropWhile_split {v : V} (rest : List V) : ∀ pre : List V, v ∉ pre →
    (pre ++ v :: rest).dropWhile (fun w => decide (w ≠ v)) = v :: rest
  | [], _ => List.dropWhile_cons_of_neg (by simp)
  | a :: t, h => by
    have ha : a ≠ v := fun e => h (by rw [e]; exact List.mem_cons_self)
    have ht : v ∉ t := fun m => h (List.mem_cons_of_mem _ m)
    rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using ha)]
    exact dropWhile_split rest t ht

/-- In a list without repetition, a member occurs neither before nor after itself. -/
theorem split_fresh {ord pre rest : List V} {v : V} (nd : ord.Nodup)
    (e : ord = pre ++ v :: rest) : v ∉ pre ∧ v ∉ rest := by
  rw [e] at nd
  have h := (List.nodup_cons.mp (List.nodup_middle.mp nd)).1
  exact ⟨fun m => h (List.mem_append_left _ m), fun m => h (List.mem_append_right _ m)⟩

/-- paper.tex 1000: for `v = v_i`, the set `{v_i, …, v_s}`. -/
theorem later_split {ord pre rest : List V} {v : V} (nd : ord.Nodup)
    (e : ord = pre ++ v :: rest) : laterSet ord v = (v :: rest).toFinset := by
  unfold laterSet
  rw [e, dropWhile_split rest pre (split_fresh nd e).1]

/-- The members of a sublist of the ordering are not earlier than its first member. -/
theorem head_later {ord : List V} (nd : ord.Nodup) {u : V} {t : List V}
    (sub : (u :: t).Sublist ord) : ∀ w, w ∈ u :: t → w ∈ laterSet ord u := by
  have hu : u ∈ ord := sub.subset List.mem_cons_self
  obtain ⟨l1, l2, e⟩ := List.append_of_mem hu
  have hl1 : u ∉ l1 := (split_fresh nd e).1
  rw [later_split nd e]
  have key : ∀ l1 : List V, u ∉ l1 → (u :: t).Sublist (l1 ++ u :: l2) →
      (u :: t).Sublist (u :: l2) := by
    intro l1
    induction l1 with
    | nil =>
      intro _ h
      exact h
    | cons a l ih =>
      intro hn h
      rw [List.cons_append] at h
      cases h with
      | cons _ h' => exact ih (fun m => hn (List.mem_cons_of_mem _ m)) h'
      | cons_cons _ h' => exact absurd List.mem_cons_self hn
  intro w hw
  rw [e] at sub
  exact List.mem_toFinset.mpr ((key l1 hl1 sub).subset hw)

/-- Two vertices of the ordering, each not earlier than the other, are equal. -/
theorem later_antisymm {ord : List V} (nd : ord.Nodup) {u u' : V} (hu : u ∈ ord)
    (h1 : u' ∈ laterSet ord u) (h2 : u ∈ laterSet ord u') : u = u' := by
  obtain ⟨l1, l2, e⟩ := List.append_of_mem hu
  rw [later_split nd e] at h1
  rcases List.mem_cons.mp (List.mem_toFinset.mp h1) with h | h
  · exact h.symm
  · obtain ⟨m1, m2, e2⟩ := List.append_of_mem h
    have e' : ord = (l1 ++ u :: m1) ++ u' :: m2 := by
      rw [e, e2]
      simp
    rw [later_split nd e'] at h2
    rcases List.mem_cons.mp (List.mem_toFinset.mp h2) with h3 | h3
    · exact h3
    · exfalso
      apply (split_fresh nd e).2
      rw [e2]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)

/-- The start vertex of each component search is the last member of the component list, and
no member of the component is earlier in the ordering. -/
theorem compsL_heads (o : Oracle V) {ord : List V} (nd : ord.Nodup) :
    ∀ (clock rem : List V), rem.Sublist ord → ∀ C, C ∈ compsL o clock rem →
      ∃ u pre, C = pre ++ [u] ∧ ∀ w, w ∈ C → w ∈ laterSet ord u
  | [], _, _, _, h => absurd h (by simp [compsL])
  | _ :: _, [], _, _, h => absurd h (by simp [compsL])
  | _ :: cl, v :: t, sub, C, h => by
    have h' : C ∈ (searchL o (v :: t) [v] t []).1 ::
        compsL o cl (searchL o (v :: t) [v] t []).2 := h
    rcases List.mem_cons.mp h' with e | h2
    · obtain ⟨pre, ep⟩ :=
        searchL_suffix o t (t.filter (adjQ o v) ++ []) (t.filter (nadjQ o v)) [v]
      have e1 : (searchL o (v :: t) [v] t []).1 = pre ++ [v] := ep
      refine ⟨v, pre, e.trans e1, ?_⟩
      intro w hw
      rw [e] at hw
      have hm : w ∈ v :: t := by
        rcases searchL_mem o _ _ _ _ w hw with h3 | h3 | h3
        · rw [List.mem_singleton.mp h3]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h3
        · simp at h3
      exact head_later nd sub w hm
    · exact compsL_heads o nd cl _
        (((searchL_sub o (v :: t) [v] t []).trans (List.sublist_cons_self v t)).trans sub) C h2

/-- The search from `v` in the graph induced by `v :: t` scans the component of `v`. -/
theorem search_region (v : V) (t : List V) (hvt : v ∉ t) :
    ∀ w, w ∈ (searchL (oracleOf G) (v :: t) [v] t []).1 ↔ w ∈ region G (v :: t).toFinset v := by
  have hvE : v ∈ (v :: t).toFinset := List.mem_toFinset.mpr List.mem_cons_self
  have init : SearchInv G (v :: t).toFinset (region G (v :: t).toFinset v) (fun w => w = v)
      (v :: t).length [v] t [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have e : w = v := by simpa using hw
      rw [e]
      exact region_self G hvE
    · intro w hw
      simp at hw
    · intro w hw
      rcases List.mem_cons.mp (List.mem_toFinset.mp hw) with h1 | h1
      · exact Or.inl (by rw [h1]; exact List.mem_cons_self)
      · exact Or.inr (Or.inl h1)
    · intro w hw
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ hw)
    · intro w hw
      simp at hw
    · intro w _ pw
      exact Or.inl (by rw [pw]; exact List.mem_cons_self)
    · simp only [List.length_cons, List.length_nil]
      omega
  exact (searchL_math G (E := (v :: t).toFinset)
    (R := region G (v :: t).toFinset v) (P := fun w => w = v) (N := (v :: t).length)
    (fun a ha b hb ab => region_step G ha hb ab)
    (fun A hA cl' => region_sub_of_closed G hvE (hA v hvE rfl) cl')
    (v :: t) [v] t [] init
    (fun w hw => ⟨fun h => hvt (by
      have e : w = v := by simpa using h
      rw [← e]
      exact hw), by simp⟩)
    (by simp only [List.length_cons, List.length_nil]; omega)).1

/-- paper.tex 1005-1007: for a sublist `rem` of the ordering without repetition, the start
vertices of the component searches of `rem` are the vertices of `rem` whose component in the
graph induced by `rem` contains no earlier vertex. -/
theorem lasts_comps {ord : List V} (nd : ord.Nodup) (rem : List V) (ndr : rem.Nodup)
    (sub : rem.Sublist ord) (u : V) :
    u ∈ lastsL (compsL (oracleOf G) rem rem) ↔
      u ∈ rem ∧ region G rem.toFinset u ⊆ laterSet ord u := by
  constructor
  · intro h
    obtain ⟨C, hC, hu⟩ := mem_lastsL.mp h
    obtain ⟨u', pre, e, later⟩ := compsL_heads (oracleOf G) nd rem rem sub C hC
    rw [e, lastL_snoc] at hu
    have uu : u = u' := List.mem_singleton.mp hu
    rw [← uu] at e later
    have uC : u ∈ C := by
      rw [e]
      simp
    have piece := (comps_pieces G rem rem ndr (Nat.le_refl _) C.toFinset).mpr ⟨C, hC, rfl⟩
    have reg := piece_eq_region G piece (List.mem_toFinset.mpr uC)
    refine ⟨compsL_mem (oracleOf G) rem rem C hC u uC, ?_⟩
    rw [← reg]
    intro w hw
    exact later w (List.mem_toFinset.mp hw)
  · rintro ⟨hu, hreg⟩
    have uS : u ∈ rem.toFinset := List.mem_toFinset.mpr hu
    have piece := region_piece G uS
    obtain ⟨C, hC, eC⟩ := (comps_pieces G rem rem ndr (Nat.le_refl _) _).mp piece
    obtain ⟨u', pre, e, later⟩ := compsL_heads (oracleOf G) nd rem rem sub C hC
    have uC : u ∈ C := by
      have m : u ∈ C.toFinset := by
        rw [eC]
        exact region_self G uS
      exact List.mem_toFinset.mp m
    have u'C : u' ∈ C := by
      rw [e]
      simp
    have u'R : u' ∈ region G rem.toFinset u := by
      rw [← eC]
      exact List.mem_toFinset.mpr u'C
    have uu : u = u' := later_antisymm nd (sub.subset hu) (hreg u'R) (later u uC)
    refine mem_lastsL.mpr ⟨C, hC, ?_⟩
    rw [e, lastL_snoc, uu]
    exact List.mem_singleton.mpr rfl

/-- paper.tex 1000, 1006-1007: for `v = v_i`, function 202 returns `D_v` in the fixed order and the
children of `v`, each once. -/
theorem node_math {U : Finset V} {ord pre rest : List V} {v : V} (nd : ord.Nodup)
    (hU : ord.toFinset = U) (e : ord = pre ++ v :: rest) :
    (sortSet U).filter (memQ (oracleOf G) (reL (oracleOf G) v rest)) =
        sortSet (subtreeSet G ord v) ∧
      (kidsL (oracleOf G) v rest).Nodup ∧
      ∀ u, u ∈ kidsL (oracleOf G) v rest ↔ u ∈ children G ord v := by
  obtain ⟨hv1, hv2⟩ := split_fresh nd e
  have later := later_split nd e
  have hre : ∀ w, w ∈ reL (oracleOf G) v rest ↔ w ∈ subtreeSet G ord v := by
    intro w
    unfold subtreeSet
    rw [later]
    exact search_region G v rest hv2 w
  have fq : memQ (oracleOf G) (reL (oracleOf G) v rest) =
      fun w => decide (w ∈ subtreeSet G ord v) := by
    funext w
    rw [memQ_oracle]
    exact decide_eq_decide.mpr (hre w)
  have subL : ∀ w, w ∈ subtreeSet G ord v → w = v ∨ w ∈ rest := by
    intro w hw
    have m : w ∈ laterSet ord v := region_sub G _ v hw
    rw [later] at m
    exact List.mem_cons.mp (List.mem_toFinset.mp m)
  have subU : ∀ w, w ∈ subtreeSet G ord v → w ∈ U := by
    intro w hw
    rw [← hU, e]
    apply List.mem_toFinset.mpr
    rcases subL w hw with h | h
    · rw [h]
      exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have ndrest : rest.Nodup := by
    have nd' := nd
    rw [e] at nd'
    exact (List.nodup_cons.mp (List.nodup_middle.mp nd')).2.sublist
      (List.sublist_append_right pre rest)
  have ndr : (restDL (oracleOf G) v rest).Nodup := ndrest.sublist List.filter_sublist
  have subr : (restDL (oracleOf G) v rest).Sublist ord := by
    have s1 : (restDL (oracleOf G) v rest).Sublist rest := List.filter_sublist
    have s2 : rest.Sublist ord := by
      rw [e]
      exact (List.sublist_cons_self v rest).trans (List.sublist_append_right pre (v :: rest))
    exact s1.trans s2
  have memr : ∀ w, w ∈ restDL (oracleOf G) v rest ↔ w ∈ (subtreeSet G ord v).erase v := by
    intro w
    show w ∈ rest.filter (memQ (oracleOf G) (reL (oracleOf G) v rest)) ↔ _
    rw [fq, List.mem_filter, decide_eq_true_eq, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun ev => hv2 (by rw [← ev]; exact h1), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(subL w h2).resolve_left h1, h2⟩
  have setr : (restDL (oracleOf G) v rest).toFinset = (subtreeSet G ord v).erase v := by
    ext w
    rw [List.mem_toFinset]
    exact memr w
  refine ⟨?_, lasts_comps_nodup (oracleOf G) _ _ ndr, ?_⟩
  · rw [fq]
    have k := sortSet_of_sublist (S := U)
      (List.filter_sublist (l := sortSet U) (p := fun w => decide (w ∈ subtreeSet G ord v)))
    refine k.trans (congrArg sortSet ?_)
    ext w
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    unfold sortSet
    rw [Finset.mem_sort]
    exact ⟨fun h => h.2, fun h => ⟨subU w h, h⟩⟩
  · intro u
    have key := lasts_comps G nd (restDL (oracleOf G) v rest) ndr subr u
    rw [setr] at key
    unfold children
    rw [Finset.mem_filter]
    exact key.trans (and_congr_left' (memr u))

/-- The list `F` describes the forest of `H = G[U]` for the ordering `ord`: one triple for
every vertex `v`, in the order of `ord`, with `D_v` in the fixed order and the children of `v`,
each once. -/
def ForestOf (U : Finset V) (ord : List V) (F : List (V × List V × List V)) : Prop :=
  F.map (fun e => e.1) = ord ∧
    ∀ e, e ∈ F → e.2.1 = sortSet (subtreeSet G ord e.1) ∧ e.2.2.Nodup ∧
      ∀ u, u ∈ e.2.2 ↔ u ∈ children G ord e.1

theorem forestL_math {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U) :
    ∀ (pre suf : List V), ord = pre ++ suf →
      (forestL (oracleOf G) (sortSet U) suf).map (fun e => e.1) = suf ∧
      ∀ e, e ∈ forestL (oracleOf G) (sortSet U) suf →
        e.2.1 = sortSet (subtreeSet G ord e.1) ∧ e.2.2.Nodup ∧
          ∀ u, u ∈ e.2.2 ↔ u ∈ children G ord e.1
  | _, [], _ => ⟨rfl, fun _ h => absurd h (by simp [forestL])⟩
  | pre, v :: rest, e => by
    obtain ⟨m1, m2⟩ := forestL_math nd hU (pre ++ [v]) rest (by rw [e]; simp)
    obtain ⟨d, k1, k2⟩ := node_math G nd hU e
    constructor
    · show v :: (forestL (oracleOf G) (sortSet U) rest).map (fun e => e.1) = v :: rest
      rw [m1]
    · intro x hx
      have hx' : x ∈ nodeL (oracleOf G) (sortSet U) v rest ::
          forestL (oracleOf G) (sortSet U) rest := hx
      rcases List.mem_cons.mp hx' with h | h
      · rw [h]
        exact ⟨d, k1, k2⟩
      · exact m2 x h

/-- paper.tex 1836: the forest of Sec. 3.3 in `O(n^3)` operations. For every graph, every
vertex set `U` and every list `ord` of the vertices of `U` without repetition, function 203
returns a description of the forest in at most `80 (|U|+1)^3` steps. -/
theorem forest_cost_of {P : Prog} (hP : HasForest P) (n : ℕ) {U : Finset V} {ord : List V}
    (nd : ord.Nodup) (hU : ord.toFinset = U) : ∃ F c,
    Eval n (oracleOf G) P (argsEnv [encL (sortSet U), encL ord]) forestBody (encF F) c ∧
      ForestOf G U ord F ∧ c ≤ 80 * (U.card + 1) ^ 3 := by
  have lenO : ord.length = U.card := by
    rw [← hU, List.toFinset_card_of_nodup nd]
  have lenU : (sortSet U).length = U.card := Finset.length_sort (· ≤ ·)
  obtain ⟨c, h, b⟩ := forest_spec (n := n) (o := oracleOf G) hP U.card (sortSet U)
    (le_of_eq lenU) ord (le_of_eq lenO)
  refine ⟨_, c, h, forestL_math G nd hU [] ord rfl, ?_⟩
  rw [lenO] at b
  have hM : 1 ≤ nodeCost U.card := by
    unfold nodeCost
    have : 1 ≤ (U.card + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  have e3 : 80 * (U.card + 1) ^ 3 = U.card * nodeCost U.card + nodeCost U.card +
      5 * (U.card * (U.card + 1) ^ 2) + 5 * (U.card + 1) ^ 2 := by
    unfold nodeCost
    ring
  have x : U.card * (nodeCost U.card + 5) = U.card * nodeCost U.card + 5 * U.card := by ring
  have hD : 1 ≤ (U.card + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have y : U.card * 1 ≤ U.card * (U.card + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  rw [x] at b
  rw [e3]
  generalize U.card * nodeCost U.card = A at *
  generalize U.card * (U.card + 1) ^ 2 = B at *
  generalize (U.card + 1) ^ 2 = D at *
  omega

/-- paper.tex 1005: the roots of the forest in `O(n^2)` operations: function 204 returns the
roots, each once, in at most `41 (|U|+1)^2` steps. -/
theorem roots_cost_of {P : Prog} (hP : HasForest P) (n : ℕ) {U : Finset V} {ord : List V}
    (nd : ord.Nodup) (hU : ord.toFinset = U) : ∃ rs c,
    Eval n (oracleOf G) P (argsEnv [encL ord]) rootsBody (encL rs) c ∧
      rs.Nodup ∧ (∀ u, u ∈ rs ↔ u ∈ roots G U ord) ∧ c ≤ 41 * (U.card + 1) ^ 2 := by
  have lenO : ord.length = U.card := by
    rw [← hU, List.toFinset_card_of_nodup nd]
  obtain ⟨c, h, b⟩ := roots_spec (n := n) (o := oracleOf G) hP U.card ord (le_of_eq lenO)
  refine ⟨_, c, h, lasts_comps_nodup (oracleOf G) ord ord nd, ?_, b⟩
  intro u
  have key := lasts_comps G nd ord nd (List.Sublist.refl ord) u
  rw [hU] at key
  unfold roots
  rw [Finset.mem_filter]
  refine key.trans (and_congr_left' ?_)
  rw [← hU]
  exact List.mem_toFinset.symm

/-- paper.tex 1836, for the program of the algorithm: the forest of Sec. 3.3 in at most
`80 (|U|+1)^3` steps. -/
theorem forest_cost (n : ℕ) {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (hU : ord.toFinset = U) : ∃ F c,
    Eval n (oracleOf G) prog (argsEnv [encL (sortSet U), encL ord]) forestBody (encF F) c ∧
      ForestOf G U ord F ∧ c ≤ 80 * (U.card + 1) ^ 3 :=
  forest_cost_of G prog_hasForest n nd hU

/-- paper.tex 1005, for the program of the algorithm: the roots in at most `41 (|U|+1)^2`
steps. -/
theorem roots_cost (n : ℕ) {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (hU : ord.toFinset = U) : ∃ rs c,
    Eval n (oracleOf G) prog (argsEnv [encL ord]) rootsBody (encL rs) c ∧
      rs.Nodup ∧ (∀ u, u ∈ rs ↔ u ∈ roots G U ord) ∧ c ≤ 41 * (U.card + 1) ^ 2 :=
  roots_cost_of G prog_hasForest n nd hU

end Graph

end EHFPaper.Lang
