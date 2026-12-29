import Statements.CostTabProps
import Statements.PaperAlgorithm
import Statements.PaperSmallFacts

/-!
# Operation count of sec:time: the tables of Sec. 3.3, mathematical content

On the oracle of a graph `G`, for a list `ord` of the vertices of `U` without repetition:

* the first pass stores at every vertex `v` exactly the sets `P` with `Obtained G U ord v P`
  (the generation procedure of paper.tex 1068-1070), each once, as increasing lists (`KeysOK`,
  `forward_inv`);
* the second pass stores for each of these sets the entry `(f_v(P), [P ∈ Q_v])`
  (`backward_inv`), which is the entry `storedEntry` of `PaperDefs` (`tables_stored`);
* every set looked up at a child is present, and every sum formed is at most `|V(G)|`;
* the answer is `tableAnswer G U ord A` (`tables_answer_iff`).

`M` is any bound on the number of sets of `P_v` for the vertices `v` of `U`.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Lists and sets -/

theorem toFinset_sortSet (P : Finset V) : (sortSet P).toFinset = P := Finset.sort_toFinset _ _

theorem tab_mem_sortSet {P : Finset V} {x : V} : x ∈ sortSet P ↔ x ∈ P := Finset.mem_sort _

theorem length_sortSet (P : Finset V) : (sortSet P).length = P.card := Finset.length_sort _

theorem sortSet_inj {P Q : Finset V} (h : sortSet P = sortSet Q) : P = Q := by
  have k := congrArg List.toFinset h
  rw [toFinset_sortSet, toFinset_sortSet] at k
  exact k

theorem tab_sortSet_empty : sortSet (∅ : Finset V) = [] := Finset.sort_empty _

theorem tab_sortSet_filter (S : Finset V) (p : V → Bool) :
    (sortSet S).filter p = sortSet (S.filter (fun x => p x = true)) := by
  have k := sortSet_of_sublist (S := S) (List.filter_sublist (l := sortSet S) (p := p))
  refine k.trans (congrArg sortSet ?_)
  ext x
  rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter, tab_mem_sortSet]

theorem length_sortSet_le (P : Finset V) : (sortSet P).length ≤ Fintype.card V := by
  rw [length_sortSet]
  exact Finset.card_le_univ P

/-! ## The functions on the oracle of a graph -/

theorem assocL_hit {β : Type} (v : V) (d : β) : ∀ T : List (V × β),
    (∃ e, e ∈ T ∧ e.1 = v) → ∃ e, e ∈ T ∧ e.1 = v ∧ assocL (oracleOf G) v d T = e.2
  | [], h => by
    obtain ⟨e, he, _⟩ := h
    exact absurd he (by simp)
  | e :: t, h => by
    by_cases hv : v = e.1
    · have he : isEq ((oracleOf G).cmp v e.1) = true := by
        rw [oracleOf_isEq]
        exact decide_eq_true hv
      exact ⟨e, List.mem_cons_self, hv.symm, by simp only [assocL, he, cond_true]⟩
    · have he : isEq ((oracleOf G).cmp v e.1) = false := by
        rw [oracleOf_isEq]
        exact decide_eq_false hv
      have ev : assocL (oracleOf G) v d (e :: t) = assocL (oracleOf G) v d t := by
        simp only [assocL, he, cond_false]
      obtain ⟨e', he', hv'⟩ := h
      have ht : ∃ e'', e'' ∈ t ∧ e''.1 = v := by
        rcases List.mem_cons.mp he' with h1 | h1
        · exfalso
          apply hv
          rw [← h1]
          exact hv'.symm
        · exact ⟨e', h1, hv'⟩
      obtain ⟨e2, m2, v2, a2⟩ := assocL_hit v d t ht
      exact ⟨e2, List.mem_cons_of_mem _ m2, v2, ev.trans a2⟩

theorem assocL_self {β : Type} (v : V) (d b : β) (t : List (V × β)) :
    assocL (oracleOf G) v d ((v, b) :: t) = b := by
  have he : isEq ((oracleOf G).cmp v v) = true := by
    rw [oracleOf_isEq]
    exact decide_eq_true rfl
  simp only [assocL, he, cond_true]

theorem assocL_other {β : Type} {v w : V} (h : w ≠ v) (d b : β) (t : List (V × β)) :
    assocL (oracleOf G) w d ((v, b) :: t) = assocL (oracleOf G) w d t := by
  have he : isEq ((oracleOf G).cmp w v) = false := by
    rw [oracleOf_isEq]
    exact decide_eq_false h
  simp only [assocL, he, cond_false]

theorem mem_insQ (acc : List (List V)) (l x : List V) :
    x ∈ insQ (oracleOf G) acc l ↔ x ∈ acc ∨ x = l := by
  rw [insQ_oracle]
  by_cases h : l ∈ acc
  · rw [if_pos h]
    constructor
    · exact Or.inl
    · rintro (h1 | h1)
      · exact h1
      · rw [h1]
        exact h
  · rw [if_neg h, List.mem_cons]
    exact or_comm

theorem nodup_insQ {acc : List (List V)} (l : List V) (h : acc.Nodup) :
    (insQ (oracleOf G) acc l).Nodup := by
  rw [insQ_oracle]
  by_cases hl : l ∈ acc
  · rw [if_pos hl]
    exact h
  · rw [if_neg hl]
    exact List.nodup_cons.mpr ⟨hl, h⟩

theorem mem_genKid (D : List V) (v : V) : ∀ (Ks acc : List (List V)) (K' : List V),
    K' ∈ genKidL (oracleOf G) D v Ks acc ↔
      K' ∈ acc ∨ ∃ K, K ∈ Ks ∧ (K' = projL (oracleOf G) v false K D ∨
        (v ∉ K ∧ K' = projL (oracleOf G) v true K D))
  | [], acc, K' => by
    constructor
    · exact Or.inl
    · rintro (h | ⟨K, hK, _⟩)
      · exact h
      · exact absurd hK (by simp)
  | K :: t, acc, K' => by
    by_cases hv : v ∈ K
    · have hq : memQ (oracleOf G) K v = true := by
        rw [memQ_oracle]
        exact decide_eq_true hv
      have ev : genKidL (oracleOf G) D v (K :: t) acc =
          genKidL (oracleOf G) D v t (insQ (oracleOf G) acc (projL (oracleOf G) v false K D)) := by
        simp only [genKidL, hq, cond_true]
      rw [ev, mem_genKid D v t _ K', mem_insQ]
      constructor
      · rintro ((h | h) | ⟨K0, hK0, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨K, List.mem_cons_self, Or.inl h⟩
        · exact Or.inr ⟨K0, List.mem_cons_of_mem _ hK0, h⟩
      · rintro (h | ⟨K0, hK0, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hK0 with e | hK1
          · rw [e] at h
            rcases h with h | ⟨nv, _⟩
            · exact Or.inl (Or.inr h)
            · exact absurd hv nv
          · exact Or.inr ⟨K0, hK1, h⟩
    · have hq : memQ (oracleOf G) K v = false := by
        rw [memQ_oracle]
        exact decide_eq_false hv
      have ev : genKidL (oracleOf G) D v (K :: t) acc =
          genKidL (oracleOf G) D v t
            (insQ (oracleOf G) (insQ (oracleOf G) acc (projL (oracleOf G) v false K D))
              (projL (oracleOf G) v true K D)) := by
        simp only [genKidL, hq, cond_false]
      rw [ev, mem_genKid D v t _ K', mem_insQ, mem_insQ]
      constructor
      · rintro (((h | h) | h) | ⟨K0, hK0, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨K, List.mem_cons_self, Or.inl h⟩
        · exact Or.inr ⟨K, List.mem_cons_self, Or.inr ⟨hv, h⟩⟩
        · exact Or.inr ⟨K0, List.mem_cons_of_mem _ hK0, h⟩
      · rintro (h | ⟨K0, hK0, h⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases List.mem_cons.mp hK0 with e | hK1
          · rw [e] at h
            rcases h with h | ⟨_, h⟩
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨K0, hK1, h⟩

theorem nodup_genKid (D : List V) (v : V) : ∀ (Ks acc : List (List V)), acc.Nodup →
    (genKidL (oracleOf G) D v Ks acc).Nodup
  | [], acc, h => h
  | K :: t, acc, h => by
    cases hq : memQ (oracleOf G) K v with
    | true =>
      have ev : genKidL (oracleOf G) D v (K :: t) acc =
          genKidL (oracleOf G) D v t (insQ (oracleOf G) acc (projL (oracleOf G) v false K D)) := by
        simp only [genKidL, hq, cond_true]
      rw [ev]
      exact nodup_genKid D v t _ (nodup_insQ G _ h)
    | false =>
      have ev : genKidL (oracleOf G) D v (K :: t) acc =
          genKidL (oracleOf G) D v t
            (insQ (oracleOf G) (insQ (oracleOf G) acc (projL (oracleOf G) v false K D))
              (projL (oracleOf G) v true K D)) := by
        simp only [genKidL, hq, cond_false]
      rw [ev]
      exact nodup_genKid D v t _ (nodup_insQ G _ (nodup_insQ G _ h))

theorem look_rows (F : List (V × List V × List V)) (VT : List (V × List (Row V))) (A : List V)
    (v : V) (kids : List V) (K : List V) : ∀ Ks : List (List V), K ∈ Ks →
    lookL (oracleOf G) K (rowsForL (oracleOf G) F VT A v kids Ks) =
      some (entryL (oracleOf G) F VT A v K kids)
  | [], h => absurd h (by simp)
  | K0 :: t, h => by
    by_cases e : K = K0
    · have hq : eqQ (oracleOf G) K K0 = true := by
        rw [eqQ_oracle]
        exact decide_eq_true e
      have ev : lookL (oracleOf G) K (rowsForL (oracleOf G) F VT A v kids (K0 :: t)) =
          some (entryL (oracleOf G) F VT A v K0 kids) := by
        simp only [rowsForL, lookL, hq, cond_true]
      rw [ev, e]
    · have hq : eqQ (oracleOf G) K K0 = false := by
        rw [eqQ_oracle]
        exact decide_eq_false e
      have ev : lookL (oracleOf G) K (rowsForL (oracleOf G) F VT A v kids (K0 :: t)) =
          lookL (oracleOf G) K (rowsForL (oracleOf G) F VT A v kids t) := by
        simp only [rowsForL, lookL, hq, cond_false]
      rw [ev]
      rcases List.mem_cons.mp h with h1 | h1
      · exact absurd h1 e
      · exact look_rows F VT A v kids K t h1

theorem answer_iff (VT : List (V × List (Row V))) : ∀ rs : List V,
    answerL (oracleOf G) VT rs = true ↔
      ∀ r, r ∈ rs → ∃ s, lookL (oracleOf G) [] (assocL (oracleOf G) r [] VT) = some (s, true)
  | [] => by
    constructor
    · intro _ r hr
      exact absurd hr (by simp)
    · intro _
      rfl
  | r :: t => by
    have ih := answer_iff VT t
    cases hl : lookL (oracleOf G) [] (assocL (oracleOf G) r [] VT) with
    | none =>
      have ev : answerL (oracleOf G) VT (r :: t) = false := by
        simp only [answerL, hl]
      rw [ev]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro h
        obtain ⟨s, hs⟩ := h r List.mem_cons_self
        rw [hl] at hs
        exact absurd hs (by simp)
    | some x =>
      obtain ⟨s, f⟩ := x
      cases f with
      | true =>
        have ev : answerL (oracleOf G) VT (r :: t) = answerL (oracleOf G) VT t := by
          simp only [answerL, hl, Bool.true_and]
        rw [ev, ih]
        constructor
        · intro h w hw
          rcases List.mem_cons.mp hw with e | h1
          · rw [e]
            exact ⟨s, hl⟩
          · exact h w h1
        · intro h w hw
          exact h w (List.mem_cons_of_mem _ hw)
      | false =>
        have ev : answerL (oracleOf G) VT (r :: t) = false := by
          simp only [answerL, hl, Bool.false_and]
        rw [ev]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          obtain ⟨s', hs⟩ := h r List.mem_cons_self
          rw [hl] at hs
          exact absurd hs (by simp)

/-! ## The sets of function 211 are the sets of Eq. (5) -/

theorem sortSet_lt (S : Finset V) : (sortSet S).Pairwise (· < ·) := by
  have pw : (sortSet S).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have ndp : (sortSet S).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  exact (pw.and ndp).imp (fun h => lt_of_le_of_ne h.1 h.2)

/-- The members dropped by function 222 are less than `x`, and the first remaining member is
not. -/
theorem dropLt_split (x : V) : ∀ K : List V, ∃ pre,
    K = pre ++ dropLtL (oracleOf G) x K ∧ (∀ p, p ∈ pre → p < x) ∧
      ∀ q rest, dropLtL (oracleOf G) x K = q :: rest → ¬ q < x
  | [] => ⟨[], rfl, fun p hp => absurd hp (by simp), fun q rest h => by simp [dropLtL] at h⟩
  | p :: t => by
    by_cases hp : p < x
    · have hq : isLt ((oracleOf G).cmp p x) = true := by
        rw [oracleOf_isLt]
        exact decide_eq_true hp
      have ev : dropLtL (oracleOf G) x (p :: t) = dropLtL (oracleOf G) x t := by
        simp only [dropLtL, hq, cond_true]
      obtain ⟨pre, e, h1, h2⟩ := dropLt_split x t
      refine ⟨p :: pre, ?_, ?_, ?_⟩
      · rw [ev, List.cons_append, ← e]
      · intro q hq'
        rcases List.mem_cons.mp hq' with h | h
        · rw [h]
          exact hp
        · exact h1 q h
      · intro q rest h
        rw [ev] at h
        exact h2 q rest h
    · have hq : isLt ((oracleOf G).cmp p x) = false := by
        rw [oracleOf_isLt]
        exact decide_eq_false hp
      have ev : dropLtL (oracleOf G) x (p :: t) = p :: t := by
        simp only [dropLtL, hq, cond_false]
      refine ⟨[], by rw [ev]; rfl, fun q hq' => absurd hq' (by simp), ?_⟩
      intro q rest h
      rw [ev] at h
      have e1 : p = q := (List.cons.inj h).1
      rw [← e1]
      exact hp

/-- paper.tex 1063-1066, 1877: on increasing lists the merge of function 211 keeps the members of
`D` that occur in `K` or, when the flag is set, are adjacent to `v`. -/
theorem projL_sorted (v : V) (e : Bool) : ∀ (D K : List V), D.Pairwise (· < ·) →
    K.Pairwise (· < ·) →
    projL (oracleOf G) v e K D = D.filter (fun y => decide (y ∈ K) || (e && decide (G.Adj v y)))
  | [], _, _, _ => rfl
  | x :: t, K, hD, hK => by
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hD
    obtain ⟨pre, eK, hpre, hhead⟩ := dropLt_split G x K
    have hK2 : (pre ++ dropLtL (oracleOf G) x K).Pairwise (· < ·) := by
      rw [← eK]
      exact hK
    have hK' : (dropLtL (oracleOf G) x K).Pairwise (· < ·) := (List.pairwise_append.mp hK2).2.1
    have ih := projL_sorted v e t (dropLtL (oracleOf G) x K) ht hK'
    have memK : ∀ y, y ∈ K ↔ y ∈ pre ∨ y ∈ dropLtL (oracleOf G) x K := by
      intro y
      constructor
      · intro h
        rw [eK] at h
        exact List.mem_append.mp h
      · intro h
        rw [eK]
        exact List.mem_append.mpr h
    have tailEq : t.filter (fun y => decide (y ∈ dropLtL (oracleOf G) x K) ||
          (e && decide (G.Adj v y))) =
        t.filter (fun y => decide (y ∈ K) || (e && decide (G.Adj v y))) := by
      apply List.filter_congr
      intro y hy
      have iff : y ∈ dropLtL (oracleOf G) x K ↔ y ∈ K := by
        rw [memK]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (hpre y h) (not_lt_of_gt (hx y hy))
          · exact h
      rw [decide_eq_decide.mpr iff]
    have headTest : headEq (oracleOf G) x (dropLtL (oracleOf G) x K) = decide (x ∈ K) := by
      cases hK'' : dropLtL (oracleOf G) x K with
      | nil =>
        have nx : x ∉ K := by
          intro h
          rcases (memK x).mp h with h1 | h1
          · exact lt_irrefl x (hpre x h1)
          · rw [hK''] at h1
            exact absurd h1 (by simp)
        rw [decide_eq_false nx]
        rfl
      | cons q rest =>
        have nq := hhead q rest hK''
        rw [hK''] at hK'
        have qrest := (List.pairwise_cons.mp hK').1
        have e1 : headEq (oracleOf G) x (q :: rest) = isEq ((oracleOf G).cmp x q) := rfl
        rw [e1, oracleOf_isEq]
        apply decide_eq_decide.mpr
        constructor
        · intro h
          rw [h, memK, hK'']
          exact Or.inr List.mem_cons_self
        · intro h
          rcases (memK x).mp h with h1 | h1
          · exact absurd (hpre x h1) (lt_irrefl x)
          · rw [hK''] at h1
            rcases List.mem_cons.mp h1 with h2 | h2
            · exact h2
            · exact absurd (qrest x h2) nq
    have ev : projL (oracleOf G) v e K (x :: t) =
        (bif headEq (oracleOf G) x (dropLtL (oracleOf G) x K) || (e && (oracleOf G).adj v x) then
          x :: projL (oracleOf G) v e (dropLtL (oracleOf G) x K) t
        else projL (oracleOf G) v e (dropLtL (oracleOf G) x K) t) := rfl
    have adjEq : (oracleOf G).adj v x = decide (G.Adj v x) := rfl
    rw [ev, headTest, adjEq, ih, tailEq]
    cases hb : (decide (x ∈ K) || (e && decide (G.Adj v x))) with
    | true =>
      rw [cond_true]
      exact (List.filter_cons_of_pos
        (p := fun y => decide (y ∈ K) || (e && decide (G.Adj v y))) (a := x) (l := t) hb).symm
    | false =>
      rw [cond_false]
      have hn : ¬ ((decide (x ∈ K) || (e && decide (G.Adj v x))) = true) := by
        rw [hb]
        simp
      exact (List.filter_cons_of_neg
        (p := fun y => decide (y ∈ K) || (e && decide (G.Adj v y))) (a := x) (l := t) hn).symm

theorem proj_false (U : Finset V) (ord : List V) (v u : V) (P : Finset V) :
    projL (oracleOf G) v false (sortSet P) (sortSet (subtreeSet G ord u)) =
      sortSet (projection G U ord u P ∅) := by
  rw [projL_sorted G v false _ _ (sortSet_lt _) (sortSet_lt _), tab_sortSet_filter,
    Alg.projection_empty]
  refine congrArg sortSet ?_
  ext x
  rw [Finset.mem_filter, Finset.mem_inter]
  refine and_congr_right (fun _ => ?_)
  simp only [Bool.false_and, Bool.or_false, decide_eq_true_eq, tab_mem_sortSet]

theorem proj_true {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U)
    {v u : V} (hu : u ∈ children G ord v) (P : Finset V) :
    projL (oracleOf G) v true (sortSet P) (sortSet (subtreeSet G ord u)) =
      sortSet (projection G U ord u P {v}) := by
  rw [projL_sorted G v true _ _ (sortSet_lt _) (sortSet_lt _), tab_sortSet_filter,
    Alg.projection_single G nd hU hu]
  refine congrArg sortSet ?_
  ext x
  rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, mem_nbhd G]
  refine and_congr_right (fun _ => ?_)
  simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, tab_mem_sortSet]

/-! ## The generation procedure -/

theorem mem_ord_of_U {U : Finset V} {ord : List V} (hU : ord.toFinset = U) {v : V} :
    v ∈ ord ↔ v ∈ U := by
  rw [← hU, List.mem_toFinset]

theorem child_mem_ord {ord : List V} {v u : V} (hu : u ∈ children G ord v) : u ∈ ord :=
  List.mem_toFinset.mp
    (Alg.subtree_sub G ord v (Finset.mem_erase.mp ((Alg.mem_children G).mp hu).1).2)

/-- At a root only the empty set is obtained. -/
theorem obt_root {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U)
    {r : V} (hr : r ∈ roots G U ord) {P : Finset V} : Obtained G U ord r P ↔ P = ∅ := by
  have up := uniqueParent_holds G U ord ⟨nd, hU⟩
  have rU : r ∈ U := ((Alg.mem_roots G).mp hr).1
  constructor
  · intro h
    cases h with
    | root _ => rfl
    | child prev isChild allowed =>
      exfalso
      have vo := (Alg.obtained_sound G nd hU prev).1
      exact up.2.1 r rU hr _ ((mem_ord_of_U hU).mp vo) isChild
  · intro h
    rw [h]
    exact Obtained.root hr

/-- At a child `u` of `v` the obtained sets are the projections of the sets obtained at `v`. -/
theorem obt_child {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U)
    {v u : V} (hv : v ∈ ord) (hu : u ∈ children G ord v) {Q : Finset V} :
    Obtained G U ord u Q ↔ ∃ P, Obtained G U ord v P ∧
      (Q = projection G U ord u P ∅ ∨ (v ∉ P ∧ Q = projection G U ord u P {v})) := by
  have up := uniqueParent_holds G U ord ⟨nd, hU⟩
  have vU : v ∈ U := (mem_ord_of_U hU).mp hv
  have uU : u ∈ U := (mem_ord_of_U hU).mp (child_mem_ord G hu)
  have notRoot : u ∉ roots G U ord := fun hr => up.2.1 u uU hr v vU hu
  constructor
  · intro h
    cases h with
    | root isRoot => exact absurd isRoot notRoot
    | @child v' _ P E prev isChild allowed =>
      have v'U : v' ∈ U := (mem_ord_of_U hU).mp (Alg.obtained_sound G nd hU prev).1
      obtain ⟨p, _, uniq⟩ := up.1 u uU notRoot
      have e1 : v' = p := uniq v' ⟨v'U, isChild⟩
      have e2 : v = p := uniq v ⟨vU, hu⟩
      have e : v' = v := e1.trans e2.symm
      rw [e] at prev allowed
      refine ⟨P, prev, ?_⟩
      rcases Finset.subset_singleton_iff.mp (allowed.trans Finset.sdiff_subset) with h0 | h1
      · rw [h0]
        exact Or.inl rfl
      · rw [h1] at allowed ⊢
        have m := Finset.mem_sdiff.mp (allowed (Finset.mem_singleton_self v))
        exact Or.inr ⟨m.2, rfl⟩
  · rintro ⟨P, hP, h | ⟨hvP, h⟩⟩
    · rw [h]
      exact Obtained.child hP hu (Finset.empty_subset _)
    · rw [h]
      refine Obtained.child hP hu ?_
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self v, hvP⟩

/-- The list `Ks` holds exactly the sets obtained at `u`, each once, as increasing lists. -/
def KeysOK (U : Finset V) (ord : List V) (u : V) (Ks : List (List V)) : Prop :=
  Ks.Nodup ∧ ∀ K, K ∈ Ks ↔ ∃ P, Obtained G U ord u P ∧ K = sortSet P

/-- paper.tex 1068-1070: function 213 turns the sets obtained at `v` into the sets obtained at a
child `u` of `v`. -/
theorem genKid_keys {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U)
    {v u : V} (hv : v ∈ ord) (hu : u ∈ children G ord v) {Ks : List (List V)}
    (ok : KeysOK G U ord v Ks) :
    KeysOK G U ord u
      (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks []) := by
  refine ⟨nodup_genKid G _ v Ks [] List.nodup_nil, fun K' => ?_⟩
  rw [mem_genKid]
  constructor
  · rintro (h | ⟨K, hK, h⟩)
    · exact absurd h (by simp)
    · obtain ⟨P, hP, eK⟩ := (ok.2 K).mp hK
      rw [eK] at h
      rcases h with h | ⟨hvK, h⟩
      · exact ⟨projection G U ord u P ∅, (obt_child G nd hU hv hu).mpr ⟨P, hP, Or.inl rfl⟩,
          h.trans (proj_false G U ord v u P)⟩
      · have hvP : v ∉ P := fun m => hvK (tab_mem_sortSet.mpr m)
        exact ⟨projection G U ord u P {v},
          (obt_child G nd hU hv hu).mpr ⟨P, hP, Or.inr ⟨hvP, rfl⟩⟩,
          h.trans (proj_true G nd hU hu P)⟩
  · rintro ⟨Q, hQ, eQ⟩
    obtain ⟨P, hP, h | ⟨hvP, h⟩⟩ := (obt_child G nd hU hv hu).mp hQ
    · refine Or.inr ⟨sortSet P, (ok.2 _).mpr ⟨P, hP, rfl⟩, Or.inl ?_⟩
      rw [eQ, h]
      exact (proj_false G U ord v u P).symm
    · refine Or.inr ⟨sortSet P, (ok.2 _).mpr ⟨P, hP, rfl⟩,
        Or.inr ⟨fun m => hvP (tab_mem_sortSet.mp m), ?_⟩⟩
      rw [eQ, h]
      exact (proj_true G nd hU hu P).symm

/-! ## The forest -/

theorem forest_node {U : Finset V} {ord : List V} {F : List (V × List V × List V)}
    (hFo : ForestOf G U ord F) {u : V} (hu : u ∈ ord) : ∃ e, e ∈ F ∧ e.1 = u := by
  have m : u ∈ F.map (fun e => e.1) := by
    rw [hFo.1]
    exact hu
  obtain ⟨e, he, h⟩ := List.mem_map.mp m
  exact ⟨e, he, h⟩

theorem nodeD_eq {U : Finset V} {ord : List V} {F : List (V × List V × List V)}
    (hFo : ForestOf G U ord F) {u : V} (hu : u ∈ ord) :
    nodeD (oracleOf G) F u = sortSet (subtreeSet G ord u) := by
  obtain ⟨e, he, hv, ha⟩ := assocL_hit G u (([], []) : List V × List V) F (forest_node G hFo hu)
  unfold nodeD
  rw [ha, (hFo.2 e he).1, hv]

/-- The number of children stored at a node. -/
def kl (nd : V × List V × List V) : ℕ := nd.2.2.length

/-- Every stored family belongs to a vertex of the ordering and holds its obtained sets. -/
def TInv (U : Finset V) (ord : List V) (T : List (V × List (List V))) : Prop :=
  ∀ e, e ∈ T → e.1 ∈ ord ∧ KeysOK G U ord e.1 e.2

theorem genNode_inv {U : Finset V} {ord : List V} {F : List (V × List V × List V)}
    (nd : ord.Nodup) (hU : ord.toFinset = U) (hFo : ForestOf G U ord F) {v : V} (hv : v ∈ ord)
    {Ks : List (List V)} (ok : KeysOK G U ord v Ks) :
    ∀ (kids : List V) (T : List (V × List (List V))),
      (∀ u, u ∈ kids → u ∈ children G ord v) → TInv G U ord T →
      TInv G U ord (genNodeL (oracleOf G) F v Ks kids T) ∧
        (∀ e, e ∈ T → e ∈ genNodeL (oracleOf G) F v Ks kids T) ∧
        (∀ u, u ∈ kids → ∃ e, e ∈ genNodeL (oracleOf G) F v Ks kids T ∧ e.1 = u) ∧
        (genNodeL (oracleOf G) F v Ks kids T).length = T.length + kids.length
  | [], T, _, inv => ⟨inv, fun e h => h, fun u h => absurd h (by simp), rfl⟩
  | u :: t, T, hk, inv => by
    have hu := hk u List.mem_cons_self
    have uo : u ∈ ord := child_mem_ord G hu
    have key := genKid_keys G nd hU hv hu ok
    rw [← nodeD_eq G hFo uo] at key
    have inv' : TInv G U ord ((u, genKidL (oracleOf G) (nodeD (oracleOf G) F u) v Ks []) :: T) := by
      intro e he
      rcases List.mem_cons.mp he with h | h
      · rw [h]
        exact ⟨uo, key⟩
      · exact inv e h
    obtain ⟨i1, i2, i3, i4⟩ := genNode_inv nd hU hFo hv ok t _
      (fun w hw => hk w (List.mem_cons_of_mem _ hw)) inv'
    refine ⟨i1, fun e h => i2 e (List.mem_cons_of_mem _ h), ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with h | h
      · exact ⟨_, i2 _ List.mem_cons_self, h.symm⟩
      · exact i3 w h
    · have e : genNodeL (oracleOf G) F v Ks (u :: t) T =
          genNodeL (oracleOf G) F v Ks t
            ((u, genKidL (oracleOf G) (nodeD (oracleOf G) F u) v Ks []) :: T) := rfl
      rw [e, i4]
      simp only [List.length_cons]
      omega

/-- The position of a parent: a vertex with a child among the later vertices is not among
them. -/
theorem parent_before {ord pre rest : List V} {v p : V} (nd : ord.Nodup)
    (e : ord = pre ++ v :: rest) (hp : p ∈ ord) (ne : v ≠ p) (lat : v ∈ laterSet ord p) :
    p ∈ pre := by
  rw [e] at hp
  rcases List.mem_append.mp hp with h | h
  · exact h
  · exfalso
    rcases List.mem_cons.mp h with h1 | h1
    · exact ne h1.symm
    · obtain ⟨l1, l2, e2⟩ := List.append_of_mem h1
      have e' : ord = (pre ++ v :: l1) ++ p :: l2 := by
        rw [e, e2]
        simp
      rw [later_split nd e'] at lat
      have vin : v ∈ p :: l2 := List.mem_toFinset.mp lat
      have e'' : ord = pre ++ v :: (l1 ++ p :: l2) := by
        rw [e, e2]
      exact (split_fresh nd e'').2 (List.mem_append_right _ vin)

/-- paper.tex 1068-1070, 1899: the first pass. Started with the families of the roots, it stores
at every vertex exactly the sets obtained there; the sizes it meets are bounded. -/
theorem forward_inv {U : Finset V} {ord : List V} {F : List (V × List V × List V)}
    (nd : ord.Nodup) (hU : ord.toFinset = U) (hFo : ForestOf G U ord F) (N M TL : ℕ)
    (hN : Fintype.card V ≤ N)
    (hM : ∀ v, v ∈ ord → ∀ Ks, KeysOK G U ord v Ks → Ks.length ≤ M) (rs : List V)
    (hrs : ∀ r, r ∈ rs ↔ r ∈ roots G U ord) (hTL : rs.length + (F.map kl).sum ≤ TL) :
    ∀ (nsuf npre : List (V × List V × List V)) (T : List (V × List (List V))),
      F = npre ++ nsuf → TInv G U ord T → (∀ r, r ∈ rs → ∃ e, e ∈ T ∧ e.1 = r) →
      (∀ ndp, ndp ∈ npre → ∀ u, u ∈ ndp.2.2 → ∃ e, e ∈ T ∧ e.1 = u) →
      T.length = rs.length + (npre.map kl).sum →
      FwdOK (oracleOf G) N M TL F nsuf T ∧
        TInv G U ord (forwardL (oracleOf G) F nsuf T) ∧
        (∀ r, r ∈ rs → ∃ e, e ∈ forwardL (oracleOf G) F nsuf T ∧ e.1 = r) ∧
        (∀ ndp, ndp ∈ F → ∀ u, u ∈ ndp.2.2 →
          ∃ e, e ∈ forwardL (oracleOf G) F nsuf T ∧ e.1 = u) ∧
        (forwardL (oracleOf G) F nsuf T).length = rs.length + (F.map kl).sum
  | [], npre, T, hF, inv, cr, ck, len => by
    have e : F = npre := by
      rw [hF]
      simp
    refine ⟨trivial, inv, cr, ?_, ?_⟩
    · rw [e]
      exact ck
    · rw [e]
      exact len
  | ndv :: t, npre, T, hF, inv, cr, ck, len => by
    have up := uniqueParent_holds G U ord ⟨nd, hU⟩
    have mem : ndv ∈ F := by
      rw [hF]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, kidsNd, kidsMem⟩ := hFo.2 ndv mem
    have ordSplit : ord = npre.map (fun e => e.1) ++ ndv.1 :: t.map (fun e => e.1) := by
      rw [← hFo.1, hF]
      simp
    have vo : ndv.1 ∈ ord := by
      rw [ordSplit]
      exact List.mem_append_right _ List.mem_cons_self
    have vU : ndv.1 ∈ U := (mem_ord_of_U hU).mp vo
    have hasEntry : ∃ e, e ∈ T ∧ e.1 = ndv.1 := by
      by_cases hr : ndv.1 ∈ roots G U ord
      · exact cr _ ((hrs _).mpr hr)
      · obtain ⟨p, ⟨pU, hp⟩, _⟩ := up.1 ndv.1 vU hr
        have po : p ∈ ord := (mem_ord_of_U hU).mpr pU
        have pv := up.2.2 p pU ndv.1 hp
        have pin : p ∈ npre.map (fun e => e.1) := parent_before nd ordSplit po pv.1 pv.2
        obtain ⟨ndp, hndp, e1⟩ := List.mem_map.mp pin
        have ndpF : ndp ∈ F := by
          rw [hF]
          exact List.mem_append_left _ hndp
        have inKids : ndv.1 ∈ ndp.2.2 := ((hFo.2 ndp ndpF).2.2 _).mpr (by rw [e1]; exact hp)
        exact ck ndp hndp _ inKids
    obtain ⟨e, eT, e1, ea⟩ := assocL_hit G ndv.1 ([] : List (List V)) T hasEntry
    have ok : KeysOK G U ord ndv.1 (assocL (oracleOf G) ndv.1 [] T) := by
      rw [ea, ← e1]
      exact (inv e eT).2
    obtain ⟨g1, g2, g3, g4⟩ := genNode_inv G nd hU hFo vo ok ndv.2.2 T
      (fun u hu => (kidsMem u).mp hu) inv
    have sumSplit : (F.map kl).sum = (npre.map kl).sum + (kl ndv + (t.map kl).sum) := by
      rw [hF]
      simp
    have hF' : F = (npre ++ [ndv]) ++ t := by
      rw [hF]
      simp
    have cover' : ∀ ndp, ndp ∈ npre ++ [ndv] → ∀ u, u ∈ ndp.2.2 →
        ∃ e, e ∈ genNodeL (oracleOf G) F ndv.1 (assocL (oracleOf G) ndv.1 [] T) ndv.2.2 T ∧
          e.1 = u := by
      intro ndp hndp u hu
      rcases List.mem_append.mp hndp with h | h
      · obtain ⟨e', he', h'⟩ := ck ndp h u hu
        exact ⟨e', g2 e' he', h'⟩
      · rw [List.mem_singleton.mp h] at hu
        exact g3 u hu
    have len' : (genNodeL (oracleOf G) F ndv.1 (assocL (oracleOf G) ndv.1 [] T) ndv.2.2
        T).length = rs.length + ((npre ++ [ndv]).map kl).sum := by
      rw [g4, len]
      simp [kl]
      omega
    obtain ⟨r1, r2, r3, r4, r5⟩ := forward_inv nd hU hFo N M TL hN hM rs hrs hTL t
      (npre ++ [ndv]) _ hF' g1
      (fun r hr => by
        obtain ⟨e', he', h'⟩ := cr r hr
        exact ⟨e', g2 e' he', h'⟩) cover' len'
    refine ⟨⟨?_, hM _ vo _ ok, ?_, ?_, r1⟩, r2, r3, r4, r5⟩
    · rw [len]
      omega
    · intro K hK
      obtain ⟨P, _, eK⟩ := (ok.2 K).mp hK
      rw [eK]
      exact (length_sortSet_le P).trans hN
    · intro u hu
      have huc := (kidsMem u).mp hu
      have uo : u ∈ ord := child_mem_ord G huc
      have key := genKid_keys G nd hU vo huc ok
      rw [← nodeD_eq G hFo uo] at key
      exact hM u uo _ key

/-! ## The entries -/

theorem powerset_single (v : V) : ({v} : Finset V).powerset = {∅, {v}} := by
  ext E
  rw [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]

/-- The sum of function 217 over a list of children of `v`: the sum of the values `f_u` at the
sets of Eq. (5), and the conjunction of their flags, provided the tables of the children are
correct. -/
theorem sum_math {U : Finset V} {ord : List V} {F : List (V × List V × List V)}
    (nd : ord.Nodup) (hU : ord.toFinset = U) (hFo : ForestOf G U ord F) (A : Finset V)
    (VT : List (V × List (Row V))) {v : V} (hv : v ∈ ord) {P : Finset V}
    (hP : Obtained G U ord v P) (e : Bool) (E : Finset V)
    (hE : (e = false ∧ E = ∅) ∨ (e = true ∧ E = {v} ∧ v ∉ P))
    (child : ∀ u, u ∈ children G ord v → ∀ Q, Obtained G U ord u Q → ∃ f,
      lookL (oracleOf G) (sortSet Q) (assocL (oracleOf G) u [] VT) =
        some (tableValue G ord u Q, f) ∧ (f = true ↔ InQ G U ord A u Q)) :
    ∀ ks : List V, (∀ u, u ∈ ks → u ∈ children G ord v) → ∃ f,
      sumKidsL (oracleOf G) F VT v (sortSet P) e ks =
        ((ks.map (fun u => tableValue G ord u (projection G U ord u P E))).sum, f) ∧
      (f = true ↔ ∀ u, u ∈ ks → InQ G U ord A u (projection G U ord u P E))
  | [], _ => ⟨true, rfl, by simp⟩
  | u :: t, hk => by
    have hu := hk u List.mem_cons_self
    have uo : u ∈ ord := child_mem_ord G hu
    obtain ⟨fr, er, ir⟩ := sum_math nd hU hFo A VT hv hP e E hE child t
      (fun w hw => hk w (List.mem_cons_of_mem _ hw))
    have allowed : E ⊆ {v} \ P := by
      rcases hE with ⟨_, h⟩ | ⟨_, h, hvP⟩
      · rw [h]
        exact Finset.empty_subset _
      · rw [h]
        intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self v, hvP⟩
    have projEq : projL (oracleOf G) v e (sortSet P) (nodeD (oracleOf G) F u) =
        sortSet (projection G U ord u P E) := by
      rw [nodeD_eq G hFo uo]
      rcases hE with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
      · rw [h1, h2]
        exact proj_false G U ord v u P
      · rw [h1, h2]
        exact proj_true G nd hU hu P
    obtain ⟨f', hl, hf'⟩ := child u hu _ (Obtained.child hP hu allowed)
    have hlook : lookL (oracleOf G) (projL (oracleOf G) v e (sortSet P) (nodeD (oracleOf G) F u))
        (assocL (oracleOf G) u [] VT) =
        some (tableValue G ord u (projection G U ord u P E), f') := by
      rw [projEq]
      exact hl
    refine ⟨f' && fr, ?_, ?_⟩
    · have ev : sumKidsL (oracleOf G) F VT v (sortSet P) e (u :: t) =
          (tableValue G ord u (projection G U ord u P E) +
            (sumKidsL (oracleOf G) F VT v (sortSet P) e t).1,
            f' && (sumKidsL (oracleOf G) F VT v (sortSet P) e t).2) := by
        simp only [sumKidsL, hlook]
      rw [ev, er]
      simp only [List.map_cons, List.sum_cons]
    · rw [Bool.and_eq_true, hf', ir]
      constructor
      · rintro ⟨h1, h2⟩ w hw
        rcases List.mem_cons.mp hw with h | h
        · rw [h]
          exact h1
        · exact h2 w h
      · intro h
        exact ⟨h u List.mem_cons_self, fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

/-- `|E|` plus the list sum over the children is `choiceValue`, the value
`|E| + Σ_{u ∈ C_v} f_u(P_u(E))` of the choice `E` in Eq. (8). -/
theorem cv_list {U : Finset V} {ord : List V} {v : V} {kids : List V} (kidsNd : kids.Nodup)
    (kidsMem : ∀ u, u ∈ kids ↔ u ∈ children G ord v) (P E : Finset V) :
    E.card + (kids.map (fun u => tableValue G ord u (projection G U ord u P E))).sum =
      choiceValue G U ord v P E := by
  have ek : kids.toFinset = children G ord v := by
    ext u
    rw [List.mem_toFinset]
    exact kidsMem u
  unfold choiceValue
  rw [← ek, List.sum_toFinset _ kidsNd]

/-- paper.tex 1076-1077 and lem:score: function 218 computes `f_v(P)` and the flag of `Q_v` for a
set `P` obtained at `v`, from correct tables of the children; the two sums it forms are at
most `|V(G)|`. -/
theorem entry_math {U : Finset V} {ord : List V} {F : List (V × List V × List V)}
    (nd : ord.Nodup) (hU : ord.toFinset = U) (hFo : ForestOf G U ord F) (A : Finset V)
    (VT : List (V × List (Row V))) {v : V} (hv : v ∈ ord) {kids : List V}
    (kidsNd : kids.Nodup) (kidsMem : ∀ u, u ∈ kids ↔ u ∈ children G ord v) {P : Finset V}
    (hP : Obtained G U ord v P)
    (child : ∀ u, u ∈ children G ord v → ∀ Q, Obtained G U ord u Q → ∃ f,
      lookL (oracleOf G) (sortSet Q) (assocL (oracleOf G) u [] VT) =
        some (tableValue G ord u Q, f) ∧ (f = true ↔ InQ G U ord A u Q)) :
    EntryOK (oracleOf G) (Fintype.card V) F VT v (sortSet P) kids ∧
      ∃ f, entryL (oracleOf G) F VT (sortSet A) v (sortSet P) kids =
          (tableValue G ord v P, f) ∧ (f = true ↔ InQ G U ord A v P) := by
  have vU : v ∈ U := (mem_ord_of_U hU).mp hv
  have fs := (forestSize_holds G U ord ⟨nd, hU⟩).2 v vU P
  have hPf := (Alg.obtained_sound G nd hU hP).2
  have sv := Alg.score_value G nd hU hv P
  have sf := Alg.score_flag G nd hU hv hPf A
  obtain ⟨f0, e0, i0⟩ := sum_math G nd hU hFo A VT hv hP false ∅ (Or.inl ⟨rfl, rfl⟩) child kids
    (fun u hu => (kidsMem u).mp hu)
  have c0 := cv_list G (U := U) kidsNd kidsMem P ∅
  rw [Finset.card_empty, Nat.zero_add] at c0
  have b0 := fs ∅ (Finset.empty_subset _)
  have i0' : f0 = true ↔ ∀ u, u ∈ children G ord v → InQ G U ord A u (projection G U ord u P ∅) := by
    rw [i0]
    exact ⟨fun h u hu => h u ((kidsMem u).mpr hu), fun h u hu => h u ((kidsMem u).mp hu)⟩
  have s0 : (sumKidsL (oracleOf G) F VT v (sortSet P) false kids).1 =
      choiceValue G U ord v P ∅ := by
    rw [e0]
    exact c0
  by_cases hvP : v ∈ P
  · have hq : memQ (oracleOf G) (sortSet P) v = true := by
      rw [memQ_oracle]
      exact decide_eq_true (tab_mem_sortSet.mpr hvP)
    have empty : ({v} : Finset V) \ P = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hvP)
    rw [empty, Finset.powerset_empty, Finset.sup_singleton] at sv
    rw [empty] at sf
    refine ⟨⟨by rw [s0]; exact b0, fun h => absurd hq (by rw [h]; simp)⟩, f0, ?_, ?_⟩
    · have ev : entryL (oracleOf G) F VT (sortSet A) v (sortSet P) kids =
          sumKidsL (oracleOf G) F VT v (sortSet P) false kids := by
        simp only [entryL, hq, cond_true]
      rw [ev, e0, c0, sv]
    · rw [sf, i0']
      constructor
      · intro h
        exact ⟨∅, Finset.Subset.refl _, sv.symm, Finset.disjoint_empty_left _, h⟩
      · rintro ⟨E, hE, _, _, h⟩
        rw [Finset.subset_empty.mp hE] at h
        exact h
  · have hq : memQ (oracleOf G) (sortSet P) v = false := by
      rw [memQ_oracle]
      exact decide_eq_false (fun m => hvP (tab_mem_sortSet.mp m))
    have single : ({v} : Finset V) \ P = {v} := by
      ext z
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, by rw [h]; exact hvP⟩
    obtain ⟨f1, e1, i1⟩ := sum_math G nd hU hFo A VT hv hP true {v} (Or.inr ⟨rfl, rfl, hvP⟩) child
      kids (fun u hu => (kidsMem u).mp hu)
    have c1 := cv_list G (U := U) kidsNd kidsMem P {v}
    rw [Finset.card_singleton] at c1
    have b1 := fs {v} (by rw [single])
    have i1' : f1 = true ↔
        ∀ u, u ∈ children G ord v → InQ G U ord A u (projection G U ord u P {v}) := by
      rw [i1]
      exact ⟨fun h u hu => h u ((kidsMem u).mpr hu), fun h u hu => h u ((kidsMem u).mp hu)⟩
    have s1 : 1 + (sumKidsL (oracleOf G) F VT v (sortSet P) true kids).1 =
        choiceValue G U ord v P {v} := by
      rw [e1]
      exact c1
    rw [single, powerset_single, Finset.sup_insert, Finset.sup_singleton] at sv
    rw [single] at sf
    have sv' : tableValue G ord v P = max (choiceValue G U ord v P ∅) (choiceValue G U ord v P {v}) :=
      sv
    refine ⟨⟨by rw [s0]; exact b0, fun _ => by rw [s1]; exact b1⟩, ?_⟩
    have ev : entryL (oracleOf G) F VT (sortSet A) v (sortSet P) kids =
        contL (choiceValue G U ord v P ∅) f0 (choiceValue G U ord v P {v})
          (bif memQ (oracleOf G) (sortSet A) v then false else f1) := by
      simp only [entryL, hq, cond_false]
      rw [s1, s0, e0, e1]
    have hA : memQ (oracleOf G) (sortSet A) v = decide (v ∈ A) := by
      rw [memQ_oracle]
      exact decide_eq_decide.mpr tab_mem_sortSet
    have flag1 : (bif memQ (oracleOf G) (sortSet A) v then false else f1) = true ↔
        v ∉ A ∧ ∀ u, u ∈ children G ord v → InQ G U ord A u (projection G U ord u P {v}) := by
      rw [hA]
      by_cases hvA : v ∈ A
      · rw [decide_eq_true hvA]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          exact absurd hvA h.1
      · rw [decide_eq_false hvA]
        show f1 = true ↔ _
        rw [i1']
        exact ⟨fun h => ⟨hvA, h⟩, fun h => h.2⟩
    have sfl : InQ G U ord A v P ↔
        (choiceValue G U ord v P ∅ = tableValue G ord v P ∧ f0 = true) ∨
        (choiceValue G U ord v P {v} = tableValue G ord v P ∧
          (bif memQ (oracleOf G) (sortSet A) v then false else f1) = true) := by
      rw [sf, i0', flag1]
      constructor
      · rintro ⟨E, hE, hval, hdis, hkids⟩
        rcases Finset.subset_singleton_iff.mp hE with h | h
        · rw [h] at hval hkids
          exact Or.inl ⟨hval, hkids⟩
        · rw [h] at hval hkids hdis
          exact Or.inr ⟨hval, Finset.disjoint_singleton_left.mp hdis, hkids⟩
      · rintro (⟨hval, hkids⟩ | ⟨hval, hvA, hkids⟩)
        · exact ⟨∅, Finset.empty_subset _, hval, Finset.disjoint_empty_left _, hkids⟩
        · exact ⟨{v}, Finset.Subset.refl _, hval, Finset.disjoint_singleton_left.mpr hvA, hkids⟩
    rw [ev]
    generalize (bif memQ (oracleOf G) (sortSet A) v then false else f1) = g1 at sfl ⊢
    generalize choiceValue G U ord v P ∅ = a0 at sv' sfl ⊢
    generalize choiceValue G U ord v P {v} = a1 at sv' sfl ⊢
    generalize tableValue G ord v P = tv at sv' sfl ⊢
    by_cases h : a0 < a1
    · refine ⟨g1, ?_, ?_⟩
      · simp only [contL, if_pos h]
        rw [sv', max_eq_right (Nat.le_of_lt h)]
      · rw [sfl]
        constructor
        · intro hg
          exact Or.inr ⟨by rw [sv', max_eq_right (Nat.le_of_lt h)], hg⟩
        · rintro (⟨hval, _⟩ | ⟨_, hg⟩)
          · exfalso
            rw [sv', max_eq_right (Nat.le_of_lt h)] at hval
            omega
          · exact hg
    · by_cases h2 : a0 = a1
      · refine ⟨f0 || g1, ?_, ?_⟩
        · simp only [contL, if_neg h, if_pos h2]
          rw [sv', h2, max_self]
        · rw [sfl, Bool.or_eq_true]
          have t0 : a0 = tv := by rw [sv', h2, max_self]
          have t1 : a1 = tv := by rw [← h2]; exact t0
          constructor
          · rintro (hg | hg)
            · exact Or.inl ⟨t0, hg⟩
            · exact Or.inr ⟨t1, hg⟩
          · rintro (⟨_, hg⟩ | ⟨_, hg⟩)
            · exact Or.inl hg
            · exact Or.inr hg
      · have gt : a1 < a0 := by omega
        refine ⟨f0, ?_, ?_⟩
        · simp only [contL, if_neg h, if_neg h2]
          rw [sv', max_eq_left (Nat.le_of_lt gt)]
        · rw [sfl]
          constructor
          · intro hg
            exact Or.inl ⟨by rw [sv', max_eq_left (Nat.le_of_lt gt)], hg⟩
          · rintro (⟨_, hg⟩ | ⟨hval, _⟩)
            · exact hg
            · exfalso
              rw [sv', max_eq_left (Nat.le_of_lt gt)] at hval
              omega

/-- paper.tex 1080, 1696: the second pass. For every vertex of the processed part of the
ordering and every set `P` obtained there, the table holds the entry `(f_v(P), [P ∈ Q_v])`;
every set looked up at a child is found, and the sums stay within `|V(G)|`. -/
theorem backward_inv {U : Finset V} {ord : List V} {F : List (V × List V × List V)}
    (nd : ord.Nodup) (hU : ord.toFinset = U) (hFo : ForestOf G U ord F) (N M : ℕ)
    (hN : Fintype.card V ≤ N) (A : Finset V) (T : List (V × List (List V)))
    (hT : ∀ v, v ∈ ord → KeysOK G U ord v (assocL (oracleOf G) v [] T))
    (hM : ∀ v, v ∈ ord → ∀ Ks, KeysOK G U ord v Ks → Ks.length ≤ M) :
    ∀ (nsuf npre : List (V × List V × List V)), F = npre ++ nsuf →
      BackOK (oracleOf G) N M (Fintype.card V) F T (sortSet A) nsuf ∧
        ∀ ndw, ndw ∈ nsuf → ∀ P, Obtained G U ord ndw.1 P → ∃ f,
          lookL (oracleOf G) (sortSet P)
              (assocL (oracleOf G) ndw.1 [] (backwardL (oracleOf G) F T (sortSet A) nsuf)) =
            some (tableValue G ord ndw.1 P, f) ∧ (f = true ↔ InQ G U ord A ndw.1 P)
  | [], npre, _ => ⟨trivial, fun _ h => absurd h (by simp)⟩
  | ndv :: t, npre, hF => by
    have up := uniqueParent_holds G U ord ⟨nd, hU⟩
    have hF' : F = (npre ++ [ndv]) ++ t := by
      rw [hF]
      simp
    obtain ⟨b1, b2⟩ := backward_inv nd hU hFo N M hN A T hT hM t (npre ++ [ndv]) hF'
    have mem : ndv ∈ F := by
      rw [hF]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, kidsNd, kidsMem⟩ := hFo.2 ndv mem
    have ordSplit : ord = npre.map (fun e => e.1) ++ ndv.1 :: t.map (fun e => e.1) := by
      rw [← hFo.1, hF]
      simp
    have vo : ndv.1 ∈ ord := by
      rw [ordSplit]
      exact List.mem_append_right _ List.mem_cons_self
    have vU : ndv.1 ∈ U := (mem_ord_of_U hU).mp vo
    have ok := hT ndv.1 vo
    have fresh := (split_fresh nd ordSplit).2
    have child : ∀ u, u ∈ children G ord ndv.1 → ∀ Q, Obtained G U ord u Q → ∃ f,
        lookL (oracleOf G) (sortSet Q)
            (assocL (oracleOf G) u [] (backwardL (oracleOf G) F T (sortSet A) t)) =
          some (tableValue G ord u Q, f) ∧ (f = true ↔ InQ G U ord A u Q) := by
      intro u hu Q hQ
      have pv := up.2.2 ndv.1 vU u hu
      have lat := pv.2
      rw [later_split nd ordSplit] at lat
      have uin : u ∈ t.map (fun e => e.1) := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp lat) with h | h
        · exact absurd h pv.1
        · exact h
      obtain ⟨ndu, hndu, eu⟩ := List.mem_map.mp uin
      have r := b2 ndu hndu Q (by rw [eu]; exact hQ)
      rw [eu] at r
      exact r
    have entries : ∀ P, Obtained G U ord ndv.1 P →
        EntryOK (oracleOf G) (Fintype.card V) F (backwardL (oracleOf G) F T (sortSet A) t) ndv.1
            (sortSet P) ndv.2.2 ∧
          ∃ f, entryL (oracleOf G) F (backwardL (oracleOf G) F T (sortSet A) t) (sortSet A)
              ndv.1 (sortSet P) ndv.2.2 = (tableValue G ord ndv.1 P, f) ∧
            (f = true ↔ InQ G U ord A ndv.1 P) :=
      fun P hP => entry_math G nd hU hFo A _ vo kidsNd kidsMem hP child
    have step : backwardL (oracleOf G) F T (sortSet A) (ndv :: t) =
        (ndv.1, rowsForL (oracleOf G) F (backwardL (oracleOf G) F T (sortSet A) t) (sortSet A)
          ndv.1 ndv.2.2 (assocL (oracleOf G) ndv.1 [] T)) ::
          backwardL (oracleOf G) F T (sortSet A) t := rfl
    refine ⟨⟨b1, hM _ vo _ ok, ?_⟩, ?_⟩
    · intro K hK
      obtain ⟨P, hP, eK⟩ := (ok.2 K).mp hK
      rw [eK]
      exact ⟨(length_sortSet_le P).trans hN, (entries P hP).1⟩
    · intro ndw hw P hP
      rw [step]
      rcases List.mem_cons.mp hw with h | h
      · rw [h] at hP ⊢
        rw [assocL_self]
        obtain ⟨_, f, ef, hf⟩ := entries P hP
        refine ⟨f, ?_, hf⟩
        rw [look_rows G _ _ _ _ _ (sortSet P) _ ((ok.2 _).mpr ⟨P, hP, rfl⟩), ef]
      · have ne : ndw.1 ≠ ndv.1 := by
          intro e
          apply fresh
          rw [← e]
          exact List.mem_map.mpr ⟨ndw, h, rfl⟩
        rw [assocL_other G ne]
        exact b2 ndw h P hP

/-! ## The whole dynamic program -/

theorem tF_forest {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U) :
    ForestOf G U ord (tF G U ord) :=
  forestL_math G nd hU [] ord rfl

theorem tRs_roots {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U) :
    (tRs G ord).Nodup ∧ ∀ r, r ∈ tRs G ord ↔ r ∈ roots G U ord := by
  refine ⟨lasts_comps_nodup (oracleOf G) ord ord nd, fun u => ?_⟩
  have key := lasts_comps G nd ord nd (List.Sublist.refl ord) u
  rw [hU] at key
  unfold roots
  rw [Finset.mem_filter]
  refine key.trans (and_congr_left' ?_)
  rw [← hU]
  exact List.mem_toFinset.symm

/-- The number of sets obtained at a vertex is at most the size of `P_v`. -/
theorem keys_le {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U) {M : ℕ}
    (hM : ∀ v, v ∈ U → (forbiddenFamily G U ord v).card ≤ M) :
    ∀ v, v ∈ ord → ∀ Ks, KeysOK G U ord v Ks → Ks.length ≤ M := by
  intro v hv Ks ok
  have vU : v ∈ U := (mem_ord_of_U hU).mp hv
  have c1 : Ks.toFinset.card = Ks.length := List.toFinset_card_of_nodup ok.1
  have c2 : Ks.toFinset.card ≤ (forbiddenFamily G U ord v).card := by
    apply Finset.card_le_card_of_injOn List.toFinset
    · intro K hK
      obtain ⟨P, hP, eK⟩ := (ok.2 K).mp (List.mem_toFinset.mp hK)
      show K.toFinset ∈ forbiddenFamily G U ord v
      rw [eK, toFinset_sortSet]
      exact (Alg.obtained_sound G nd hU hP).2
    · intro K hK K' hK' e
      obtain ⟨P, _, eK⟩ := (ok.2 K).mp (List.mem_toFinset.mp hK)
      obtain ⟨P', _, eK'⟩ := (ok.2 K').mp (List.mem_toFinset.mp hK')
      have e' : K.toFinset = K'.toFinset := e
      rw [eK, eK', toFinset_sortSet, toFinset_sortSet] at e'
      rw [eK, eK', e']
  have := hM v vU
  omega

theorem tF_kl_sum {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U) :
    ((tF G U ord).map kl).sum ≤ Fintype.card V := by
  have hFo := tF_forest G nd hU
  have e1 : (tF G U ord).map kl =
      (tF G U ord).map (fun e => (children G ord e.1).card) := by
    apply List.map_congr_left
    intro e he
    obtain ⟨_, kn, km⟩ := hFo.2 e he
    have ek : e.2.2.toFinset = children G ord e.1 := by
      ext u
      rw [List.mem_toFinset]
      exact km u
    show e.2.2.length = (children G ord e.1).card
    rw [← ek, List.toFinset_card_of_nodup kn]
  have e2 : (tF G U ord).map (fun e => (children G ord e.1).card) =
      ord.map (fun v => (children G ord v).card) := by
    have k : ((tF G U ord).map (fun e => e.1)).map (fun v => (children G ord v).card) =
        (tF G U ord).map (fun e => (children G ord e.1).card) := List.map_map
    rw [← k, hFo.1]
  rw [e1, e2, ← List.sum_toFinset _ nd, hU]
  exact (forestSize_holds G U ord ⟨nd, hU⟩).1

/-- The facts about the two passes on a graph, for an ordering `ord` of `U` and a bound `M`
on the sizes of the families `P_v`: the size and sum conditions of `CostTabA` hold with
`N = n = |V(G)|` and `TL = 2 |V(G)|`, and the tables are correct. -/
theorem tables_math {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U)
    (A : Finset V) {M : ℕ} (hM : ∀ v, v ∈ U → (forbiddenFamily G U ord v).card ≤ M) :
    FSmall (Fintype.card V) (tF G U ord) ∧
      FwdOK (oracleOf G) (Fintype.card V) M (2 * Fintype.card V) (tF G U ord) (tF G U ord)
        (initL (tRs G ord)) ∧
      (tT G U ord).length ≤ 2 * Fintype.card V ∧
      BackOK (oracleOf G) (Fintype.card V) M (Fintype.card V) (tF G U ord) (tT G U ord)
        (sortSet A) (tF G U ord) ∧
      (∀ v, v ∈ ord → KeysOK G U ord v (assocL (oracleOf G) v [] (tT G U ord))) ∧
      ∀ v, v ∈ ord → ∀ P, Obtained G U ord v P → ∃ f,
        lookL (oracleOf G) (sortSet P) (assocL (oracleOf G) v [] (tVT G U A ord)) =
          some (tableValue G ord v P, f) ∧ (f = true ↔ InQ G U ord A v P) := by
  have hFo := tF_forest G nd hU
  obtain ⟨rsNd, rsMem⟩ := tRs_roots G nd hU
  have hK := keys_le G nd hU hM
  have klSum := tF_kl_sum G nd hU
  have rsLen : (tRs G ord).length ≤ Fintype.card V := List.Nodup.length_le_card rsNd
  have small : FSmall (Fintype.card V) (tF G U ord) := by
    refine ⟨?_, ?_⟩
    · have e : (tF G U ord).length = ord.length := by
        have k := congrArg List.length hFo.1
        rw [List.length_map] at k
        exact k
      rw [e]
      exact List.Nodup.length_le_card nd
    · intro e he
      obtain ⟨d, kn, _⟩ := hFo.2 e he
      refine ⟨?_, List.Nodup.length_le_card kn⟩
      rw [d]
      exact length_sortSet_le _
  have inv0 : TInv G U ord (initL (tRs G ord)) := by
    have k : ∀ rs : List V, (∀ r, r ∈ rs → r ∈ roots G U ord) → TInv G U ord (initL rs) := by
      intro rs
      induction rs with
      | nil =>
        intro _ e he
        exact absurd he (by simp [initL])
      | cons r t ih =>
        intro hr e he
        have he' : e ∈ (r, [[]]) :: initL t := he
        rcases List.mem_cons.mp he' with h | h
        · rw [h]
          have root := hr r List.mem_cons_self
          refine ⟨(mem_ord_of_U hU).mpr ((Alg.mem_roots G).mp root).1,
            List.nodup_singleton _, fun K => ?_⟩
          rw [List.mem_singleton]
          constructor
          · intro eK
            exact ⟨∅, Obtained.root root, by rw [eK, tab_sortSet_empty]⟩
          · rintro ⟨P, hP, eK⟩
            rw [eK, (obt_root G nd hU root).mp hP, tab_sortSet_empty]
        · exact ih (fun w hw => hr w (List.mem_cons_of_mem _ hw)) e h
    exact k _ (fun r hr => (rsMem r).mp hr)
  have cov0 : ∀ r, r ∈ tRs G ord → ∃ e, e ∈ initL (tRs G ord) ∧ e.1 = r := by
    have k : ∀ rs : List V, ∀ r, r ∈ rs → ∃ e, e ∈ initL rs ∧ e.1 = r := by
      intro rs
      induction rs with
      | nil =>
        intro r hr
        exact absurd hr (by simp)
      | cons a t ih =>
        intro r hr
        rcases List.mem_cons.mp hr with h | h
        · exact ⟨(a, [[]]), List.mem_cons_self, h.symm⟩
        · obtain ⟨e, he, h'⟩ := ih r h
          exact ⟨e, List.mem_cons_of_mem _ he, h'⟩
    exact k _
  have len0 : (initL (tRs G ord)).length = (tRs G ord).length + (([] : List (V × List V × List V)).map kl).sum := by
    have k : ∀ rs : List V, (initL rs).length = rs.length := by
      intro rs
      induction rs with
      | nil => rfl
      | cons a t ih => exact congrArg Nat.succ ih
    rw [k]
    rfl
  obtain ⟨f1, f2, f3, f4, f5⟩ := forward_inv G nd hU hFo (Fintype.card V) M (2 * Fintype.card V)
    (Nat.le_refl _) hK (tRs G ord) rsMem (by omega) (tF G U ord) [] (initL (tRs G ord)) rfl inv0
    cov0 (fun _ h => absurd h (by simp)) len0
  have hT : ∀ v, v ∈ ord → KeysOK G U ord v (assocL (oracleOf G) v [] (tT G U ord)) := by
    intro v hv
    have up := uniqueParent_holds G U ord ⟨nd, hU⟩
    have vU : v ∈ U := (mem_ord_of_U hU).mp hv
    have hasEntry : ∃ e, e ∈ tT G U ord ∧ e.1 = v := by
      by_cases hr : v ∈ roots G U ord
      · exact f3 v ((rsMem v).mpr hr)
      · obtain ⟨p, ⟨pU, hp⟩, _⟩ := up.1 v vU hr
        obtain ⟨ndp, hndp, e1⟩ := forest_node G hFo ((mem_ord_of_U hU).mpr pU)
        exact f4 ndp hndp v (((hFo.2 ndp hndp).2.2 v).mpr (by rw [e1]; exact hp))
    obtain ⟨e, eT, e1, ea⟩ := assocL_hit G v ([] : List (List V)) (tT G U ord) hasEntry
    rw [ea, ← e1]
    exact (f2 e eT).2
  obtain ⟨b1, b2⟩ := backward_inv G nd hU hFo (Fintype.card V) M (Nat.le_refl _) A (tT G U ord)
    hT hK (tF G U ord) [] rfl
  refine ⟨small, f1, ?_, b1, hT, ?_⟩
  · have e : (tT G U ord).length = (tRs G ord).length + ((tF G U ord).map kl).sum := f5
    omega
  · intro v hv P hP
    obtain ⟨ndw, hndw, e1⟩ := forest_node G hFo hv
    have r := b2 ndw hndw P (by rw [e1]; exact hP)
    rw [e1] at r
    exact r

/-- paper.tex 1086 and eq:result: the answer of the program is `tableAnswer`. -/
theorem tables_answer_iff {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (hU : ord.toFinset = U) (A : Finset V) {M : ℕ}
    (hM : ∀ v, v ∈ U → (forbiddenFamily G U ord v).card ≤ M) :
    tablesL (oracleOf G) (sortSet U) (sortSet A) ord = true ↔ tableAnswer G U ord A := by
  obtain ⟨_, _, _, _, _, look⟩ := tables_math G nd hU A hM
  obtain ⟨_, rsMem⟩ := tRs_roots G nd hU
  have e : tablesL (oracleOf G) (sortSet U) (sortSet A) ord =
      answerL (oracleOf G) (tVT G U A ord) (tRs G ord) := rfl
  rw [e, answer_iff]
  unfold tableAnswer
  constructor
  · intro h v hv
    have vo : v ∈ ord := (mem_ord_of_U hU).mpr ((Alg.mem_roots G).mp hv).1
    obtain ⟨s, hs⟩ := h v ((rsMem v).mpr hv)
    obtain ⟨f, hl, hf⟩ := look v vo ∅ (Obtained.root hv)
    rw [tab_sortSet_empty, hs] at hl
    have ef : f = true := by
      have k := Option.some.inj hl
      exact (congrArg Prod.snd k).symm
    have hPf := (Alg.obtained_sound G nd hU (Obtained.root hv)).2
    exact (Alg.computed_spec G nd hU A vo hPf).2.mpr (hf.mp ef)
  · intro h r hr
    have root := (rsMem r).mp hr
    have vo : r ∈ ord := (mem_ord_of_U hU).mpr ((Alg.mem_roots G).mp root).1
    obtain ⟨f, hl, hf⟩ := look r vo ∅ (Obtained.root root)
    have hPf := (Alg.obtained_sound G nd hU (Obtained.root root)).2
    have ef : f = true := hf.mpr ((Alg.computed_spec G nd hU A vo hPf).2.mp (h r root))
    rw [tab_sortSet_empty, ef] at hl
    exact ⟨_, hl⟩

/-- paper.tex 1068-1080, the refinement to `storedEntry`: the family stored at `v` by the first
pass contains `sortSet P` exactly when `storedEntry` is defined at `P`, and then a search for
`sortSet P` in the table at `v` returns that entry. -/
theorem tables_stored {U : Finset V} {ord : List V} (nd : ord.Nodup) (hU : ord.toFinset = U)
    (A : Finset V) {M : ℕ} (hM : ∀ v, v ∈ U → (forbiddenFamily G U ord v).card ≤ M) {v : V}
    (hv : v ∈ ord) (P : Finset V) :
    (sortSet P ∈ assocL (oracleOf G) v [] (tT G U ord) ↔
        (storedEntry G U ord A v P).isSome = true) ∧
      ∀ x, storedEntry G U ord A v P = some x →
        lookL (oracleOf G) (sortSet P) (assocL (oracleOf G) v [] (tVT G U A ord)) = some x := by
  obtain ⟨_, _, _, _, keys, look⟩ := tables_math G nd hU A hM
  have ok := keys v hv
  have memIff : sortSet P ∈ assocL (oracleOf G) v [] (tT G U ord) ↔ Obtained G U ord v P := by
    rw [ok.2]
    constructor
    · rintro ⟨Q, hQ, e⟩
      rw [sortSet_inj e]
      exact hQ
    · intro h
      exact ⟨P, h, rfl⟩
  constructor
  · rw [memIff]
    unfold storedEntry
    constructor
    · intro h
      rw [if_pos h]
      rfl
    · intro h
      by_contra hn
      rw [if_neg hn] at h
      exact absurd h (by simp)
  · intro x hx
    unfold storedEntry at hx
    by_cases h : Obtained G U ord v P
    · rw [if_pos h] at hx
      obtain ⟨f, hl, hf⟩ := look v hv P h
      have hPf := (Alg.obtained_sound G nd hU h).2
      obtain ⟨c1, c2⟩ := Alg.computed_spec G nd hU A hv hPf
      have ex : x = computedTables G U ord A v P := (Option.some.inj hx).symm
      rw [hl, ex]
      have e2 : f = (computedTables G U ord A v P).2 := by
        cases hc : (computedTables G U ord A v P).2 with
        | true => exact hf.mpr (c2.mp hc)
        | false =>
          cases f with
          | true =>
            have k := c2.mpr (hf.mp rfl)
            rw [hc] at k
            exact absurd k (by simp)
          | false => rfl
      rw [e2, ← c1]
    · rw [if_neg h] at hx
      exact absurd hx (by simp)

end Graph

end EHFPaper.Lang
