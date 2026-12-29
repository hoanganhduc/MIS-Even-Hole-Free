import Statements.PaperDefs
import Statements.CostProg

/-!
# Operation count of sec:time: the graph search for U(x,r) (paper.tex 1742-1749)

Functions 0-6 of the program (`CostProg`): appending, the vertices outside N[x], the split of
a list by adjacency to a vertex, the graph search, membership, the final filter, and U(x,r)
itself. `union_spec` proves that function 6, on the current vertex set listed in the fixed order,
returns `EHFPaper.unionIn` in the fixed order after at most `41 (|S|+1)^2` steps, on every
graph.
-/

namespace EHFPaper.Lang

open EHFExchange EHFMinimumEdge

/-! ## The tests computed by the functions -/

/-- The test of function 1. -/
def extQ {ι : Type} (o : Oracle ι) (x u : ι) : Bool := !isEq (o.cmp u x) && !o.adj x u

/-- Adjacent to `u`. -/
def adjQ {ι : Type} (o : Oracle ι) (u a : ι) : Bool := o.adj u a

/-- Not adjacent to `u`. -/
def nadjQ {ι : Type} (o : Oracle ι) (u a : ι) : Bool := !o.adj u a

/-- The test of function 4. -/
def memQ {ι : Type} (o : Oracle ι) (re : List ι) (v : ι) : Bool :=
  re.any (fun a => isEq (o.cmp v a))

/-! ## Evaluation of the functions on an arbitrary oracle -/

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Function 0 appends, in at most `4 |xs| + 2` steps. -/
theorem app_spec : ∀ (xs ys : List ι), ∃ c,
    Eval n o prog (argsEnv [encL xs, encL ys]) appBody (encL (xs ++ ys)) c ∧
      c ≤ 4 * xs.length + 2
  | [], ys => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | a :: t, ys => by
    obtain ⟨c1, h1, b1⟩ := app_spec t ys
    refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
      (Eval.letC (vals := [encL t, encL ys]) rfl h1
        (Eval.letA (w := encL (a :: (t ++ ys))) rfl (Eval.ret rfl))), ?_⟩
    simp only [List.length_cons]
    omega

/-- Function 1 filters by `extQ`, in at most `8 |S| + 2` steps. -/
theorem ext_spec (x : ι) : ∀ (S : List ι), ∃ c,
    Eval n o prog (argsEnv [encL S, Val.vtx x]) extBody (encL (S.filter (extQ o x))) c ∧
      c ≤ 8 * S.length + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | u :: t => by
    obtain ⟨c1, h1, b1⟩ := ext_spec x t
    cases he : isEq (o.cmp u x) with
    | true =>
      have e : (u :: t).filter (extQ o x) = t.filter (extQ o x) :=
        List.filter_cons_of_neg (by simp [extQ, he])
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
        (Eval.letC (vals := [encL t, Val.vtx x]) rfl h1
          (Eval.letA (w := Val.bool (isEq (o.cmp u x))) rfl
            (Eval.ifT (congrArg Val.bool he) (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      cases ha : o.adj x u with
      | true =>
        have e : (u :: t).filter (extQ o x) = t.filter (extQ o x) :=
          List.filter_cons_of_neg (by simp [extQ, he, ha])
        rw [e]
        refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
          (Eval.letC (vals := [encL t, Val.vtx x]) rfl h1
            (Eval.letA (w := Val.bool (isEq (o.cmp u x))) rfl
              (Eval.ifF (congrArg Val.bool he)
                (Eval.letA (w := Val.bool (o.adj x u)) rfl
                  (Eval.ifT (congrArg Val.bool ha) (Eval.ret rfl)))))), ?_⟩
        simp only [List.length_cons]
        omega
      | false =>
        have e : (u :: t).filter (extQ o x) = u :: t.filter (extQ o x) :=
          List.filter_cons_of_pos (by simp [extQ, he, ha])
        rw [e]
        refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
          (Eval.letC (vals := [encL t, Val.vtx x]) rfl h1
            (Eval.letA (w := Val.bool (isEq (o.cmp u x))) rfl
              (Eval.ifF (congrArg Val.bool he)
                (Eval.letA (w := Val.bool (o.adj x u)) rfl
                  (Eval.ifF (congrArg Val.bool ha)
                    (Eval.letA (w := encL (u :: t.filter (extQ o x))) rfl
                      (Eval.ret rfl))))))), ?_⟩
        simp only [List.length_cons]
        omega

/-- Function 2 splits by adjacency to `u`, in at most `9 |xs| + 4` steps. -/
theorem split_spec (u : ι) : ∀ (xs : List ι), ∃ c,
    Eval n o prog (argsEnv [encL xs, Val.vtx u]) splitBody
      (Val.pair (encL (xs.filter (adjQ o u))) (encL (xs.filter (nadjQ o u)))) c ∧
      c ≤ 9 * xs.length + 4
  | [] => ⟨_, Eval.caseNil rfl
      (Eval.letA (w := Val.nil) rfl
        (Eval.letA (w := Val.pair Val.nil Val.nil) rfl (Eval.ret rfl))), by simp⟩
  | a :: t => by
    obtain ⟨c1, h1, b1⟩ := split_spec u t
    cases ha : o.adj u a with
    | true =>
      have e1 : (a :: t).filter (adjQ o u) = a :: t.filter (adjQ o u) :=
        List.filter_cons_of_pos (by simp [adjQ, ha])
      have e2 : (a :: t).filter (nadjQ o u) = t.filter (nadjQ o u) :=
        List.filter_cons_of_neg (by simp [nadjQ, ha])
      rw [e1, e2]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letC (vals := [encL t, Val.vtx u]) rfl h1
          (Eval.letA (w := encL (t.filter (adjQ o u))) rfl
            (Eval.letA (w := encL (t.filter (nadjQ o u))) rfl
              (Eval.letA (w := Val.bool (o.adj u a)) rfl
                (Eval.ifT (congrArg Val.bool ha)
                  (Eval.letA (w := encL (a :: t.filter (adjQ o u))) rfl
                    (Eval.letA (w := Val.pair (encL (a :: t.filter (adjQ o u)))
                        (encL (t.filter (nadjQ o u)))) rfl
                      (Eval.ret rfl)))))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e1 : (a :: t).filter (adjQ o u) = t.filter (adjQ o u) :=
        List.filter_cons_of_neg (by simp [adjQ, ha])
      have e2 : (a :: t).filter (nadjQ o u) = a :: t.filter (nadjQ o u) :=
        List.filter_cons_of_pos (by simp [nadjQ, ha])
      rw [e1, e2]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letC (vals := [encL t, Val.vtx u]) rfl h1
          (Eval.letA (w := encL (t.filter (adjQ o u))) rfl
            (Eval.letA (w := encL (t.filter (nadjQ o u))) rfl
              (Eval.letA (w := Val.bool (o.adj u a)) rfl
                (Eval.ifF (congrArg Val.bool ha)
                  (Eval.letA (w := encL (a :: t.filter (nadjQ o u))) rfl
                    (Eval.letA (w := Val.pair (encL (t.filter (adjQ o u)))
                        (encL (a :: t.filter (nadjQ o u)))) rfl
                      (Eval.ret rfl)))))))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 4 tests membership by comparisons, in at most `5 |xs| + 3` steps. -/
theorem mem_spec (v : ι) : ∀ (xs : List ι), ∃ c,
    Eval n o prog (argsEnv [Val.vtx v, encL xs]) memBody (Val.bool (memQ o xs v)) c ∧
      c ≤ 5 * xs.length + 3
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)), by simp⟩
  | a :: t => by
    obtain ⟨c1, h1, b1⟩ := mem_spec v t
    cases he : isEq (o.cmp v a) with
    | true =>
      have e : memQ o (a :: t) v = true := by simp [memQ, he]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letA (w := Val.bool (isEq (o.cmp v a))) rfl
          (Eval.ifT (congrArg Val.bool he) (Eval.ret (congrArg Val.bool he)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : memQ o (a :: t) v = memQ o t v := by simp [memQ, he]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letA (w := Val.bool (isEq (o.cmp v a))) rfl
          (Eval.ifF (congrArg Val.bool he)
            (Eval.letC (vals := [Val.vtx v, encL t]) rfl h1 (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 5 keeps the members of `ext` that occur in `re`, in at most
`|ext| (5 |re| + 9) + 2` steps. -/
theorem keep_spec (re : List ι) : ∀ (ext : List ι), ∃ c,
    Eval n o prog (argsEnv [encL ext, encL re]) keepBody (encL (ext.filter (memQ o re))) c ∧
      c ≤ ext.length * (5 * re.length + 9) + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | v :: t => by
    obtain ⟨c1, h1, b1⟩ := keep_spec re t
    obtain ⟨c2, h2, b2⟩ := mem_spec n o v re
    have ar : (t.length + 1) * (5 * re.length + 9) =
        t.length * (5 * re.length + 9) + (5 * re.length + 9) := by ring
    cases hm : memQ o re v with
    | true =>
      have e : (v :: t).filter (memQ o re) = v :: t.filter (memQ o re) :=
        List.filter_cons_of_pos hm
      rw [e]
      rw [hm] at h2
      refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL t) rfl
        (Eval.letC (vals := [encL t, encL re]) rfl h1
          (Eval.letC (vals := [Val.vtx v, encL re]) rfl h2
            (Eval.ifT rfl
              (Eval.letA (w := encL (v :: t.filter (memQ o re))) rfl (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : (v :: t).filter (memQ o re) = t.filter (memQ o re) :=
        List.filter_cons_of_neg (by simp [hm])
      rw [e]
      rw [hm] at h2
      refine ⟨_, Eval.caseCons (a := Val.vtx v) (b := encL t) rfl
        (Eval.letC (vals := [encL t, encL re]) rfl h1
          (Eval.letC (vals := [Val.vtx v, encL re]) rfl h2
            (Eval.ifF rfl (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- The two parts of a split have the length of the list together. -/
theorem split_length (u : ι) : ∀ (xs : List ι),
    (xs.filter (adjQ o u)).length + (xs.filter (nadjQ o u)).length = xs.length
  | [] => rfl
  | a :: t => by
    have ih := split_length u t
    cases ha : o.adj u a with
    | true =>
      rw [List.filter_cons_of_pos (by simp [adjQ, ha] : adjQ o u a = true),
        List.filter_cons_of_neg (by simp [nadjQ, ha] : ¬ nadjQ o u a = true)]
      simp only [List.length_cons]
      omega
    | false =>
      rw [List.filter_cons_of_neg (by simp [adjQ, ha] : ¬ adjQ o u a = true),
        List.filter_cons_of_pos (by simp [nadjQ, ha] : nadjQ o u a = true)]
      simp only [List.length_cons]
      omega

end Generic

/-! ## The graph search on a concrete graph -/

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_adjQ (u v : V) (un : List V) :
    v ∈ un.filter (adjQ (oracleOf G) u) ↔ v ∈ un ∧ G.Adj u v := by
  rw [List.mem_filter]
  show v ∈ un ∧ decide (G.Adj u v) = true ↔ v ∈ un ∧ G.Adj u v
  rw [decide_eq_true_iff]

theorem mem_nadjQ (u v : V) (un : List V) :
    v ∈ un.filter (nadjQ (oracleOf G) u) ↔ v ∈ un ∧ ¬ G.Adj u v := by
  rw [List.mem_filter]
  show v ∈ un ∧ (!decide (G.Adj u v)) = true ↔ v ∈ un ∧ ¬ G.Adj u v
  simp

theorem memQ_oracle (re : List V) (v : V) : memQ (oracleOf G) re v = decide (v ∈ re) := by
  induction re with
  | nil => simp [memQ]
  | cons a t ih =>
    have e : memQ (oracleOf G) (a :: t) v =
        (isEq ((oracleOf G).cmp v a) || memQ (oracleOf G) t v) := rfl
    rw [e, ih, oracleOf_isEq]
    simp [List.mem_cons]

theorem extQ_oracle (x u : V) :
    extQ (oracleOf G) x u = decide (u ≠ x ∧ ¬ G.Adj x u) := by
  show (!isEq ((oracleOf G).cmp u x) && !decide (G.Adj x u)) = decide (u ≠ x ∧ ¬ G.Adj x u)
  rw [oracleOf_isEq]
  by_cases h1 : u = x <;> by_cases h2 : G.Adj x u <;> simp [h1, h2]

/-- The invariant of the graph search in the vertex set `E` towards the set `R`, started from
the vertices of `E` that satisfy `P`; `N` bounds the three lists together. -/
structure SearchInv (E R : Finset V) (P : V → Prop) (N : ℕ) (fr un re : List V) : Prop where
  front : ∀ v, v ∈ fr → v ∈ R
  back : ∀ v, v ∈ re → v ∈ R
  cover : ∀ v, v ∈ E → v ∈ fr ∨ v ∈ un ∨ v ∈ re
  unIn : ∀ v, v ∈ un → v ∈ E
  apart : ∀ u, u ∈ re → ∀ v, v ∈ un → ¬ G.Adj u v
  seeds : ∀ v, v ∈ E → P v → v ∈ fr ∨ v ∈ re
  short : fr.length + un.length + re.length ≤ N

/-- One round of the search keeps the invariant. -/
theorem searchInv_step {E R : Finset V} {P : V → Prop} {N : ℕ} {u : V} {fr un re : List V}
    (closed : ∀ a, a ∈ R → ∀ b, b ∈ E → G.Adj a b → b ∈ R)
    (h : SearchInv G E R P N (u :: fr) un re) :
    SearchInv G E R P N (un.filter (adjQ (oracleOf G) u) ++ fr)
      (un.filter (nadjQ (oracleOf G) u)) (u :: re) := by
  have hu : u ∈ R := h.front u List.mem_cons_self
  have hlen := split_length (oracleOf G) u un
  have hshort : (u :: fr).length + un.length + re.length ≤ N := h.short
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with h1 | h1
    · obtain ⟨h2, h3⟩ := (mem_adjQ G u v un).mp h1
      exact closed u hu v (h.unIn v h2) h3
    · exact h.front v (List.mem_cons_of_mem _ h1)
  · intro v hv
    rcases List.mem_cons.mp hv with h1 | h1
    · rw [h1]; exact hu
    · exact h.back v h1
  · intro v hv
    rcases h.cover v hv with h1 | h1 | h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · right; right; rw [h2]; exact List.mem_cons_self
      · left; exact List.mem_append.mpr (Or.inr h2)
    · by_cases a : G.Adj u v
      · left; exact List.mem_append.mpr (Or.inl ((mem_adjQ G u v un).mpr ⟨h1, a⟩))
      · right; left; exact (mem_nadjQ G u v un).mpr ⟨h1, a⟩
    · right; right; exact List.mem_cons_of_mem _ h1
  · intro v hv
    exact h.unIn v ((mem_nadjQ G u v un).mp hv).1
  · intro w hw v hv
    obtain ⟨hv1, hv2⟩ := (mem_nadjQ G u v un).mp hv
    rcases List.mem_cons.mp hw with h1 | h1
    · rw [h1]; exact hv2
    · exact h.apart w h1 v hv1
  · intro v hv pv
    rcases h.seeds v hv pv with h1 | h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · right; rw [h2]; exact List.mem_cons_self
      · left; exact List.mem_append.mpr (Or.inr h2)
    · right; exact List.mem_cons_of_mem _ h1
  · simp only [List.length_append, List.length_cons] at hshort ⊢
    omega

/-- When no reached vertex is left to scan, the scanned vertices are exactly `R`. -/
theorem searchInv_final {E R : Finset V} {P : V → Prop} {N : ℕ} {un re : List V}
    (least : ∀ A : Finset V, (∀ v, v ∈ E → P v → v ∈ A) →
      (∀ a, a ∈ A → ∀ b, b ∈ E → G.Adj a b → b ∈ A) → R ⊆ A)
    (h : SearchInv G E R P N [] un re) : ∀ v, v ∈ re ↔ v ∈ R := by
  intro v
  refine ⟨h.back v, fun hv => ?_⟩
  have sub := least re.toFinset
    (fun w hw pw => by
      rcases h.seeds w hw pw with h1 | h1
      · simp at h1
      · exact List.mem_toFinset.mpr h1)
    (fun a ha b hb ab => by
      rcases h.cover b hb with h1 | h1 | h1
      · simp at h1
      · exact absurd ab (h.apart a (List.mem_toFinset.mp ha) b h1)
      · exact List.mem_toFinset.mpr h1)
  exact List.mem_toFinset.mp (sub hv)

/-- Function 3: started in a state with the invariant and with a clock at least as long as
the two lists `fr` and `un` together, the search returns a list whose members are exactly the
vertices of `R`, in at most `|clock| (13 N + 15) + 2` steps. -/
theorem search_spec (n : ℕ) {E R : Finset V} {P : V → Prop} {N : ℕ}
    (closed : ∀ a, a ∈ R → ∀ b, b ∈ E → G.Adj a b → b ∈ R)
    (least : ∀ A : Finset V, (∀ v, v ∈ E → P v → v ∈ A) →
      (∀ a, a ∈ A → ∀ b, b ∈ E → G.Adj a b → b ∈ A) → R ⊆ A) :
    ∀ (clock fr un re : List V), SearchInv G E R P N fr un re →
      fr.length + un.length ≤ clock.length →
      ∃ (res : List V) (c : ℕ),
        Eval n (oracleOf G) prog (argsEnv [encL clock, encL fr, encL un, encL re]) searchBody
          (encL res) c ∧
        (∀ v, v ∈ res ↔ v ∈ R) ∧ res.length ≤ N ∧ c ≤ clock.length * (13 * N + 15) + 2
  | [], [], un, re, inv, _ =>
    ⟨re, _, Eval.caseNil rfl (Eval.ret rfl), searchInv_final G least inv,
      by have k := inv.short; omega, by simp⟩
  | [], _ :: _, un, re, _, hm => by
    exfalso
    simp only [List.length_cons, List.length_nil] at hm
    omega
  | k :: cl, [], un, re, inv, _ => by
    refine ⟨re, _, Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (Eval.caseNil rfl (Eval.ret rfl)), searchInv_final G least inv, ?_, ?_⟩
    · have j := inv.short
      omega
    · simp only [List.length_cons]
      have ar : (cl.length + 1) * (13 * N + 15) = cl.length * (13 * N + 15) + (13 * N + 15) := by
        ring
      omega
  | k :: cl, u :: fr, un, re, inv, hm => by
    obtain ⟨cs, hs, bs⟩ := split_spec n (oracleOf G) u un
    obtain ⟨ca, ha, ba⟩ := app_spec n (oracleOf G) (un.filter (adjQ (oracleOf G) u)) fr
    have inv' := searchInv_step G closed inv
    have hlen := split_length (oracleOf G) u un
    have hshort : (u :: fr).length + un.length + re.length ≤ N := inv.short
    simp only [List.length_cons] at hm hshort
    obtain ⟨res, cr, hr, r1, r2, r3⟩ := search_spec n closed least cl
      (un.filter (adjQ (oracleOf G) u) ++ fr) (un.filter (nadjQ (oracleOf G) u)) (u :: re) inv'
      (by simp only [List.length_append]; omega)
    refine ⟨res, _, Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (Eval.caseCons (a := Val.vtx u) (b := encL fr) rfl
        (Eval.letC (vals := [encL un, Val.vtx u]) rfl hs
          (Eval.letA (w := encL (un.filter (adjQ (oracleOf G) u))) rfl
            (Eval.letA (w := encL (un.filter (nadjQ (oracleOf G) u))) rfl
              (Eval.letC (vals := [encL (un.filter (adjQ (oracleOf G) u)), encL fr]) rfl ha
                (Eval.letA (w := encL (u :: re)) rfl
                  (Eval.letC (vals := [encL cl, encL (un.filter (adjQ (oracleOf G) u) ++ fr),
                      encL (un.filter (nadjQ (oracleOf G) u)), encL (u :: re)]) rfl hr
                    (Eval.ret rfl)))))))), r1, r2, ?_⟩
    simp only [List.length_cons]
    have ar : (cl.length + 1) * (13 * N + 15) = cl.length * (13 * N + 15) + (13 * N + 15) := by
      ring
    omega

/-- A set that contains `s` and is closed under adjacency inside `E` contains the component
of `s`. -/
theorem region_sub_of_closed {E A : Finset V} {s : V} (hs : s ∈ E) (hA : s ∈ A)
    (closed : ∀ a, a ∈ A → ∀ b, b ∈ E → G.Adj a b → b ∈ A) : region G E s ⊆ A := by
  intro w hw
  obtain ⟨m, p, first, last, inside, edges⟩ :=
    region_conn G E s s (region_self G hs) w hw
  have along : ∀ i, i ≤ m → p i ∈ A := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [first]; exact hA
    | succ j ih =>
      intro hi
      exact closed (p j) (ih (Nat.le_of_succ_le hi)) (p (j + 1))
        (region_sub G E s (inside (j + 1) hi)) (edges j hi)
  rw [← last]
  exact along m le_rfl

theorem union_cost_arith (s m k c1 c2 c3 c4 : ℕ) (hm : m ≤ s) (hk : k ≤ m)
    (h1 : c1 ≤ 8 * s + 2) (h2 : c2 ≤ 9 * m + 4) (h3 : c3 ≤ m * (13 * m + 15) + 2)
    (h4 : c4 ≤ m * (5 * k + 9) + 2) :
    c1 + (c2 + (c3 + (c4 + 1 + 1) + 1 + 1 + 1 + 1) + 1) + 1 ≤ 41 * (s + 1) ^ 2 := by
  have mm : m * m ≤ s * s := Nat.mul_le_mul hm hm
  have mk : m * k ≤ m * m := Nat.mul_le_mul_left m hk
  have e1 : m * (13 * m + 15) = 13 * (m * m) + 15 * m := by ring
  have e2 : m * (5 * k + 9) = 5 * (m * k) + 9 * m := by ring
  have e3 : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  omega

/-- Eq. (1), paper.tex 826-828, and the bound of paper.tex 1749. On the current vertex set `S`
listed in the fixed order and two vertices `x`, `r`, function 6 returns `U(x,r)` of the graph
induced by `S`, listed in the fixed order, in at most `41 (|S|+1)^2` steps. No hypothesis on
the graph. -/
theorem union_spec (n : ℕ) (S : Finset V) (x r : V) : ∃ c,
    Eval n (oracleOf G) prog (argsEnv [encL (sortSet S), Val.vtx x, Val.vtx r]) unionBody
      (encL (sortSet (unionIn G S x r))) c ∧ c ≤ 41 * (S.card + 1) ^ 2 := by
  obtain ⟨c1, h1, b1⟩ := ext_spec n (oracleOf G) x (sortSet S)
  obtain ⟨c2, h2, b2⟩ := split_spec n (oracleOf G) r ((sortSet S).filter (extQ (oracleOf G) x))
  have hE : ((sortSet S).filter (extQ (oracleOf G) x)).toFinset = S ∩ exterior G x := by
    ext v
    rw [List.mem_toFinset, List.mem_filter, extQ_oracle]
    simp [sortSet, exterior]
  have hU : unionIn G S x r =
      ((((sortSet S).filter (extQ (oracleOf G) x)).toFinset).filter (fun u => G.Adj r u)).biUnion
        (region G ((sortSet S).filter (extQ (oracleOf G) x)).toFinset) := by
    rw [hE]; rfl
  have hlenS : (sortSet S).length = S.card := Finset.length_sort (· ≤ ·)
  have hlenE : ((sortSet S).filter (extQ (oracleOf G) x)).length ≤ S.card := by
    have j := List.length_filter_le (extQ (oracleOf G) x) (sortSet S)
    omega
  have hsplit := split_length (oracleOf G) r ((sortSet S).filter (extQ (oracleOf G) x))
  have closed : ∀ a, a ∈ unionIn G S x r →
      ∀ b, b ∈ ((sortSet S).filter (extQ (oracleOf G) x)).toFinset → G.Adj a b →
        b ∈ unionIn G S x r := by
    intro a ha b hb ab
    rw [hU] at ha ⊢
    obtain ⟨s, hs, as⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨s, hs, region_step G as hb ab⟩
  have least : ∀ A : Finset V,
      (∀ v, v ∈ ((sortSet S).filter (extQ (oracleOf G) x)).toFinset → G.Adj r v → v ∈ A) →
      (∀ a, a ∈ A → ∀ b, b ∈ ((sortSet S).filter (extQ (oracleOf G) x)).toFinset →
        G.Adj a b → b ∈ A) → unionIn G S x r ⊆ A := by
    intro A hA cl w hw
    rw [hU] at hw
    obtain ⟨s, hs, ws⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
    exact region_sub_of_closed G hs1 (hA s hs1 hs2) cl ws
  have init : SearchInv G ((sortSet S).filter (extQ (oracleOf G) x)).toFinset (unionIn G S x r)
      (fun v => G.Adj r v) ((sortSet S).filter (extQ (oracleOf G) x)).length
      (((sortSet S).filter (extQ (oracleOf G) x)).filter (adjQ (oracleOf G) r))
      (((sortSet S).filter (extQ (oracleOf G) x)).filter (nadjQ (oracleOf G) r)) [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨hv1, hv2⟩ := (mem_adjQ G r v _).mp hv
      have hvE := List.mem_toFinset.mpr hv1
      rw [hU]
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hvE, hv2⟩, region_self G hvE⟩
    · intro v hv
      simp at hv
    · intro v hv
      have hv1 := List.mem_toFinset.mp hv
      by_cases a : G.Adj r v
      · exact Or.inl ((mem_adjQ G r v _).mpr ⟨hv1, a⟩)
      · exact Or.inr (Or.inl ((mem_nadjQ G r v _).mpr ⟨hv1, a⟩))
    · intro v hv
      exact List.mem_toFinset.mpr ((mem_nadjQ G r v _).mp hv).1
    · intro u hu
      simp at hu
    · intro v hv pv
      exact Or.inl ((mem_adjQ G r v _).mpr ⟨List.mem_toFinset.mp hv, pv⟩)
    · simp only [List.length_nil]
      omega
  obtain ⟨res, c3, h3, r1, r2, b3⟩ := search_spec G n closed least
    ((sortSet S).filter (extQ (oracleOf G) x))
    (((sortSet S).filter (extQ (oracleOf G) x)).filter (adjQ (oracleOf G) r))
    (((sortSet S).filter (extQ (oracleOf G) x)).filter (nadjQ (oracleOf G) r)) [] init
    (by omega)
  obtain ⟨c4, h4, b4⟩ := keep_spec n (oracleOf G) res ((sortSet S).filter (extQ (oracleOf G) x))
  have hres : ((sortSet S).filter (extQ (oracleOf G) x)).filter (memQ (oracleOf G) res) =
      sortSet (unionIn G S x r) := by
    have sub : (((sortSet S).filter (extQ (oracleOf G) x)).filter (memQ (oracleOf G) res)).Sublist
        (sortSet S) := List.Sublist.trans List.filter_sublist List.filter_sublist
    have key := sortSet_of_sublist sub
    have ef : (((sortSet S).filter (extQ (oracleOf G) x)).filter
        (memQ (oracleOf G) res)).toFinset = unionIn G S x r := by
      ext v
      rw [List.mem_toFinset, List.mem_filter, memQ_oracle, decide_eq_true_iff, r1 v]
      constructor
      · exact fun hv => hv.2
      · intro hv
        refine ⟨?_, hv⟩
        have hv' := hv
        rw [hU] at hv'
        obtain ⟨s, _, vs⟩ := Finset.mem_biUnion.mp hv'
        exact List.mem_toFinset.mp (region_sub G _ s vs)
    rw [ef] at key
    exact key
  rw [← hres]
  refine ⟨_, Eval.letC (vals := [encL (sortSet S), Val.vtx x]) rfl h1
    (Eval.letC (vals := [encL ((sortSet S).filter (extQ (oracleOf G) x)), Val.vtx r]) rfl h2
      (Eval.letA (w := encL (((sortSet S).filter (extQ (oracleOf G) x)).filter
          (adjQ (oracleOf G) r))) rfl
        (Eval.letA (w := encL (((sortSet S).filter (extQ (oracleOf G) x)).filter
            (nadjQ (oracleOf G) r))) rfl
          (Eval.letA (w := Val.nil) rfl
            (Eval.letC (vals := [encL ((sortSet S).filter (extQ (oracleOf G) x)),
                encL (((sortSet S).filter (extQ (oracleOf G) x)).filter (adjQ (oracleOf G) r)),
                encL (((sortSet S).filter (extQ (oracleOf G) x)).filter (nadjQ (oracleOf G) r)),
                encL []]) rfl h3
              (Eval.letC (vals := [encL ((sortSet S).filter (extQ (oracleOf G) x)), encL res])
                rfl h4 (Eval.ret rfl))))))), ?_⟩
  rw [hlenS] at b1
  have fin := union_cost_arith S.card ((sortSet S).filter (extQ (oracleOf G) x)).length
    res.length c1 c2 c3 c4 hlenE r2 b1 b2 b3 b4
  omega

/-- The result and the number of steps of function 6 are unique. -/
theorem union_unique (n : ℕ) (S : Finset V) (x r : V) (v : Val V n) (c : ℕ)
    (h : Eval n (oracleOf G) prog (argsEnv [encL (sortSet S), Val.vtx x, Val.vtx r]) unionBody
      v c) :
    v = encL (sortSet (unionIn G S x r)) ∧ c ≤ 41 * (S.card + 1) ^ 2 := by
  obtain ⟨c0, h0, b0⟩ := union_spec G n S x r
  obtain ⟨e1, e2⟩ := h0.det h
  exact ⟨e1.symm, by omega⟩

end Graph

end EHFPaper.Lang
