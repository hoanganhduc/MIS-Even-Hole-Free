import Statements.CostUnion

/-!
# Operation count of sec:time: the components of an induced subgraph (paper.tex 1803)

Functions 20 and 21 of the program. `comps_spec`: function 21 returns the list `compsL o rem
rem` in at most `|rem| (13 |rem| + 29) + 3` steps: every vertex is scanned once, and scanning a
vertex costs one pass over the vertices not reached yet. `comps_pieces`: for a list without
repetition and a clock at least as long as the list, the members of `compsL`, read as sets,
are exactly the components (`Piece`) of the graph induced by the list. Each member lists its
component in reverse order of the search, not in the fixed order. Both theorems hold on every
graph.
-/

namespace EHFPaper.Lang

open EHFExchange EHFMinimumEdge EHFAvoidance

/-- The graph search as a function on lists: the scanned vertices, in reverse order of
scanning, and the vertices not reached, in their order in `un`. -/
def searchL {ι : Type} (o : Oracle ι) : List ι → List ι → List ι → List ι → List ι × List ι
  | [], _, un, re => (re, un)
  | _ :: _, [], un, re => (re, un)
  | _ :: cl, u :: fr, un, re =>
    searchL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u)) (u :: re)

/-- The components of the graph induced by a list, as lists: one search from the first vertex
not reached yet, repeated on the vertices not reached, stopping when no vertex remains or the
clock (first argument) is empty. Each component is listed in reverse order of scanning. For the
oracle of a graph, a list without repetition and a clock at least as long as the list, the
members, read as sets, are exactly the components (`comps_pieces`). -/
def compsL {ι : Type} (o : Oracle ι) : List ι → List ι → List (List ι)
  | [], _ => []
  | _ :: _, [] => []
  | _ :: cl, v :: t =>
    (searchL o (v :: t) [v] t []).1 :: compsL o cl (searchL o (v :: t) [v] t []).2

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Lengths in the search: nothing is created, the unreached list only shrinks, the scanned
list only grows. -/
theorem searchL_len : ∀ (clock fr un re : List ι),
    (searchL o clock fr un re).1.length + (searchL o clock fr un re).2.length ≤
      fr.length + un.length + re.length ∧
    (searchL o clock fr un re).2.length ≤ un.length ∧
    re.length ≤ (searchL o clock fr un re).1.length
  | [], fr, un, re => by
    refine ⟨?_, Nat.le_refl _, Nat.le_refl _⟩
    show re.length + un.length ≤ fr.length + un.length + re.length
    omega
  | _ :: _, [], un, re => by
    refine ⟨?_, Nat.le_refl _, Nat.le_refl _⟩
    show re.length + un.length ≤ ([] : List ι).length + un.length + re.length
    omega
  | _ :: cl, u :: fr, un, re => by
    obtain ⟨h1, h2, h3⟩ := searchL_len cl (un.filter (adjQ o u) ++ fr)
      (un.filter (nadjQ o u)) (u :: re)
    have hs := split_length o u un
    have hf := List.length_filter_le (nadjQ o u) un
    simp only [List.length_append, List.length_cons] at h1 h3
    refine ⟨?_, ?_, ?_⟩
    · show (searchL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u)) (u :: re)).1.length +
        (searchL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u)) (u :: re)).2.length ≤
          (fr.length + 1) + un.length + re.length
      omega
    · show (searchL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u))
        (u :: re)).2.length ≤ un.length
      omega
    · show re.length ≤
        (searchL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u)) (u :: re)).1.length
      omega

/-- Function 20 computes `searchL`. Each scanned vertex costs at most `13 N + 15` steps when
the unreached list has at most `N` members. -/
theorem searchP_spec (N : ℕ) : ∀ (clock fr un re : List ι), un.length ≤ N → ∃ c,
    Eval n o prog (argsEnv [encL clock, encL fr, encL un, encL re]) searchPBody
      (Val.pair (encL (searchL o clock fr un re).1) (encL (searchL o clock fr un re).2)) c ∧
      c + re.length * (13 * N + 15) ≤ (searchL o clock fr un re).1.length * (13 * N + 15) + 4
  | [], fr, un, re, _ => by
    refine ⟨_, Eval.caseNil rfl
      (Eval.letA (w := Val.pair (encL re) (encL un)) rfl (Eval.ret rfl)), ?_⟩
    show 1 + 1 + 1 + re.length * (13 * N + 15) ≤ re.length * (13 * N + 15) + 4
    omega
  | k :: cl, [], un, re, _ => by
    refine ⟨_, Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl (Eval.caseNil rfl
      (Eval.letA (w := Val.pair (encL re) (encL un)) rfl (Eval.ret rfl))), ?_⟩
    show 1 + 1 + 1 + 1 + re.length * (13 * N + 15) ≤ re.length * (13 * N + 15) + 4
    omega
  | k :: cl, u :: fr, un, re, hN => by
    obtain ⟨cs, hs, bs⟩ := split_spec n o u un
    obtain ⟨ca, ha, ba⟩ := app_spec n o (un.filter (adjQ o u)) fr
    have hfa := List.length_filter_le (adjQ o u) un
    have hfb := List.length_filter_le (nadjQ o u) un
    obtain ⟨cr, hr, br⟩ := searchP_spec N cl (un.filter (adjQ o u) ++ fr)
      (un.filter (nadjQ o u)) (u :: re) (by omega)
    simp only [List.length_cons] at br
    have ar : (re.length + 1) * (13 * N + 15) = re.length * (13 * N + 15) + (13 * N + 15) := by
      ring
    refine ⟨_, Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (Eval.caseCons (a := Val.vtx u) (b := encL fr) rfl
        (Eval.letC (vals := [encL un, Val.vtx u]) rfl hs
          (Eval.letA (w := encL (un.filter (adjQ o u))) rfl
            (Eval.letA (w := encL (un.filter (nadjQ o u))) rfl
              (Eval.letC (vals := [encL (un.filter (adjQ o u)), encL fr]) rfl ha
                (Eval.letA (w := encL (u :: re)) rfl
                  (Eval.letC (vals := [encL cl, encL (un.filter (adjQ o u) ++ fr),
                      encL (un.filter (nadjQ o u)), encL (u :: re)]) rfl hr
                    (Eval.ret rfl)))))))), ?_⟩
    show _ + re.length * (13 * N + 15) ≤
      (searchL o cl (un.filter (adjQ o u) ++ fr) (un.filter (nadjQ o u)) (u :: re)).1.length *
        (13 * N + 15) + 4
    omega

/-- Function 21 computes `compsL`, in at most `|rem| (13 N + 29) + 3` steps when the list has
at most `N` members (paper.tex 1803: the components in O(n^2)). -/
theorem comps_spec (N : ℕ) : ∀ (clock rem : List ι), rem.length ≤ N → ∃ c,
    Eval n o prog (argsEnv [encL clock, encL rem]) compsBody (encLL (compsL o clock rem)) c ∧
      c ≤ rem.length * (13 * N + 29) + 3
  | [], rem, _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by omega⟩
  | k :: cl, [], _ => ⟨_, Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (Eval.caseNil rfl (Eval.ret rfl)), by omega⟩
  | k :: cl, v :: t, hN => by
    simp only [List.length_cons] at hN
    obtain ⟨l1, l2, _⟩ := searchL_len o (v :: t) [v] t []
    have l3 : ([v] : List ι).length ≤
        (searchL o t (t.filter (adjQ o v) ++ []) (t.filter (nadjQ o v)) [v]).1.length :=
      (searchL_len o t (t.filter (adjQ o v) ++ []) (t.filter (nadjQ o v)) [v]).2.2
    have l3' : 1 ≤ (searchL o (v :: t) [v] t []).1.length := l3
    simp only [List.length_cons, List.length_nil] at l1
    obtain ⟨cs, hs, bs⟩ := searchP_spec n o N (v :: t) [v] t [] (by omega)
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at bs
    obtain ⟨cr, hr, br⟩ := comps_spec N cl (searchL o (v :: t) [v] t []).2 (by omega)
    have e1 : (searchL o (v :: t) [v] t []).1.length * (13 * N + 29) =
        (searchL o (v :: t) [v] t []).1.length * (13 * N + 15) +
          (searchL o (v :: t) [v] t []).1.length * 14 := by ring
    have e2 : ((searchL o (v :: t) [v] t []).1.length + (searchL o (v :: t) [v] t []).2.length) *
        (13 * N + 29) =
        (searchL o (v :: t) [v] t []).1.length * (13 * N + 29) +
          (searchL o (v :: t) [v] t []).2.length * (13 * N + 29) := by ring
    have e3 : ((searchL o (v :: t) [v] t []).1.length + (searchL o (v :: t) [v] t []).2.length) *
        (13 * N + 29) ≤ (t.length + 1) * (13 * N + 29) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨_, Eval.caseCons (a := Val.vtx k) (b := encL cl) rfl
      (Eval.caseCons (a := Val.vtx v) (b := encL t) rfl
        (Eval.letA (w := Val.nil) rfl
          (Eval.letA (w := encL [v]) rfl
            (Eval.letC (vals := [encL (v :: t), encL [v], encL t, encL []]) rfl hs
              (Eval.letA (w := encL (searchL o (v :: t) [v] t []).1) rfl
                (Eval.letA (w := encL (searchL o (v :: t) [v] t []).2) rfl
                  (Eval.letC (vals := [encL cl, encL (searchL o (v :: t) [v] t []).2]) rfl hr
                    (Eval.letA (w := encLL ((searchL o (v :: t) [v] t []).1 ::
                        compsL o cl (searchL o (v :: t) [v] t []).2)) rfl
                      (Eval.ret rfl))))))))), ?_⟩
    simp only [List.length_cons]
    omega

end Generic

/-! ## The lists are the components -/

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The search on lists: with the invariant of `CostUnion`, unreached vertices that occur in
no other list, and a clock at least as long as the two lists `fr` and `un` together, the
scanned vertices are exactly `R` and the unreached ones are the vertices of `E` outside `R`. -/
theorem searchL_math {E R : Finset V} {P : V → Prop} {N : ℕ}
    (closed : ∀ a, a ∈ R → ∀ b, b ∈ E → G.Adj a b → b ∈ R)
    (least : ∀ A : Finset V, (∀ v, v ∈ E → P v → v ∈ A) →
      (∀ a, a ∈ A → ∀ b, b ∈ E → G.Adj a b → b ∈ A) → R ⊆ A) :
    ∀ (clock fr un re : List V), SearchInv G E R P N fr un re →
      (∀ v, v ∈ un → v ∉ fr ∧ v ∉ re) → fr.length + un.length ≤ clock.length →
      (∀ v, v ∈ (searchL (oracleOf G) clock fr un re).1 ↔ v ∈ R) ∧
      (∀ v, v ∈ (searchL (oracleOf G) clock fr un re).2 ↔ v ∈ E ∧ v ∉ R) ∧
      (searchL (oracleOf G) clock fr un re).2.Sublist un
  | [], [], un, re, inv, disj, _ => by
    have fin := searchInv_final G least inv
    refine ⟨fin, fun v => ⟨fun hv => ⟨inv.unIn v hv, fun hR => (disj v hv).2 ((fin v).mpr hR)⟩,
      fun hv => ?_⟩, List.Sublist.refl _⟩
    rcases inv.cover v hv.1 with h1 | h1 | h1
    · simp at h1
    · exact h1
    · exact absurd (inv.back v h1) hv.2
  | [], _ :: _, un, re, _, _, hm => by
    exfalso
    simp only [List.length_cons, List.length_nil] at hm
    omega
  | k :: cl, [], un, re, inv, disj, _ => by
    have fin := searchInv_final G least inv
    refine ⟨fin, fun v => ⟨fun hv => ⟨inv.unIn v hv, fun hR => (disj v hv).2 ((fin v).mpr hR)⟩,
      fun hv => ?_⟩, List.Sublist.refl _⟩
    rcases inv.cover v hv.1 with h1 | h1 | h1
    · simp at h1
    · exact h1
    · exact absurd (inv.back v h1) hv.2
  | k :: cl, u :: fr, un, re, inv, disj, hm => by
    have inv' := searchInv_step G closed inv
    have hlen := split_length (oracleOf G) u un
    simp only [List.length_cons] at hm
    have disj' : ∀ v, v ∈ un.filter (nadjQ (oracleOf G) u) →
        v ∉ un.filter (adjQ (oracleOf G) u) ++ fr ∧ v ∉ u :: re := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := (mem_nadjQ G u v un).mp hv
      obtain ⟨d1, d2⟩ := disj v hv1
      constructor
      · intro h
        rcases List.mem_append.mp h with h1 | h1
        · exact hv2 ((mem_adjQ G u v un).mp h1).2
        · exact d1 (List.mem_cons_of_mem _ h1)
      · intro h
        rcases List.mem_cons.mp h with h1 | h1
        · exact d1 (by rw [h1]; exact List.mem_cons_self)
        · exact d2 h1
    obtain ⟨r1, r2, r3⟩ := searchL_math closed least cl
      (un.filter (adjQ (oracleOf G) u) ++ fr) (un.filter (nadjQ (oracleOf G) u)) (u :: re)
      inv' disj' (by simp only [List.length_append]; omega)
    exact ⟨r1, r2, r3.trans List.filter_sublist⟩

/-- A component is the set of vertices reachable from any of its vertices. -/
theorem piece_eq_region {S R : Finset V} (hR : Piece G S R) {x : V} (hx : x ∈ R) :
    R = region G S x := by
  apply Finset.Subset.antisymm
  · exact joined_region G hR.2.1 hR.1 hx
  · exact region_sub_of_closed G (hR.1 hx) hx hR.2.2

/-- The components of `S` minus a component `C` are the other components of `S`. -/
theorem piece_sdiff {S C R : Finset V} (hC : Piece G S C) :
    Piece G (S \ C) R ↔ Piece G S R ∧ R ≠ C := by
  constructor
  · rintro ⟨hsub, hj, hcl⟩
    refine ⟨⟨fun x hx => (Finset.mem_sdiff.mp (hsub hx)).1, hj, fun u hu w hw uw => ?_⟩, ?_⟩
    · by_cases hwC : w ∈ C
      · exact absurd (hC.2.2 w hwC u (Finset.mem_sdiff.mp (hsub hu)).1 uw.symm)
          (Finset.mem_sdiff.mp (hsub hu)).2
      · exact hcl u hu w (Finset.mem_sdiff.mpr ⟨hw, hwC⟩) uw
    · obtain ⟨x, hx⟩ := hj.1
      intro e
      rw [e] at hx hsub
      exact (Finset.mem_sdiff.mp (hsub hx)).2 hx
  · rintro ⟨⟨hsub, hj, hcl⟩, hne⟩
    refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hsub hx, fun hxC => hne ?_⟩, hj,
      fun u hu w hw uw => hcl u hu w (Finset.mem_sdiff.mp hw).1 uw⟩
    rw [piece_eq_region G ⟨hsub, hj, hcl⟩ hx, piece_eq_region G hC hxC]

/-- paper.tex 1803: for a list without repetition and a clock at least as long as the list, the
lists computed by function 21, read as sets, are exactly the components of the graph induced by
the list. -/
theorem comps_pieces : ∀ (clock rem : List V), rem.Nodup → rem.length ≤ clock.length →
    ∀ R : Finset V, Piece G rem.toFinset R ↔
      ∃ C, C ∈ compsL (oracleOf G) clock rem ∧ C.toFinset = R
  | [], rem, _, hl => by
    intro R
    have e : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    subst e
    constructor
    · rintro ⟨hsub, hj, _⟩
      obtain ⟨x, hx⟩ := hj.1
      exact absurd (hsub hx) (by simp)
    · rintro ⟨C, hC, _⟩
      exact absurd hC (by simp [compsL])
  | k :: cl, [], _, _ => by
    intro R
    constructor
    · rintro ⟨hsub, hj, _⟩
      obtain ⟨x, hx⟩ := hj.1
      exact absurd (hsub hx) (by simp)
    · rintro ⟨C, hC, _⟩
      exact absurd hC (by simp [compsL])
  | k :: cl, v :: t, nd, hl => by
    intro R
    have hvE : v ∈ (v :: t).toFinset := List.mem_toFinset.mpr List.mem_cons_self
    have hvt : v ∉ t := (List.nodup_cons.mp nd).1
    have ndt : t.Nodup := (List.nodup_cons.mp nd).2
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
    obtain ⟨m1, m2, sub⟩ := searchL_math G (E := (v :: t).toFinset)
      (R := region G (v :: t).toFinset v) (P := fun w => w = v) (N := (v :: t).length)
      (fun a ha b hb ab => region_step G ha hb ab)
      (fun A hA cl' => region_sub_of_closed G hvE (hA v hvE rfl) cl')
      (v :: t) [v] t [] init
      (fun w hw => ⟨fun h => hvt (by
        have e : w = v := by simpa using h
        rw [← e]
        exact hw), by simp⟩)
      (by simp only [List.length_cons, List.length_nil]; omega)
    have nd2 : (searchL (oracleOf G) (v :: t) [v] t []).2.Nodup := ndt.sublist sub
    have len2 : (searchL (oracleOf G) (v :: t) [v] t []).2.length ≤ cl.length := by
      have j := sub.length_le
      simp only [List.length_cons] at hl
      omega
    have ih := comps_pieces cl (searchL (oracleOf G) (v :: t) [v] t []).2 nd2 len2 R
    have hC : Piece G (v :: t).toFinset (region G (v :: t).toFinset v) := region_piece G hvE
    have e1 : (searchL (oracleOf G) (v :: t) [v] t []).1.toFinset =
        region G (v :: t).toFinset v := by
      ext w
      rw [List.mem_toFinset]
      exact m1 w
    have e2 : (searchL (oracleOf G) (v :: t) [v] t []).2.toFinset =
        (v :: t).toFinset \ region G (v :: t).toFinset v := by
      ext w
      rw [List.mem_toFinset, Finset.mem_sdiff]
      exact m2 w
    rw [e2] at ih
    show Piece G (v :: t).toFinset R ↔
      ∃ C, C ∈ (searchL (oracleOf G) (v :: t) [v] t []).1 ::
        compsL (oracleOf G) cl (searchL (oracleOf G) (v :: t) [v] t []).2 ∧ C.toFinset = R
    constructor
    · intro hR
      by_cases hne : R = region G (v :: t).toFinset v
      · exact ⟨_, List.mem_cons_self, by rw [e1, hne]⟩
      · obtain ⟨C, hCm, hCe⟩ := ih.mp ((piece_sdiff G hC).mpr ⟨hR, hne⟩)
        exact ⟨C, List.mem_cons_of_mem _ hCm, hCe⟩
    · rintro ⟨C, hCm, hCe⟩
      rcases List.mem_cons.mp hCm with h1 | h1
      · rw [← hCe, h1, e1]
        exact hC
      · exact ((piece_sdiff G hC).mp (ih.mpr ⟨C, h1, hCe⟩)).1

end Graph

end EHFPaper.Lang
