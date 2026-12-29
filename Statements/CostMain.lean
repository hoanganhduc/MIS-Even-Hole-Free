import Statements.CostTabFinal
import Statements.CostIter
import Statements.PaperAlgorithmFinal
import Statements.PaperAlgoFacts
import Statements.PaperAlgoFactsB
import Statements.PaperCliques
import Statements.PaperSmallFacts
import Statements.PaperOrder
import Statements.PaperWheel
import Statements.CostFinite
import Statements.CostStatements

/-!
# Operation count of sec:time: the main loop and the statements of `CostStatements`

`main_loop`, `alg_run`: functions 60 and 61 of the program run the main loop of Sec. 3.1 over
the list of the remaining vertices, with one call of function 310 per round; the run is a
`MainLoop` of `PaperDefs`. The theorems `*_holds` prove part of the statements of
`CostStatements`; the others are proved in further `Cost*` modules (for example `forest_holds`,
`lookup_holds` and `tablePasses_holds` in `CostTabFinal`). The bounds of the earlier modules
are in powers of `s + 1` for a set of `s` vertices; for `s ≤ n` and `n ≥ 1`, `one_term_conv`
and `two_term_conv` turn them into powers of `n`, except that the factor `(s+1)^(2K)` of the
two-term bound becomes `(n+1)^(2K)`.
-/

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## Arithmetic -/

theorem pow_conv (s N a : ℕ) (hs : s ≤ N) (hN : 1 ≤ N) : (s + 1) ^ a ≤ 2 ^ a * N ^ a := by
  have h : s + 1 ≤ 2 * N := by omega
  calc (s + 1) ^ a ≤ (2 * N) ^ a := Nat.pow_le_pow_left h a
    _ = 2 ^ a * N ^ a := Nat.mul_pow 2 N a

theorem one_term_conv (a C s N k : ℕ) (hs : s ≤ N) (hN : 1 ≤ N) (h : k ≤ C * (s + 1) ^ a) :
    k ≤ 2 ^ a * C * N ^ a := by
  have m := Nat.mul_le_mul_left C (pow_conv s N a hs hN)
  have e : 2 ^ a * C * N ^ a = C * (2 ^ a * N ^ a) := by ring
  omega

theorem two_term_conv (a e K C SC s N k : ℕ) (hs : s ≤ N) (hN : 1 ≤ N)
    (h : k ≤ C * (s + 1) ^ a + SC * ((s + 1) ^ e * (s + 1) ^ (2 * K))) :
    k ≤ (2 ^ a * C + SC * 2 ^ e) * (N ^ a + N ^ e * (N + 1) ^ (2 * K)) := by
  have pa := pow_conv s N a hs hN
  have pe := pow_conv s N e hs hN
  have p2 : (s + 1) ^ (2 * K) ≤ (N + 1) ^ (2 * K) := Nat.pow_le_pow_left (by omega) _
  have m6 := Nat.mul_le_mul_left C pa
  have m1 := Nat.mul_le_mul_left SC (Nat.mul_le_mul pe p2)
  have e2 : (2 ^ a * C + SC * 2 ^ e) * (N ^ a + N ^ e * (N + 1) ^ (2 * K)) =
      C * (2 ^ a * N ^ a) + SC * (2 ^ e * N ^ e * (N + 1) ^ (2 * K)) +
        (2 ^ a * C * (N ^ e * (N + 1) ^ (2 * K)) + SC * 2 ^ e * N ^ a) := by ring
  omega

theorem poly_eval (c c0 m N : ℕ) :
    (Polynomial.C c * Polynomial.X ^ 3 * (Polynomial.X + 1) ^ m + Polynomial.C c0 :
      Polynomial ℕ).eval N = c * N ^ 3 * (N + 1) ^ m + c0 := by
  simp

theorem poly_eval2 (m N : ℕ) :
    ((Polynomial.X : Polynomial ℕ) ^ 3 * (Polynomial.X + 1) ^ m).eval N = N ^ 3 * (N + 1) ^ m := by
  simp

theorem poly_deg (m : ℕ) :
    ((Polynomial.X : Polynomial ℕ) ^ 3 * (Polynomial.X + 1) ^ m).natDegree = 3 + m := by
  have h1 : (Polynomial.X + 1 : Polynomial ℕ) = Polynomial.X + Polynomial.C 1 := by
    rw [Polynomial.C_1]
  have m1 : (Polynomial.X + 1 : Polynomial ℕ).Monic := by
    rw [h1]
    exact Polynomial.monic_X_add_C 1
  have m3 : ((Polynomial.X : Polynomial ℕ) ^ 3).Monic := Polynomial.monic_X_pow 3
  rw [Polynomial.Monic.natDegree_mul m3 (m1.pow _), Polynomial.natDegree_X_pow,
    Polynomial.Monic.natDegree_pow m1, h1, Polynomial.natDegree_X_add_C, Nat.mul_one]

theorem quad_conv (N a b c0 X : ℕ) (hN : 1 ≤ N) (h : X ≤ N * (a * N + b) + c0) :
    X ≤ (a + b + c0) * N ^ 2 := by
  have e1 : N * (a * N + b) = a * (N * N) + b * N := by ring
  have e2 : (a + b + c0) * N ^ 2 = a * (N * N) + b * (N * N) + c0 * (N * N) := by ring
  have h1 : N ≤ N * N := Nat.le_mul_self N
  have h2 : b * N ≤ b * (N * N) := Nat.mul_le_mul_left b h1
  have h3 : c0 ≤ c0 * (N * N) := Nat.le_mul_of_pos_right c0 (Nat.mul_pos (by omega) (by omega))
  omega

theorem add_const (c1 c0 X k : ℕ) (h : k ≤ c1 * X ∨ k ≤ c0) : k ≤ (c1 + c0) * (X + 1) := by
  have e : (c1 + c0) * (X + 1) = c1 * X + c1 + c0 * X + c0 := by ring
  rcases h with h | h <;> omega

theorem total_arith (N cI P steps : ℕ) (hN : 1 ≤ N) (hP : 1 ≤ P)
    (h : steps ≤ N * (cI * N ^ 2 * P + 6) + 6) : steps ≤ (cI + 12) * N ^ 3 * P := by
  have e1 : N * (cI * N ^ 2 * P + 6) = cI * N ^ 3 * P + 6 * N := by ring
  have e2 : (cI + 12) * N ^ 3 * P = cI * N ^ 3 * P + 12 * (N ^ 3 * P) := by ring
  have h3 : N ≤ N ^ 3 := Nat.le_self_pow (by omega) N
  have h4 : N ^ 3 ≤ N ^ 3 * P := Nat.le_mul_of_pos_right _ hP
  omega

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## The main loop (functions 60 and 61) -/

/-- What the loop needs from one iteration (function 310) on the graph `G`: within `B` steps,
either "no edge", or the list of the vertices left by one round of `MainLoop`. -/
def IterOk (B : ℕ) : Prop :=
  ∀ S : Finset V, ∃ (res : Val V (Fintype.card V)) (k : ℕ),
    Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL (sortSet S)]) iterBody res k ∧
    k ≤ B ∧
    (((∀ x, x ∈ S → ∀ r, r ∈ S → ¬ G.Adj x r) ∧ res = Val.nil) ∨
      ∃ (x r : V) (ord : List V), IsChosenPair G S x r ∧
        ProcedureOrder G (unionIn G S x r) ord ∧
        ((tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r) ∧
            res = Val.cons (encL (sortSet (S.erase x))) Val.nil) ∨
          (¬ tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r) ∧
            res = Val.cons (encL (sortSet (S.erase r))) Val.nil)))

/-- paper.tex 835-847: function 60 on a clock with at least `|S|` links and the list of `S`
returns the one-member list of the list of a set `I` such that the main loop of Sec. 3.1,
started with `S`, returns `I` after `k` deletions; it takes at most `|clock| (B + 6) + 4`
steps. Every round passes on the list that the iteration computed. -/
theorem main_loop (B : ℕ) (hIter : IterOk G B) : ∀ (clock : List V) (S : Finset V),
    S.card ≤ clock.length → ∃ (I : Finset V) (k steps : ℕ),
      Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL clock, encL (sortSet S)]) mainBody
        (Val.cons (encL (sortSet I)) Val.nil) steps ∧
      MainLoop G k S I ∧ steps ≤ clock.length * (B + 6) + 4
  | [], S, h => by
    have e : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
    subst e
    exact ⟨∅, 0, _, Eval.caseNil rfl
      (Eval.letA (w := Val.nil) rfl
        (Eval.letA (w := Val.cons (encL (sortSet (∅ : Finset V))) Val.nil) rfl (Eval.ret rfl))),
      MainLoop.stop ∅ (fun x hx => absurd hx (Finset.notMem_empty x)), by simp⟩
  | c :: cl, S, h => by
    obtain ⟨res, ki, hi, bi, hcase⟩ := hIter S
    have ar : (cl.length + 1) * (B + 6) = cl.length * (B + 6) + (B + 6) := by ring
    simp only [List.length_cons] at h
    rcases hcase with ⟨noEdge, hres⟩ | ⟨x, r, ord, pair, order, hz⟩
    · rw [hres] at hi
      refine ⟨S, 0, _, Eval.caseCons (a := Val.vtx c) (b := encL cl) rfl
        (Eval.letC (vals := [encL (sortSet S)]) rfl hi
          (Eval.caseNil rfl
            (Eval.letA (w := Val.nil) rfl
              (Eval.letA (w := Val.cons (encL (sortSet S)) Val.nil) rfl (Eval.ret rfl))))),
        MainLoop.stop S noEdge, ?_⟩
      simp only [List.length_cons]
      omega
    · have pair' := pair
      obtain ⟨xS, rS, _, _⟩ := pair'
      rcases hz with ⟨yes, hres⟩ | ⟨no, hres⟩
      · have hc : (S.erase x).card ≤ cl.length := by
          rw [Finset.card_erase_of_mem xS]
          omega
        obtain ⟨I, k, st, hr, run, bs⟩ := main_loop B hIter cl (S.erase x) hc
        rw [hres] at hi
        refine ⟨I, k + 1, _, Eval.caseCons (a := Val.vtx c) (b := encL cl) rfl
          (Eval.letC (vals := [encL (sortSet S)]) rfl hi
            (Eval.caseCons (a := encL (sortSet (S.erase x))) (b := Val.nil) rfl
              (Eval.caseNil rfl
                (Eval.letC (vals := [encL cl, encL (sortSet (S.erase x))]) rfl hr
                  (Eval.ret rfl))))),
          MainLoop.deleteFirst pair order yes run, ?_⟩
        simp only [List.length_cons]
        omega
      · have hc : (S.erase r).card ≤ cl.length := by
          rw [Finset.card_erase_of_mem rS]
          omega
        obtain ⟨I, k, st, hr, run, bs⟩ := main_loop B hIter cl (S.erase r) hc
        rw [hres] at hi
        refine ⟨I, k + 1, _, Eval.caseCons (a := Val.vtx c) (b := encL cl) rfl
          (Eval.letC (vals := [encL (sortSet S)]) rfl hi
            (Eval.caseCons (a := encL (sortSet (S.erase r))) (b := Val.nil) rfl
              (Eval.caseNil rfl
                (Eval.letC (vals := [encL cl, encL (sortSet (S.erase r))]) rfl hr
                  (Eval.ret rfl))))),
          MainLoop.deleteSecond pair order no run, ?_⟩
        simp only [List.length_cons]
        omega

/-- paper.tex 835-847: function 61 on the list of all vertices returns the one-member list of
the list of a set `I` that the algorithm of Sec. 3.1 returns after `k` deletions, in at most
`n (B + 6) + 6` steps. -/
theorem alg_run (B : ℕ) (hIter : IterOk G B) : ∃ (I : Finset V) (k steps : ℕ),
    Eval (Fintype.card V) (oracleOf G) prog
      (argsEnv [encL (sortSet (Finset.univ : Finset V))]) algBody
      (Val.cons (encL (sortSet I)) Val.nil) steps ∧
    AlgorithmReturns G k I ∧ steps ≤ Fintype.card V * (B + 6) + 6 := by
  have hl : (sortSet (Finset.univ : Finset V)).length = Fintype.card V :=
    (Finset.length_sort (· ≤ ·)).trans Finset.card_univ
  obtain ⟨I, k, st, h, run, b⟩ := main_loop G B hIter (sortSet (Finset.univ : Finset V))
    Finset.univ (by rw [hl, Finset.card_univ])
  rw [hl] at b
  refine ⟨I, k, _, Eval.letC (vals := [encL (sortSet (Finset.univ : Finset V)),
    encL (sortSet (Finset.univ : Finset V))]) rfl h (Eval.ret rfl), run, ?_⟩
  omega

/-- A run of the main loop deletes `k` vertices of `S` and leaves a nonempty set when `S` is
nonempty. -/
theorem mainLoop_card {k : ℕ} {S I : Finset V} (run : MainLoop G k S I) :
    I ⊆ S ∧ I.card + k = S.card ∧ (S.Nonempty → I.Nonempty) := by
  induction run with
  | stop S noEdge => exact ⟨Finset.Subset.refl _, by omega, fun h => h⟩
  | @deleteFirst k S I x r ord pair order yes rest ih =>
    obtain ⟨xS, rS, edge, _⟩ := pair
    obtain ⟨i1, i2, i3⟩ := ih
    have hc := Finset.card_erase_of_mem xS
    have pos : 0 < S.card := Finset.card_pos.mpr ⟨x, xS⟩
    refine ⟨i1.trans (Finset.erase_subset _ _), by omega, fun _ => i3 ⟨r, ?_⟩⟩
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj edge).symm, rS⟩
  | @deleteSecond k S I x r ord pair order no rest ih =>
    obtain ⟨xS, rS, edge, _⟩ := pair
    obtain ⟨i1, i2, i3⟩ := ih
    have hc := Finset.card_erase_of_mem rS
    have pos : 0 < S.card := Finset.card_pos.mpr ⟨r, rS⟩
    refine ⟨i1.trans (Finset.erase_subset _ _), by omega, fun _ => i3 ⟨x, ?_⟩⟩
    exact Finset.mem_erase.mpr ⟨G.ne_of_adj edge, xS⟩

/-- Processing a vertex turns a listing of the family for `ys` into a listing of the family
for `v :: ys` (paper.tex 928-934). -/
theorem stepL_rep (v : V) (ys : List V) (F : List (List V))
    (hrep : FamRep F ys (cliqueFamilyOfList G ys)) :
    FamRep (stepL (oracleOf G) v ys F) (v :: ys) (cliqueFamilyOfList G (v :: ys)) := by
  obtain ⟨nd, sub, mem⟩ := hrep
  have hmem : ∀ l, l ∈ stepL (oracleOf G) v ys F ↔
      l = [] ∨ l ∈ F.map (growQ (oracleOf G) v) ∨ l ∈ seedsL (oracleOf G) v ys ys := by
    intro l
    show l ∈ (seedsL (oracleOf G) v ys ys).foldl (insQ (oracleOf G))
      ((F.map (growQ (oracleOf G) v)).foldl (insQ (oracleOf G)) [[]]) ↔ _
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

end Graph

/-! ## The statements of `CostStatements` -/

/-- paper.tex 1749-1751. -/
theorem unionSearch_holds : CostStatement.unionSearch := by
  unfold CostStatement.unionSearch
  refine ⟨2 ^ 2 * 41, ?_⟩
  intro V _ _ G _ S x r
  obtain ⟨k, h, b⟩ := union_spec G (Fintype.card V) S x r
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  exact ⟨k, h, one_term_conv 2 41 S.card _ k (Finset.card_le_univ S) hN b⟩

/-- paper.tex 1735-1755. -/
theorem pairChoice_holds : CostStatement.pairChoice := by
  unfold CostStatement.pairChoice
  refine ⟨2 ^ 4 * 81, ?_⟩
  intro V _ _ G _ S hN
  obtain ⟨k, h, b⟩ := pick_spec G (Fintype.card V) S
  exact ⟨pickPure G S, k, h, one_term_conv 4 81 S.card _ k (Finset.card_le_univ S) hN b,
    fun x r e => pickPure_some G S x r e, fun e => pickPure_none G S e⟩

/-- paper.tex 1776-1785. -/
theorem familyVertex_holds : CostStatement.familyVertex := by
  unfold CostStatement.familyVertex
  refine ⟨2 ^ 5 * 120, ?_⟩
  intro V _ _ G _ v ys F hys hF hmem
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨k, h, b⟩ := poolStep_spec (Fintype.card V) (oracleOf G) v ys F ys.length hmem
    (Nat.le_refl _)
  have hb := poolStep_bound F.length ys.length ys.length (Fintype.card V) hF hys hys
  have hp := poolB_le (Fintype.card V)
  have conv := one_term_conv 5 120 (Fintype.card V) (Fintype.card V) k (Nat.le_refl _) hN
    (by omega)
  exact ⟨stepL (oracleOf G) v ys F, k, h, conv, stepL_length (oracleOf G) v ys F,
    stepL_rep G v ys F⟩

/-- paper.tex 1776 and lem:pool, the count. -/
theorem familySize_holds : CostStatement.familySize := by
  unfold CostStatement.familySize
  intro V _ _ G _ ys _
  obtain ⟨_, _, mem⟩ := famL_rep G ys
  have hsub : cliqueFamilyOfList G ys ⊆ ((famL (oracleOf G) ys).map List.toFinset).toFinset := by
    intro X hX
    obtain ⟨l, hl, e⟩ := (mem X).mp hX
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, e⟩)
  have hcard : (cliqueFamilyOfList G ys).card ≤ (famL (oracleOf G) ys).length := by
    have c1 := Finset.card_le_card hsub
    have c2 := List.toFinset_card_le ((famL (oracleOf G) ys).map List.toFinset)
    rw [List.length_map] at c2
    omega
  have h1 := famL_len (oracleOf G) ys
  have h2 := famL_len_sq (oracleOf G) ys
  exact ⟨by omega, by omega⟩

/-- paper.tex 1790. -/
theorem family_holds : CostStatement.family := by
  unfold CostStatement.family
  refine ⟨2 ^ 6 * 124, ?_⟩
  intro V _ _ G _ J hN
  obtain ⟨k, h, b⟩ := fam_set_spec G (Fintype.card V) J
  exact ⟨famL (oracleOf G) (sortSet J), k, h,
    one_term_conv 6 124 J.card _ k (Finset.card_le_univ J) hN b, fam_family G J⟩

/-- paper.tex 1797-1820. -/
theorem separatorSearch_holds : CostStatement.separatorSearch := by
  unfold CostStatement.separatorSearch
  refine ⟨2 ^ 6 * (6 * 10074 + 20324) + sepC 10074 * 2 ^ (10074 + 1), ?_⟩
  intro V _ _ G _ J B hBJ hN
  obtain ⟨k, h, b⟩ := sep_set_spec G (Fintype.card V) J (sortSet B)
  have eB : (sortSet B).toFinset = B := Finset.sort_toFinset B (· ≤ ·)
  have lB : (sortSet B).length = B.card := Finset.length_sort (· ≤ ·)
  rw [eB] at h
  rw [lB] at b
  have b' := b.trans (sepB_le J.card B.card (Finset.card_le_card hBJ))
  have conv := two_term_conv 6 (10074 + 1) 10074 (6 * 10074 + 20324) (sepC 10074) J.card
    (Fintype.card V) k (Finset.card_le_univ J) hN b'
  exact ⟨k, h, conv⟩

/-- paper.tex 1766 and 1826-1828. -/
theorem ordering_holds : CostStatement.ordering := by
  unfold CostStatement.ordering
  refine ⟨2 ^ 7 * (6 * 10074 + 20324 + 195) + sepC 10074 * 2 ^ (10074 + 2), ?_⟩
  intro V _ _ G _ U hN
  obtain ⟨k, res, h, b, ok, bad⟩ := proc_run G (Fintype.card V) U
  have b' := b.trans (procB_le U.card)
  have conv := two_term_conv 7 (10074 + 2) 10074 (6 * 10074 + 20324 + 195) (sepC 10074) U.card
    (Fintype.card V) k (Finset.card_le_univ U) hN b'
  exact ⟨res, k, h, conv, ok, bad⟩

/-- paper.tex 979-981. -/
theorem orderingFailureExclusive_holds : CostStatement.orderingFailureExclusive := by
  unfold CostStatement.orderingFailureExclusive
  intro V _ _ G _ U pre s fails ord run
  exact orderFails_not_run G fails ord run

/-- paper.tex 1937. -/
theorem stepsDominated_holds : CostStatement.stepsDominated := by
  unfold CostStatement.stepsDominated
  refine ⟨8, ?_⟩
  intro n hn
  have d4 := pow_dom n 4 (2 * paperL) hn (by omega) (by unfold paperL; omega)
  have d3 := pow_dom n 3 (2 * paperL) hn (by omega) (by unfold paperL; omega)
  have d7 := pow_dom n 7 (2 * paperL) hn (by omega) (by unfold paperL; omega)
  have dK := pow_dom n (paperK + 2 + 2 * paperK) (2 * paperL) hn (by omega)
    (by unfold paperK paperL; omega)
  have q4 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have q3 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have q7 : n ^ 7 ≤ (n + 1) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have qK : n ^ (paperK + 2) * (n + 1) ^ (2 * paperK) ≤ (n + 1) ^ (paperK + 2 + 2 * paperK) := by
    rw [pow_add (n + 1) (paperK + 2) (2 * paperK)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have eA : 8 * n ^ 2 * (n + 1) ^ (2 * paperL) = 8 * (n ^ 2 * (n + 1) ^ (2 * paperL)) :=
    Nat.mul_assoc _ _ _
  exact ⟨by omega, by omega, by omega⟩

/-- paper.tex 1937: one iteration. -/
theorem iteration_holds : CostStatement.iteration := by
  unfold CostStatement.iteration
  obtain ⟨cT, hT⟩ := tablePasses_holds
  have hT' : TablesSpec cT := by
    unfold TablesSpec
    intro V _ _ G _
    exact @hT V _ _ G _
  refine ⟨cT + iterC, ?_⟩
  intro V _ _ G _ ehf S hn
  obtain ⟨res, k, h, b, hc⟩ := iter_run G cT hT' noHubSubset_holds order_holds archive_holds
    ehf S hn
  refine ⟨res, k, h, b, ?_⟩
  rcases hc with h1 | ⟨x, r, z, ord, pair, order, hz, _, hres⟩
  · exact Or.inl h1
  · right
    refine ⟨x, r, ord, pair, order, ?_⟩
    rcases hz with ⟨yes, e⟩ | ⟨no, e⟩
    · left
      rw [e] at hres
      exact ⟨yes, hres⟩
    · right
      rw [e] at hres
      exact ⟨no, hres⟩

/-- paper.tex 1931: the number of deletions, on every graph. -/
theorem deletionCount_holds : CostStatement.deletionCount := by
  unfold CostStatement.deletionCount
  intro V _ _ G _ k I hN run
  obtain ⟨_, h2, h3⟩ := mainLoop_card G run
  have ne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hN)
  have pos := Finset.card_pos.mpr (h3 ne)
  rw [Finset.card_univ] at h2
  omega

/-- thm:main with the bound of paper.tex 554 and 1941. -/
theorem mainTheorem_holds : CostStatement.mainTheorem := by
  unfold CostStatement.mainTheorem
  obtain ⟨cI, hI⟩ := iteration_holds
  refine ⟨cI + 12, ?_⟩
  intro V _ _ G _ ehf hn
  have hIter : IterOk G (cI * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL)) := by
    unfold IterOk
    intro S
    exact @hI V _ _ G _ ehf S hn
  obtain ⟨I, k, steps, h, run, b⟩ := alg_run G _ hIter
  obtain ⟨_, hall⟩ := @correct_holds V _ _ G _ ehf
  obtain ⟨hmax, hk⟩ := hall k I run
  have p1 : 1 ≤ (Fintype.card V + 1) ^ (2 * paperL) := Nat.one_le_pow _ _ (by omega)
  exact ⟨I, k, steps, h, run, hk hn, hmax, total_arith _ cI _ steps hn p1 b⟩

/-- paper.tex 1924: the empty input. -/
theorem emptyInput_holds : CostStatement.emptyInput := by
  unfold CostStatement.emptyInput
  refine ⟨6, ?_⟩
  intro V _ _ G _ h0
  have eu : (Finset.univ : Finset V) = ∅ :=
    Finset.card_eq_zero.mp (by rw [Finset.card_univ]; exact h0)
  rw [eu, sortSet_empty]
  exact ⟨_, Eval.letC (vals := [encL [], encL []]) rfl
    (Eval.caseNil rfl
      (Eval.letA (w := Val.nil) rfl
        (Eval.letA (w := Val.cons (encL []) Val.nil) rfl (Eval.ret rfl))))
    (Eval.ret rfl), by omega⟩

/-- paper.tex 271 and thm:main: polynomial time in the number of vertices. -/
theorem polynomialTime_holds : CostStatement.polynomialTime := by
  unfold CostStatement.polynomialTime
  obtain ⟨c, hc⟩ := mainTheorem_holds
  obtain ⟨c0, h0⟩ := emptyInput_holds
  refine ⟨Polynomial.C c * Polynomial.X ^ 3 * (Polynomial.X + 1) ^ (2 * paperL) +
    Polynomial.C c0, ?_⟩
  intro V _ _ G _ ehf
  rw [poly_eval c c0 (2 * paperL) (Fintype.card V)]
  by_cases hn : 1 ≤ Fintype.card V
  · obtain ⟨I, k, steps, h, _, _, hmax, b⟩ := @hc V _ _ G _ ehf hn
    exact ⟨I, steps, h, hmax, by omega⟩
  · have hz : Fintype.card V = 0 := by omega
    obtain ⟨steps, h, b⟩ := @h0 V _ _ G _ hz
    have eu : (Finset.univ : Finset V) = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_univ]; exact hz)
    have es : sortSet (∅ : Finset V) = [] := sortSet_empty
    have run : AlgorithmReturns G 0 (Finset.univ : Finset V) :=
      MainLoop.stop _ (fun x _ => (Fintype.card_eq_zero_iff.mp hz).elim x)
    have hmax := ((@correct_holds V _ _ G _ ehf).2 0 Finset.univ run).1
    rw [eu] at hmax
    refine ⟨∅, steps, ?_, ?_, by omega⟩
    · rw [es]
      exact h
    · rw [eu]
      exact hmax

/-- eq:constants and paper.tex 3639: the constants and the degree. -/
theorem degree_holds : CostStatement.degree := by
  unfold CostStatement.degree
  refine ⟨paperK_eq, rfl, paperL_eq, rfl, rfl, ?_, fun n => poly_eval2 (2 * paperL) n⟩
  rw [poly_deg (2 * paperL)]
  rfl

/-- The counting claims of sec:time, proved in the `Paper*` modules. -/
theorem countingClaims_holds : CostStatement.countingClaims := by
  unfold CostStatement.countingClaims
  exact ⟨pairCount_holds, poolStages_holds, subfamilyCount_holds, balanceTest_holds,
    searchCount_holds, keyCount_holds, subtreeComponent_holds, archive_holds, forestSize_holds⟩

/-- The program is a finite table of bounded width, and evaluation is deterministic. -/
theorem programFacts_holds : CostStatement.programFacts := by
  unfold CostStatement.programFacts
  refine ⟨prog_finite, prog_width, ?_⟩
  intro V _ _ G _ e args v v' k k' r1 r2
  exact r1.det r2


/-! ## The loop as a sequence of calls (paper.tex 1931) -/

section Trace

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Function 60 on a nonempty clock with at least `|S|` links: the execution is `k` calls of
the iteration with a deletion and one final call without; besides these calls it takes
`6 (k + 1)` steps. -/
theorem main_loop_trace (B : ℕ) (hIter : IterOk G B) : ∀ (clock : List V) (S : Finset V),
    S.card ≤ clock.length → 1 ≤ clock.length → ∃ (I : Finset V) (k T steps : ℕ),
      Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL clock, encL (sortSet S)]) mainBody
        (Val.cons (encL (sortSet I)) Val.nil) steps ∧
      MainLoop G k S I ∧ CostStatement.LoopTrace G S I k T ∧ steps = T + 6 * (k + 1)
  | [], S, _, h1 => by
    exfalso
    simp only [List.length_nil] at h1
    omega
  | c :: cl, S, h, _ => by
    obtain ⟨res, ki, hi, bi, hcase⟩ := hIter S
    simp only [List.length_cons] at h
    rcases hcase with ⟨noEdge, hres⟩ | ⟨x, r, ord, pair, order, hz⟩
    · rw [hres] at hi
      exact ⟨S, 0, ki, _, Eval.caseCons (a := Val.vtx c) (b := encL cl) rfl
        (Eval.letC (vals := [encL (sortSet S)]) rfl hi
          (Eval.caseNil rfl
            (Eval.letA (w := Val.nil) rfl
              (Eval.letA (w := Val.cons (encL (sortSet S)) Val.nil) rfl (Eval.ret rfl))))),
        MainLoop.stop S noEdge, CostStatement.LoopTrace.final hi, by omega⟩
    · have pair' := pair
      obtain ⟨xS, rS, edge, _⟩ := pair'
      have two : 1 < S.card := Finset.one_lt_card.mpr ⟨x, xS, r, rS, G.ne_of_adj edge⟩
      rcases hz with ⟨yes, hres⟩ | ⟨no, hres⟩
      · have hc : (S.erase x).card ≤ cl.length := by
          rw [Finset.card_erase_of_mem xS]
          omega
        obtain ⟨I, k, T, st, hr, run, tr, es⟩ := main_loop_trace B hIter cl (S.erase x) hc
          (by omega)
        rw [hres] at hi
        exact ⟨I, k + 1, ki + T, _, Eval.caseCons (a := Val.vtx c) (b := encL cl) rfl
          (Eval.letC (vals := [encL (sortSet S)]) rfl hi
            (Eval.caseCons (a := encL (sortSet (S.erase x))) (b := Val.nil) rfl
              (Eval.caseNil rfl
                (Eval.letC (vals := [encL cl, encL (sortSet (S.erase x))]) rfl hr
                  (Eval.ret rfl))))),
          MainLoop.deleteFirst pair order yes run, CostStatement.LoopTrace.step hi tr, by omega⟩
      · have hc : (S.erase r).card ≤ cl.length := by
          rw [Finset.card_erase_of_mem rS]
          omega
        obtain ⟨I, k, T, st, hr, run, tr, es⟩ := main_loop_trace B hIter cl (S.erase r) hc
          (by omega)
        rw [hres] at hi
        exact ⟨I, k + 1, ki + T, _, Eval.caseCons (a := Val.vtx c) (b := encL cl) rfl
          (Eval.letC (vals := [encL (sortSet S)]) rfl hi
            (Eval.caseCons (a := encL (sortSet (S.erase r))) (b := Val.nil) rfl
              (Eval.caseNil rfl
                (Eval.letC (vals := [encL cl, encL (sortSet (S.erase r))]) rfl hr
                  (Eval.ret rfl))))),
          MainLoop.deleteSecond pair order no run, CostStatement.LoopTrace.step hi tr, by omega⟩

end Trace

/-! ## Further statements of `CostStatements` -/

/-- paper.tex 1785. -/
theorem setComparison_holds : CostStatement.setComparison := by
  unfold CostStatement.setComparison
  refine ⟨10, ?_⟩
  intro V _ _ G _ xs ys hx hN
  obtain ⟨k, h, b⟩ := eqList_spec (Fintype.card V) (oracleOf G) xs ys
  rw [eqQ_oracle] at h
  exact ⟨k, h, by omega⟩

/-- paper.tex 1819-1820. -/
theorem lexComparison_holds : CostStatement.lexComparison := by
  unfold CostStatement.lexComparison
  refine ⟨11, ?_⟩
  intro V _ _ G _ xs ys hy hN
  obtain ⟨k, h, b⟩ := lexLt_spec (Fintype.card V) (oracleOf G) ys xs
  exact ⟨lexR (oracleOf G) ys xs, k, h, lexR_oracle G ys xs, by omega⟩

/-- paper.tex 1803. -/
theorem candidateComponents_holds : CostStatement.candidateComponents := by
  unfold CostStatement.candidateComponents
  refine ⟨13 * paperK + 100, ?_⟩
  intro V _ _ G _ J Z hN
  have hJ := Finset.card_le_univ J
  have hlJ : (sortSet J).length = J.card := Finset.length_sort (· ≤ ·)
  refine ⟨?_, ?_, ?_⟩
  · intro Cs hlen hmem
    obtain ⟨k, h, b⟩ := unionOf_spec (Fintype.card V) (oracleOf G) Cs (Fintype.card V) hmem
      (sortSet J)
    rw [hlJ] at b
    have e : (sortSet J).filter (unionQ (oracleOf G) Cs) =
        (sortSet J).filter (fun v => decide (∃ C ∈ Cs, v ∈ C)) := by
      apply List.filter_congr
      intro v _
      apply Bool.eq_iff_iff.mpr
      rw [unionQ_oracle, decide_eq_true_iff]
    rw [e] at h
    refine ⟨k, h, ?_⟩
    have m : J.card * (Cs.length * (5 * Fintype.card V + 8) + 9) ≤
        Fintype.card V * (paperK * (5 * Fintype.card V + 8) + 9) :=
      Nat.mul_le_mul hJ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _)
    have e3 : paperK * (5 * Fintype.card V + 8) + 9 =
        (5 * paperK) * Fintype.card V + (8 * paperK + 9) := by ring
    rw [e3] at m
    have q := quad_conv (Fintype.card V) (5 * paperK) (8 * paperK + 9) 2 k hN (by omega)
    exact q.trans (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨k, h, b⟩ := keepNot_spec (Fintype.card V) (oracleOf G) (sortSet Z) (sortSet J)
    have hlZ : (sortSet Z).length = Z.card := Finset.length_sort (· ≤ ·)
    have hZ := Finset.card_le_univ Z
    rw [hlJ, hlZ] at b
    have e : (sortSet J).filter (nmemQ (oracleOf G) (sortSet Z)) = sortSet (J \ Z) :=
      sortSet_filter J _ (J \ Z) (fun x => by
        rw [Finset.mem_sdiff]
        unfold nmemQ
        rw [memQ_oracle]
        simp [mem_sortSet])
    rw [e] at h
    refine ⟨k, h, ?_⟩
    have m : J.card * (5 * Z.card + 9) ≤ Fintype.card V * (5 * Fintype.card V + 9) :=
      Nat.mul_le_mul hJ (by omega)
    have q := quad_conv (Fintype.card V) 5 9 2 k hN (by omega)
    exact q.trans (Nat.mul_le_mul_right _ (by omega))
  · have hl : (sortSet (J \ Z)).length = (J \ Z).card := Finset.length_sort (· ≤ ·)
    have hD := Finset.card_le_univ (J \ Z)
    obtain ⟨k, h, b⟩ := comps_spec (Fintype.card V) (oracleOf G) (sortSet (J \ Z)).length
      (sortSet (J \ Z)) (sortSet (J \ Z)) (Nat.le_refl _)
    have pieces := comps_pieces G (sortSet (J \ Z)) (sortSet (J \ Z))
      (Finset.sort_nodup (J \ Z) (· ≤ ·)) (Nat.le_refl _)
    have eT : (sortSet (J \ Z)).toFinset = J \ Z := Finset.sort_toFinset (J \ Z) (· ≤ ·)
    rw [eT] at pieces
    rw [hl] at b
    refine ⟨compsL (oracleOf G) (sortSet (J \ Z)) (sortSet (J \ Z)), k, h, ?_, pieces⟩
    have m : (J \ Z).card * (13 * (J \ Z).card + 29) ≤
        Fintype.card V * (13 * Fintype.card V + 29) := Nat.mul_le_mul hD (by omega)
    have q := quad_conv (Fintype.card V) 13 29 3 k hN (by omega)
    exact q.trans (Nat.mul_le_mul_right _ (by omega))

/-- paper.tex 1808-1811. -/
theorem subsetTest_holds : CostStatement.subsetTest := by
  unfold CostStatement.subsetTest
  refine ⟨5 * 10075 + 16, ?_⟩
  intro V _ _ G _ xs nd
  obtain ⟨k, h, b⟩ := hasIndep_spec (Fintype.card V) (oracleOf G) 10075
    (List.replicate (10074 + 1) ()) xs []
    (by rw [List.length_replicate]; show 0 + (10074 + 1) ≤ 10075; omega)
  rw [List.length_replicate] at b
  have key := indep_finset G nd (List.replicate (10074 + 1) ())
  rw [List.length_replicate] at key
  exact ⟨_, k, h, key, by rw [show paperK = 10074 from rfl]; omega⟩

/-- lem:balanced, the time part, for every size. -/
theorem balancedSearchTime_holds : CostStatement.balancedSearchTime := by
  unfold CostStatement.balancedSearchTime
  refine ⟨(2 ^ 6 * (6 * 10074 + 20324) + sepC 10074 * 2 ^ (10074 + 1)) +
    ((6 * 10074 + 20324) + sepC 10074), ?_⟩
  intro V _ _ G _ J B hBJ
  obtain ⟨k, h, b⟩ := sep_set_spec G (Fintype.card V) J (sortSet B)
  have eB : (sortSet B).toFinset = B := Finset.sort_toFinset B (· ≤ ·)
  have lB : (sortSet B).length = B.card := Finset.length_sort (· ≤ ·)
  rw [eB] at h
  rw [lB] at b
  have b' := b.trans (sepB_le J.card B.card (Finset.card_le_card hBJ))
  refine ⟨k, h, add_const _ _ _ k ?_⟩
  by_cases hN : 1 ≤ Fintype.card V
  · exact Or.inl (two_term_conv 6 (10074 + 1) 10074 (6 * 10074 + 20324) (sepC 10074) J.card
      (Fintype.card V) k (Finset.card_le_univ J) hN b')
  · right
    have hJ0 : J.card = 0 := by
      have j := Finset.card_le_univ J
      omega
    rw [hJ0] at b'
    simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one] at b'
    exact b'

/-- thm:order, the time part, for every size. -/
theorem orderTime_holds : CostStatement.orderTime := by
  unfold CostStatement.orderTime
  refine ⟨(2 ^ 7 * (6 * 10074 + 20324 + 195) + sepC 10074 * 2 ^ (10074 + 2)) +
    ((6 * 10074 + 20324 + 195) + sepC 10074), ?_⟩
  intro V _ _ G _ U
  obtain ⟨k, res, h, b, ok, bad⟩ := proc_run G (Fintype.card V) U
  have b' := b.trans (procB_le U.card)
  refine ⟨res, k, h, add_const _ _ _ k ?_, ok, bad⟩
  by_cases hN : 1 ≤ Fintype.card V
  · exact Or.inl (two_term_conv 7 (10074 + 2) 10074 (6 * 10074 + 20324 + 195) (sepC 10074)
      U.card (Fintype.card V) k (Finset.card_le_univ U) hN b')
  · right
    have hU0 : U.card = 0 := by
      have j := Finset.card_le_univ U
      omega
    rw [hU0] at b'
    simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one] at b'
    exact b'

/-- paper.tex 1931: the calls of the main loop. -/
theorem loopDecomposition_holds : CostStatement.loopDecomposition := by
  unfold CostStatement.loopDecomposition
  obtain ⟨cI, hI⟩ := iteration_holds
  intro V _ _ G _ ehf hn
  have hIter : IterOk G (cI * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL)) := by
    unfold IterOk
    intro S
    exact @hI V _ _ G _ ehf S hn
  have hl : (sortSet (Finset.univ : Finset V)).length = Fintype.card V :=
    (Finset.length_sort (· ≤ ·)).trans Finset.card_univ
  obtain ⟨I, k, T, st, h, run, tr, es⟩ := main_loop_trace G _ hIter
    (sortSet (Finset.univ : Finset V)) Finset.univ (by rw [hl, Finset.card_univ])
    (by rw [hl]; exact hn)
  exact ⟨I, k, T, _, tr, run,
    Eval.letC (vals := [encL (sortSet (Finset.univ : Finset V)),
      encL (sortSet (Finset.univ : Finset V))]) rfl h (Eval.ret rfl), by omega⟩

/-- The body of the main loop. -/
theorem mainLoopBody_holds : CostStatement.mainLoopBody := by
  unfold CostStatement.mainLoopBody
  obtain ⟨cI, hI⟩ := iteration_holds
  refine ⟨cI, ?_⟩
  intro V _ _ G _ ehf hn clock S hS
  have hIter : IterOk G (cI * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL)) := by
    unfold IterOk
    intro S
    exact @hI V _ _ G _ ehf S hn
  exact main_loop G _ hIter clock S hS

/-- The entries of the program are the named bodies. -/
theorem entryBodies_holds : CostStatement.entryBodies := by
  unfold CostStatement.entryBodies
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- Further counting claims, proved in the `Paper*` modules. -/
theorem countingClaimsMore_holds : CostStatement.countingClaimsMore := by
  unfold CostStatement.countingClaimsMore
  exact ⟨poolStep_holds, twoChoices_holds, kPositive_holds, childrenPartition_holds⟩


/-! ## The bound per subset test, the candidate test and the number of searches -/

theorem selNodes_zero (p : ℕ) : CostStatement.selNodes 0 p = 1 := by
  cases p <;> rfl

/-- Function 23 takes at most `(5 h + 12) · selNodes |cl| |xs|` steps when `|ch| + |cl| ≤ h`:
at most `5 h + 12` steps for each node of the tree of partial choices bounded by `selNodes`. -/
theorem hasIndep_nodes {ι : Type} (n : ℕ) (o : Oracle ι) (h : ℕ) :
    ∀ (cl : List Unit) (xs ch : List ι), ch.length + cl.length ≤ h → ∃ c,
      Eval n o prog (argsEnv [encU cl, encL xs, encL ch]) hasIndepBody
        (Val.bool (indepQ o cl xs ch)) c ∧
      c ≤ (5 * h + 12) * CostStatement.selNodes cl.length xs.length
  | [], xs, ch, _ => by
    rw [indepQ_nil]
    refine ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl)), ?_⟩
    show 1 + 1 + 1 ≤ (5 * h + 12) * CostStatement.selNodes 0 xs.length
    rw [selNodes_zero]
    omega
  | k :: cl, [], ch, _ => by
    refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
      (Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl))), ?_⟩
    show 1 + 1 + 1 + 1 ≤ (5 * h + 12) * 1
    omega
  | k :: cl, a :: t, ch, hh => by
    obtain ⟨ca, hca, bca⟩ := anti_spec n o a ch
    obtain ⟨c2, h2, b2⟩ := hasIndep_nodes n o h (k :: cl) t ch hh
    simp only [List.length_cons] at hh
    have b2' : c2 ≤ (5 * h + 12) * CostStatement.selNodes (cl.length + 1) t.length := b2
    have e : (5 * h + 12) * (1 + CostStatement.selNodes cl.length t.length +
        CostStatement.selNodes (cl.length + 1) t.length) =
        (5 * h + 12) + (5 * h + 12) * CostStatement.selNodes cl.length t.length +
          (5 * h + 12) * CostStatement.selNodes (cl.length + 1) t.length := by ring
    cases hanti : antiQ o a ch with
    | false =>
      have e1 : indepQ o (k :: cl) (a :: t) ch = indepQ o (k :: cl) t ch := by
        simp [indepQ, hanti]
      rw [e1]
      rw [hanti] at hca
      refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
        (Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
          (Eval.letC (vals := [Val.vtx a, encL ch]) rfl hca
            (Eval.ifF rfl
              (Eval.letC (vals := [encU (k :: cl), encL t, encL ch]) rfl h2 (Eval.ret rfl))))), ?_⟩
      show _ ≤ (5 * h + 12) * (1 + CostStatement.selNodes cl.length t.length +
        CostStatement.selNodes (cl.length + 1) t.length)
      omega
    | true =>
      obtain ⟨c1, h1, b1⟩ := hasIndep_nodes n o h cl t (a :: ch)
        (by simp only [List.length_cons]; omega)
      rw [hanti] at hca
      cases hi : indepQ o cl t (a :: ch) with
      | true =>
        have e1 : indepQ o (k :: cl) (a :: t) ch = true := by simp [indepQ, hanti, hi]
        rw [e1]
        rw [hi] at h1
        refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
          (Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
            (Eval.letC (vals := [Val.vtx a, encL ch]) rfl hca
              (Eval.ifT rfl
                (Eval.letA (w := encL (a :: ch)) rfl
                  (Eval.letC (vals := [encU cl, encL t, encL (a :: ch)]) rfl h1
                    (Eval.ifT rfl (Eval.ret rfl))))))), ?_⟩
        show _ ≤ (5 * h + 12) * (1 + CostStatement.selNodes cl.length t.length +
          CostStatement.selNodes (cl.length + 1) t.length)
        omega
      | false =>
        have e1 : indepQ o (k :: cl) (a :: t) ch = indepQ o (k :: cl) t ch := by
          simp [indepQ, hanti, hi]
        rw [e1]
        rw [hi] at h1
        refine ⟨_, Eval.caseCons (a := Val.nil) (b := encU cl) rfl
          (Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
            (Eval.letC (vals := [Val.vtx a, encL ch]) rfl hca
              (Eval.ifT rfl
                (Eval.letA (w := encL (a :: ch)) rfl
                  (Eval.letC (vals := [encU cl, encL t, encL (a :: ch)]) rfl h1
                    (Eval.ifF rfl
                      (Eval.letC (vals := [encU (k :: cl), encL t, encL ch]) rfl h2
                        (Eval.ret rfl)))))))), ?_⟩
        show _ ≤ (5 * h + 12) * (1 + CostStatement.selNodes cl.length t.length +
          CostStatement.selNodes (cl.length + 1) t.length)
        omega

/-- paper.tex 1811: the bound per test. -/
theorem subsetStep_holds : CostStatement.subsetStep := by
  unfold CostStatement.subsetStep
  refine ⟨5 * 10075 + 12, ?_⟩
  intro V _ _ G _
  constructor
  · intro a ch hch
    obtain ⟨k, h, b⟩ := anti_spec (Fintype.card V) (oracleOf G) a ch
    have e : antiQ (oracleOf G) a ch = decide (∀ b ∈ ch, ¬ G.Adj a b) := by
      apply Bool.eq_iff_iff.mpr
      rw [antiQ_oracle, decide_eq_true_iff]
    rw [e] at h
    have hch' : ch.length ≤ 10074 + 1 := hch
    exact ⟨k, h, by omega⟩
  · intro xs
    obtain ⟨k, h, b⟩ := hasIndep_nodes (Fintype.card V) (oracleOf G) 10075
      (List.replicate (10074 + 1) ()) xs []
      (by rw [List.length_replicate]; show 0 + (10074 + 1) ≤ 10075; omega)
    rw [List.length_replicate] at b
    exact ⟨_, k, h, b⟩

theorem cand_arith (N j z b K A k : ℕ) (hj : j ≤ N) (hz : z ≤ N) (hb : b ≤ N) (hN : 1 ≤ N)
    (h : k ≤ j * (5 * z + 9) + j * (13 * j + 29) + 2 * j * (5 * b + 19) +
      A * (2 * j) ^ (K + 1) + 12) :
    k ≤ (116 + A * 2 ^ (K + 1)) * (N ^ 2 + N ^ (K + 1)) := by
  have m1 : j * (5 * z + 9) ≤ N * (5 * N + 9) := Nat.mul_le_mul hj (by omega)
  have m2 : j * (13 * j + 29) ≤ N * (13 * N + 29) := Nat.mul_le_mul hj (by omega)
  have m3 : 2 * j * (5 * b + 19) ≤ 2 * N * (5 * N + 19) := Nat.mul_le_mul (by omega) (by omega)
  have p : (2 * j) ^ (K + 1) ≤ (2 * N) ^ (K + 1) := Nat.pow_le_pow_left (by omega) _
  have e : (2 * N) ^ (K + 1) = 2 ^ (K + 1) * N ^ (K + 1) := Nat.mul_pow _ _ _
  have m4 := Nat.mul_le_mul_left A p
  rw [e] at m4
  have e1 : N * (5 * N + 9) + N * (13 * N + 29) + 2 * N * (5 * N + 19) =
      28 * (N * N) + 76 * N := by ring
  have h1 : N ≤ N * N := Nat.le_mul_self N
  have e2 : (116 + A * 2 ^ (K + 1)) * (N ^ 2 + N ^ (K + 1)) =
      116 * (N * N) + A * (2 ^ (K + 1) * N ^ (K + 1)) +
        (116 * N ^ (K + 1) + A * 2 ^ (K + 1) * N ^ 2) := by ring
  omega

/-- paper.tex 1803-1811: the test of one candidate. -/
theorem candidateTest_holds : CostStatement.candidateTest := by
  unfold CostStatement.candidateTest
  refine ⟨116 + (5 * 10075 + 16) * 2 ^ (10074 + 1), ?_⟩
  intro V _ _ G _ J B Z hN
  obtain ⟨k, h, b⟩ := passes_spec (Fintype.card V) (oracleOf G) (sortSet J) (sortSet B)
    (sortSet Z) 10074 10075 (Nat.le_refl _)
  have hlJ : (sortSet J).length = J.card := Finset.length_sort (· ≤ ·)
  have hlB : (sortSet B).length = B.card := Finset.length_sort (· ≤ ·)
  have hlZ : (sortSet Z).length = Z.card := Finset.length_sort (· ≤ ·)
  rw [hlJ, hlB, hlZ] at b
  have key := passQ_iff G (sortSet J) (sortSet B) (sortSet Z) (Finset.sort_nodup J (· ≤ ·)) 10074
  have eJ : (sortSet J).toFinset = J := Finset.sort_toFinset J (· ≤ ·)
  have eB : (sortSet B).toFinset = B := Finset.sort_toFinset B (· ≤ ·)
  have eZ : (sortSet Z).toFinset = Z := Finset.sort_toFinset Z (· ≤ ·)
  rw [eJ, eB, eZ] at key
  exact ⟨_, k, h, key, cand_arith (Fintype.card V) J.card Z.card B.card 10074 (5 * 10075 + 16) k
    (Finset.card_le_univ J) (Finset.card_le_univ Z) (Finset.card_le_univ B) hN b⟩

theorem selsL_length {ι : Type} : ∀ (cl : List Unit) (F ch : List (List ι)),
    (selsL cl F ch).length = Nat.choose F.length cl.length
  | [], F, ch => by
    rw [selsL_nil]
    simp
  | _ :: cl, [], ch => by
    show 0 = Nat.choose 0 (cl.length + 1)
    simp
  | k :: cl, C :: Ft, ch => by
    show (selsL cl Ft (C :: ch) ++ selsL (k :: cl) Ft ch).length =
      Nat.choose (Ft.length + 1) (cl.length + 1)
    rw [List.length_append, selsL_length cl Ft (C :: ch), selsL_length (k :: cl) Ft ch,
      Nat.choose_succ_succ] <;> rfl

/-- paper.tex 1797: one evaluation per subfamily. -/
theorem candidateEvaluations_holds : CostStatement.candidateEvaluations := by
  unfold CostStatement.candidateEvaluations
  intro V _ _ G _ J
  have ff := famFacts G J
  have hcard := FamFacts.card G ff
  obtain ⟨_, _, m3, m4⟩ := minU_len (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J))
  rw [List.length_replicate] at m3 m4
  have hcl : (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J))).length =
      min 10074 (famL (oracleOf G) (sortSet J)).length := by
    by_cases hle : 10074 ≤ (famL (oracleOf G) (sortSet J)).length
    · rw [m3 hle, Nat.min_eq_left hle]
    · have hle' : (famL (oracleOf G) (sortSet J)).length ≤ 10074 := by omega
      rw [m4 hle', Nat.min_eq_right hle']
  constructor
  · show (selsL (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J)))
      (famL (oracleOf G) (sortSet J)) []).length =
      ((cliqueFamily G J).powersetCard (min 10074 (cliqueFamily G J).card)).card
    rw [selsL_length, Finset.card_powersetCard, hcard, hcl]
  · intro Bl
    exact enumL_fold _ _ _ _ _

/-- paper.tex 1766: at most `|U|` searches in a successful run. -/
theorem orderingSearches_holds : CostStatement.orderingSearches := by
  unfold CostStatement.orderingSearches
  intro V _ _ G _ U ord s hs
  obtain ⟨hiff, hle⟩ := @searchCount_holds V _ _ G _ U (queueWith (scanPieces G U) ∅) ord
  have run : OrderRun G U (queueWith (scanPieces G U) ∅) ord := hiff.mpr ⟨s, hs⟩
  obtain ⟨nd, eU⟩ := Alg.procedure_ordering G run
  have j := hle s hs
  have len : ord.length = U.card := by
    rw [← eU, List.toFinset_card_of_nodup nd]
  omega


/-! ## The degree as a function of the bounds -/

theorem cFun_lt {b b' : ℕ} (h : b < b') : cFun b < cFun b' := by
  have m := Nat.choose_le_choose 2 (Nat.le_of_lt h)
  unfold cFun
  omega

theorem boundK_lt_left {a a' b c : ℕ} (h : a < a') (hbc : 1 ≤ b + c) :
    CostStatement.boundK a b c < CostStatement.boundK a' b c := by
  unfold CostStatement.boundK
  have pos : 1 ≤ cFun b + cFun c := by
    unfold cFun
    omega
  have m := Nat.mul_le_mul_right (cFun b + cFun c) (show a + 1 ≤ a' from h)
  have e : (a + 1) * (cFun b + cFun c) = a * (cFun b + cFun c) + (cFun b + cFun c) := by ring
  omega

theorem boundK_lt_of_sum {a s s' : ℕ} (ha : 1 ≤ a) (h : s < s') : a * s < a * s' := by
  have m := Nat.mul_le_mul_left a (show s + 1 ≤ s' from h)
  have e : a * (s + 1) = a * s + a := by ring
  omega

/-- paper.tex 3639-3644: the degree as a function of the bounds. -/
theorem degreeInBounds_holds : CostStatement.degreeInBounds := by
  unfold CostStatement.degreeInBounds
  have hK : CostStatement.boundK 23 29 2 = paperK := paperK_eq.symm
  refine ⟨hK, ?_, fun L => ?_, fun L L' h => by omega, fun a a' b c h hbc => ?_,
    fun a b b' c ha h => ?_, fun a b c c' ha h => ?_⟩
  · unfold CostStatement.degreeOf
    rw [hK]
    rfl
  · rw [poly_deg (2 * L)]
    omega
  · have k := boundK_lt_left h hbc
    unfold CostStatement.degreeOf
    omega
  · have k : CostStatement.boundK a b c < CostStatement.boundK a b' c := by
      unfold CostStatement.boundK
      have j := cFun_lt h
      exact boundK_lt_of_sum ha (by omega)
    unfold CostStatement.degreeOf
    omega
  · have k : CostStatement.boundK a b c < CostStatement.boundK a b c' := by
      unfold CostStatement.boundK
      have j := cFun_lt h
      exact boundK_lt_of_sum ha (by omega)
    unfold CostStatement.degreeOf
    omega

end EHFPaper.Lang
