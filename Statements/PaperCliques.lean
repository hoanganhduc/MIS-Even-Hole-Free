import Statements.PaperStatements
import Statements.PaperSec6
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The family of cliques and three cited results

Proofs of Lemma 4.6 (`Statement.pool`), Lemma 4.7 (`Statement.cliqueCover`), the two counting
claims of Section 5 about `𝒞(J)` (`Statement.poolStages`, `Statement.subfamilyCount`), the
remark `Statement.noFourCycle`, and the cited results `Cited.wagon`, `Cited.farber` and
`Cited.motzkinStraus`. The proofs of the clique-family lemmas adapt `cliquePool_valid`,
`cliquePool_covers`, `cliquePool_card` and `pool_cover` of `OrderedGoal`, with
"no induced four-cycle" in place of even-hole-freeness.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## Arithmetic -/

/-- `1 + l(l+1)/2 ≤ (n+1)^2` for `l ≤ n`. -/
theorem quad_bound {l n : ℕ} (h : l ≤ n) : 1 + l * (l + 1) / 2 ≤ (n + 1) ^ 2 := by
  have h1 : l * (l + 1) / 2 ≤ l * (l + 1) := Nat.div_le_self _ _
  have h2 : l * (l + 1) ≤ n * (n + 1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
  have h3 : (n + 1) ^ 2 = n * (n + 1) + n + 1 := by ring
  rw [h3]
  omega

/-! ## The family of a list -/

section Family

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Rule (3): the empty set is a member at every stage. -/
theorem empty_mem_cliqueFamilyOfList (G : SimpleGraph V) [DecidableRel G.Adj] (xs : List V) :
    ∅ ∈ cliqueFamilyOfList G xs := by
  cases xs with
  | nil => simp [cliqueFamilyOfList]
  | cons v xs =>
    rw [cliqueFamilyOfList]
    exact Finset.mem_insert_self _ _

/-- Adding a vertex complete to a clique gives a clique. -/
theorem cliques_insert_complete {G : SimpleGraph V} {v : V} {L : Finset V}
    (cl : IsComplete G L) (full : ∀ x ∈ L, G.Adj v x) : IsComplete G (insert v L) := by
  intro x hx y hy diff
  rcases Finset.mem_insert.mp hx with xv | hx <;> rcases Finset.mem_insert.mp hy with yv | hy
  · exact (diff (xv.trans yv.symm)).elim
  · rw [xv]
    exact full y hy
  · rw [yv]
    exact (full x hx).symm
  · exact cl x hx y hy diff

/-- Without an induced four-cycle, two distinct common neighbors of two distinct nonadjacent
vertices are adjacent. -/
theorem common_adj_of_noFourCycle {G : SimpleGraph V} [DecidableRel G.Adj] {J : Finset V}
    (h4 : NoInducedFourCycle G J) {a b x y : V}
    (ha : a ∈ J) (hb : b ∈ J) (hx : x ∈ J) (hy : y ∈ J)
    (ab : a ≠ b) (miss : ¬ G.Adj a b) (xy : x ≠ y)
    (ax : G.Adj a x) (bx : G.Adj b x) (ay : G.Adj a y) (by' : G.Adj b y) : G.Adj x y := by
  by_contra gap
  unfold NoInducedFourCycle HasInducedFourCycle at h4
  exact h4 ⟨a, ha, x, hx, b, hb, y, hy, ab, xy, ax, bx.symm, by', ay.symm, miss, gap⟩

/-- Lemma 4.6, first part, for every stage: the members are cliques of the processed set. -/
theorem cliqueFamilyOfList_valid (G : SimpleGraph V) [DecidableRel G.Adj] {J : Finset V}
    (h4 : NoInducedFourCycle G J) (xs : List V) (nd : xs.Nodup) (sub : xs.toFinset ⊆ J) :
    ∀ L ∈ cliqueFamilyOfList G xs, L ⊆ xs.toFinset ∧ IsComplete G L := by
  induction xs with
  | nil => simp [cliqueFamilyOfList, IsComplete]
  | cons v xs ih =>
    intro L hL
    rw [cliqueFamilyOfList] at hL
    rw [List.toFinset_cons] at sub ⊢
    have nd' : xs.Nodup := (List.nodup_cons.mp nd).2
    have fresh : v ∉ xs.toFinset := fun h => (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp h)
    have sub' : xs.toFinset ⊆ J := (Finset.subset_insert _ _).trans sub
    have vJ : v ∈ J := sub (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp hL with rfl | rest
    · exact ⟨Finset.empty_subset _, by simp [IsComplete]⟩
    rcases Finset.mem_union.mp rest with grown | seed
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp grown
      obtain ⟨subK, cl⟩ := ih nd' sub' K hK
      by_cases full : ∀ x ∈ K, G.Adj v x
      · rw [poolGrow, if_pos full]
        exact ⟨Finset.insert_subset_insert v subK, cliques_insert_complete cl full⟩
      · rw [poolGrow, if_neg full]
        exact ⟨subK.trans (Finset.subset_insert _ _), cl⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp seed
      obtain ⟨uD, miss⟩ := Finset.mem_filter.mp hu
      have vu : v ≠ u := by
        intro eq
        apply fresh
        rw [eq]
        exact uD
      refine ⟨?_, ?_⟩
      · unfold poolSeed
        exact Finset.insert_subset_insert v (Finset.filter_subset _ _)
      · unfold poolSeed
        apply cliques_insert_complete
        · intro x hx y hy xy
          obtain ⟨xD, vx, ux⟩ := Finset.mem_filter.mp hx
          obtain ⟨yD, vy, uy⟩ := Finset.mem_filter.mp hy
          exact common_adj_of_noFourCycle h4 vJ (sub' uD) (sub' xD) (sub' yD) vu miss xy
            vx ux vy uy
        · intro x hx
          exact (Finset.mem_filter.mp hx).2.1

/-- Lemma 4.6, last part, for every stage: every clique of the processed set lies in a
member. -/
theorem cliqueFamilyOfList_covers (G : SimpleGraph V) [DecidableRel G.Adj] {J : Finset V}
    (h4 : NoInducedFourCycle G J) (xs : List V) (nd : xs.Nodup) (sub : xs.toFinset ⊆ J) :
    ∀ A ⊆ xs.toFinset, IsComplete G A → ∃ L ∈ cliqueFamilyOfList G xs, A ⊆ L := by
  induction xs with
  | nil =>
    intro A subA _
    rw [List.toFinset_nil] at subA
    exact ⟨∅, empty_mem_cliqueFamilyOfList G [], subA⟩
  | cons v xs ih =>
    intro A subA cl
    rw [List.toFinset_cons] at sub subA
    have nd' : xs.Nodup := (List.nodup_cons.mp nd).2
    have sub' : xs.toFinset ⊆ J := (Finset.subset_insert _ _).trans sub
    rw [cliqueFamilyOfList]
    have old : A.erase v ⊆ xs.toFinset := Finset.subset_insert_iff.mp subA
    obtain ⟨L, hL, cover⟩ :=
      ih nd' sub' (A.erase v) old (complete_sub G cl (Finset.erase_subset _ _))
    have grown := Finset.mem_image_of_mem (poolGrow G v) hL
    by_cases full : ∀ x ∈ L, G.Adj v x
    · refine ⟨poolGrow G v L, Finset.mem_insert_of_mem (Finset.mem_union_left _ grown), ?_⟩
      rw [poolGrow, if_pos full]
      exact Finset.subset_insert_iff.mpr cover
    by_cases va : v ∈ A
    · obtain ⟨u, fail⟩ := Classical.not_forall.mp full
      obtain ⟨hu, miss⟩ := Classical.not_imp.mp fail
      obtain ⟨subL, clL⟩ := cliqueFamilyOfList_valid G h4 xs nd' sub' L hL
      have seed : poolSeed G xs.toFinset v u ∈
          (xs.toFinset.filter (fun u => ¬ G.Adj v u)).image (poolSeed G xs.toFinset v) :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨subL hu, miss⟩, rfl⟩
      refine ⟨poolSeed G xs.toFinset v u,
        Finset.mem_insert_of_mem (Finset.mem_union_right _ seed), ?_⟩
      unfold poolSeed
      apply Finset.subset_insert_iff.mpr
      intro x hx
      obtain ⟨xv, xa⟩ := Finset.mem_erase.mp hx
      have vx := cl v va x xa (Ne.symm xv)
      have ux : u ≠ x := by
        intro eq
        apply miss
        rw [eq]
        exact vx
      exact Finset.mem_filter.mpr ⟨old hx, vx, clL u hu x (cover hx) ux⟩
    · refine ⟨poolGrow G v L, Finset.mem_insert_of_mem (Finset.mem_union_left _ grown), ?_⟩
      rw [poolGrow, if_neg full]
      rw [Finset.erase_eq_of_notMem va] at cover
      exact cover

/-- Lemma 4.6, the count, for every list: at most `1 + l(l+1)/2` members after `l` entries.
No hypothesis on the graph or the list is needed. -/
theorem cliqueFamilyOfList_card (G : SimpleGraph V) [DecidableRel G.Adj] (xs : List V) :
    (cliqueFamilyOfList G xs).card ≤ 1 + xs.length * (xs.length + 1) / 2 := by
  induction xs with
  | nil => simp [cliqueFamilyOfList]
  | cons v xs ih =>
    rw [cliqueFamilyOfList, List.length_cons]
    have step : 1 + (1 + xs.length * (xs.length + 1) / 2 + xs.length) ≤
        1 + (xs.length + 1) * (xs.length + 1 + 1) / 2 := by
      have e : (xs.length + 1) * (xs.length + 1 + 1) =
          xs.length * (xs.length + 1) + (xs.length + 1) * 2 := by ring
      rw [e, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
      omega
    refine le_trans ?_ step
    have hA : ((cliqueFamilyOfList G xs).image (poolGrow G v)).card ≤
        1 + xs.length * (xs.length + 1) / 2 := Finset.card_image_le.trans ih
    have hB : ((xs.toFinset.filter (fun u => ¬ G.Adj v u)).image
        (poolSeed G xs.toFinset v)).card ≤ xs.length :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans xs.toFinset_card_le)
    apply Nat.le_trans (Finset.card_insert_le _ _)
    have both := Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add hA hB)
    omega

end Family

/-! ## Lemma 4.6 and the counts of Section 5 -/

/-- Lemma 4.6 (lem:pool), paper.tex 1456-1480. -/
theorem pool_holds : Statement.pool := by
  unfold Statement.pool
  intro V _ _ G _ J h4
  unfold cliqueFamily
  have nd := Finset.sort_nodup J (· ≤ ·)
  have tf : (J.sort (· ≤ ·)).toFinset = J := Finset.sort_toFinset J (· ≤ ·)
  have sub : (J.sort (· ≤ ·)).toFinset ⊆ J := fun x hx => (Finset.ext_iff.mp tf x).mp hx
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨s, c⟩ := cliqueFamilyOfList_valid G h4 (J.sort (· ≤ ·)) nd sub C hC
    exact ⟨s.trans sub, c⟩
  · have count := cliqueFamilyOfList_card G (J.sort (· ≤ ·))
    rw [Finset.length_sort] at count
    exact count
  · intro C mx
    unfold IsMaximalClique at mx
    obtain ⟨cj, cl, top⟩ := mx
    obtain ⟨L, hL, cL⟩ := cliqueFamilyOfList_covers G h4 (J.sort (· ≤ ·)) nd sub C
      (fun x hx => (Finset.ext_iff.mp tf x).mpr (cj hx)) cl
    obtain ⟨s, c⟩ := cliqueFamilyOfList_valid G h4 (J.sort (· ≤ ·)) nd sub L hL
    have same : L = C := top L (s.trans sub) c cL
    rw [← same]
    exact hL

/-- paper.tex 1776: every stage of the construction of `𝒞(J)` has at most `(n+1)^2` members. -/
theorem poolStages_holds : Statement.poolStages := by
  unfold Statement.poolStages
  intro V _ _ G _ J n small i
  have count := cliqueFamilyOfList_card G ((J.sort (· ≤ ·)).drop i)
  have len : ((J.sort (· ≤ ·)).drop i).length ≤ n := by
    rw [List.length_drop, Finset.length_sort]
    omega
  exact count.trans (quad_bound len)

/-- paper.tex 1797: at most `(n+1)^{2K}` subfamilies are examined. -/
theorem subfamilyCount_holds : Statement.subfamilyCount := by
  unfold Statement.subfamilyCount
  intro V _ _ G _ J n small
  have c : (cliqueFamily G J).card ≤ (n + 1) ^ 2 := by
    have count := cliqueFamilyOfList_card G (J.sort (· ≤ ·))
    rw [Finset.length_sort] at count
    exact count.trans (quad_bound small)
  rw [Finset.card_powersetCard]
  calc Nat.choose (cliqueFamily G J).card (min paperK (cliqueFamily G J).card)
      ≤ (cliqueFamily G J).card ^ (min paperK (cliqueFamily G J).card) :=
        Nat.choose_le_pow _ _
    _ ≤ ((n + 1) ^ 2) ^ (min paperK (cliqueFamily G J).card) := Nat.pow_le_pow_left c _
    _ ≤ ((n + 1) ^ 2) ^ paperK :=
        Nat.pow_le_pow_right (pow_pos (Nat.succ_pos n) 2) (min_le_left _ _)
    _ = (n + 1) ^ (2 * paperK) := (pow_mul _ _ _).symm

/-- paper.tex 521: an even-hole-free graph has no induced four-cycle. -/
theorem noFourCycle_holds : Statement.noFourCycle := by
  unfold Statement.noFourCycle
  intro V _ _ G _ ehf J
  unfold NoInducedFourCycle HasInducedFourCycle
  rintro ⟨a, _, b, _, c, _, d, _, ac, bd, ab, bc, cd, da, nac, nbd⟩
  exact nbd (square_clique ehf ac nac bd ab bc.symm da.symm cd)

/-! ## Covering a set of bounded independence number -/

section Cover

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem insert_avoiding_set {I : Finset V} {x : V} (stable : Independent G I)
    (away : AvoidSet G x I) : Independent G (insert x I) := by
  intro u hu v hv
  rcases Finset.mem_insert.mp hu with rfl | ui <;> rcases Finset.mem_insert.mp hv with rfl | vi
  · exact G.irrefl
  · exact (away v vi).2
  · exact fun edge => (away u ui).2 edge.symm
  · exact stable u ui v vi

theorem adjacent_off_erase_set {I S : Finset V} {i x y : V}
    (inc : I ⊆ S) (stable : Independent G I) (size : I.card = alpha G S)
    (hi : i ∈ I) (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y)
    (ax : AvoidSet G x (I.erase i)) (ay : AvoidSet G y (I.erase i)) : G.Adj x y := by
  by_contra miss
  have free : AvoidSet G x (insert y (I.erase i)) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact ⟨xy, miss⟩
    · exact ax u h
  have rest := Finset.erase_subset i I
  have larger := insert_avoiding_set (insert_avoiding_set (independent_mono G stable rest) ay)
    free
  have bound := card_le_alpha G
    (Finset.insert_subset xs (Finset.insert_subset ys (rest.trans inc))) larger
  rw [Finset.card_insert_of_notMem free.notMem, Finset.card_insert_of_notMem ay.notMem,
    Finset.card_erase_add_one hi, size] at bound
  omega

theorem enlarge_groups_set {ι : Type*} (D : Finset ι) (f : ι → Finset V)
    {P : Finset (Finset V)} (pick : ∀ i ∈ D, ∃ L ∈ P, f i ⊆ L) :
    ∃ T ⊆ P, T.card ≤ D.card ∧ ∀ i ∈ D, f i ⊆ T.biUnion id := by
  let g (i : {i // i ∈ D}) := Classical.choose (pick i.1 i.2)
  have spec (i : {i // i ∈ D}) : g i ∈ P ∧ f i.1 ⊆ g i :=
    Classical.choose_spec (pick i.1 i.2)
  refine ⟨D.attach.image g, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
    exact (spec i).1
  · calc
      (D.attach.image g).card ≤ D.attach.card := Finset.card_image_le
      _ = D.card := Finset.card_attach
  · intro i hi x hx
    let j : {i // i ∈ D} := ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨g j, Finset.mem_image_of_mem g (Finset.mem_attach D j),
      (spec j).2 hx⟩

/-- The covering argument behind Lemma 4.7 and Wagon's theorem. Suppose that in `S` any two
distinct common neighbors of two distinct nonadjacent vertices are adjacent, and that every
clique inside `S` lies in a member of `P`. If `α(S) ≤ k`, then at most `k + binom(k,2)` members
of `P` cover `S`. -/
theorem cover_core {S : Finset V} {P : Finset (Finset V)} {k : ℕ}
    (sq : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b → ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → G.Adj x y)
    (covers : ∀ A ⊆ S, IsComplete G A → ∃ L ∈ P, A ⊆ L)
    (small : alpha G S ≤ k) :
    ∃ T ⊆ P, T.card ≤ k + Nat.choose k 2 ∧ S ⊆ T.biUnion id := by
  classical
  obtain ⟨I, inc, stable, size⟩ := alpha_attained G S
  let single (i : V) := S.filter (fun x => AvoidSet G x (I.erase i))
  let common (B : Finset V) := S.filter (fun x => ∀ b ∈ B, G.Adj b x)
  have one (i : V) (hi : i ∈ I) : ∃ L ∈ P, single i ⊆ L := by
    apply covers (single i) (Finset.filter_subset _ _)
    intro x hx y hy xy
    obtain ⟨xs, ax⟩ := Finset.mem_filter.mp hx
    obtain ⟨ys, ay⟩ := Finset.mem_filter.mp hy
    exact adjacent_off_erase_set inc stable size hi xs ys xy ax ay
  have two (B : Finset V) (hb : B ∈ I.powersetCard 2) : ∃ L ∈ P, common B ⊆ L := by
    apply covers (common B) (Finset.filter_subset _ _)
    obtain ⟨bi, count⟩ := Finset.mem_powersetCard.mp hb
    obtain ⟨a, b, ab, rfl⟩ := Finset.card_eq_two.mp count
    have ha : a ∈ ({a,b} : Finset V) := by simp
    have hb' : b ∈ ({a,b} : Finset V) := by simp
    intro x hx y hy xy
    obtain ⟨xs, ax⟩ := Finset.mem_filter.mp hx
    obtain ⟨ys, ay⟩ := Finset.mem_filter.mp hy
    exact sq a (inc (bi ha)) b (inc (bi hb')) ab (stable a (bi ha) b (bi hb')) x xs y ys xy
      (ax a ha) (ax b hb') (ay a ha) (ay b hb')
  obtain ⟨T, tp, nt, singles⟩ := enlarge_groups_set I single one
  obtain ⟨U, up, nu, pairs⟩ := enlarge_groups_set (I.powersetCard 2) common two
  refine ⟨T ∪ U, Finset.union_subset tp up, ?_, ?_⟩
  · rw [Finset.card_powersetCard, size] at nu
    rw [size] at nt
    exact (Finset.card_union_le T U).trans
      (Nat.add_le_add (nt.trans small) (nu.trans (Nat.choose_le_choose 2 small)))
  · rw [Finset.union_biUnion]
    intro x xs
    by_cases xi : x ∈ I
    · refine Finset.mem_union_left _ (singles x xi ?_)
      refine Finset.mem_filter.mpr ⟨xs, ?_⟩
      intro u hu
      obtain ⟨ux, ui⟩ := Finset.mem_erase.mp hu
      exact ⟨Ne.symm ux, stable x xi u ui⟩
    have touch : TouchTail G x I := by
      by_contra miss
      have larger := insert_avoiding_set stable (avoid_of_no_touch xi miss)
      have bound := card_le_alpha G (Finset.insert_subset xs inc) larger
      rw [Finset.card_insert_of_notMem xi, size] at bound
      omega
    obtain ⟨i, hi, xi'⟩ := touch
    by_cases second : TouchTail G x (I.erase i)
    · obtain ⟨j, hj, xj⟩ := second
      obtain ⟨ji, hj'⟩ := Finset.mem_erase.mp hj
      have pair : ({j,i} : Finset V) ∈ I.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hj' (Finset.singleton_subset_iff.mpr hi),
          Finset.card_pair_eq_two_iff.mpr ji⟩
      refine Finset.mem_union_right _ (pairs _ pair ?_)
      refine Finset.mem_filter.mpr ⟨xs, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact xj.symm
      · rw [Finset.mem_singleton.mp h]
        exact xi'.symm
    · have out : x ∉ I.erase i := fun h => xi (Finset.mem_erase.mp h).2
      exact Finset.mem_union_left _ (singles i hi
        (Finset.mem_filter.mpr ⟨xs, avoid_of_no_touch out second⟩))

end Cover

/-- Lemma 4.7 (lem:cliquecover), paper.tex 1485-1499. -/
theorem cliqueCover_holds : Statement.cliqueCover := by
  unfold Statement.cliqueCover
  intro V _ _ G _ J h4 t Y yj small
  unfold CoveredByCliques cFun
  have nd := Finset.sort_nodup J (· ≤ ·)
  have tf : (J.sort (· ≤ ·)).toFinset = J := Finset.sort_toFinset J (· ≤ ·)
  have sub : (J.sort (· ≤ ·)).toFinset ⊆ J := fun x hx => (Finset.ext_iff.mp tf x).mp hx
  have covers : ∀ A ⊆ Y, IsComplete G A → ∃ L ∈ cliqueFamily G J, A ⊆ L := by
    intro A subA cl
    exact cliqueFamilyOfList_covers G h4 (J.sort (· ≤ ·)) nd sub A
      (fun x hx => (Finset.ext_iff.mp tf x).mpr (yj (subA hx))) cl
  have sq : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ¬ G.Adj a b → ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → G.Adj x y := by
    intro a ha b hb ab nab x hx y hy xy ax bx ay by'
    exact common_adj_of_noFourCycle h4 (yj ha) (yj hb) (yj hx) (yj hy) ab nab xy ax bx ay by'
  exact cover_core sq covers small

/-- Wagon's theorem as cited at paper.tex 1494: the covering argument in the complement. -/
theorem wagon_holds : Cited.wagon := by
  unfold Cited.wagon
  intro V _ _ G _ Y t no2 small
  classical
  have sq : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ¬ Gᶜ.Adj a b → ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      Gᶜ.Adj a x → Gᶜ.Adj b x → Gᶜ.Adj a y → Gᶜ.Adj b y → Gᶜ.Adj x y := by
    intro a ha b hb ab nab x hx y hy xy ax bx ay by'
    by_contra gap
    have eab : G.Adj a b := by
      by_contra h
      exact nab ((SimpleGraph.compl_adj G a b).mpr ⟨ab, h⟩)
    have exy : G.Adj x y := by
      by_contra h
      exact gap ((SimpleGraph.compl_adj G x y).mpr ⟨xy, h⟩)
    obtain ⟨ax1, ax2⟩ := (SimpleGraph.compl_adj G a x).mp ax
    obtain ⟨bx1, bx2⟩ := (SimpleGraph.compl_adj G b x).mp bx
    obtain ⟨ay1, ay2⟩ := (SimpleGraph.compl_adj G a y).mp ay
    obtain ⟨by1, by2⟩ := (SimpleGraph.compl_adj G b y).mp by'
    apply no2
    unfold HasInducedTwoEdges
    exact ⟨a, ha, b, hb, x, hx, y, hy, eab, exy, ax1, ay1, bx1, by1, ax2, ay2, bx2, by2⟩
  have alphaC : alpha Gᶜ Y ≤ t := by
    apply alpha_le Gᶜ
    intro I subI ind
    apply small I subI
    intro u hu v hv uv
    by_contra h
    exact ind u hu v hv ((SimpleGraph.compl_adj G u v).mpr ⟨uv, h⟩)
  have covers : ∀ A ⊆ Y, IsComplete Gᶜ A →
      ∃ L ∈ Y.powerset.filter (fun A => IsComplete Gᶜ A), A ⊆ L := by
    intro A subA cl
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subA, cl⟩, Finset.Subset.refl _⟩
  obtain ⟨T, tp, nt, cov⟩ := cover_core (G := Gᶜ) sq covers alphaC
  have e : Nat.choose (t + 1) 2 = Nat.choose t 1 + Nat.choose t 2 := Nat.choose_succ_succ t 1
  refine ⟨T, ?_, ?_, cov⟩
  · rw [e, Nat.choose_one_right]
    exact nt
  · intro I hI
    obtain ⟨hp, cl⟩ := Finset.mem_filter.mp (tp hI)
    refine ⟨Finset.mem_powerset.mp hp, ?_⟩
    intro x hx y hy adj
    exact ((SimpleGraph.compl_adj G x y).mp (cl x hx y hy (G.ne_of_adj adj))).2 adj

/-! ## Farber's bound -/

/-- The maximal cliques of a graph with `s` vertices and no induced four-cycle lie in a family
of at most `1 + s(s+1)/2` sets. All notions are spelled out, so that the statement does not
depend on the equality test of the vertex type. -/
theorem maximalCliques_count {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : Finset V)
    (h4 : ¬ ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ d ∈ J, a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d) :
    ∃ P : Finset (Finset V), P.card ≤ 1 + J.card * (J.card + 1) / 2 ∧
      ∀ C : Finset V, C ⊆ J → (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) →
        (∀ D : Finset V, D ⊆ J → (∀ u ∈ D, ∀ v ∈ D, u ≠ v → G.Adj u v) → C ⊆ D → D = C) →
          C ∈ P := by
  have p : Statement.pool := pool_holds
  unfold Statement.pool at p
  obtain ⟨_, count, mx⟩ := p G J h4
  exact ⟨cliqueFamily G J, count, fun C cj cl top => mx C (And.intro cj (And.intro cl top))⟩

/-- paper.tex 918, with the constant `1`: at most `(s+1)^2` maximal cliques. -/
theorem farber_holds : Cited.farber := by
  unfold Cited.farber
  refine ⟨1, ?_⟩
  intro V fin dec G decAdj J h4 F hF
  let lo : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨P, count, mem⟩ := @maximalCliques_count V fin lo G decAdj J h4
  have sub : F ⊆ P := by
    intro C hC
    have m := hF C hC
    unfold IsMaximalClique at m
    exact mem C m.1 m.2.1 m.2.2
  rw [one_mul]
  exact (Finset.card_le_card sub).trans (count.trans (quad_bound (le_refl J.card)))

/-! ## The corollary of Motzkin and Straus over the reals -/

section MotzkinStraus

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The weight of the closed neighborhood of `i` inside `A`. -/
def closedRow (F : SimpleGraph W) [DecidableRel F.Adj] (A : Finset W) (w : W → ℝ) (i : W) : ℝ :=
  ∑ j ∈ A, if i = j ∨ F.Adj i j then w j else 0

/-- The sum of `w i * w j` over the ordered pairs of `A` that are equal or adjacent. -/
def closedMass (F : SimpleGraph W) [DecidableRel F.Adj] (A : Finset W) (w : W → ℝ) : ℝ :=
  ∑ i ∈ A, w i * closedRow F A w i

theorem closedRow_nonneg (F : SimpleGraph W) [DecidableRel F.Adj] (A : Finset W) (w : W → ℝ)
    (nonneg : ∀ u, 0 ≤ w u) (i : W) : 0 ≤ closedRow F A w i := by
  unfold closedRow
  apply Finset.sum_nonneg
  intro j _
  by_cases h : i = j ∨ F.Adj i j
  · rw [if_pos h]
    exact nonneg j
  · rw [if_neg h]

theorem closedMass_nonneg (F : SimpleGraph W) [DecidableRel F.Adj] (A : Finset W) (w : W → ℝ)
    (nonneg : ∀ u, 0 ≤ w u) : 0 ≤ closedMass F A w := by
  unfold closedMass
  exact Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (closedRow_nonneg F A w nonneg i)

theorem greedy_mass_step_real (k : ℕ) (d b c : ℝ) (hc : 0 ≤ c) (h : b ^ 2 ≤ (k : ℝ) * c) :
    (d + b) ^ 2 ≤ ((k : ℝ) + 1) * (d ^ 2 + c) := by
  have cross : 2 * (d * b) ≤ (k : ℝ) * d ^ 2 + c := by
    rcases Nat.eq_zero_or_pos k with k0 | kp
    · rw [k0, Nat.cast_zero, zero_mul] at h
      have b0 : b = 0 := by
        have sq0 : b ^ 2 = 0 := le_antisymm h (sq_nonneg b)
        exact pow_eq_zero_iff (two_ne_zero) |>.mp sq0
      rw [k0, b0, Nat.cast_zero, zero_mul, mul_zero, mul_zero, zero_add]
      exact hc
    · have kr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast kp
      have h1 : 0 ≤ ((k : ℝ) * d - b) ^ 2 := sq_nonneg _
      have scaled : (k : ℝ) * (2 * (d * b)) ≤ (k : ℝ) * ((k : ℝ) * d ^ 2 + c) := by
        nlinarith [h1, h]
      exact le_of_mul_le_mul_left scaled (by linarith)
  nlinarith [cross, h]

/-- Real weights: if every independent subset of `A` has at most `k` vertices, then the square
of the total weight of `A` is at most `k` times the closed mass of `A`. -/
theorem closedMass_lower (F : SimpleGraph W) [DecidableRel F.Adj] (w : W → ℝ)
    (nonneg : ∀ u, 0 ≤ w u) (k : ℕ) (A : Finset W)
    (bound : ∀ S ⊆ A, Independent F S → S.card ≤ k) :
    (∑ i ∈ A, w i) ^ 2 ≤ (k : ℝ) * closedMass F A w := by
  induction k generalizing A with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · simp [closedMass]
    obtain ⟨i, hi⟩ := ne
    have single : Independent F {i} := by
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact F.irrefl
    have bad := bound {i} (Finset.singleton_subset_iff.mpr hi) single
    simp at bad
  | succ k ih =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · simp [closedMass]
    obtain ⟨i, hi, least⟩ := A.exists_min_image (closedRow F A w) ne
    let B := A.filter (fun j => i = j ∨ F.Adj i j)
    let T := A.filter (fun j => ¬ (i = j ∨ F.Adj i j))
    have subB : B ⊆ A := Finset.filter_subset _ _
    have subT : T ⊆ A := Finset.filter_subset _ _
    have outside (j : W) (hj : j ∈ T) : ¬ (i = j ∨ F.Adj i j) := (Finset.mem_filter.mp hj).2
    have smaller : ∀ S ⊆ T, Independent F S → S.card ≤ k := by
      intro S st sep
      have fresh : i ∉ S := fun h => outside i (st h) (Or.inl rfl)
      have extend : Independent F (insert i S) := by
        intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | us <;>
          rcases Finset.mem_insert.mp hv with rfl | vs
        · exact F.irrefl
        · exact fun edge => outside v (st vs) (Or.inr edge)
        · exact fun edge => outside u (st us) (Or.inr edge.symm)
        · exact sep u us v vs
      have size := bound (insert i S) (Finset.insert_subset hi (st.trans subT)) extend
      rw [Finset.card_insert_of_notMem fresh] at size
      exact Nat.le_of_succ_le_succ size
    have split_sum (f : W → ℝ) :
        (∑ j ∈ B, f j) + (∑ j ∈ T, f j) = ∑ j ∈ A, f j :=
      Finset.sum_filter_add_sum_filter_not A (fun j => i = j ∨ F.Adj i j) f
    have weightB : (∑ j ∈ B, w j) = closedRow F A w i := by
      unfold closedRow
      exact Finset.sum_filter _ _
    have costB : (∑ j ∈ B, w j) ^ 2 ≤ ∑ j ∈ B, w j * closedRow F A w j := by
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (weightB.le.trans (least j (subB hj))) (nonneg j)
    have costT : closedMass F T w ≤ ∑ j ∈ T, w j * closedRow F A w j := by
      unfold closedMass
      refine Finset.sum_le_sum ?_
      intro j _
      apply mul_le_mul_of_nonneg_left _ (nonneg j)
      unfold closedRow
      refine Finset.sum_le_sum_of_subset_of_nonneg subT ?_
      intro l _ _
      by_cases h : j = l ∨ F.Adj j l
      · rw [if_pos h]
        exact nonneg l
      · rw [if_neg h]
    have cost : (∑ j ∈ B, w j) ^ 2 + closedMass F T w ≤ closedMass F A w :=
      (add_le_add costB costT).trans_eq (split_sum (fun j => w j * closedRow F A w j))
    have step := greedy_mass_step_real k (∑ j ∈ B, w j) (∑ j ∈ T, w j) (closedMass F T w)
      (closedMass_nonneg F T w nonneg) (ih T smaller)
    have scale : ((k : ℝ) + 1) * ((∑ j ∈ B, w j) ^ 2 + closedMass F T w) ≤
        ((k : ℝ) + 1) * closedMass F A w :=
      mul_le_mul_of_nonneg_left cost (add_nonneg (Nat.cast_nonneg k) zero_le_one)
    rw [← split_sum w, Nat.cast_add_one]
    exact step.trans scale

/-- The closed mass of the whole vertex set is the expression of the cited inequality. -/
theorem closedMass_univ (F : SimpleGraph W) [DecidableRel F.Adj] (x : W → ℝ) :
    closedMass F Finset.univ x =
      (∑ u, x u ^ 2) + ∑ u, ∑ v, if F.Adj u v then x u * x v else 0 := by
  unfold closedMass closedRow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro u _
  have term : ∀ v, x u * (if u = v ∨ F.Adj u v then x v else 0) =
      (if u = v then x u * x v else 0) + (if F.Adj u v then x u * x v else 0) := by
    intro v
    by_cases e : u = v
    · have loop : ¬ F.Adj u v := by
        rw [e]
        exact F.irrefl
      rw [if_pos (Or.inl e), if_pos e, if_neg loop, add_zero]
    · by_cases a : F.Adj u v
      · rw [if_pos (Or.inr a), if_neg e, if_pos a, zero_add]
      · have neither : ¬ (u = v ∨ F.Adj u v) := fun h => h.elim e a
        rw [if_neg neither, if_neg e, if_neg a, mul_zero, add_zero]
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun v _ => term v), Finset.sum_add_distrib,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ u), pow_two]

end MotzkinStraus

/-- The corollary of Motzkin and Straus cited at paper.tex 3305. -/
theorem motzkinStraus_holds : Cited.motzkinStraus := by
  unfold Cited.motzkinStraus
  intro W _ _ F _ ne x nonneg total
  have key := closedMass_lower F x nonneg (alpha F Finset.univ) Finset.univ
    (fun S subS ind => card_le_alpha F subS ind)
  rw [total, one_pow, closedMass_univ] at key
  obtain ⟨u⟩ := ne
  have single : Independent F {u} := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact F.irrefl
  have one : 1 ≤ alpha F Finset.univ := by
    have := card_le_alpha F (Finset.subset_univ {u}) single
    rw [Finset.card_singleton] at this
    exact this
  have pos : (0 : ℝ) < (alpha F Finset.univ : ℝ) := Nat.cast_pos.mpr one
  rw [div_le_iff₀' pos]
  exact key

end

end EHFPaper
