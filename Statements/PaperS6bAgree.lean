import Statements.PaperSec6
import Statements.PaperBridge

/-!
# Two graphs that agree on a vertex set

If two graphs on the same vertex type have the same edges inside a set `S`, every notion that
only concerns `S` agrees for the two graphs. Each lemma gives one direction; the other one is
the same lemma for `AgreeOn.symm`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- The two graphs have the same edges between vertices of `S`. -/
def AgreeOn {V : Type*} (G₁ G₂ : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, (G₁.Adj u v ↔ G₂.Adj u v)

section Agree

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

theorem AgreeOn.symm {S : Finset V} (ag : AgreeOn G₁ G₂ S) : AgreeOn G₂ G₁ S :=
  fun u hu v hv => (ag u hu v hv).symm

theorem AgreeOn.mono {S T : Finset V} (ag : AgreeOn G₁ G₂ T) (sub : S ⊆ T) :
    AgreeOn G₁ G₂ S :=
  fun u hu v hv => ag u (sub hu) v (sub hv)

theorem agree_onPath {S : Finset V} (ag : AgreeOn G₁ G₂ S) {p : ℕ → V} {n : ℕ}
    (h : OnPath G₁ S p n) : OnPath G₂ S p n :=
  ⟨h.1, fun i j ij jn => ⟨(h.2 i j ij jn).1,
    (ag _ (h.1 i (Nat.lt_trans ij jn)) _ (h.1 j jn)).symm.trans (h.2 i j ij jn).2⟩⟩

theorem agree_rim {S : Finset V} (ag : AgreeOn G₁ G₂ S) {p : ℕ → V} {n : ℕ}
    (h : Rim G₁ S p n) : Rim G₂ S p n :=
  ⟨h.long, h.inside, fun i j ij jn => ⟨(h.pair i j ij jn).1,
    (ag _ (h.inside i (Nat.lt_trans ij jn)) _ (h.inside j jn)).symm.trans
      (h.pair i j ij jn).2⟩⟩

theorem agree_ehfOn {S : Finset V} (ag : AgreeOn G₁ G₂ S) (h : EvenHoleFreeOn G₁ S) :
    EvenHoleFreeOn G₂ S :=
  fun p n r => h p n (agree_rim ag.symm r)

theorem agree_reach {S : Finset V} (ag : AgreeOn G₁ G₂ S) {u v : V}
    (h : Reach G₁ (fun z => z ∈ S) u v) : Reach G₂ (fun z => z ∈ S) u v := by
  obtain ⟨L, g, h0, hL, hP, hadj⟩ := h
  exact ⟨L, g, h0, hL, hP, fun k hk =>
    (ag _ (hP k (Nat.le_of_lt hk)) _ (hP (k + 1) hk)).mp (hadj k hk)⟩

theorem agree_joined {D : Finset V} (ag : AgreeOn G₁ G₂ D) (h : Joined G₁ D) : Joined G₂ D :=
  ⟨h.1, fun u hu v hv => agree_reach ag (h.2 u hu v hv)⟩

theorem agree_piece {S D : Finset V} (ag : AgreeOn G₁ G₂ S) (h : Piece G₁ S D) :
    Piece G₂ S D :=
  ⟨h.1, agree_joined (ag.mono h.1) h.2.1,
    fun u hu v hv e => h.2.2 u hu v hv ((ag u (h.1 hu) v hv).mpr e)⟩

/-- Membership in `region G S x`: reachability from `x` inside `S` (the private `mem_region`
of `OrderedGoal`, line 1704). -/
theorem agree_mem_region (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x u : V} :
    u ∈ region G S x ↔ Reach G (fun z => z ∈ S) x u := by
  classical
  simp [region]

theorem agree_region {S : Finset V} (ag : AgreeOn G₁ G₂ S) (x : V) :
    region G₁ S x = region G₂ S x := by
  ext u
  rw [agree_mem_region G₁, agree_mem_region G₂]
  exact ⟨agree_reach ag, agree_reach ag.symm⟩

theorem agree_independent {S : Finset V} (ag : AgreeOn G₁ G₂ S) (h : Independent G₁ S) :
    Independent G₂ S :=
  fun x hx y hy e => h x hx y hy ((ag x hx y hy).mpr e)

theorem agree_alpha_le {S : Finset V} (ag : AgreeOn G₁ G₂ S) : alpha G₁ S ≤ alpha G₂ S := by
  obtain ⟨I, sub, ind, card⟩ := EHFInterfaces.alpha_attained G₁ S
  rw [← card]
  exact EHFInterfaces.card_le_alpha G₂ sub (agree_independent (ag.mono sub) ind)

theorem agree_alpha {S : Finset V} (ag : AgreeOn G₁ G₂ S) : alpha G₁ S = alpha G₂ S :=
  le_antisymm (agree_alpha_le ag) (agree_alpha_le ag.symm)

theorem agree_isComplete {S : Finset V} (ag : AgreeOn G₁ G₂ S) (h : IsComplete G₁ S) :
    IsComplete G₂ S :=
  fun u hu v hv ne => (ag u hu v hv).mp (h u hu v hv ne)

theorem agree_cutset {A C : Finset V} (ag : AgreeOn G₁ G₂ A) (h : IsCliqueCutset G₁ A C) :
    IsCliqueCutset G₂ A C := by
  obtain ⟨sub, cl, D₁, D₂, p₁, p₂, ne⟩ := h
  exact ⟨sub, agree_isComplete (ag.mono sub) cl, D₁, D₂,
    agree_piece (ag.mono Finset.sdiff_subset) p₁,
    agree_piece (ag.mono Finset.sdiff_subset) p₂, ne⟩

theorem agree_isAtom {A : Finset V} (ag : AgreeOn G₁ G₂ A) (h : IsAtom G₁ A) : IsAtom G₂ A :=
  ⟨h.1, fun C cut => h.2 C (agree_cutset ag.symm cut)⟩

theorem nbhdIn_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a : V) :
    nbhdIn G S a ⊆ S := by
  unfold nbhdIn
  exact Finset.inter_subset_left

theorem outsideIn_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a : V) :
    outsideIn G S a ⊆ S :=
  Finset.inter_subset_left

theorem agree_nbhdIn {T S : Finset V} (ag : AgreeOn G₁ G₂ T) (sub : S ⊆ T) {a : V}
    (ha : a ∈ T) : nbhdIn G₁ S a = nbhdIn G₂ S a := by
  ext w
  simp only [nbhdIn, Finset.mem_inter, mem_nbhd]
  exact ⟨fun h => ⟨h.1, (ag a ha w (sub h.1)).mp h.2⟩,
    fun h => ⟨h.1, (ag a ha w (sub h.1)).mpr h.2⟩⟩

theorem agree_outsideIn {T S : Finset V} (ag : AgreeOn G₁ G₂ T) (sub : S ⊆ T) {a : V}
    (ha : a ∈ T) : outsideIn G₁ S a = outsideIn G₂ S a := by
  ext w
  simp only [Finset.mem_inter, mem_exterior]
  exact ⟨fun h => ⟨h.1, h.2.1, fun e => h.2.2 ((ag a ha w (sub h.1)).mpr e)⟩,
    fun h => ⟨h.1, h.2.1, fun e => h.2.2 ((ag a ha w (sub h.1)).mp e)⟩⟩

theorem agree_closedNbhdIn {T S : Finset V} (ag : AgreeOn G₁ G₂ T) (sub : S ⊆ T) {a : V}
    (ha : a ∈ T) : closedNbhdIn G₁ S a = closedNbhdIn G₂ S a := by
  have e := agree_nbhdIn ag sub ha
  unfold nbhdIn at e
  unfold closedNbhdIn
  rw [e]

theorem agree_rimSet {T S C : Finset V} (ag : AgreeOn G₁ G₂ T) (sub : S ⊆ T)
    (subC : C ⊆ T) : rim G₁ S C = rim G₂ S C := by
  ext u
  simp only [rim, Finset.mem_inter, mem_setNbhd]
  constructor
  · rintro ⟨hu, hn, z, hz, e⟩
    exact ⟨hu, hn, z, hz, (ag z (subC hz) u (sub hu)).mp e⟩
  · rintro ⟨hu, hn, z, hz, e⟩
    exact ⟨hu, hn, z, hz, (ag z (subC hz) u (sub hu)).mpr e⟩

theorem agree_closedSetNbhdIn {T S C : Finset V} (ag : AgreeOn G₁ G₂ T) (sub : S ⊆ T)
    (subC : C ⊆ T) : closedSetNbhdIn G₁ S C = closedSetNbhdIn G₂ S C := by
  unfold closedSetNbhdIn
  rw [agree_rimSet ag sub subC]

theorem agree_bramble {S : Finset V} (ag : AgreeOn G₁ G₂ S) {F : Finset V → Prop}
    (h : Bramble G₁ S F) : Bramble G₂ S F :=
  ⟨fun X fx => ⟨(h.1 X fx).1, agree_joined (ag.mono (h.1 X fx).1) (h.1 X fx).2⟩,
    fun X fx Y fy dis anti => h.2 X fx Y fy dis (fun a ha b hb e =>
      anti a ha b hb ((ag a ((h.1 X fx).1 ha) b ((h.1 Y fy).1 hb)).mp e))⟩

theorem agree_far {T C D : Finset V} (ag : AgreeOn G₁ G₂ T) (subC : C ⊆ T) (subD : D ⊆ T)
    (h : Far G₁ C D) : Far G₂ C D :=
  fun c hc d hd => ⟨(h c hc d hd).1,
    fun e => (h c hc d hd).2 ((ag c (subC hc) d (subD hd)).mpr e)⟩

theorem rimNeighbors_subset (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    {p : ℕ → V} {n : ℕ} (inside : ∀ i < n, p i ∈ S) (c : V) : rimNeighbors G p n c ⊆ S := by
  intro u hu
  simp only [rimNeighbors, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hu
  obtain ⟨⟨i, hi, rfl⟩, _⟩ := hu
  exact inside i hi

theorem agree_rimNeighbors {S : Finset V} (ag : AgreeOn G₁ G₂ S) {p : ℕ → V} {n : ℕ}
    (inside : ∀ i < n, p i ∈ S) {c : V} (hc : c ∈ S) :
    rimNeighbors G₁ p n c = rimNeighbors G₂ p n c := by
  ext u
  simp only [rimNeighbors, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, e⟩
    exact ⟨⟨i, hi, rfl⟩, (ag c hc _ (inside i hi)).mp e⟩
  · rintro ⟨⟨i, hi, rfl⟩, e⟩
    exact ⟨⟨i, hi, rfl⟩, (ag c hc _ (inside i hi)).mpr e⟩

theorem agree_pathThree {S R : Finset V} (ag : AgreeOn G₁ G₂ S) (sub : R ⊆ S)
    (h : InducesPathThree G₁ R) : InducesPathThree G₂ R := by
  obtain ⟨x, y, z, xy, yz, xz, eq, e1, e2, n3⟩ := h
  have hx : x ∈ S := sub (by rw [eq]; simp)
  have hy : y ∈ S := sub (by rw [eq]; simp)
  have hz : z ∈ S := sub (by rw [eq]; simp)
  exact ⟨x, y, z, xy, yz, xz, eq, (ag x hx y hy).mp e1, (ag y hy z hz).mp e2,
    fun e => n3 ((ag x hx z hz).mpr e)⟩

theorem agree_edgeAndVertex {S R : Finset V} (ag : AgreeOn G₁ G₂ S) (sub : R ⊆ S)
    (h : InducesEdgeAndVertex G₁ R) : InducesEdgeAndVertex G₂ R := by
  obtain ⟨x, y, z, xy, yz, xz, eq, e1, n2, n3⟩ := h
  have hx : x ∈ S := sub (by rw [eq]; simp)
  have hy : y ∈ S := sub (by rw [eq]; simp)
  have hz : z ∈ S := sub (by rw [eq]; simp)
  exact ⟨x, y, z, xy, yz, xz, eq, (ag x hx y hy).mp e1,
    fun e => n2 ((ag y hy z hz).mpr e), fun e => n3 ((ag x hx z hz).mpr e)⟩

theorem agree_properWheel {S : Finset V} (ag : AgreeOn G₁ G₂ S) {p : ℕ → V} {n : ℕ} {c : V}
    (h : IsProperWheel G₁ S p n c) : IsProperWheel G₂ S p n c := by
  obtain ⟨⟨hole, cs, off, three⟩, np, ne⟩ := h
  have eq : rimNeighbors G₁ p n c = rimNeighbors G₂ p n c :=
    agree_rimNeighbors ag hole.inside cs
  have sub : rimNeighbors G₂ p n c ⊆ S := rimNeighbors_subset G₂ hole.inside c
  rw [eq] at three np ne
  exact ⟨⟨agree_rim ag hole, cs, off, three⟩,
    fun q => np (agree_pathThree ag.symm sub q),
    fun q => ne (agree_edgeAndVertex ag.symm sub q)⟩

theorem agree_loadedCorner {S : Finset V} (ag : AgreeOn G₁ G₂ S) {v : V}
    (h : EHFHub.LoadedCorner G₁ S v) : EHFHub.LoadedCorner G₂ S v := by
  unfold EHFHub.LoadedCorner at h ⊢
  obtain ⟨a, b₁, b₃, P, g, d, L⟩ := h
  have m1 : ∀ i ≤ P.n₁, P.q₁ i ∈ S := fun i hi => P.path₁.1 i (Nat.lt_succ_of_le hi)
  have m3 : ∀ i ≤ P.n₃, P.q₃ i ∈ S := fun i hi => P.path₃.1 i (Nat.lt_succ_of_le hi)
  have mg : ∀ i ≤ d, g i ∈ S := fun i hi => L.path.1 i (Nat.lt_succ_of_le hi)
  have mv : v ∈ S := P.corner
  let T : EHFHub.ShortPyramid G₂ S a b₁ v b₃ :=
    { n₁ := P.n₁,
      q₁ := P.q₁,
      n₃ := P.n₃,
      q₃ := P.q₃,
      corner := mv,
      path₁ := agree_onPath ag P.path₁,
      path₃ := agree_onPath ag P.path₃,
      first₁ := P.first₁,
      last₁ := P.last₁,
      first₃ := P.first₃,
      last₃ := P.last₃,
      long₁ := P.long₁,
      long₃ := P.long₃,
      off₁ := fun i hi => ⟨(P.off₁ i hi).1, (ag v mv _ (m1 i hi)).symm.trans (P.off₁ i hi).2⟩,
      off₃ := fun j hj => ⟨(P.off₃ j hj).1, (ag v mv _ (m3 j hj)).symm.trans (P.off₃ j hj).2⟩,
      apart := fun i i1 hi j j1 hj => ⟨(P.apart i i1 hi j j1 hj).1,
        (ag _ (m1 i hi) _ (m3 j hj)).symm.trans (P.apart i i1 hi j j1 hj).2⟩ }
  have touch : ∃ j, 1 ≤ j ∧ j < P.n₁ ∧ G₂.Adj (g d) (P.q₁ j) := by
    obtain ⟨j, j1, jn, e⟩ := L.touch
    exact ⟨j, j1, jn, (ag _ (mg d le_rfl) _ (m1 j (Nat.le_of_lt jn))).mp e⟩
  have loads : EHFHub.Loads G₂ T g d :=
    ⟨agree_onPath ag L.path, L.fresh₁,
      fun i hi j hj => ⟨(L.clear₃ i hi j hj).1,
        fun e => (L.clear₃ i hi j hj).2 ((ag _ (mg i hi) _ (m3 j hj)).mpr e)⟩,
      fun i hi => ⟨(L.atCorner i hi).1, (ag v mv _ (mg i hi)).symm.trans (L.atCorner i hi).2⟩,
      touch,
      fun i hi j hj e => L.prior i hi j hj
        ((ag _ (mg i (Nat.le_of_lt hi)) _ (m1 j (Nat.le_of_lt hj))).mpr e)⟩
  exact ⟨a, b₁, b₃, T, g, d, loads⟩

theorem agree_isHub {S : Finset V} (ag : AgreeOn G₁ G₂ S) {v : V} (h : IsHub G₁ S v) :
    IsHub G₂ S v := by
  rcases h with ⟨p, n, w⟩ | l
  · exact Or.inl ⟨p, n, agree_properWheel ag w⟩
  · exact Or.inr (agree_loadedCorner ag l)

theorem agree_hubFree {S : Finset V} (ag : AgreeOn G₁ G₂ S) (h : HubFree G₁ S) :
    HubFree G₂ S :=
  fun v hv hub => h v hv (agree_isHub ag.symm hub)

theorem agree_namingHyp {H : Finset V} {a : V} (ag : AgreeOn G₁ G₂ H)
    (h : NamingHyp G₁ H a) : NamingHyp G₂ H a := by
  obtain ⟨hub, ehf, ha, card, ind, conn, nb⟩ := h
  have eN : nbhdIn G₁ H a = nbhdIn G₂ H a := agree_nbhdIn ag (Finset.Subset.refl H) ha
  have eD : outsideIn G₁ H a = outsideIn G₂ H a := agree_outsideIn ag (Finset.Subset.refl H) ha
  have subN : nbhdIn G₂ H a ⊆ H := nbhdIn_subset G₂ H a
  have subD : outsideIn G₂ H a ⊆ H := outsideIn_subset G₂ H a
  rw [eN] at card ind nb
  rw [eD] at conn nb
  refine ⟨agree_hubFree ag hub, agree_ehfOn ag ehf, ha, card,
    agree_independent (ag.mono subN) ind, agree_joined (ag.mono subD) conn, ?_⟩
  intro v hv
  obtain ⟨u, hu, e⟩ := nb v hv
  exact ⟨u, hu, (ag v (subN hv) u (subD hu)).mp e⟩

theorem agree_ordering {H : Finset V} {a x y z : V} (ag : AgreeOn G₁ G₂ H) (ha : a ∈ H)
    (h : IsNeighborOrdering G₁ H a x y z) : IsNeighborOrdering G₂ H a x y z := by
  obtain ⟨eq, rest⟩ := h
  rw [agree_nbhdIn ag (Finset.Subset.refl H) ha] at eq
  exact ⟨eq, rest⟩

theorem agree_localHyp {J : Finset V} {a : V} (ag : AgreeOn G₁ G₂ J) (h : LocalHyp G₁ J a) :
    LocalHyp G₂ J a :=
  ⟨agree_hubFree ag h.1, agree_ehfOn ag h.2.1, h.2.2⟩

end Agree

end EHFPaper
