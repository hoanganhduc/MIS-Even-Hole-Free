import Statements.PaperWheel
import Statements.PaperOrder

/-!
# Introduction and definitions (paper.tex 249, 293, 299, 504, 582-583, 1315-1317)

Statements for the weighted problem, star cutsets, caps (with Lemma 4.3(b)), two separated heavy
sets, complete and anticomplete sets, and the proper wheel theorem on a class of graphs, with
their proofs. Helpers are in namespace `EHFPaper.IntroFacts`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Cited

/-- Proper wheel theorem, paper.tex 1315-1317, read literally: some class of finite graphs contains
every even-hole-free graph, and in each graph of the class no component `D` of `G - N[v]` has
the whole rim of a proper wheel with center `v` inside `N[D]`. The paper leaves the class
unnamed and uses only the even-hole-free case; the class of the source, the
(C4, theta, prism, even wheel)-free graphs, is not formalized. -/
def properWheelOnClass : Prop :=
  ∃ cls : ∀ {V : Type}, SimpleGraph V → Prop,
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      EvenHoleFree G → cls G) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], cls G →
      ∀ (p : ℕ → V) (n : ℕ) (v : V), IsProperWheel G Finset.univ p n v →
        ∀ D, Piece G (exterior G v) D → ¬ (∀ i < n, p i ∈ closedSetNbhd G D)

end Cited

namespace Statement

/-- paper.tex 249 (weighted problem): for weights `w` in a linearly ordered additive commutative
monoid, the weight of a set is the sum of its weights, some independent subset of `S` weighs
`maxWeight G w S`, none weighs more, and an independent subset of `S` weighs `maxWeight G w S`
exactly when no independent subset of `S` weighs more. Reading choice: `M : Type` (a `Prop`
cannot quantify over universes); ℕ, ℤ, ℚ and ℝ are in `Type`. -/
def maxWeightSpec : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Type) [AddCommMonoid M] [LinearOrder M] (S : Finset V) (w : V → M),
      (∀ I : Finset V, weightOf w I = ∑ x ∈ I, w x) ∧
      (∃ I, I ⊆ S ∧ Independent G I ∧ weightOf w I = maxWeight G w S) ∧
      (∀ I, I ⊆ S → Independent G I → weightOf w I ≤ maxWeight G w S) ∧
      ∀ I, I ⊆ S → Independent G I →
        (weightOf w I = maxWeight G w S ↔
          ∀ I', I' ⊆ S → Independent G I' → weightOf w I' ≤ weightOf w I)

/-- paper.tex 293 (star cutset): `C` is a star cutset of the subgraph induced by `J` exactly when
`C ⊆ J`, deleting `C` leaves at least two components, and some vertex of `C` is adjacent to all
other vertices of `C`; equivalently, the second condition says that `J \ C` is nonempty and not
connected ("disconnects"). -/
def starCutsetChar : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J C : Finset V),
      (IsStarCutset G J C ↔ C ⊆ J ∧
          (∃ D₁ D₂, IsComponent G (J \ C) D₁ ∧ IsComponent G (J \ C) D₂ ∧ D₁ ≠ D₂) ∧
          ∃ c ∈ C, ∀ u ∈ C, u ≠ c → G.Adj c u) ∧
      (IsStarCutset G J C ↔ C ⊆ J ∧ ((J \ C).Nonempty ∧ ¬ IsConnectedSet G (J \ C)) ∧
          ∃ c ∈ C, ∀ u ∈ C, u ≠ c → G.Adj c u)

/-- paper.tex 293, examples of star cutsets: for `v ∈ J`, a set `C` with `v ∈ C ⊆ N_J[v]` is a
star cutset of the subgraph induced by `J` exactly when deleting it leaves two distinct
components; in particular `N_J[v]` is one exactly when `J - N_J[v]` has two distinct components;
and a nonempty clique is a star cutset exactly when it is a clique cutset. -/
def starCutsetExamples : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V),
      (∀ v ∈ J, ∀ C, v ∈ C → C ⊆ closedNbhdIn G J v →
        (IsStarCutset G J C ↔
          ∃ D₁ D₂, IsComponent G (J \ C) D₁ ∧ IsComponent G (J \ C) D₂ ∧ D₁ ≠ D₂)) ∧
      (∀ v ∈ J, (IsStarCutset G J (closedNbhdIn G J v) ↔
          ∃ D₁ D₂, IsComponent G (outsideIn G J v) D₁ ∧ IsComponent G (outsideIn G J v) D₂ ∧
            D₁ ≠ D₂)) ∧
      ∀ C, C.Nonempty → IsClique G C → (IsStarCutset G J C ↔ IsCliqueCutset G J C)

/-- paper.tex 299 (cap): a hole `p 0, …, p (n-1)` of the subgraph induced by `J` and a vertex `c`
of `J` outside it form a cap exactly when the neighbors of `c` on the hole are the two
consecutive vertices `p i` and `p ((i+1) mod n)` for some `i < n`; equivalently, `c` is adjacent
to `p t` (`t < n`) exactly for `t = i` and `t = (i+1) mod n`. -/
def capChar : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (c : V),
      (IsCap G J p n c ↔ IsHole G J p n ∧ c ∈ J ∧ (∀ i < n, c ≠ p i) ∧
          ∃ i < n, rimNeighbors G p n c = {p i, p ((i + 1) % n)}) ∧
      (IsCap G J p n c ↔ IsHole G J p n ∧ c ∈ J ∧ (∀ i < n, c ≠ p i) ∧
          ∃ i < n, ∀ t < n, (G.Adj c (p t) ↔ t = i ∨ t = (i + 1) % n))

/-- Lemma 4.3(b), paper.tex 1293, with the cap of paper.tex 299: if the subgraph induced by `J` is
even-hole-free, a vertex of `J` outside a hole of it with a positive even number of neighbors on
the hole forms a cap with the hole, its neighbors being `p i` and `p ((i+1) mod n)`. The second
part is the sentence of the paper for an even-hole-free graph `G` (`J = V(G)`). -/
def parityCap : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ (J : Finset V) (p : ℕ → V) (n : ℕ) (x : V), EvenHoleFreeOn G J → IsHole G J p n →
      x ∈ J → (∀ i < n, x ≠ p i) → 0 < (rimNeighbors G p n x).card →
      Even (rimNeighbors G p n x).card →
        IsCap G J p n x ∧ ∃ i < n, rimNeighbors G p n x = {p i, p ((i + 1) % n)}) ∧
    (EvenHoleFree G → ∀ (p : ℕ → V) (n : ℕ) (x : V), IsHole G Finset.univ p n →
      (∀ i < n, x ≠ p i) → 0 < (rimNeighbors G p n x).card →
      Even (rimNeighbors G p n x).card → IsCap G Finset.univ p n x)

/-- paper.tex 582-583: `X` is complete (anticomplete) to `Y` when every vertex of `X` is
adjacent (nonadjacent) to every vertex of `Y`; a vertex `v` is complete (anticomplete) to `Y`
when `{v}` is; and a set complete to `Y` is disjoint from `Y`. The paper uses the words for
disjoint sets only. The predicates are defined for all pairs of sets, so a set may be anticomplete
to a set it meets (for example `{v}` to itself); where the paper needs disjointness, the Lean
statements state it separately. -/
def completeConventions : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ X Y : Finset V, CompleteTo G X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) ∧
    (∀ X Y : Finset V, AnticompleteTo G X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) ∧
    (∀ (v : V) (Y : Finset V), VertexCompleteTo G v Y ↔ CompleteTo G {v} Y) ∧
    (∀ (v : V) (Y : Finset V), VertexAnticompleteTo G v Y ↔ AnticompleteTo G {v} Y) ∧
    ∀ X Y : Finset V, CompleteTo G X Y → Disjoint X Y

/-- paper.tex 504: two disjoint sets joined by no edge, each meeting `B` in a set of independence
number greater than `K`, together contain `2K+2` pairwise nonadjacent vertices of `B`; no bound
on `α(B)` and no connectivity is assumed. The second part is the case of two members of the
family `Heavy G J B K` (connected subsets `Y` of `J` with `α(Y ∩ B) > K`) of the sentence. -/
def heavySeparatedWitness : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ (B Y₁ Y₂ : Finset V) (K : ℕ), Disjoint Y₁ Y₂ → AnticompleteTo G Y₁ Y₂ →
      K < alpha G (Y₁ ∩ B) → K < alpha G (Y₂ ∩ B) →
        ∃ I, I ⊆ Y₁ ∪ Y₂ ∧ I ⊆ B ∧ Independent G I ∧ I.card = 2 * K + 2) ∧
    ∀ (J B Y₁ Y₂ : Finset V) (K : ℕ), Heavy G J B K Y₁ → Heavy G J B K Y₂ →
      Disjoint Y₁ Y₂ → AnticompleteTo G Y₁ Y₂ →
        ∃ I, I ⊆ Y₁ ∪ Y₂ ∧ I ⊆ B ∧ Independent G I ∧ I.card = 2 * K + 2

end Statement

namespace IntroFacts

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex set has two distinct components exactly when it is nonempty and not connected. -/
theorem two_pieces_iff (S : Finset V) :
    (∃ D₁ D₂, Piece G S D₁ ∧ Piece G S D₂ ∧ D₁ ≠ D₂) ↔ (S.Nonempty ∧ ¬ Joined G S) := by
  constructor
  · rintro ⟨D₁, D₂, p₁, p₂, ne⟩
    obtain ⟨x, hx⟩ := p₁.2.1.1
    obtain ⟨y, hy⟩ := p₂.2.1.1
    refine ⟨⟨x, p₁.1 hx⟩, fun conn => ne ?_⟩
    have e₁ : D₁ = S :=
      Finset.Subset.antisymm p₁.1 (piece_absorbs p₁ (Finset.Subset.refl S) conn ⟨x, p₁.1 hx, hx⟩)
    have e₂ : D₂ = S :=
      Finset.Subset.antisymm p₂.1 (piece_absorbs p₂ (Finset.Subset.refl S) conn ⟨y, p₂.1 hy, hy⟩)
    rw [e₁, e₂]
  · rintro ⟨⟨x, hx⟩, disc⟩
    have px : Piece G S (region G S x) := region_piece G hx
    have notAll : ¬ S ⊆ region G S x := by
      intro all
      have conn := px.2.1
      rw [Finset.Subset.antisymm px.1 all] at conn
      exact disc conn
    obtain ⟨y, hy, out⟩ := Finset.not_subset.mp notAll
    refine ⟨region G S x, region G S y, px, region_piece G hy, fun e => out ?_⟩
    rw [e]
    exact region_self G hy

theorem self_mem_closedNbhdIn (J : Finset V) (v : V) : v ∈ closedNbhdIn G J v :=
  Finset.mem_insert_self _ _

theorem closedNbhdIn_subset {J : Finset V} {v : V} (hv : v ∈ J) : closedNbhdIn G J v ⊆ J := by
  intro u hu
  rcases Finset.mem_insert.mp hu with e | h
  · rw [e]
    exact hv
  · exact (Finset.mem_inter.mp h).1

theorem adj_of_mem_closedNbhdIn {J : Finset V} {v u : V} (hu : u ∈ closedNbhdIn G J v)
    (ne : u ≠ v) : G.Adj v u := by
  rcases Finset.mem_insert.mp hu with e | h
  · exact absurd e ne
  · exact (mem_nbhd G).mp (Finset.mem_inter.mp h).2

/-- The vertex set of `J - N_J[v]`. -/
theorem sdiff_closedNbhdIn (J : Finset V) (v : V) :
    J \ closedNbhdIn G J v = outsideIn G J v := by
  ext u
  constructor
  · intro hu
    obtain ⟨uJ, notIn⟩ := Finset.mem_sdiff.mp hu
    refine Finset.mem_inter.mpr ⟨uJ, (mem_exterior G).mpr ⟨fun e => notIn ?_, fun adj => notIn ?_⟩⟩
    · rw [e]
      exact self_mem_closedNbhdIn J v
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨uJ, (mem_nbhd G).mpr adj⟩)
  · intro hu
    obtain ⟨uJ, out⟩ := Finset.mem_inter.mp hu
    obtain ⟨ne, nadj⟩ := (mem_exterior G).mp out
    refine Finset.mem_sdiff.mpr ⟨uJ, fun h => ?_⟩
    rcases Finset.mem_insert.mp h with e | h
    · exact ne e
    · exact nadj ((mem_nbhd G).mp (Finset.mem_inter.mp h).2)

theorem hole_inj {J : Finset V} {p : ℕ → V} {n i j : ℕ} (hole : Rim G J p n) (hi : i < n)
    (hj : j < n) (e : p i = p j) : i = j := by
  by_contra ne
  exact hole.distinct hi hj ne e

/-- On a hole, the neighbors of `c` are `p i` and `p k` exactly when `c` is adjacent to `p t`
(`t < n`) exactly for `t = i` and `t = k`. -/
theorem nbrs_pair_iff {J : Finset V} {p : ℕ → V} {n i k : ℕ} {c : V} (hole : Rim G J p n)
    (hi : i < n) (hk : k < n) :
    rimNeighbors G p n c = {p i, p k} ↔ ∀ t < n, (G.Adj c (p t) ↔ t = i ∨ t = k) := by
  constructor
  · intro eq t ht
    have mem : p t ∈ rimNeighbors G p n c ↔ G.Adj c (p t) := by
      rw [mem_rimNeighbors]
      exact ⟨fun h => h.2, fun h => ⟨⟨t, ht, rfl⟩, h⟩⟩
    rw [← mem, eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (e | e)
      · exact Or.inl (hole_inj hole ht hi e)
      · exact Or.inr (hole_inj hole ht hk e)
    · rintro (e | e)
      · rw [e]
        exact Or.inl rfl
      · rw [e]
        exact Or.inr rfl
  · intro adj
    ext u
    rw [mem_rimNeighbors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨t, ht, e⟩, a⟩
      rw [← e] at a ⊢
      rcases (adj t ht).mp a with h | h
      · rw [h]
        exact Or.inl rfl
      · rw [h]
        exact Or.inr rfl
    · rintro (e | e)
      · rw [e]
        exact ⟨⟨i, hi, rfl⟩, (adj i hi).mpr (Or.inl rfl)⟩
      · rw [e]
        exact ⟨⟨k, hk, rfl⟩, (adj k hk).mpr (Or.inr rfl)⟩

/-- Lemma 4.3(b) in the subgraph induced by `J`, from `wheelParityB_holds` applied to
`restrictTo G J` (PaperOrder). -/
theorem parity_cap_on {J : Finset V} {p : ℕ → V} {n : ℕ} {x : V} (ehf : EvenHoleFreeOn G J)
    (hole : Rim G J p n) (xJ : x ∈ J) (off : ∀ i < n, x ≠ p i)
    (pos : 0 < (rimNeighbors G p n x).card) (even : Even (rimNeighbors G p n x).card) :
    ∃ u w, u ≠ w ∧ rimNeighbors G p n x = {u, w} ∧ G.Adj u w := by
  have ehf' := restrict_ehf G J ehf
  have rim' : Rim (restrictTo G J) Finset.univ p n :=
    ⟨hole.long, fun _ _ => Finset.mem_univ _, fun i j lt hj =>
      ⟨(hole.pair i j lt hj).1,
        (adj_in G J (hole.inside i (by omega)) (hole.inside j hj)).trans (hole.pair i j lt hj).2⟩⟩
  have same : rimNeighbors (restrictTo G J) p n x = rimNeighbors G p n x := by
    ext u
    rw [mem_rimNeighbors (G := restrictTo G J), mem_rimNeighbors (G := G)]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, adj⟩
      exact ⟨⟨i, hi, rfl⟩, ((restrict_adj G J).mp adj).1⟩
    · rintro ⟨⟨i, hi, rfl⟩, adj⟩
      exact ⟨⟨i, hi, rfl⟩, (adj_in G J xJ (hole.inside i hi)).mpr adj⟩
  obtain ⟨u, w, uw, eq, adj⟩ := @wheelParityB_holds V _ _ (restrictTo G J) _ ehf' p n x rim' off
    (by rw [same]; exact pos) (by rw [same]; exact even)
  rw [same] at eq
  exact ⟨u, w, uw, eq, ((restrict_adj G J).mp adj).1⟩

end IntroFacts

/-- paper.tex 249. -/
theorem maxWeightSpec_holds : Statement.maxWeightSpec := by
  intro V _ _ G _ M _ _ S w
  have upper : ∀ I, I ⊆ S → Independent G I → weightOf w I ≤ maxWeight G w S := by
    intro I sub ind
    unfold maxWeight
    exact Finset.le_sup' (weightOf w) ((mem_independentFamily G S I).mpr ⟨sub, ind⟩)
  have attained : ∃ I, I ⊆ S ∧ Independent G I ∧ weightOf w I = maxWeight G w S := by
    unfold maxWeight
    obtain ⟨I, mem, eq⟩ := Finset.exists_mem_eq_sup'
      (⟨∅, (mem_independentFamily G S ∅).mpr ⟨Finset.empty_subset S, independent_empty G⟩⟩ :
        (independentFamily G S).Nonempty) (weightOf w)
    obtain ⟨sub, ind⟩ := (mem_independentFamily G S I).mp mem
    exact ⟨I, sub, ind, eq.symm⟩
  refine ⟨fun I => rfl, attained, upper, fun I sub ind => ⟨fun eq J subJ indJ => ?_, fun best => ?_⟩⟩
  · rw [eq]
    exact upper J subJ indJ
  · obtain ⟨I₀, sub₀, ind₀, eq₀⟩ := attained
    apply le_antisymm (upper I sub ind)
    rw [← eq₀]
    exact best I₀ sub₀ ind₀

/-- paper.tex 293. -/
theorem starCutsetChar_holds : Statement.starCutsetChar := by
  intro V _ _ G _ J C
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · rintro ⟨sub, pieces, star⟩
    exact ⟨sub, (IntroFacts.two_pieces_iff (J \ C)).mp pieces, star⟩
  · rintro ⟨sub, disc, star⟩
    exact ⟨sub, (IntroFacts.two_pieces_iff (J \ C)).mpr disc, star⟩

/-- paper.tex 293, examples. -/
theorem starCutsetExamples_holds : Statement.starCutsetExamples := by
  intro V _ _ G _ J
  have star : ∀ v ∈ J, ∀ C, v ∈ C → C ⊆ closedNbhdIn G J v →
      (IsStarCutset G J C ↔
        ∃ D₁ D₂, IsComponent G (J \ C) D₁ ∧ IsComponent G (J \ C) D₂ ∧ D₁ ≠ D₂) := by
    intro v hv C vC sub
    constructor
    · rintro ⟨_, pieces, _⟩
      exact pieces
    · intro pieces
      exact ⟨sub.trans (IntroFacts.closedNbhdIn_subset hv), pieces, v, vC,
        fun u hu ne => IntroFacts.adj_of_mem_closedNbhdIn (sub hu) ne⟩
  refine ⟨star, fun v hv => ?_, fun C ne clique => ?_⟩
  · have h := star v hv (closedNbhdIn G J v) (IntroFacts.self_mem_closedNbhdIn J v)
      (Finset.Subset.refl _)
    rw [IntroFacts.sdiff_closedNbhdIn J v] at h
    exact h
  · constructor
    · rintro ⟨sub, pieces, _⟩
      exact ⟨sub, clique, pieces⟩
    · rintro ⟨sub, _, pieces⟩
      obtain ⟨c, hc⟩ := ne
      exact ⟨sub, pieces, c, hc, fun u hu uc => clique c hc u hu (Ne.symm uc)⟩

/-- paper.tex 299. -/
theorem capChar_holds : Statement.capChar := by
  intro V _ _ G _ J p n c
  have base : IsCap G J p n c ↔ IsHole G J p n ∧ c ∈ J ∧ (∀ i < n, c ≠ p i) ∧
      ∃ i < n, rimNeighbors G p n c = {p i, p ((i + 1) % n)} := by
    constructor
    · rintro ⟨hole, cJ, off, u, w, uw, eq, adj⟩
      refine ⟨hole, cJ, off, ?_⟩
      have hu : u ∈ rimNeighbors G p n c := by
        rw [eq]
        exact Finset.mem_insert_self _ _
      have hw : w ∈ rimNeighbors G p n c := by
        rw [eq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨⟨i, hi, rfl⟩, _⟩ := mem_rimNeighbors.mp hu
      obtain ⟨⟨j, hj, rfl⟩, _⟩ := mem_rimNeighbors.mp hw
      have long := hole.long
      rcases (hole.adj hi hj).mp adj with h | h | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · refine ⟨i, hi, ?_⟩
        rw [eq, Nat.mod_eq_of_lt (by omega), h]
      · refine ⟨j, hj, ?_⟩
        rw [eq, Nat.mod_eq_of_lt (by omega), h, Finset.pair_comm]
      · refine ⟨j, hj, ?_⟩
        rw [eq, h1, Nat.mod_self, ← h0, Finset.pair_comm]
      · refine ⟨i, hi, ?_⟩
        rw [eq, h1, Nat.mod_self, ← h0]
    · rintro ⟨hole, cJ, off, i, hi, eq⟩
      have long := hole.long
      by_cases last : i + 1 < n
      · refine ⟨hole, cJ, off, p i, p (i + 1), fun e => hole.distinct hi last (by omega) e, ?_,
          (hole.adj hi last).mpr (Or.inl rfl)⟩
        rw [eq, Nat.mod_eq_of_lt last]
      · have e : i + 1 = n := by omega
        refine ⟨hole, cJ, off, p i, p 0, fun h => hole.distinct (j := 0) hi (by omega) (by omega) h,
          ?_, (hole.adj (j := 0) hi (by omega)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, e⟩)))⟩
        rw [eq, e, Nat.mod_self]
  refine ⟨base, base.trans ?_⟩
  constructor
  · rintro ⟨hole, cJ, off, i, hi, eq⟩
    have long := hole.long
    exact ⟨hole, cJ, off, i, hi,
      (IntroFacts.nbrs_pair_iff hole hi (Nat.mod_lt (i + 1) (by omega))).mp eq⟩
  · rintro ⟨hole, cJ, off, i, hi, adj⟩
    have long := hole.long
    exact ⟨hole, cJ, off, i, hi,
      (IntroFacts.nbrs_pair_iff hole hi (Nat.mod_lt (i + 1) (by omega))).mpr adj⟩

/-- Lemma 4.3(b) with paper.tex 299. -/
theorem parityCap_holds : Statement.parityCap := by
  intro V _ _ G _
  have general : ∀ (J : Finset V) (p : ℕ → V) (n : ℕ) (x : V), EvenHoleFreeOn G J →
      IsHole G J p n → x ∈ J → (∀ i < n, x ≠ p i) → 0 < (rimNeighbors G p n x).card →
      Even (rimNeighbors G p n x).card →
        IsCap G J p n x ∧ ∃ i < n, rimNeighbors G p n x = {p i, p ((i + 1) % n)} := by
    intro J p n x ehf hole xJ off pos even
    obtain ⟨u, w, uw, eq, adj⟩ := IntroFacts.parity_cap_on ehf hole xJ off pos even
    have cap : IsCap G J p n x := ⟨hole, xJ, off, u, w, uw, eq, adj⟩
    exact ⟨cap, ((@capChar_holds V _ _ G _ J p n x).1.mp cap).2.2.2⟩
  refine ⟨general, fun ehf p n x hole off pos even => ?_⟩
  exact (general Finset.univ p n x ((evenHoleFree_iff G).mp ehf) hole (Finset.mem_univ x) off
    pos even).1

/-- paper.tex 582-583. -/
theorem completeConventions_holds : Statement.completeConventions := by
  intro V _ _ G _
  refine ⟨fun X Y => Iff.rfl, fun X Y => Iff.rfl, fun v Y => ?_, fun v Y => ?_,
    fun X Y comp => ?_⟩
  · constructor
    · intro h x hx y hy
      rw [Finset.mem_singleton.mp hx]
      exact h y hy
    · intro h y hy
      exact h v (Finset.mem_singleton_self v) y hy
  · constructor
    · intro h x hx y hy
      rw [Finset.mem_singleton.mp hx]
      exact h y hy
    · intro h y hy
      exact h v (Finset.mem_singleton_self v) y hy
  · rw [Finset.disjoint_left]
    intro z hX hY
    exact G.irrefl (comp z hX z hY)

/-- paper.tex 1315-1317, with the class of even-hole-free graphs. -/
theorem properWheelOnClass_holds : Cited.properWheelOnClass := by
  refine ⟨fun {V} G => EvenHoleFree G, ?_, ?_⟩
  · intro V _ _ G _ ehf
    exact ehf
  · intro V _ _ G _ ehf
    exact @properWheel_holds V _ _ G _ ehf

/-- paper.tex 504. -/
theorem heavySeparatedWitness_holds : Statement.heavySeparatedWitness := by
  intro V _ _ G _
  have main : ∀ (B Y₁ Y₂ : Finset V) (K : ℕ), Disjoint Y₁ Y₂ → AnticompleteTo G Y₁ Y₂ →
      K < alpha G (Y₁ ∩ B) → K < alpha G (Y₂ ∩ B) →
        ∃ I, I ⊆ Y₁ ∪ Y₂ ∧ I ⊆ B ∧ Independent G I ∧ I.card = 2 * K + 2 := by
    intro B Y₁ Y₂ K dis anti h₁ h₂
    obtain ⟨I₁, s₁, ind₁, c₁⟩ := (heavy_test G Y₁ B K).mp h₁
    obtain ⟨I₂, s₂, ind₂, c₂⟩ := (heavy_test G Y₂ B K).mp h₂
    have y₁ : I₁ ⊆ Y₁ := s₁.trans Finset.inter_subset_left
    have y₂ : I₂ ⊆ Y₂ := s₂.trans Finset.inter_subset_left
    have b₁ : I₁ ⊆ B := s₁.trans Finset.inter_subset_right
    have b₂ : I₂ ⊆ B := s₂.trans Finset.inter_subset_right
    refine ⟨I₁ ∪ I₂, Finset.union_subset_union y₁ y₂, Finset.union_subset b₁ b₂, ?_, ?_⟩
    · exact independent_union G ind₁ ind₂ (fun x hx y hy => anti x (y₁ hx) y (y₂ hy))
    · rw [Finset.card_union_of_disjoint (dis.mono y₁ y₂), c₁, c₂]
      omega
  exact ⟨main, fun J B Y₁ Y₂ K heavy₁ heavy₂ dis anti =>
    main B Y₁ Y₂ K dis anti heavy₁.2.2 heavy₂.2.2⟩

end

end EHFPaper
