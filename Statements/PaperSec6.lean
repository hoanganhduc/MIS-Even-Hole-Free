import Statements.PaperDefs
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fin.VecNotation

/-!
# Section 6 of the paper: definitions and statements

The notions that Section 6 of `paper.tex` (lines 1947-3630) defines, in namespace `EHFPaper`,
one `Prop` for every numbered statement and every in-text claim used later, in namespace
`EHFPaper.Statement`, and the cited results other than the tree-decomposition facts, in
namespace `EHFPaper.Cited`. No statement is proved in this file. Conventions:

* "a hub-free even-hole-free graph" is an induced subgraph `G[J]` (or `G[H]`) of an arbitrary
  finite graph `G` with `HubFree G J` and `EvenHoleFreeOn G J`; the case `J = univ` is the
  sentence of the paper;
* a path is an index function `p : ℕ → V` with its length `n` (vertices `p 0, …, p n`), or a
  `Route`; paths are induced, as in the paper;
* an edge of a path `p` is given by the position `k` of its end closer to `p 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## Section 6.1: paths to an atom (paper.tex 1955-2879) -/

section Routes

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sec. 6.1.1, paper.tex 1984-1986 and 2042: the hypotheses of lem:route-naming on the graph
`G[H]` and the vertex `a`: hub-free, even-hole-free, `a` has exactly three neighbors, they are
pairwise nonadjacent, `H - N_H[a]` is connected and contains a neighbor of each of them. -/
def NamingHyp (H : Finset V) (a : V) : Prop :=
  HubFree G H ∧ EvenHoleFreeOn G H ∧ a ∈ H ∧ (nbhdIn G H a).card = 3 ∧
    Independent G (nbhdIn G H a) ∧ Joined G (outsideIn G H a) ∧
    ∀ v ∈ nbhdIn G H a, ∃ u ∈ outsideIn G H a, G.Adj v u

/-- Sec. 6.1.1, paper.tex 1986: `x, y, z` is an ordering of `N_H(a)`. -/
def IsNeighborOrdering (H : Finset V) (a x y z : V) : Prop :=
  nbhdIn G H a = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- Sec. 6.1.1, paper.tex 1986: the vertex set of `W = H - {a, z}`. -/
def routeW (H : Finset V) (a z : V) : Finset V := (H.erase a).erase z

/-- Sec. 6.1.1, paper.tex 2063: the path `p 0, …, p n` contains a neighbor of `z`. Its negation
is the assumption at paper.tex 1992. -/
def SeesPath (z : V) (p : ℕ → V) (n : ℕ) : Prop := ∃ i ≤ n, G.Adj z (p i)

/-- Sec. 6.1.1, paper.tex 1993-1995: `f 0, …, f m` is a `z`-arm at the edge `p k, p (k+1)` of
the path `p 0, …, p n` in `W`: a path of `W - V(p)` on which only `f 0` is adjacent to `z` and
whose only edges to `p` join `f m` to `p k` and `p (k+1)`. The context "`z` has no neighbor
on `p`" is not part of this predicate. `EHFAvoidance.GapArm` (OrderedGoal 7172) is the same
with the path in a set `D` in place of `W - V(p)` and disjointness from the vertices of `p`
required separately (field `apart`). -/
def IsArmAt (W : Finset V) (z : V) (p : ℕ → V) (n k : ℕ) (f : ℕ → V) (m : ℕ) : Prop :=
  k < n ∧ OnPath G (W \ pathVertices p n) f (m + 1) ∧
    (∀ j ≤ m, G.Adj z (f j) ↔ j = 0) ∧
    ∀ j ≤ m, ∀ i ≤ n, G.Adj (f j) (p i) ↔ j = m ∧ (i = k ∨ i = k + 1)

/-- Sec. 6.1.1, paper.tex 1993-1996: `f 0, …, f m` is a `z`-arm on the path `p`: it attaches at
some edge of `p`. -/
def IsArmOn (W : Finset V) (z : V) (p : ℕ → V) (n : ℕ) (f : ℕ → V) (m : ℕ) : Prop :=
  ∃ k, IsArmAt G W z p n k f m

/-- Sec. 6.1.1, paper.tex 2132: the path `p` has `z`-arms at two distinct edges. -/
def TwoArms (W : Finset V) (z : V) (p : ℕ → V) (n : ℕ) : Prop :=
  ∃ k k' f m f' m', k ≠ k' ∧ IsArmAt G W z p n k f m ∧ IsArmAt G W z p n k' f' m'

/-- Sec. 6.1.1, paper.tex 2132: for the ordering `x, y, z`, some `xy`-path in `W = H - {a, z}`
contains no neighbor of `z` and has `z`-arms at two distinct edges. -/
def DoubleOrdering (H : Finset V) (a x y z : V) : Prop :=
  ∃ P : Route G (routeW H a z) x y,
    ¬ SeesPath G z P.p P.n ∧ TwoArms G (routeW H a z) z P.p P.n

/-- Sec. 6.1.2, paper.tex 2143-2146: the change from `P` to `P'` replaces the segment
`p_0 … p_h` of `P`, with `p_i = P.p (s+i)`, by `p_0 v_1 … v_m p_h`, with `v_j = P'.p (s+j)`,
where `h ≥ 2`, `m ≥ 1` and the `v_j` are not on `P`. Between `p_i` (`0 < i < h`) and `v_j`
(`1 ≤ j ≤ m`) there is an edge exactly when `(i, j) = (e₁, e₂)`; if `(e₁, e₂)` is outside these
ranges, there is no such edge. `ElementaryFront` and `ElementaryBack` take `(e₁, e₂)` inside the
ranges, so that `p_{e₁} v_{e₂}` is the one extra edge of paper.tex 2145; other extra edges are
excluded because both paths are induced. -/
def ElementaryAt {W : Finset V} {x y : V} (P P' : Route G W x y) (s h m e₁ e₂ : ℕ) : Prop :=
  2 ≤ h ∧ 1 ≤ m ∧ s + h ≤ P.n ∧ P'.n + h = P.n + m + 1 ∧
    (∀ i ≤ s, P'.p i = P.p i) ∧
    (∀ i, s + h + i ≤ P.n → P'.p (s + m + 1 + i) = P.p (s + h + i)) ∧
    (∀ j, 1 ≤ j → j ≤ m → ∀ i ≤ P.n, P'.p (s + j) ≠ P.p i) ∧
    ∀ i j, 1 ≤ i → i < h → 1 ≤ j → j ≤ m →
      (G.Adj (P.p (s + i)) (P'.p (s + j)) ↔ i = e₁ ∧ j = e₂)

/-- Sec. 6.1.2, paper.tex 2143-2149: an elementary change in the orientation the paper fixes:
`p_0` precedes `p_h` from `x` and the extra edge is `p_1 v_1`. -/
def ElementaryFront {W : Finset V} {x y : V} (P P' : Route G W x y) (s h m : ℕ) : Prop :=
  ElementaryAt G P P' s h m 1 1

/-- Sec. 6.1.2, paper.tex 2146: the other orientation: the extra edge is `p_{h-1} v_m`, which
becomes `p_1 v_1` after both paths are reversed. -/
def ElementaryBack {W : Finset V} {x y : V} (P P' : Route G W x y) (s h m : ℕ) : Prop :=
  ElementaryAt G P P' s h m (h - 1) m

/-- Sec. 6.1.2, paper.tex 2143-2147: `P` and `P'` are related by an elementary change. -/
def IsElementary {W : Finset V} {x y : V} (P P' : Route G W x y) : Prop :=
  ∃ s h m, ElementaryFront G P P' s h m ∨ ElementaryBack G P P' s h m

/-- Two routes are the same path: same length and same vertices in the same order (the values
of the index function beyond the length are irrelevant). -/
def SamePath {W : Finset V} {x y : V} (P Q : Route G W x y) : Prop :=
  P.n = Q.n ∧ ∀ i ≤ P.n, P.p i = Q.p i

/-- Sec. 6.1.2, paper.tex 2223: one can pass from `P` to `Q` by a sequence of elementary
changes (paths are compared as vertex sequences). -/
def ElementaryReach {W : Finset V} {x y : V} (P Q : Route G W x y) : Prop :=
  Relation.ReflTransGen (fun A B : Route G W x y => IsElementary G A B ∨ SamePath G A B) P Q

/-- Sec. 6.1, paper.tex 2041-2048: the three properties (a), (b), (c) of lem:route-naming for
the ordering `x, y, z` of `N_H(a)`, with `W = H - {a, z}`. -/
def NamingProps (H : Finset V) (a x y z : V) : Prop :=
  (∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n) ∧
  (∀ (P Q : Route G (routeW H a z) x y) (f : ℕ → V) (m : ℕ),
    IsArmOn G (routeW H a z) z P.p P.n f m → IsArmOn G (routeW H a z) z Q.p Q.n f m) ∧
  (∀ (P : Route G (routeW H a z) x y) (e : ℕ → V) (d : ℕ),
    OnPath G (routeW H a z \ pathVertices P.p P.n) e (d + 1) →
    (∀ j ≤ d, G.Adj z (e j) ↔ j = 0) →
    ¬ ((∀ j ≤ d, ∀ i ≤ P.n, G.Adj (e j) (P.p i) ↔ j = d ∧ i = 0) ∨
       (∀ j ≤ d, ∀ i ≤ P.n, G.Adj (e j) (P.p i) ↔ j = d ∧ i = P.n)))

/-- Sec. 6.1.5, paper.tex 2748-2749: the set `U` for a neighbor `t` of `z` and the path `p` in
`W`: empty if `t` has a neighbor on `p`, otherwise the component of `W - N_W[V(p)]` containing
`t`. -/
def zoneU (W : Finset V) (p : ℕ → V) (n : ℕ) (t : V) : Finset V := by
  classical
  exact if SeesPath G t p n then ∅
    else region G (W \ closedSetNbhdIn G W (pathVertices p n)) t

/-- Sec. 6.1.5, paper.tex 2748-2749: the set `T`: `{t}` if `t` has a neighbor on `p`, otherwise
`N_W(U)`. -/
def zoneT (W : Finset V) (p : ℕ → V) (n : ℕ) (t : V) : Finset V := by
  classical
  exact if SeesPath G t p n then {t} else rim G W (zoneU G W p n t)

/-- Sec. 6.1.5, paper.tex 2752: the set `M = U ∪ T`. -/
def zoneM (W : Finset V) (p : ℕ → V) (n : ℕ) (t : V) : Finset V :=
  zoneU G W p n t ∪ zoneT G W p n t

/-- Sec. 6.1.5, paper.tex 2784: the graph obtained by adding a new pendant vertex `inr i` at
`c i` for `i = 0, 1, 2`. -/
def pendantGraph (c : Fin 3 → V) : SimpleGraph (V ⊕ Fin 3) :=
  SimpleGraph.fromRel fun a b =>
    Sum.elim (fun u => Sum.elim (fun v => G.Adj u v) (fun i => u = c i) b) (fun _ => False) a

instance pendantGraph.decRel (c : Fin 3 → V) : DecidableRel (pendantGraph G c).Adj :=
  Classical.decRel _

/-- Sec. 6.1.5, paper.tex 2788: after pendant vertices are added to `G[W]` at `c 0, c 1, c 2`,
deleting `S` puts the three new vertices in distinct components. -/
def PendantSeparated (W S : Finset V) (c : Fin 3 → V) : Prop :=
  ∀ C : Finset (V ⊕ Fin 3),
    Piece (pendantGraph G c) ((W \ S).disjSum (Finset.univ : Finset (Fin 3))) C →
      ∀ i j : Fin 3, i ≠ j → Sum.inr i ∈ C → Sum.inr j ∉ C

end Routes

/-! ## Section 6.2: closed neighborhoods (paper.tex 2881-3243) -/

section Centres

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sec. 6.2.2, paper.tex 2974: `p 0, …, p n` is an induced path of `G[J]` and `B ⊆ J` is a
connected set disjoint from and anticomplete to it. -/
def PathAndSet (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V) : Prop :=
  OnPath G J p (n + 1) ∧ B ⊆ J ∧ Joined G B ∧ ∀ b ∈ B, ∀ i ≤ n, b ≠ p i ∧ ¬ G.Adj b (p i)

/-- Sec. 6.2.2, paper.tex 2974: the set `N(V(P)) ∩ N(B)` of common neighbors, in `G[J]`. -/
def commonNbrs (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V) : Finset V :=
  rim G J (pathVertices p n) ∩ rim G J B

/-- Sec. 6.2.2, paper.tex 2976-2977: every neighbor of `s` on the path comes before every
neighbor of `t`; for two vertices with neighbors on the path: `P(s)` and `P(t)` are disjoint
and `P(s)` comes first. -/
def SubpathBefore (p : ℕ → V) (n : ℕ) (s t : V) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, G.Adj s (p i) → G.Adj t (p j) → i < j

/-- Sec. 6.2.4, paper.tex 3162-3166: `C` is the component `β(X)` of `G[J] - X`: a component
that contains every member of the family disjoint from `X`. -/
def IsBeta (J : Finset V) (F : Finset V → Prop) (X C : Finset V) : Prop :=
  Piece G (J \ X) C ∧ ∀ M, F M → Disjoint M X → M ⊆ C

end Centres

/-! ## Section 6.3: near a vertex (paper.tex 3245-3607) -/

section Local

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sec. 6.3, paper.tex 3248 and 3262: the standing assumptions of the subsection: `G[J]` is
hub-free and even-hole-free and `a ∈ J`. The paper's `X` is `nbhdIn G J a` and its `D` is
`outsideIn G J a`. -/
def LocalHyp (J : Finset V) (a : V) : Prop :=
  HubFree G J ∧ EvenHoleFreeOn G J ∧ a ∈ J

/-- Sec. 6.3.1, paper.tex 3272-3276: two pairs conflict: their first coordinates are equal or
adjacent, or their second coordinates are. -/
def ConflictPair (e f : V × V) : Prop :=
  (e.1 = f.1 ∨ G.Adj e.1 f.1) ∨ (e.2 = f.2 ∨ G.Adj e.2 f.2)

/-- Sec. 6.3.1, paper.tex 3280: `R` has no five pairwise nonconflicting members. -/
def NoFiveNonconflicting (R : Finset (V × V)) : Prop :=
  ¬ ∃ S, S ⊆ R ∧ S.card = 5 ∧ ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ¬ ConflictPair G e f

/-- Sec. 6.3.4, paper.tex 3446-3447: the graph `H_Z` on `X = N_J(a)`: two distinct vertices of
`X` are adjacent when they are adjacent in `G` or both lie in `N_J(C)` for one component `C` of
`J[D \ Z]`. Vertices outside `X` are isolated. On `X` this is `EHFAvoidance.torso G (D \ Z)`
(OrderedGoal 16613). -/
def supportGraph (J : Finset V) (a : V) (Z : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y =>
    x ∈ nbhdIn G J a ∧ y ∈ nbhdIn G J a ∧
      (G.Adj x y ∨ ∃ C, Piece G (outsideIn G J a \ Z) C ∧ x ∈ rim G J C ∧ y ∈ rim G J C)

instance supportGraph.decRel (J : Finset V) (a : V) (Z : Finset V) :
    DecidableRel (supportGraph G J a Z).Adj :=
  Classical.decRel _

/-- Sec. 6.3.5, paper.tex 3505-3508: the family `𝓕_Z` of the sets `B ∩ X` for the members `B`
disjoint from `Z`. This is `EHFAvoidance.Projected` (OrderedGoal 16624). -/
abbrev traceFamily (F : Finset V → Prop) (X Z : Finset V) : Finset V → Prop := Projected F X Z

/-- Sec. 6.3.5, paper.tex 3511: `Z` belongs to the family `𝒵`: `Z ⊆ D` and no `Q ⊆ X` with
`α_J(Q) ≤ 2` hits `𝓕_Z`. -/
def InZFamily (J : Finset V) (a : V) (F : Finset V → Prop) (Z : Finset V) : Prop :=
  Z ⊆ outsideIn G J a ∧
    ∀ Q, Q ⊆ nbhdIn G J a → alpha G Q ≤ 2 → ¬ Hits (Projected F (nbhdIn G J a) Z) Q

end Local

/-! ## Cited results used in Section 6 (not the tree-decomposition facts) -/

namespace Cited

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- lem:connector, paper.tex 2073: `M` is a connected vertex set of `G[J] - {x 0, x 1, x 2}`
containing a neighbor of each `x i`. -/
def ConnectsThree (J : Finset V) (x : Fin 3 → V) (M : Finset V) : Prop :=
  M ⊆ J \ Finset.univ.image x ∧ Joined G M ∧ ∀ i, ∃ m ∈ M, G.Adj (x i) m

/-- lem:connector, outcome (a), paper.tex 2076: a path between two of the vertices with interior
`M`; the third has two nonadjacent neighbors in `M`, or exactly two neighbors, adjacent. -/
def ConnectorA (J : Finset V) (x : Fin 3 → V) (M : Finset V) : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (∃ R : Route G J (x i) (x j), pathInterior R.p R.n = M) ∧
    ((∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.Adj (x k) u ∧ G.Adj (x k) v ∧ ¬ G.Adj u v) ∨
      (∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.Adj u v ∧ ∀ w ∈ M, G.Adj (x k) w ↔ w = u ∨ w = v))

/-- lem:connector, outcome (b), paper.tex 2077: three paths from a vertex `c ∈ M` to the three
vertices, covering `M`, pairwise disjoint and anticomplete apart from `c`. -/
def ConnectorB (J : Finset V) (x : Fin 3 → V) (M : Finset V) : Prop :=
  ∃ c ∈ M, ∃ P : (i : Fin 3) → Route G J c (x i),
    M = (Finset.univ.biUnion fun i => pathVertices (P i).p (P i).n) \ Finset.univ.image x ∧
    ∀ i j, i ≠ j → ∀ k, 1 ≤ k → k ≤ (P i).n → ∀ l, 1 ≤ l → l ≤ (P j).n →
      (P i).p k ≠ (P j).p l ∧ ¬ G.Adj ((P i).p k) ((P j).p l)

/-- lem:connector, outcome (c), paper.tex 2078: a triangle `c 0, c 1, c 2` in `M` and pairwise
disjoint paths from `c i` to `x i`, covering `M`, whose only edges between distinct paths are
the triangle edges. -/
def ConnectorC (J : Finset V) (x : Fin 3 → V) (M : Finset V) : Prop :=
  ∃ c : Fin 3 → V, (∀ i, c i ∈ M) ∧ ∃ P : (i : Fin 3) → Route G J (c i) (x i),
    M = (Finset.univ.biUnion fun i => pathVertices (P i).p (P i).n) \ Finset.univ.image x ∧
    ∀ i j, i ≠ j → ∀ k ≤ (P i).n, ∀ l ≤ (P j).n,
      (P i).p k ≠ (P j).p l ∧ (G.Adj ((P i).p k) ((P j).p l) ↔ k = 0 ∧ l = 0)

end

/-- lem:connector (cited), paper.tex 2072-2080: for three distinct pairwise nonadjacent vertices
and an inclusion-minimal connected set `M` avoiding them and containing a neighbor of each,
one of the three outcomes holds. Stated for an induced subgraph `G[J]`. -/
def connector : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (x : Fin 3 → V) (M : Finset V),
    Function.Injective x → (∀ i, x i ∈ J) → (∀ i j, ¬ G.Adj (x i) (x j)) →
    ConnectsThree G J x M → (∀ M', M' ⊆ M → ConnectsThree G J x M' → M' = M) →
      ConnectorA G J x M ∨ ConnectorB G J x M ∨ ConnectorC G J x M

/-- Corollary of Motzkin and Straus (cited), paper.tex 3305: for a nonempty graph and nonnegative
reals `x u` with sum one, the sum of the squares plus twice the sum of `x u * x v` over the
edges is at least `1 / α`. The double sum over ordered adjacent pairs is twice the edge sum. -/
def motzkinStraus : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
    Nonempty W → ∀ x : W → ℝ, (∀ u, 0 ≤ x u) → (∑ u, x u) = 1 →
      1 / (alpha F Finset.univ : ℝ) ≤
        (∑ u, x u ^ 2) + ∑ u, ∑ v, if F.Adj u v then x u * x v else 0

end Cited

/-! ## Statements -/

namespace Statement

/-! ### Section 6.1 -/

/-- lem:routes, paper.tex 1966-1968 (restated 2853-2855): in a hub-free even-hole-free graph
`G[J]`, for an atom `A` outside `N[a]`, there are no three pairwise disjoint, pairwise
anticomplete `N(a)`-`A` paths. -/
def routes : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V) (A : Finset V),
    HubFree G J → EvenHoleFreeOn G J → a ∈ J → A ⊆ outsideIn G J a → IsAtom G A →
      ¬ ∃ (s e : Fin 3 → V) (R : (i : Fin 3) → Route G J (s i) (e i)),
        (∀ i, IsSetPath G (nbhdIn G J a) A (R i)) ∧
        ∀ i j, i ≠ j → ∀ k ≤ (R i).n, ∀ l ≤ (R j).n,
          (R i).p k ≠ (R j).p l ∧ ¬ G.Adj ((R i).p k) ((R j).p l)

/-- paper.tex 1975-1976: an `N(a)`-`A` path, `A` an atom outside `N[a]`, does not contain `a`,
and its vertices after the first lie in the component of `J - N[a]` that contains `A`. -/
def routesRemark : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V) (A : Finset V),
    a ∈ J → A ⊆ outsideIn G J a → IsAtom G A →
      ∀ (s e : V) (R : Route G J s e), IsSetPath G (nbhdIn G J a) A R →
        (∀ i ≤ R.n, R.p i ≠ a) ∧
        ∃ C, Piece G (outsideIn G J a) C ∧ A ⊆ C ∧ ∀ i, 1 ≤ i → i ≤ R.n → R.p i ∈ C

/-- paper.tex 1988: under the hypotheses of lem:route-naming, for every ordering the graph
`W = H - {a, z}` is connected. -/
def namingWConnected : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z → Joined G (routeW H a z)

/-- paper.tex 1998-2001: a `z`-arm `f` at the edge `u v` of an `xy`-path `P` with no neighbor of
`z` gives a pyramid with apex `a` and base `w, u, v`; its constituent paths go through `z` and
the arm, through `x` to `u`, and through `y` to `v`. -/
def armPyramid : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ (P : Route G (routeW H a z) x y) (k : ℕ) (f : ℕ → V) (m : ℕ),
        ¬ SeesPath G z P.p P.n → IsArmAt G (routeW H a z) z P.p P.n k f m →
          ∃ T : Pyramid G H a,
            (T.leg 0).n = m + 1 ∧ (T.leg 0).p 0 = z ∧ (∀ j ≤ m, (T.leg 0).p (j + 1) = f j) ∧
            (T.leg 1).n = k ∧ (∀ i ≤ k, (T.leg 1).p i = P.p i) ∧
            (T.leg 2).n + k + 1 = P.n ∧ (∀ i ≤ (T.leg 2).n, (T.leg 2).p i = P.p (P.n - i))

/-- lem:route-naming, paper.tex 2041-2048 (restated 2680-2687): some ordering `x, y, z` of
`N_H(a)` has the properties (a), (b), (c). -/
def routeNaming : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a : V),
    NamingHyp G H a → ∃ x y z, IsNeighborOrdering G H a x y z ∧ NamingProps G H a x y z

/-- paper.tex 2056: in a hub-free even-hole-free graph, a vertex with at least three neighbors
on a hole has exactly three, two of them consecutive. -/
def threeOnHole : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (c : V),
    HubFree G J → EvenHoleFreeOn G J → IsWheel G J p n c →
      (rimNeighbors G p n c).card = 3 ∧ ∃ i < n, G.Adj c (p i) ∧ G.Adj c (p ((i + 1) % n))

/-- paper.tex 2052-2053, the local form of Lemma 4.3(b) as Section 6 uses it: in an
even-hole-free graph `G[J]`, a vertex outside a hole with exactly two neighbors on the hole
has them consecutive. -/
def twoOnHole : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (c : V),
    EvenHoleFreeOn G J → IsHole G J p n → c ∈ J → (∀ i < n, c ≠ p i) →
    (rimNeighbors G p n c).card = 2 →
      ∃ i < n, rimNeighbors G p n c = {p i, p ((i + 1) % n)}

/-- paper.tex 1972: the first vertices of three pairwise disjoint, pairwise anticomplete paths
are distinct and pairwise nonadjacent. -/
def routesFirstVertices : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (s e : Fin 3 → V) (R : (i : Fin 3) → Route G J (s i) (e i)),
    (∀ i j, i ≠ j → ∀ k ≤ (R i).n, ∀ l ≤ (R j).n,
      (R i).p k ≠ (R j).p l ∧ ¬ G.Adj ((R i).p k) ((R j).p l)) →
      ∀ i j, i ≠ j → s i ≠ s j ∧ ¬ G.Adj (s i) (s j)

/-- paper.tex 2059-2060: for every `xy`-path `P` in `W`, the set `V(P) ∪ {a}` induces a hole
`C(P)`, and `P` has odd length. -/
def pathHole : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P : Route G (routeW H a z) x y,
        IsHole G H (fun i => if i = 0 then a else P.p (i - 1)) (P.n + 2) ∧ Odd P.n

/-- paper.tex 2063-2066: if `z` has a neighbor on an `xy`-path `P` in `W`, then its neighbors on
`P` are exactly two consecutive internal vertices. -/
def pathNeighbors : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P : Route G (routeW H a z) x y, SeesPath G z P.p P.n →
        ∃ c, 0 < c ∧ c + 1 < P.n ∧ ∀ i ≤ P.n, G.Adj z (P.p i) ↔ i = c ∨ i = c + 1

/-- lem:route-pyramid, paper.tex 2086-2090: there is a pyramid with apex `a` whose constituent
paths start with the three edges at `a`; for each long constituent path, with `z` its first
vertex after `a` and `x, y` the other two neighbors of `a` (in either order), some `xy`-path
in `W` contains no neighbor of `z` and carries the rest of that path as a `z`-arm. -/
def routePyramid : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a : V),
    NamingHyp G H a →
      ∃ T : Pyramid G H a,
        nbhdIn G H a = {(T.leg 0).p 0, (T.leg 1).p 0, (T.leg 2).p 0} ∧
        ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → 0 < (T.leg l).n →
          ∃ P : Route G (routeW H a ((T.leg l).p 0)) ((T.leg i).p 0) ((T.leg j).p 0),
            ¬ SeesPath G ((T.leg l).p 0) P.p P.n ∧
            IsArmOn G (routeW H a ((T.leg l).p 0)) ((T.leg l).p 0) P.p P.n
              (fun k => (T.leg l).p (k + 1)) ((T.leg l).n - 1)

/-- paper.tex 2149: the reverse of an elementary change is an elementary change. -/
def elementaryReverse : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (x y : V) (P P' : Route G W x y),
    IsElementary G P P' → IsElementary G P' P

/-- lem:route-changes, paper.tex 2222-2224: for every ordering, any two `xy`-paths in `W` are
joined by a sequence of elementary changes. -/
def routeChanges : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P Q : Route G (routeW H a z) x y, ElementaryReach G P Q

/-- lem:route-separated, paper.tex 2274-2278: on a hole `c` of an even-hole-free graph, two
connected sets off the hole, each attached only through one vertex to the two ends of one edge,
at distinct edges, are disjoint and anticomplete, and no connected set off and anticomplete to
the hole touches both. The edge `k` of the hole joins `c k` and `c ((k+1) % n)`. -/
def routeSeparated : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (c : ℕ → V) (n : ℕ) (F₁ F₂ : Finset V) (w₁ w₂ : V) (k₁ k₂ : ℕ),
    EvenHoleFreeOn G J → IsHole G J c n →
    F₁ ⊆ J → F₂ ⊆ J → Joined G F₁ → Joined G F₂ →
    (∀ i < n, c i ∉ F₁) → (∀ i < n, c i ∉ F₂) →
    w₁ ∈ F₁ → w₂ ∈ F₂ → k₁ < n → k₂ < n →
    (∀ u ∈ F₁, ∀ i < n, G.Adj u (c i) ↔ u = w₁ ∧ (i = k₁ ∨ i = (k₁ + 1) % n)) →
    (∀ u ∈ F₂, ∀ i < n, G.Adj u (c i) ↔ u = w₂ ∧ (i = k₂ ∨ i = (k₂ + 1) % n)) →
    k₁ ≠ k₂ →
      Far G F₁ F₂ ∧
      ∀ S, S ⊆ J → Joined G S → (∀ i < n, c i ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u (c i)) →
        ¬ (Touch G S F₁ ∧ Touch G S F₂)

/-- lem:route-lost, paper.tex 2298-2301: `P`, `P'` related by an elementary change in the fixed
orientation; a path `g 0 = a, g 1 = z, …, g d = w` disjoint from both whose only edges to their
union are `a x`, `a y`, `w p_i`, `w p_{i+1}` with `1 ≤ i < h-1`. Then `p_h = y`, and the
ordering `x, z, y` has a path with no neighbor of `y` and `y`-arms at two distinct edges. -/
def routeLost : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ (P P' : Route G (routeW H a z) x y) (s h m : ℕ), ElementaryFront G P P' s h m →
        ∀ (g : ℕ → V) (d i : ℕ), 1 ≤ d → OnPath G H g (d + 1) → g 0 = a → g 1 = z →
          (∀ j ≤ d, g j ∉ pathVertices P.p P.n ∪ pathVertices P'.p P'.n) →
          1 ≤ i → i + 1 < h →
          (∀ j ≤ d, ∀ u ∈ pathVertices P.p P.n ∪ pathVertices P'.p P'.n,
            G.Adj (g j) u ↔
              (j = 0 ∧ (u = x ∨ u = y)) ∨ (j = d ∧ (u = P.p (s + i) ∨ u = P.p (s + i + 1)))) →
            P.p (s + h) = y ∧ DoubleOrdering G H a x z y

/-- lem:route-switch, paper.tex 2329-2332: `P` an `xy`-path in `W` with a neighbor of `z`; its
neighbors of `z` are `p = P.p c`, `q = P.p (c+1)` (paper.tex 2063-2066). If `t ∈ W \ {p, q}` is
adjacent to `z` and a path in `W` on which `t` is the only neighbor of `z` leads from `t` to a
vertex of `P` before `p` or after `q`, then `t` is adjacent to `p` or `q`, and some `xy`-path
in `W` has exactly two neighbors of `z`: `t` and one of `p, q`. -/
def routeSwitch : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P : Route G (routeW H a z) x y, SeesPath G z P.p P.n →
        ∃ c, c + 1 ≤ P.n ∧ (∀ i ≤ P.n, G.Adj z (P.p i) ↔ i = c ∨ i = c + 1) ∧
          ∀ t ∈ routeW H a z, t ≠ P.p c → t ≠ P.p (c + 1) → G.Adj z t →
            (∃ (g : ℕ → V) (d : ℕ), OnPath G (routeW H a z) g (d + 1) ∧ g 0 = t ∧
              (∀ j ≤ d, G.Adj z (g j) ↔ j = 0) ∧
              ∃ i ≤ P.n, (i < c ∨ c + 1 < i) ∧ g d = P.p i) →
            (G.Adj t (P.p c) ∨ G.Adj t (P.p (c + 1))) ∧
            ∃ (Q : Route G (routeW H a z) x y) (r : V), (r = P.p c ∨ r = P.p (c + 1)) ∧
              (∃ i ≤ Q.n, Q.p i = t) ∧ (∃ i ≤ Q.n, Q.p i = r) ∧
              ∀ i ≤ Q.n, G.Adj z (Q.p i) → Q.p i = t ∨ Q.p i = r

/-- lem:route-pair, paper.tex 2371-2377: (a) if disjoint anticomplete paths in `W` lead from `x`
and from `y` to neighbors of `z`, then no `xy`-path in `W` contains a neighbor of `z`; (b) such
paths exist when an `xy`-path with no neighbor of `z` has `z`-arms at two distinct edges. -/
def routePair : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ((∃ (g₁ : ℕ → V) (d₁ : ℕ) (g₂ : ℕ → V) (d₂ : ℕ),
          OnPath G (routeW H a z) g₁ (d₁ + 1) ∧ OnPath G (routeW H a z) g₂ (d₂ + 1) ∧
          g₁ 0 = x ∧ g₂ 0 = y ∧ G.Adj z (g₁ d₁) ∧ G.Adj z (g₂ d₂) ∧
          ∀ i ≤ d₁, ∀ j ≤ d₂, g₁ i ≠ g₂ j ∧ ¬ G.Adj (g₁ i) (g₂ j)) →
        ∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n) ∧
      (∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n →
        TwoArms G (routeW H a z) z P.p P.n →
          ∃ (g₁ : ℕ → V) (d₁ : ℕ) (g₂ : ℕ → V) (d₂ : ℕ),
            OnPath G (routeW H a z) g₁ (d₁ + 1) ∧ OnPath G (routeW H a z) g₂ (d₂ + 1) ∧
            g₁ 0 = x ∧ g₂ 0 = y ∧ G.Adj z (g₁ d₁) ∧ G.Adj z (g₂ d₂) ∧
            ∀ i ≤ d₁, ∀ j ≤ d₂, g₁ i ≠ g₂ j ∧ ¬ G.Adj (g₁ i) (g₂ j))

/-- lem:route-uniform, paper.tex 2464-2467: if no ordering has a path with no neighbor of the
third vertex and arms at two distinct edges, then for each ordering: if some `xy`-path in `W`
contains no neighbor of `z`, none does. -/
def routeUniform : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a : V),
    NamingHyp G H a →
    (∀ x y z, IsNeighborOrdering G H a x y z → ¬ DoubleOrdering G H a x y z) →
      ∀ x y z, IsNeighborOrdering G H a x y z →
        (∃ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n) →
          ∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n

/-- lem:route-first, paper.tex 2490-2493: `Q` an `xy`-path in `W` with no neighbor of `z`; `f` a
path of `W - V(Q)` whose first vertex is its only neighbor of `z` and whose last vertex `w` is
its only vertex with a neighbor on `Q`. Then `f` is a `z`-arm on `Q`, or `w` has a single
neighbor on `Q`, an end of `Q`. -/
def routeFirst : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ Q : Route G (routeW H a z) x y, ¬ SeesPath G z Q.p Q.n →
        ∀ (f : ℕ → V) (m : ℕ), OnPath G (routeW H a z \ pathVertices Q.p Q.n) f (m + 1) →
          (∀ j ≤ m, G.Adj z (f j) ↔ j = 0) →
          (∀ j ≤ m, SeesPath G (f j) Q.p Q.n ↔ j = m) →
            IsArmOn G (routeW H a z) z Q.p Q.n f m ∨
            (∀ i ≤ Q.n, G.Adj (f m) (Q.p i) ↔ i = 0) ∨
            (∀ i ≤ Q.n, G.Adj (f m) (Q.p i) ↔ i = Q.n)

/-- lem:route-loss, paper.tex 2515-2523: `P`, `P'` with no neighbor of `z`, related by an
elementary change in the fixed orientation; `f` a `z`-arm on `P` at the edge `k` no initial
segment of which is a `z`-arm on `P'`. Then (a) the arm is disjoint from and anticomplete to
`P'`; (b) `k = s + i` with `1 ≤ i < h-1`, and `p_h = y`; (c) the ordering `x, z, y` has a path
with no neighbor of `y` and `y`-arms at two distinct edges. -/
def routeLoss : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ (P P' : Route G (routeW H a z) x y) (s h m : ℕ),
        ¬ SeesPath G z P.p P.n → ¬ SeesPath G z P'.p P'.n → ElementaryFront G P P' s h m →
        ∀ (k : ℕ) (f : ℕ → V) (l : ℕ), IsArmAt G (routeW H a z) z P.p P.n k f l →
          (∀ l' ≤ l, ¬ IsArmOn G (routeW H a z) z P'.p P'.n f l') →
            (∀ j ≤ l, ∀ i ≤ P'.n, f j ≠ P'.p i ∧ ¬ G.Adj (f j) (P'.p i)) ∧
            (∃ i, 1 ≤ i ∧ i + 1 < h ∧ k = s + i ∧ P.p (s + h) = y) ∧
            DoubleOrdering G H a x z y

/-- lem:route-end, paper.tex 2571-2574: `P` an `xy`-path in `W` with no neighbor of `z`, `f` a
`z`-arm on `P`, `e` a path of `W - V(P)` whose first vertex is its only neighbor of `z` and
whose only edge to `P` joins its last vertex to `x`. Then `e` meets `f`, or a vertex of `e`
other than the last has a neighbor in `f`. -/
def routeEnd : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n →
        ∀ (f : ℕ → V) (m : ℕ), IsArmOn G (routeW H a z) z P.p P.n f m →
        ∀ (e : ℕ → V) (d : ℕ), OnPath G (routeW H a z \ pathVertices P.p P.n) e (d + 1) →
          (∀ j ≤ d, G.Adj z (e j) ↔ j = 0) →
          (∀ j ≤ d, ∀ i ≤ P.n, G.Adj (e j) (P.p i) ↔ j = d ∧ i = 0) →
            (∃ j ≤ d, ∃ l ≤ m, e j = f l) ∨ (∃ j < d, ∃ l ≤ m, G.Adj (e j) (f l))

/-- lem:route-double, paper.tex 2616-2619: `P`, `P'` with no neighbor of `z`, related by an
elementary change; two `z`-arms on `P` at distinct edges each have an initial segment that is a
`z`-arm on `P'`, and these segments attach at distinct edges of `P'`. -/
def routeDouble : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P P' : Route G (routeW H a z) x y,
        ¬ SeesPath G z P.p P.n → ¬ SeesPath G z P'.p P'.n → IsElementary G P P' →
        ∀ (k k' : ℕ) (f : ℕ → V) (m : ℕ) (f' : ℕ → V) (m' : ℕ), k ≠ k' →
          IsArmAt G (routeW H a z) z P.p P.n k f m →
          IsArmAt G (routeW H a z) z P.p P.n k' f' m' →
            ∃ t ≤ m, ∃ t' ≤ m', ∃ l l', l ≠ l' ∧
              IsArmAt G (routeW H a z) z P'.p P'.n l f t ∧
              IsArmAt G (routeW H a z) z P'.p P'.n l' f' t'

/-- paper.tex 2746-2753: for an ordering with the properties of lem:route-naming, a neighbor `t`
of `z` in `W` and an `xy`-path `P`: no `xy`-path contains `t`; if `U ≠ ∅`, every vertex of `T`
is off `P` and has a neighbor on `P`; `T` is nonempty; `M` is connected and contains `t`. -/
def zoneFacts : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z → NamingProps G H a x y z →
      ∀ t ∈ routeW H a z, G.Adj z t → ∀ P : Route G (routeW H a z) x y,
        (∀ Q : Route G (routeW H a z) x y, ∀ i ≤ Q.n, Q.p i ≠ t) ∧
        ((zoneU G (routeW H a z) P.p P.n t).Nonempty →
          ∀ w ∈ zoneT G (routeW H a z) P.p P.n t,
            (∀ i ≤ P.n, w ≠ P.p i) ∧ SeesPath G w P.p P.n) ∧
        (zoneT G (routeW H a z) P.p P.n t).Nonempty ∧
        Joined G (zoneM G (routeW H a z) P.p P.n t) ∧
        t ∈ zoneM G (routeW H a z) P.p P.n t

/-- lem:route-boundary, paper.tex 2757-2760: with `U, T, M` defined from `t` and `P`, every
`xy`-path `Q` in `W` is disjoint from `M`, `U` is anticomplete to `Q`, and all vertices of `T`
have the same neighbors on `Q`: the two ends of one edge of `Q`. -/
def routeBoundary : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z → NamingProps G H a x y z →
      ∀ t ∈ routeW H a z, G.Adj z t → ∀ P Q : Route G (routeW H a z) x y,
        (∀ i ≤ Q.n, Q.p i ∉ zoneM G (routeW H a z) P.p P.n t) ∧
        (∀ u ∈ zoneU G (routeW H a z) P.p P.n t, ∀ i ≤ Q.n, ¬ G.Adj u (Q.p i)) ∧
        ∃ k < Q.n, ∀ w ∈ zoneT G (routeW H a z) P.p P.n t, ∀ i ≤ Q.n,
          G.Adj w (Q.p i) ↔ i = k ∨ i = k + 1

/-- lem:route-cut, paper.tex 2787-2789: for an ordering with the properties of lem:route-naming
and every neighbor `t` of `z` in `W`, some clique `S` of `W` separates the three pendant
vertices added at `x, y, t`. -/
def routeCut : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V),
    NamingHyp G H a → IsNeighborOrdering G H a x y z → NamingProps G H a x y z →
      ∀ t ∈ routeW H a z, G.Adj z t →
        ∃ S, S ⊆ routeW H a z ∧ IsComplete G S ∧
          PendantSeparated G (routeW H a z) S ![x, y, t]

/-- paper.tex 2842-2843: the equivalent form of the conclusion of lem:route-cut without pendant
vertices: each component of `W - S` contains at most one attachment index `c i` (no component
contains `c i` and `c j` for indices `i ≠ j`); when `c` is injective, as for the three
different vertices `x, y, t`, this says that each component contains at most one attachment
vertex, that is, at most one vertex of `{x, y, t} \ S`. -/
def routeCutComponents : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W S : Finset V) (c : Fin 3 → V),
      (PendantSeparated G W S c ↔
        ∀ C, Piece G (W \ S) C → ∀ i j : Fin 3, i ≠ j → c i ∈ C → c j ∉ C)

/-! ### Section 6.2 -/

/-- lem:centres, paper.tex 2896-2898 (restated 3171-3173): for every bramble in a hub-free
even-hole-free graph `G[J]` some set `Z` of at most 23 vertices has `N[Z]` hitting it. -/
def centres : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), HubFree G J → EvenHoleFreeOn G J →
      ∀ F : Finset V → Prop, Bramble G J F →
        ∃ Z, Z ⊆ J ∧ Z.card ≤ 23 ∧ Hits F (closedSetNbhdIn G J Z)

/-- lem:pyramid-separation, paper.tex 2917-2920: for a pyramid with apex `a` in a hub-free
even-hole-free graph, some base vertex `b` on a long constituent path is such that no component
of `J - (N[a] ∪ N[b])` meets two constituent paths. -/
def pyramidSeparation : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), HubFree G J → EvenHoleFreeOn G J →
      ∀ T : Pyramid G J a, ∃ l : Fin 3, 0 < (T.leg l).n ∧
        ∀ C, Piece G (J \ (closedNbhdIn G J a ∪ closedNbhdIn G J ((T.leg l).p (T.leg l).n))) C →
          ∀ i j : Fin 3, i ≠ j →
            ¬ ((∃ k ≤ (T.leg i).n, (T.leg i).p k ∈ C) ∧ (∃ k ≤ (T.leg j).n, (T.leg j).p k ∈ C))

/-- lem:five-terminals, paper.tex 2984-2987: `P`, `B` as in Sec. 6.2.2 in a hub-free
even-hole-free graph. Among five pairwise nonadjacent common neighbors with pairwise disjoint
subpaths there are `x, y, z` with `P(x), P(y), P(z)` in this order and a connected `B' ⊆ B`
containing a neighbor of `y` and exactly one neighbor of each of `x` and `z`. -/
def fiveTerminals : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V),
    HubFree G J → EvenHoleFreeOn G J → PathAndSet G J p n B →
      ∀ w : Fin 5 → V, Function.Injective w → (∀ i, w i ∈ commonNbrs G J p n B) →
        (∀ i j, ¬ G.Adj (w i) (w j)) →
        (∀ i j, i ≠ j → SubpathBefore G p n (w i) (w j) ∨ SubpathBefore G p n (w j) (w i)) →
          ∃ i j l : Fin 5, ∃ B', B' ⊆ B ∧ Joined G B' ∧
            SubpathBefore G p n (w i) (w j) ∧ SubpathBefore G p n (w j) (w l) ∧
            (∃ b ∈ B', G.Adj (w j) b) ∧
            (∃! b, b ∈ B' ∧ G.Adj (w i) b) ∧ (∃! b, b ∈ B' ∧ G.Adj (w l) b)

/-- lem:segment-separation, paper.tex 3066-3070: `P`, `B` as in Sec. 6.2.2, `I = p s … p t` a
segment. If no 16 closed neighborhoods cover the common neighbors with a neighbor in `I`, then
some `Y` of at most two vertices is such that for every component `C` of `J - N[Y]` the set
`N[C]` misses the prefix before `I` or the suffix after `I`. -/
def segmentSeparation : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V) (s t : ℕ),
    HubFree G J → EvenHoleFreeOn G J → PathAndSet G J p n B → s ≤ t → t ≤ n →
    (¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs G J p n B,
        (∃ i, s ≤ i ∧ i ≤ t ∧ G.Adj v (p i)) → v ∈ closedSetNbhdIn G J Z) →
      ∃ Y, Y ⊆ J ∧ Y.card ≤ 2 ∧
        ∀ C, Piece G (J \ closedSetNbhdIn G J Y) C →
          (∀ i < s, p i ∉ closedSetNbhdIn G J C) ∨
          (∀ i, t < i → i ≤ n → p i ∉ closedSetNbhdIn G J C)

/-- paper.tex 3162-3167: for a bramble and a set `X` that does not hit it, the members disjoint
from `X` lie in one component `β(X)` of `J - X`; and `β(X') ⊆ β(X)` if `X ⊆ X'` and `X'`
does not hit the bramble either. -/
def betaComponent : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (F : Finset V → Prop), Bramble G J F →
      (∀ X, ¬ Hits F X → ∃ C, IsBeta G J F X C ∧ ∀ C', IsBeta G J F X C' → C' = C) ∧
      ∀ X X' C C', X ⊆ X' → ¬ Hits F X' → IsBeta G J F X C → IsBeta G J F X' C' → C' ⊆ C

/-! ### Section 6.3 -/

/-- lem:localhit, paper.tex 3256-3259 (restated 3569-3572): for a nonempty bramble in `J - a`
all of whose members meet `N_J(a)` there are `W ⊆ J` and `Q ⊆ N_J(a)` with `W ∪ Q` hitting it,
`α(W) ≤ 29` and `α(Q) ≤ 2`. -/
def localhit : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), LocalHyp G J a →
      ∀ F : Finset V → Prop, Bramble G (J.erase a) F → (∃ M, F M) →
        (∀ M, F M → (M ∩ nbhdIn G J a).Nonempty) →
          ∃ W Q, W ⊆ J ∧ Q ⊆ nbhdIn G J a ∧ Hits F (W ∪ Q) ∧ alpha G W ≤ 29 ∧ alpha G Q ≤ 2

/-- lem:endpointcover, paper.tex 3286-3288: for `Y ⊆ J \ X` and `R ⊆ X × Y` with no five
pairwise nonconflicting members there are `U_X ⊆ X`, `U_Y ⊆ Y` with `α(U_X) ≤ 14`,
`α(U_Y) ≤ 15` covering every pair of `R` at one coordinate. -/
def endpointcover : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), LocalHyp G J a →
      ∀ (Y : Finset V) (R : Finset (V × V)), Y ⊆ J \ nbhdIn G J a →
        (∀ e ∈ R, e.1 ∈ nbhdIn G J a ∧ e.2 ∈ Y) → NoFiveNonconflicting G R →
          ∃ UX UY, UX ⊆ nbhdIn G J a ∧ UY ⊆ Y ∧ alpha G UX ≤ 14 ∧ alpha G UY ≤ 15 ∧
            ∀ e ∈ R, e.1 ∈ UX ∨ e.2 ∈ UY

/-- lem:atomintercept, paper.tex 3356-3358: if `A ⊆ D` induces an atom and `N_J(C) ∩ A` is a
clique for every component `C` of `J[D \ A]`, some `W ⊆ X ∪ A` with `α(W) ≤ 29` meets every
connected set of `J - a` that meets both `X` and `A`. -/
def atomintercept : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), LocalHyp G J a →
      ∀ A, A ⊆ outsideIn G J a → IsAtom G A →
        (∀ C, Piece G (outsideIn G J a \ A) C → IsComplete G (rim G J C ∩ A)) →
          ∃ W, W ⊆ nbhdIn G J a ∪ A ∧ alpha G W ≤ 29 ∧
            ∀ S, S ⊆ J.erase a → Joined G S → (S ∩ nbhdIn G J a).Nonempty →
              (S ∩ A).Nonempty → (S ∩ W).Nonempty

/-- paper.tex 3427-3437: in a tree decomposition of `G[H]` whose bags induce atoms and whose
adhesions are cliques, for every bag `A` the neighbors in `A` of each component of `H - A`
form a clique. -/
def bagNeighborsClique : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) {ι : Type} [Finite ι] (D : TreeDecomposition G H ι),
    H.Nonempty → (∀ s, IsAtom G (D.bag s)) →
    (∀ s t, D.tree.Adj s t → IsComplete G (D.bag s ∩ D.bag t)) →
      ∀ s C, Piece G (H \ D.bag s) C → IsComplete G (rim G H C ∩ D.bag s)

/-- lem:localsupport, paper.tex 3453-3456: for `Z ⊆ D` the graph `H_Z` is chordal; for a clique
`M` of `H_Z` with `α_J(M) ≥ 3` one component `C` of `J[D \ Z]` has every independent triple of
`J[M]` in its neighborhood, and for each triple it is the only such component. -/
def localsupport : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), LocalHyp G J a →
      ∀ Z, Z ⊆ outsideIn G J a →
        ChordalOn (supportGraph G J a Z) (nbhdIn G J a) ∧
        ∀ M, M ⊆ nbhdIn G J a → IsComplete (supportGraph G J a Z) M → 3 ≤ alpha G M →
          ∃ C, Piece G (outsideIn G J a \ Z) C ∧
            ∀ I, I ⊆ M → I.card = 3 → Independent G I →
              I ⊆ rim G J C ∧
              ∀ C', Piece G (outsideIn G J a \ Z) C' → I ⊆ rim G J C' → C' = C

/-- paper.tex 3511-3513: for `Z ⊆ D`, `Z ∈ 𝒵` iff for every `Q ⊆ X` with `α(Q) ≤ 2` some member of the
bramble is disjoint from `Z ∪ Q`; and `𝓕_Z` is nonempty for `Z ∈ 𝒵`. -/
def inZFamilyIff : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), LocalHyp G J a →
      ∀ F : Finset V → Prop, Bramble G (J.erase a) F → (∃ M, F M) →
        (∀ M, F M → (M ∩ nbhdIn G J a).Nonempty) →
          ∀ Z, Z ⊆ outsideIn G J a →
            (InZFamily G J a F Z ↔
              ∀ Q, Q ⊆ nbhdIn G J a → alpha G Q ≤ 2 → ∃ M, F M ∧ Disjoint M (Z ∪ Q)) ∧
            (InZFamily G J a F Z → ∃ P, traceFamily F (nbhdIn G J a) Z P)

/-- paper.tex 3534-3539 (in the proof of lem:localnesting): for `Z ⊆ D`, a connected set of
`J - a` disjoint from `Z` and meeting `X` has a trace on `X` that is connected in `H_Z`; and
`𝓕_Z` is a bramble in `H_Z`. -/
def traceBramble : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), LocalHyp G J a →
      ∀ F : Finset V → Prop, Bramble G (J.erase a) F → (∃ M, F M) →
        (∀ M, F M → (M ∩ nbhdIn G J a).Nonempty) →
          ∀ Z, Z ⊆ outsideIn G J a →
            (∀ S, S ⊆ J.erase a → Joined G S → Disjoint S Z → (S ∩ nbhdIn G J a).Nonempty →
              Joined (supportGraph G J a Z) (S ∩ nbhdIn G J a)) ∧
            Bramble (supportGraph G J a Z) (nbhdIn G J a) (traceFamily F (nbhdIn G J a) Z)

/-- lem:localnesting, paper.tex 3523-3525: one can choose for each `Z ∈ 𝒵` a component `C_Z` of
`J[D \ Z]` so that `C_Z ⊆ C_{Z'}` whenever `Z, Z' ∈ 𝒵` and `Z' ⊆ Z`. -/
def localnesting : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), LocalHyp G J a →
      ∀ F : Finset V → Prop, Bramble G (J.erase a) F → (∃ M, F M) →
        (∀ M, F M → (M ∩ nbhdIn G J a).Nonempty) →
          ∃ C : Finset V → Finset V,
            (∀ Z, InZFamily G J a F Z → Piece G (outsideIn G J a \ Z) (C Z)) ∧
            ∀ Z Z', InZFamily G J a F Z → InZFamily G J a F Z' → Z' ⊆ Z → C Z ⊆ C Z'

/-! ### Section 6.4 -/

/-- lem:globalhit as restated in Sec. 6.4, paper.tex 3614-3616 (Lemma 4.8, 1503-1505): in a
hub-free even-hole-free graph `G[J]` every bramble is hit by the union of at most `K` members
of `𝒞(J)`. -/
def globalHitRestated : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), HubFree G J → EvenHoleFreeOn G J →
      ∀ F : Finset V → Prop, Bramble G J F →
        ∃ T : Finset (Finset V), T ⊆ cliqueFamily G J ∧ T.card ≤ paperK ∧ Hits F (T.biUnion id)

end Statement

end

end EHFPaper
