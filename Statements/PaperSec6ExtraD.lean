import Statements.PaperSec6ExtraB

/-!
# Section 6.2: the pyramid of the three terminals, components, strong brambles

paper.tex 3058-3060 with the three vertices of lem:five-terminals and the pyramid that the proof
of lem:segment-separation builds from them (3092-3146); paper.tex 3164 (distinct components are
anticomplete); paper.tex 2902-2903 (strong brambles).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section ExtraDDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- paper.tex 2902: a strong bramble of `G[J]` (Choi et al.): a bramble whose members pairwise
intersect. -/
def IsStrongBramble (J : Finset V) (F : Finset V → Prop) : Prop :=
  Bramble G J F ∧ ∀ X, F X → ∀ Y, F Y → ¬ Disjoint X Y

end ExtraDDefs

namespace Statement

/-- paper.tex 3058-3060 (lem:five-terminals 2984-2987, construction 3092-3146): under the
hypotheses of lem:segment-separation there are five selected vertices `w` as in `fiveSelected`,
three of them `x = w ix`, `y = w iy`, `z = w iz` with the properties of lem:five-terminals for a
connected `B' ⊆ B`, and a pyramid built from them whose two outer constituent paths contain
vertices `p c` of the segment. Reading (3137-3146): the outer paths are those along `O_x` and
`O_z`, through `x` and `z`; `x` lies on the first and `z` on the second (`T.leg i` is the `i`-th
constituent path without the apex), both long, each before its base vertex; `y` is the apex or
lies on the third; every vertex of the pyramid is `x`, `y`, `z`, in `B'` or in the segment. -/
def segmentPyramidFromTerminals : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V) (s t : ℕ),
    HubFree G J → EvenHoleFreeOn G J → PathAndSet G J p n B → s ≤ t → t ≤ n →
    (¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs G J p n B,
        (∃ i, s ≤ i ∧ i ≤ t ∧ G.Adj v (p i)) → v ∈ closedSetNbhdIn G J Z) →
      ∃ w : Fin 5 → V, Function.Injective w ∧
        (∀ i, w i ∈ commonNbrs G J p n B ∧ ∃ k, s ≤ k ∧ k ≤ t ∧ G.Adj (w i) (p k)) ∧
        (∀ i j, ¬ G.Adj (w i) (w j)) ∧
        (∀ i j, i < j → ∀ k ≤ n, ∀ l ≤ n, G.Adj (w i) (p k) → G.Adj (w j) (p l) → k + 1 < l) ∧
        ∃ (ix iy iz : Fin 5) (B' : Finset V), ix < iy ∧ iy < iz ∧
          SubpathBefore G p n (w ix) (w iy) ∧ SubpathBefore G p n (w iy) (w iz) ∧
          B' ⊆ B ∧ Joined G B' ∧ (∃ b ∈ B', G.Adj (w iy) b) ∧
          (∃! b, b ∈ B' ∧ G.Adj (w ix) b) ∧ (∃! b, b ∈ B' ∧ G.Adj (w iz) b) ∧
          ∃ (a : V) (T : Pyramid G J a), 0 < (T.leg 0).n ∧ 0 < (T.leg 1).n ∧
            (∃ k < (T.leg 0).n, (T.leg 0).p k = w ix) ∧
            (∃ k < (T.leg 1).n, (T.leg 1).p k = w iz) ∧
            (w iy = a ∨ ∃ k ≤ (T.leg 2).n, (T.leg 2).p k = w iy) ∧
            (∃ c, s ≤ c ∧ c ≤ t ∧ ∃ k < (T.leg 0).n, (T.leg 0).p k = p c) ∧
            (∃ c, s ≤ c ∧ c ≤ t ∧ ∃ k < (T.leg 1).n, (T.leg 1).p k = p c) ∧
            ∀ v, (v = a ∨ ∃ e : Fin 3, ∃ k ≤ (T.leg e).n, (T.leg e).p k = v) →
              v = w ix ∨ v = w iy ∨ v = w iz ∨ v ∈ B' ∨ ∃ c, s ≤ c ∧ c ≤ t ∧ p c = v

/-- paper.tex 3164 (also 1168): two distinct components of `G[X]` are disjoint and no edge
joins them (anticomplete in the sense of 582). -/
def componentsAnticomplete : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X C D : Finset V), IsComponent G X C → IsComponent G X D → C ≠ D →
      Disjoint C D ∧ AnticompleteTo G C D

/-- paper.tex 2902-2903: a strong bramble is a bramble, and the strong brambles of `G[J]` are
exactly the families of connected subsets of `J` that pairwise intersect; in a bramble two
disjoint members may touch by an edge: for an edge `uv` of `G[J]` the family `{{u}, {v}}` is
such a bramble and is not strong, and such a bramble exists (complete graph on two vertices). -/
def strongBrambleFacts : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (J : Finset V) (F : Finset V → Prop),
      (IsStrongBramble G J F → Bramble G J F) ∧
      (IsStrongBramble G J F ↔
        (∀ X, F X → X ⊆ J ∧ Joined G X) ∧ ∀ X, F X → ∀ Y, F Y → ¬ Disjoint X Y)) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (J : Finset V) (u v : V), u ∈ J → v ∈ J → G.Adj u v →
      Bramble G J (fun X => X = {u} ∨ X = {v}) ∧ Disjoint ({u} : Finset V) {v} ∧
        ¬ IsStrongBramble G J (fun X => X = {u} ∨ X = {v})) ∧
  ∃ F : Finset (Fin 2) → Prop, Bramble (⊤ : SimpleGraph (Fin 2)) Finset.univ F ∧
    (∃ X Y, F X ∧ F Y ∧ Disjoint X Y ∧ ∃ x ∈ X, ∃ y ∈ Y, (⊤ : SimpleGraph (Fin 2)).Adj x y) ∧
    ¬ IsStrongBramble (⊤ : SimpleGraph (Fin 2)) Finset.univ F

end Statement

namespace ExtraD

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem pairedSymm {J : Finset V} {a : V} {X Y : Leg G J a} (xy : Paired G X Y) :
    Paired G Y X := by
  intro j hj i hi
  obtain ⟨ne, edges⟩ := xy i hi j hj
  exact ⟨Ne.symm ne, (G.adj_comm _ _).trans (edges.trans and_comm)⟩

/-- For `a ∈ J`, three pairwise disjoint legs at `a` whose bases are pairwise adjacent, with no
other edge between two of the legs and with the first two legs of positive length, form a
pyramid with these legs in order (as `marked_of_legs`, OrderedGoal 8061). -/
theorem d4_assemble {J : Finset V} {a : V} (ha : a ∈ J) (X Y Z : Leg G J a) (lx : 0 < X.n)
    (ly : 0 < Y.n) (xy : Paired G X Y) (xz : Paired G X Z) (yz : Paired G Y Z) :
    ∃ T : Pyramid G J a, T.leg 0 = X ∧ T.leg 1 = Y ∧ T.leg 2 = Z := by
  let leg (i : Fin 3) : Leg G J a := if i = 0 then X else if i = 1 then Y else Z
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have paired : ∀ i j, i ≠ j → Paired G (leg i) (leg j) := by
    intro i j ne
    rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl
    · exact False.elim (ne rfl)
    · exact xy
    · exact xz
    · exact pairedSymm G xy
    · exact False.elim (ne rfl)
    · exact yz
    · exact pairedSymm G xz
    · exact pairedSymm G yz
    · exact False.elim (ne rfl)
  have long : ∀ i j, i ≠ j → 0 < (leg i).n ∨ 0 < (leg j).n := by
    intro i j ne
    rcases cases3 i with rfl | rfl | rfl
    · exact Or.inl lx
    · exact Or.inl ly
    · rcases cases3 j with rfl | rfl | rfl
      · exact Or.inr lx
      · exact Or.inr ly
      · exact False.elim (ne rfl)
  exact ⟨⟨ha, leg, paired, long⟩, rfl, rfl, rfl⟩

/-- A vertex of a leg other than its base vertex comes strictly before the base. -/
theorem d4_beforeBase {J : Finset V} {c : V} {X : Leg G J c} {R : V → Prop} {u : V}
    (hv : HasVertices G X R) (hu : R u) (ne : u ≠ X.p X.n) : ∃ k < X.n, X.p k = u := by
  obtain ⟨k, hk, e⟩ := (hv u).mp hu
  refine ⟨k, lt_of_le_of_ne hk ?_, e⟩
  intro eq
  rw [eq] at e
  exact ne e.symm

/-- `oriented_shape` (OrderedGoal 8136) with the vertex sets of the three legs. -/
theorem d4_oriented {J C D : Finset V} {a b : V} {P : LinkPath G a b C}
    {Q : LinkPath G a b D} {f : ℕ → V} {m l r i j : ℕ} (h : RimBridge G J P Q f m l r i j)
    (adj : r = l+1) (span : i = j ∨ i+2 ≤ j) (longF : i ≠ j → 0 < m) :
    ∃ T : Pyramid G J (bridgeApex G Q f m i j), 0 < (T.leg 0).n ∧ 0 < (T.leg 1).n ∧
      (T.leg 0).p (T.leg 0).n = P.p l ∧ (T.leg 1).p (T.leg 1).n = P.p r ∧
      HasVertices G (T.leg 0) (LeftVertices G P Q l i j) ∧
      HasVertices G (T.leg 1) (RightVertices G P Q r i j) ∧
      HasVertices G (T.leg 2) (CentralVertices f m i j) := by
  obtain ⟨X, Y, lx, ly, ex, ey, sx, sy⟩ := outer_legs G h adj span longF
  obtain ⟨host, Z, ez, sz⟩ := central_leg G h longF
  obtain ⟨xy, xz, yz⟩ := bridge_crossing G h adj span longF
  obtain ⟨T, t0, t1, t2⟩ := d4_assemble G host X Y Z lx ly
    (paired_of_sets G sx sy ex ey xy) (paired_of_sets G sx sz ex ez xz)
    (paired_of_sets G sy sz ey ez yz)
  refine ⟨T, ?_⟩
  rw [t0, t1, t2]
  exact ⟨lx, ly, ex, ey, sx, sy, sz⟩

/-- `bridge_shape` (OrderedGoal 8161) with the positions of the ends `x`, `z` of the two links,
of the second and second-to-last vertex of `P`, and of `f 0`, and the vertices used. -/
theorem d4_bridge {J C D : Finset V} {x z : V} {P : LinkPath G x z C} {Q : LinkPath G x z D}
    {f : ℕ → V} {m l r i j : ℕ} (h : RimBridge G J P Q f m l r i j) (front : 3 ≤ l)
    (back : r+3 ≤ P.n) (types : BridgeType m l r i j) :
    ∃ (c : V) (T : Pyramid G J c), 0 < (T.leg 0).n ∧ 0 < (T.leg 1).n ∧
      (∃ k < (T.leg 0).n, (T.leg 0).p k = x) ∧ (∃ k < (T.leg 0).n, (T.leg 0).p k = P.p 1) ∧
      (∃ k < (T.leg 1).n, (T.leg 1).p k = z) ∧
      (∃ k < (T.leg 1).n, (T.leg 1).p k = P.p (P.n-1)) ∧
      (f 0 = c ∨ ∃ k ≤ (T.leg 2).n, (T.leg 2).p k = f 0) ∧
      ∀ q, (q = c ∨ ∃ e : Fin 3, ∃ k ≤ (T.leg e).n, (T.leg e).p k = q) →
        (∃ k ≤ P.n, P.p k = q) ∨ (∃ k ≤ Q.n, Q.p k = q) ∨ ∃ k ≤ m, f k = q := by
  obtain ⟨casesOf, short⟩ := types
  have lr := h.sideP.ends.ord
  have ij := h.sideQ.ends.ord
  have ip := h.sideQ.left
  have jn := h.sideQ.right
  have rn := h.sideP.right
  have cases3 : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2 := by decide
  rcases casesOf with ⟨adj, even⟩ | ⟨adj, even⟩
  · have longF : i ≠ j → 0 < m := by
      intro ne
      by_contra zero
      have := short (by omega)
      omega
    obtain ⟨T, l0, l1, b0, b1, s0, s1, s2⟩ := d4_oriented G h adj (by omega) longF
    refine ⟨_, T, l0, l1,
      d4_beforeBase G s0 (Or.inr ⟨0, Nat.zero_le _, by omega, Q.first⟩)
        (fun e => (P.pair 0 l (by omega) (by omega)).1 (P.first.trans (e.trans b0))),
      d4_beforeBase G s0 (Or.inl ⟨1, by omega, by omega, rfl⟩)
        (fun e => (P.pair 1 l (by omega) (by omega)).1 (e.trans b0)),
      d4_beforeBase G s1 (Or.inr ⟨Q.n, by omega, by omega, le_rfl, Q.last⟩)
        (fun e => (P.pair r P.n (by omega) le_rfl).1 ((e.trans b1).symm.trans P.last.symm)),
      d4_beforeBase G s1 (Or.inl ⟨P.n-1, by omega, by omega, rfl⟩)
        (fun e => (P.pair r (P.n-1) (by omega) (by omega)).1 (e.trans b1).symm),
      Or.inr ((s2 (f 0)).mp ⟨0, Nat.zero_le _,
        if same : i = j then Or.inl same else Or.inr (longF same), rfl⟩), ?_⟩
    rintro q (rfl | ⟨e, hq⟩)
    · by_cases same : i = j
      · rw [bridgeApex, if_pos same]
        exact Or.inr (Or.inl ⟨i, by omega, rfl⟩)
      · rw [bridgeApex, if_neg same]
        exact Or.inr (Or.inr ⟨m, le_rfl, rfl⟩)
    · rcases cases3 e with rfl | rfl | rfl
      · rcases (s0 q).mpr hq with ⟨k, _, kl, rfl⟩ | ⟨k, ki, _, rfl⟩
        · exact Or.inl ⟨k, by omega, rfl⟩
        · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
      · rcases (s1 q).mpr hq with ⟨k, _, kn, rfl⟩ | ⟨k, _, _, kn, rfl⟩
        · exact Or.inl ⟨k, by omega, rfl⟩
        · exact Or.inr (Or.inl ⟨k, kn, rfl⟩)
      · obtain ⟨k, km, _, rfl⟩ := (s2 q).mpr hq
        exact Or.inr (Or.inr ⟨k, km, rfl⟩)
  · have longF : l ≠ r → 0 < m := by
      intro ne
      by_contra zero
      have := short (by omega)
      omega
    obtain ⟨T, l0, l1, b0, b1, s0, s1, s2⟩ :=
      d4_oriented G (flip_bridge G h) adj (by omega) longF
    refine ⟨_, T, l0, l1,
      d4_beforeBase G s0 (Or.inr ⟨0, Nat.zero_le _, by omega, P.first⟩)
        (fun e => (Q.pair 0 i ip (by omega)).1 (Q.first.trans (e.trans b0))),
      d4_beforeBase G s0 (Or.inr ⟨1, by omega, by omega, rfl⟩)
        (fun e => (h.apart _ (P.inside 1 (by omega) (by omega)) _
          (Q.inside i ip (by omega))).1 (e.trans b0)),
      d4_beforeBase G s1 (Or.inr ⟨P.n, by omega, by omega, le_rfl, P.last⟩)
        (fun e => (Q.pair j Q.n jn le_rfl).1 ((e.trans b1).symm.trans Q.last.symm)),
      d4_beforeBase G s1 (Or.inr ⟨P.n-1, by omega, by omega, by omega, rfl⟩)
        (fun e => (h.apart _ (P.inside (P.n-1) (by omega) (by omega)) _
          (Q.inside j (by omega) jn)).1 (e.trans b1)), ?_, ?_⟩
    · by_cases same : l = r
      · exact Or.inr ((s2 (f 0)).mp ⟨m, le_rfl, Or.inl same, congrArg f (Nat.sub_self m)⟩)
      · left
        rw [bridgeApex, if_neg same]
        exact (congrArg f (Nat.sub_self m)).symm
    · rintro q (rfl | ⟨e, hq⟩)
      · by_cases same : l = r
        · rw [bridgeApex, if_pos same]
          exact Or.inl ⟨l, by omega, rfl⟩
        · rw [bridgeApex, if_neg same]
          exact Or.inr (Or.inr ⟨m - m, by omega, rfl⟩)
      · rcases cases3 e with rfl | rfl | rfl
        · rcases (s0 q).mpr hq with ⟨k, _, ki, rfl⟩ | ⟨k, kl, _, rfl⟩
          · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
          · exact Or.inl ⟨k, by omega, rfl⟩
        · rcases (s1 q).mpr hq with ⟨k, _, kn, rfl⟩ | ⟨k, _, _, kn, rfl⟩
          · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
          · exact Or.inl ⟨k, kn, rfl⟩
        · obtain ⟨k, km, _, rfl⟩ := (s2 q).mpr hq
          exact Or.inr (Or.inr ⟨m - k, by omega, rfl⟩)

/-- paper.tex 3092-3146 for an even-hole-free graph: the pyramid built from three terminals
`x, y, z` and a connected `C ⊆ B` as in lem:five-terminals (the proof of `x_pyr`,
PaperSec6ExtraB, with `C` in place of `B` and the positions kept). -/
theorem d4_triple (ehf : EvenHoleFree G) {J B C : Finset V} {p : ℕ → V} {n s t : ℕ}
    {x y z : V} (free : HubFree G J) (tn : t ≤ n) (path : OnPath G J p (n+1))
    (off : B ⊆ offPath G J p (n+1)) (tx : Terminal G J B p (n+1) x)
    (ty : Terminal G J B p (n+1) y) (tz : Terminal G J B p (n+1) z)
    (xs : SeesInterval G p x s (t+1)) (zs : SeesInterval G p z s (t+1))
    (xy : Spaced G p (n+1) x y) (yz : Spaced G p (n+1) y z) (xz : Spaced G p (n+1) x z)
    (cb : C ⊆ B) (conn : Joined G C) (ux : UniqueOn G C x) (touch : ∃ b ∈ C, G.Adj y b)
    (uz : UniqueOn G C z) :
    ∃ (a : V) (T : Pyramid G J a), 0 < (T.leg 0).n ∧ 0 < (T.leg 1).n ∧
      (∃ k < (T.leg 0).n, (T.leg 0).p k = x) ∧ (∃ k < (T.leg 1).n, (T.leg 1).p k = z) ∧
      (y = a ∨ ∃ k ≤ (T.leg 2).n, (T.leg 2).p k = y) ∧
      (∃ c, s ≤ c ∧ c ≤ t ∧ ∃ k < (T.leg 0).n, (T.leg 0).p k = p c) ∧
      (∃ c, s ≤ c ∧ c ≤ t ∧ ∃ k < (T.leg 1).n, (T.leg 1).p k = p c) ∧
      ∀ q, (q = a ∨ ∃ e : Fin 3, ∃ k ≤ (T.leg e).n, (T.leg e).p k = q) →
        q = x ∨ q = y ∨ q = z ∨ q ∈ C ∨ ∃ c, s ≤ c ∧ c ≤ t ∧ p c = q := by
  have offC : C ⊆ offPath G J p (n+1) := cb.trans off
  have tC (q : V) (tq : Terminal G J B p (n+1) q) (adj : ∃ b ∈ C, G.Adj b q) :
      Terminal G J C p (n+1) q :=
    ⟨tq.1, fun hq => tq.2.1 (cb hq), tq.2.2.1, adj, tq.2.2.2.2⟩
  have tx' : Terminal G J C p (n+1) x := by
    obtain ⟨b, hb, e, _⟩ := ux
    exact tC x tx ⟨b, hb, e.symm⟩
  have ty' : Terminal G J C p (n+1) y := by
    obtain ⟨b, hb, e⟩ := touch
    exact tC y ty ⟨b, hb, e.symm⟩
  have tz' : Terminal G J C p (n+1) z := by
    obtain ⟨b, hb, e, _⟩ := uz
    exact tC z tz ⟨b, hb, e.symm⟩
  obtain ⟨xa, u, ex⟩ := terminal_ends G tx
  obtain ⟨v, zb, ez⟩ := terminal_ends G tz
  have vn := lt_of_le_of_lt ez.ord ez.bound
  have uv := ends_gap G (before_of_spaced G xz) ex ez
  obtain ⟨i₀, si, it, ix⟩ := xs
  obtain ⟨j₀, _, jt, jz⟩ := zs
  have su : s ≤ u := si.trans (ex.limits i₀ (by omega) ix.symm).2
  have vt : v < t + 1 := lt_of_le_of_lt (ez.limits j₀ (by omega) jz.symm).1 jt
  obtain ⟨D, Q, f, m, i, j, dc, hostQ, bridge, fy, tail, sideQ⟩ :=
    return_side G tx' ty' tz' offC xy yz xz ⟨C, Finset.Subset.refl C, conn, ux, touch, uz⟩
  have strictlyInside (h : ℕ) (hm : h ≤ m) (k : ℕ) (hk : k ≤ Q.n)
      (edge : G.Adj (Q.p k) (f h)) : 0 < k ∧ k < Q.n := by
    have adj := edge.symm
    rw [sideQ.clean h hm k hk adj] at adj
    obtain ⟨lo, hi⟩ := sideQ.ends.limits k (by omega) adj
    exact ⟨lt_of_lt_of_le sideQ.left lo, lt_of_le_of_lt hi sideQ.right⟩
  have missX : ∀ h ≤ m, ¬ G.Adj x (f h) := by
    intro h hm edge
    rw [← Q.first] at edge
    exact (Nat.lt_irrefl 0) (strictlyInside h hm 0 (Nat.zero_le _) edge).1
  have missZ : ∀ h ≤ m, ¬ G.Adj z (f h) := by
    intro h hm edge
    rw [← Q.last] at edge
    exact (Nat.lt_irrefl _) (strictlyInside h hm Q.n le_rfl edge).2
  obtain ⟨P, l, r, hostP, first, last, gapL, gapR, sideP⟩ :=
    first_side G path offC tx' ty' tz' xy yz xz ex ez fy tail missX missZ
  have apart : Far G (pathPortion p u (v+1)) D := by
    intro c hc d hd
    obtain ⟨k, _, kv, rfl⟩ := mem_pathPortion.mp hc
    obtain ⟨ne, miss⟩ := ((mem_offPath G).mp (offC (dc hd))).2 k (by omega)
    exact ⟨Ne.symm ne, miss⟩
  have hb : RimBridge G J P Q f m l r i j := ⟨apart, hostP, hostQ, bridge, sideP, sideQ⟩
  obtain ⟨c, T, l0, l1, hx, hu, hz, hv, hy, verts⟩ :=
    d4_bridge G hb gapL gapR (bridge_type G ehf hb (noSplitTriple_of_hubFree free))
  obtain ⟨k₁, hk₁, e₁⟩ := hu
  obtain ⟨k₂, hk₂, e₂⟩ := hv
  refine ⟨c, T, l0, l1, hx, hz, ?_, ⟨u, su, by omega, k₁, hk₁, e₁.trans first⟩,
    ⟨v, by omega, by omega, k₂, hk₂, e₂.trans last⟩, ?_⟩
  · rw [← fy]
    exact hy
  · intro q hq
    rcases verts q hq with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · by_cases k0 : k = 0
      · subst k0
        exact Or.inl P.first
      by_cases kn : k = P.n
      · subst kn
        exact Or.inr (Or.inr (Or.inl P.last))
      obtain ⟨c', lo, hi, e⟩ := mem_pathPortion.mp (P.inside k (by omega) (by omega))
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c', by omega, by omega, e.symm⟩)))
    · by_cases k0 : k = 0
      · subst k0
        exact Or.inl Q.first
      by_cases kn : k = Q.n
      · subst kn
        exact Or.inr (Or.inr (Or.inl Q.last))
      exact Or.inr (Or.inr (Or.inr (Or.inl (dc (Q.inside k (by omega) (by omega))))))
    · by_cases k0 : k = 0
      · subst k0
        exact Or.inr (Or.inl fy)
      exact Or.inr (Or.inr (Or.inr (Or.inl (tail k (by omega) hk))))

/-- For an edge `uv` of `G[J]` the family `{{u}, {v}}` is a bramble with two disjoint members
that is not strong. -/
theorem d4_pair {J : Finset V} {u v : V} (hu : u ∈ J) (hv : v ∈ J) (uv : G.Adj u v) :
    Bramble G J (fun X => X = {u} ∨ X = {v}) ∧ Disjoint ({u} : Finset V) {v} ∧
      ¬ IsStrongBramble G J (fun X => X = {u} ∨ X = {v}) := by
  have dis : Disjoint ({u} : Finset V) {v} := Finset.disjoint_singleton.mpr uv.ne
  have br : Bramble G J (fun X => X = {u} ∨ X = {v}) := by
    refine ⟨?_, ?_⟩
    · rintro X (rfl | rfl)
      · exact ⟨Finset.singleton_subset_iff.mpr hu, joined_singleton G u⟩
      · exact ⟨Finset.singleton_subset_iff.mpr hv, joined_singleton G v⟩
    · rintro X (rfl | rfl) Y (rfl | rfl) d anti
      · exact Finset.disjoint_singleton.mp d rfl
      · exact anti u (Finset.mem_singleton_self u) v (Finset.mem_singleton_self v) uv
      · exact anti v (Finset.mem_singleton_self v) u (Finset.mem_singleton_self u) uv.symm
      · exact Finset.disjoint_singleton.mp d rfl
  refine ⟨br, dis, ?_⟩
  rintro ⟨_, inter⟩
  exact inter {u} (Or.inl rfl) {v} (Or.inr rfl) dis

end Bridge

end ExtraD

/-- paper.tex 3058-3060. -/
theorem segmentPyramidFromTerminals_holds : Statement.segmentPyramidFromTerminals := by
  intro V _ _ G _ J p n B s t hub free ps st tn nocover
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have ps' : PathAndSet (restrictTo G J) J p n B := t1_pathAndSet ag.symm ps
  have eC : commonNbrs (restrictTo G J) J p n B = commonNbrs G J p n B := t1_commonNbrs ag ps'
  have pj : ∀ i ≤ n, p i ∈ J := fun i hi => ps.1.1 i (Nat.lt_succ_of_le hi)
  have nocover' : ¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs (restrictTo G J) J p n B,
      (∃ i, s ≤ i ∧ i ≤ t ∧ (restrictTo G J).Adj v (p i)) →
        v ∈ closedSetNbhdIn (restrictTo G J) J Z := by
    rintro ⟨Z, zj, zc, cov⟩
    refine nocover ⟨Z, zj, zc, ?_⟩
    rintro v hv ⟨i, si, it, e⟩
    have hv' : v ∈ commonNbrs (restrictTo G J) J p n B := by
      rw [eC]
      exact hv
    have vj : v ∈ J := t1_commonNbrs_sub G hv
    have inN := cov v hv' ⟨i, si, it, (ag v vj _ (pj i (le_trans it tn))).mpr e⟩
    rw [agree_closedSetNbhdIn ag (Finset.Subset.refl J) zj] at inN
    exact inN
  have ehf := evenHoleFree_restrictTo free
  have off := p1_off ps'
  have noCover := x_noCover (restrictTo G J) nocover'
  obtain ⟨path, bj, conn, _⟩ := ps'
  obtain ⟨w, term, gap⟩ := five_terminals (restrictTo G J) ehf path conn off noCover
  obtain ⟨i₁, i₂, i₃, h12, h23, h3, C, cb, cconn, ux, touch, uz⟩ :=
    triple_of_five (restrictTo G J) ehf path conn off (w := w) (fun a h => (term a h).1)
      (fun a b ab hb => before_of_spaced (restrictTo G J) (gap a b ab hb))
  obtain ⟨a, T, l0, l1, hx, hz, hy, hu, hv, verts⟩ :=
    ExtraD.d4_triple (restrictTo G J) ehf (agree_hubFree ag.symm hub) tn path off
      (term i₁ (by omega)).1 (term i₂ (by omega)).1 (term i₃ h3).1 (term i₁ (by omega)).2
      (term i₃ h3).2 (gap i₁ i₂ h12 (by omega)) (gap i₂ i₃ h23 h3) (gap i₁ i₃ (by omega) h3)
      cb cconn ux touch uz
  have wj (i : ℕ) (hi : i < 5) : w i ∈ J := (term i hi).1.1
  have cj : C ⊆ J := cb.trans bj
  have adjW (i : ℕ) (hi : i < 5) (k : ℕ) (hk : k ≤ n) :
      (restrictTo G J).Adj (p k) (w i) ↔ G.Adj (w i) (p k) :=
    (ag _ (pj k hk) _ (wj i hi)).trans (G.adj_comm _ _)
  have spacedG (i j : ℕ) (ij : i < j) (hj : j < 5) (k : ℕ) (hk : k ≤ n) (l : ℕ) (hl : l ≤ n)
      (e1 : G.Adj (w i) (p k)) (e2 : G.Adj (w j) (p l)) : k + 1 < l :=
    (gap i j ij hj).2.2 k l (by omega) (by omega) ((adjW i (by omega) k hk).mpr e1)
      ((adjW j hj l hl).mpr e2)
  have uniq (i : ℕ) (hi : i < 5) (h : UniqueOn (restrictTo G J) C (w i)) :
      ∃! b, b ∈ C ∧ G.Adj (w i) b := by
    obtain ⟨b, hb, e, only⟩ := h
    exact ⟨b, ⟨hb, (ag _ (wj i hi) _ (cj hb)).mp e⟩,
      fun b' hb' => only b' hb'.1 ((ag _ (wj i hi) _ (cj hb'.1)).mpr hb'.2)⟩
  refine ⟨fun i => w i.val, ?_, ?_, ?_, ?_, ⟨i₁, by omega⟩, ⟨i₂, by omega⟩, ⟨i₃, h3⟩, C,
    Fin.mk_lt_mk.mpr h12, Fin.mk_lt_mk.mpr h23, ?_, ?_, cb, agree_joined (ag.mono cj) cconn,
    ?_, uniq i₁ (by omega) ux, uniq i₃ h3 uz, a, t1_pyramid ag T, l0, l1, hx, hz, hy, hu, hv,
    verts⟩
  · intro i j e
    by_contra ne
    have vne : i.val ≠ j.val := fun h => ne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne vne with h | h
    · exact (gap i.val j.val h j.isLt).1 e
    · exact (gap j.val i.val h i.isLt).1 e.symm
  · intro i
    obtain ⟨tv, k, sk, kt, kadj⟩ := term i.val i.isLt
    have hc : w i.val ∈ commonNbrs G J p n B := by
      rw [← eC]
      exact x_common (restrictTo G J) tv
    exact ⟨hc, k, sk, by omega, (adjW i.val i.isLt k (by omega)).mp kadj⟩
  · intro i j
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact fun e => (gap i.val j.val h j.isLt).2.1 ((ag _ (wj _ i.isLt) _ (wj _ j.isLt)).mpr e)
    · have e : i = j := Fin.ext h
      rw [e]
      exact fun adj => adj.ne rfl
    · exact fun e => (gap j.val i.val h i.isLt).2.1
        ((ag _ (wj _ j.isLt) _ (wj _ i.isLt)).mpr e.symm)
  · intro i j ij k hk l hl e1 e2
    exact spacedG i.val j.val ij j.isLt k hk l hl e1 e2
  · intro k hk l hl e1 e2
    have := spacedG i₁ i₂ h12 (by omega) k hk l hl e1 e2
    omega
  · intro k hk l hl e1 e2
    have := spacedG i₂ i₃ h23 h3 k hk l hl e1 e2
    omega
  · obtain ⟨b, hb, e⟩ := touch
    exact ⟨b, hb, (ag _ (wj i₂ (by omega)) _ (cj hb)).mp e⟩

/-- paper.tex 3164. -/
theorem componentsAnticomplete_holds : Statement.componentsAnticomplete := by
  intro V _ _ G _ X C D hC hD ne
  have far := pieces_far hC hD ne
  exact ⟨Finset.disjoint_left.mpr fun c hc hd => (far c hc c hd).1 rfl,
    fun c hc d hd => (far c hc d hd).2⟩

/-- paper.tex 2902-2903. -/
theorem strongBrambleFacts_holds : Statement.strongBrambleFacts := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ G _ J F
    exact ⟨fun h => h.1, fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, fun X hX Y hY d _ => h.2 X hX Y hY d⟩, h.2⟩⟩
  · intro V _ _ G _ J u v hu hv uv
    exact ExtraD.d4_pair G hu hv uv
  · obtain ⟨br, dis, ns⟩ := ExtraD.d4_pair (⊤ : SimpleGraph (Fin 2))
      (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
      ((SimpleGraph.top_adj (0 : Fin 2) 1).mpr (by decide))
    exact ⟨_, br, ⟨{0}, {1}, Or.inl rfl, Or.inr rfl, dis, 0, Finset.mem_singleton_self 0, 1,
      Finset.mem_singleton_self 1, (SimpleGraph.top_adj (0 : Fin 2) 1).mpr (by decide)⟩, ns⟩

end EHFPaper
