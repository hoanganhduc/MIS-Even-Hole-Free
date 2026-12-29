import Statements.PaperSec6

/-! The Section 6 statements of `PaperSec6` with the additional hypothesis `EvenHoleFree G` that
the whole graph is even-hole-free: each definition `Global.s` is `Statement.s` with this
hypothesis added. -/

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Global

/-- `Statement.routes` with `EvenHoleFree G` added. -/
def routes : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V) (A : Finset V), EHFInterfaces.EvenHoleFree G →
    HubFree G J → EvenHoleFreeOn G J → a ∈ J → A ⊆ outsideIn G J a → IsAtom G A →
      ¬ ∃ (s e : Fin 3 → V) (R : (i : Fin 3) → Route G J (s i) (e i)),
        (∀ i, IsSetPath G (nbhdIn G J a) A (R i)) ∧
        ∀ i j, i ≠ j → ∀ k ≤ (R i).n, ∀ l ≤ (R j).n,
          (R i).p k ≠ (R j).p l ∧ ¬ G.Adj ((R i).p k) ((R j).p l)

/-- `Statement.routesRemark` with `EvenHoleFree G` added. -/
def routesRemark : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V) (A : Finset V), EHFInterfaces.EvenHoleFree G →
    a ∈ J → A ⊆ outsideIn G J a → IsAtom G A →
      ∀ (s e : V) (R : Route G J s e), IsSetPath G (nbhdIn G J a) A R →
        (∀ i ≤ R.n, R.p i ≠ a) ∧
        ∃ C, Piece G (outsideIn G J a) C ∧ A ⊆ C ∧ ∀ i, 1 ≤ i → i ≤ R.n → R.p i ∈ C

/-- `Statement.namingWConnected` with `EvenHoleFree G` added. -/
def namingWConnected : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z → Joined G (routeW H a z)

/-- `Statement.routeNaming` with `EvenHoleFree G` added. -/
def routeNaming : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → ∃ x y z, IsNeighborOrdering G H a x y z ∧ NamingProps G H a x y z

/-- `Statement.threeOnHole` with `EvenHoleFree G` added. -/
def threeOnHole : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (c : V), EHFInterfaces.EvenHoleFree G →
    HubFree G J → EvenHoleFreeOn G J → IsWheel G J p n c →
      (rimNeighbors G p n c).card = 3 ∧ ∃ i < n, G.Adj c (p i) ∧ G.Adj c (p ((i + 1) % n))

/-- `Statement.pathHole` with `EvenHoleFree G` added. -/
def pathHole : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P : Route G (routeW H a z) x y,
        IsHole G H (fun i => if i = 0 then a else P.p (i - 1)) (P.n + 2) ∧ Odd P.n

/-- `Statement.pathNeighbors` with `EvenHoleFree G` added. -/
def pathNeighbors : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P : Route G (routeW H a z) x y, SeesPath G z P.p P.n →
        ∃ c, 0 < c ∧ c + 1 < P.n ∧ ∀ i ≤ P.n, G.Adj z (P.p i) ↔ i = c ∨ i = c + 1

/-- `Statement.elementaryReverse` with `EvenHoleFree G` added. -/
def elementaryReverse : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (x y : V) (P P' : Route G W x y), EHFInterfaces.EvenHoleFree G →
    IsElementary G P P' → IsElementary G P' P

/-- `Statement.routeChanges` with `EvenHoleFree G` added. -/
def routeChanges : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P Q : Route G (routeW H a z) x y, ElementaryReach G P Q

/-- `Statement.routeLost` with `EvenHoleFree G` added. -/
def routeLost : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ (P P' : Route G (routeW H a z) x y) (s h m : ℕ), ElementaryFront G P P' s h m →
        ∀ (g : ℕ → V) (d i : ℕ), 1 ≤ d → OnPath G H g (d + 1) → g 0 = a → g 1 = z →
          (∀ j ≤ d, g j ∉ pathVertices P.p P.n ∪ pathVertices P'.p P'.n) →
          1 ≤ i → i + 1 < h →
          (∀ j ≤ d, ∀ u ∈ pathVertices P.p P.n ∪ pathVertices P'.p P'.n,
            G.Adj (g j) u ↔
              (j = 0 ∧ (u = x ∨ u = y)) ∨ (j = d ∧ (u = P.p (s + i) ∨ u = P.p (s + i + 1)))) →
            P.p (s + h) = y ∧ DoubleOrdering G H a x z y

/-- `Statement.routeUniform` with `EvenHoleFree G` added. -/
def routeUniform : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a →
    (∀ x y z, IsNeighborOrdering G H a x y z → ¬ DoubleOrdering G H a x y z) →
      ∀ x y z, IsNeighborOrdering G H a x y z →
        (∃ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n) →
          ∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n

/-- `Statement.routeFirst` with `EvenHoleFree G` added. -/
def routeFirst : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ Q : Route G (routeW H a z) x y, ¬ SeesPath G z Q.p Q.n →
        ∀ (f : ℕ → V) (m : ℕ), OnPath G (routeW H a z \ pathVertices Q.p Q.n) f (m + 1) →
          (∀ j ≤ m, G.Adj z (f j) ↔ j = 0) →
          (∀ j ≤ m, SeesPath G (f j) Q.p Q.n ↔ j = m) →
            IsArmOn G (routeW H a z) z Q.p Q.n f m ∨
            (∀ i ≤ Q.n, G.Adj (f m) (Q.p i) ↔ i = 0) ∨
            (∀ i ≤ Q.n, G.Adj (f m) (Q.p i) ↔ i = Q.n)

/-- `Statement.routeLoss` with `EvenHoleFree G` added. -/
def routeLoss : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ (P P' : Route G (routeW H a z) x y) (s h m : ℕ),
        ¬ SeesPath G z P.p P.n → ¬ SeesPath G z P'.p P'.n → ElementaryFront G P P' s h m →
        ∀ (k : ℕ) (f : ℕ → V) (l : ℕ), IsArmAt G (routeW H a z) z P.p P.n k f l →
          (∀ l' ≤ l, ¬ IsArmOn G (routeW H a z) z P'.p P'.n f l') →
            (∀ j ≤ l, ∀ i ≤ P'.n, f j ≠ P'.p i ∧ ¬ G.Adj (f j) (P'.p i)) ∧
            (∃ i, 1 ≤ i ∧ i + 1 < h ∧ k = s + i ∧ P.p (s + h) = y) ∧
            DoubleOrdering G H a x z y

/-- `Statement.routeEnd` with `EvenHoleFree G` added. -/
def routeEnd : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n →
        ∀ (f : ℕ → V) (m : ℕ), IsArmOn G (routeW H a z) z P.p P.n f m →
        ∀ (e : ℕ → V) (d : ℕ), OnPath G (routeW H a z \ pathVertices P.p P.n) e (d + 1) →
          (∀ j ≤ d, G.Adj z (e j) ↔ j = 0) →
          (∀ j ≤ d, ∀ i ≤ P.n, G.Adj (e j) (P.p i) ↔ j = d ∧ i = 0) →
            (∃ j ≤ d, ∃ l ≤ m, e j = f l) ∨ (∃ j < d, ∃ l ≤ m, G.Adj (e j) (f l))

/-- `Statement.routeDouble` with `EvenHoleFree G` added. -/
def routeDouble : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z →
      ∀ P P' : Route G (routeW H a z) x y,
        ¬ SeesPath G z P.p P.n → ¬ SeesPath G z P'.p P'.n → IsElementary G P P' →
        ∀ (k k' : ℕ) (f : ℕ → V) (m : ℕ) (f' : ℕ → V) (m' : ℕ), k ≠ k' →
          IsArmAt G (routeW H a z) z P.p P.n k f m →
          IsArmAt G (routeW H a z) z P.p P.n k' f' m' →
            ∃ t ≤ m, ∃ t' ≤ m', ∃ l l', l ≠ l' ∧
              IsArmAt G (routeW H a z) z P'.p P'.n l f t ∧
              IsArmAt G (routeW H a z) z P'.p P'.n l' f' t'

/-- `Statement.zoneFacts` with `EvenHoleFree G` added. -/
def zoneFacts : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z → NamingProps G H a x y z →
      ∀ t ∈ routeW H a z, G.Adj z t → ∀ P : Route G (routeW H a z) x y,
        (∀ Q : Route G (routeW H a z) x y, ∀ i ≤ Q.n, Q.p i ≠ t) ∧
        ((zoneU G (routeW H a z) P.p P.n t).Nonempty →
          ∀ w ∈ zoneT G (routeW H a z) P.p P.n t,
            (∀ i ≤ P.n, w ≠ P.p i) ∧ SeesPath G w P.p P.n) ∧
        (zoneT G (routeW H a z) P.p P.n t).Nonempty ∧
        Joined G (zoneM G (routeW H a z) P.p P.n t) ∧
        t ∈ zoneM G (routeW H a z) P.p P.n t

/-- `Statement.routeBoundary` with `EvenHoleFree G` added. -/
def routeBoundary : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z → NamingProps G H a x y z →
      ∀ t ∈ routeW H a z, G.Adj z t → ∀ P Q : Route G (routeW H a z) x y,
        (∀ i ≤ Q.n, Q.p i ∉ zoneM G (routeW H a z) P.p P.n t) ∧
        (∀ u ∈ zoneU G (routeW H a z) P.p P.n t, ∀ i ≤ Q.n, ¬ G.Adj u (Q.p i)) ∧
        ∃ k < Q.n, ∀ w ∈ zoneT G (routeW H a z) P.p P.n t, ∀ i ≤ Q.n,
          G.Adj w (Q.p i) ↔ i = k ∨ i = k + 1

/-- `Statement.routeCut` with `EvenHoleFree G` added. -/
def routeCut : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a x y z : V), EHFInterfaces.EvenHoleFree G →
    NamingHyp G H a → IsNeighborOrdering G H a x y z → NamingProps G H a x y z →
      ∀ t ∈ routeW H a z, G.Adj z t →
        ∃ S, S ⊆ routeW H a z ∧ IsComplete G S ∧
          PendantSeparated G (routeW H a z) S ![x, y, t]

/-- `Statement.routeCutComponents` with `EvenHoleFree G` added. -/
def routeCutComponents : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W S : Finset V) (c : Fin 3 → V), EHFInterfaces.EvenHoleFree G →
      (PendantSeparated G W S c ↔
        ∀ C, Piece G (W \ S) C → ∀ i j : Fin 3, i ≠ j → c i ∈ C → c j ∉ C)

/-- `Statement.centres` with `EvenHoleFree G` added. -/
def centres : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), EHFInterfaces.EvenHoleFree G → HubFree G J → EvenHoleFreeOn G J →
      ∀ F : Finset V → Prop, Bramble G J F →
        ∃ Z, Z ⊆ J ∧ Z.card ≤ 23 ∧ Hits F (closedSetNbhdIn G J Z)

/-- `Statement.pyramidSeparation` with `EvenHoleFree G` added. -/
def pyramidSeparation : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), EHFInterfaces.EvenHoleFree G → HubFree G J → EvenHoleFreeOn G J →
      ∀ T : Pyramid G J a, ∃ l : Fin 3, 0 < (T.leg l).n ∧
        ∀ C, Piece G (J \ (closedNbhdIn G J a ∪ closedNbhdIn G J ((T.leg l).p (T.leg l).n))) C →
          ∀ i j : Fin 3, i ≠ j →
            ¬ ((∃ k ≤ (T.leg i).n, (T.leg i).p k ∈ C) ∧ (∃ k ≤ (T.leg j).n, (T.leg j).p k ∈ C))

/-- `Statement.fiveTerminals` with `EvenHoleFree G` added. -/
def fiveTerminals : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V), EHFInterfaces.EvenHoleFree G →
    HubFree G J → EvenHoleFreeOn G J → PathAndSet G J p n B →
      ∀ w : Fin 5 → V, Function.Injective w → (∀ i, w i ∈ commonNbrs G J p n B) →
        (∀ i j, ¬ G.Adj (w i) (w j)) →
        (∀ i j, i ≠ j → SubpathBefore G p n (w i) (w j) ∨ SubpathBefore G p n (w j) (w i)) →
          ∃ i j l : Fin 5, ∃ B', B' ⊆ B ∧ Joined G B' ∧
            SubpathBefore G p n (w i) (w j) ∧ SubpathBefore G p n (w j) (w l) ∧
            (∃ b ∈ B', G.Adj (w j) b) ∧
            (∃! b, b ∈ B' ∧ G.Adj (w i) b) ∧ (∃! b, b ∈ B' ∧ G.Adj (w l) b)

/-- `Statement.segmentSeparation` with `EvenHoleFree G` added. -/
def segmentSeparation : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V) (s t : ℕ), EHFInterfaces.EvenHoleFree G →
    HubFree G J → EvenHoleFreeOn G J → PathAndSet G J p n B → s ≤ t → t ≤ n →
    (¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs G J p n B,
        (∃ i, s ≤ i ∧ i ≤ t ∧ G.Adj v (p i)) → v ∈ closedSetNbhdIn G J Z) →
      ∃ Y, Y ⊆ J ∧ Y.card ≤ 2 ∧
        ∀ C, Piece G (J \ closedSetNbhdIn G J Y) C →
          (∀ i < s, p i ∉ closedSetNbhdIn G J C) ∨
          (∀ i, t < i → i ≤ n → p i ∉ closedSetNbhdIn G J C)

/-- `Statement.betaComponent` with `EvenHoleFree G` added. -/
def betaComponent : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (F : Finset V → Prop), EHFInterfaces.EvenHoleFree G → Bramble G J F →
      (∀ X, ¬ Hits F X → ∃ C, IsBeta G J F X C ∧ ∀ C', IsBeta G J F X C' → C' = C) ∧
      ∀ X X' C C', X ⊆ X' → ¬ Hits F X' → IsBeta G J F X C → IsBeta G J F X' C' → C' ⊆ C

/-- `Statement.localhit` with `EvenHoleFree G` added. -/
def localhit : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), EHFInterfaces.EvenHoleFree G → LocalHyp G J a →
      ∀ F : Finset V → Prop, Bramble G (J.erase a) F → (∃ M, F M) →
        (∀ M, F M → (M ∩ nbhdIn G J a).Nonempty) →
          ∃ W Q, W ⊆ J ∧ Q ⊆ nbhdIn G J a ∧ Hits F (W ∪ Q) ∧ alpha G W ≤ 29 ∧ alpha G Q ≤ 2

/-- `Statement.endpointcover` with `EvenHoleFree G` added. -/
def endpointcover : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), EHFInterfaces.EvenHoleFree G → LocalHyp G J a →
      ∀ (Y : Finset V) (R : Finset (V × V)), Y ⊆ J \ nbhdIn G J a →
        (∀ e ∈ R, e.1 ∈ nbhdIn G J a ∧ e.2 ∈ Y) → NoFiveNonconflicting G R →
          ∃ UX UY, UX ⊆ nbhdIn G J a ∧ UY ⊆ Y ∧ alpha G UX ≤ 14 ∧ alpha G UY ≤ 15 ∧
            ∀ e ∈ R, e.1 ∈ UX ∨ e.2 ∈ UY

/-- `Statement.atomintercept` with `EvenHoleFree G` added. -/
def atomintercept : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), EHFInterfaces.EvenHoleFree G → LocalHyp G J a →
      ∀ A, A ⊆ outsideIn G J a → IsAtom G A →
        (∀ C, Piece G (outsideIn G J a \ A) C → IsComplete G (rim G J C ∩ A)) →
          ∃ W, W ⊆ nbhdIn G J a ∪ A ∧ alpha G W ≤ 29 ∧
            ∀ S, S ⊆ J.erase a → Joined G S → (S ∩ nbhdIn G J a).Nonempty →
              (S ∩ A).Nonempty → (S ∩ W).Nonempty

/-- `Statement.localsupport` with `EvenHoleFree G` added. -/
def localsupport : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), EHFInterfaces.EvenHoleFree G → LocalHyp G J a →
      ∀ Z, Z ⊆ outsideIn G J a →
        ChordalOn (supportGraph G J a Z) (nbhdIn G J a) ∧
        ∀ M, M ⊆ nbhdIn G J a → IsComplete (supportGraph G J a Z) M → 3 ≤ alpha G M →
          ∃ C, Piece G (outsideIn G J a \ Z) C ∧
            ∀ I, I ⊆ M → I.card = 3 → Independent G I →
              I ⊆ rim G J C ∧
              ∀ C', Piece G (outsideIn G J a \ Z) C' → I ⊆ rim G J C' → C' = C

/-- `Statement.inZFamilyIff` with `EvenHoleFree G` added. -/
def inZFamilyIff : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), EHFInterfaces.EvenHoleFree G → LocalHyp G J a →
      ∀ F : Finset V → Prop, Bramble G (J.erase a) F → (∃ M, F M) →
        (∀ M, F M → (M ∩ nbhdIn G J a).Nonempty) →
          ∀ Z, Z ⊆ outsideIn G J a →
            (InZFamily G J a F Z ↔
              ∀ Q, Q ⊆ nbhdIn G J a → alpha G Q ≤ 2 → ∃ M, F M ∧ Disjoint M (Z ∪ Q)) ∧
            (InZFamily G J a F Z → ∃ P, traceFamily F (nbhdIn G J a) Z P)

/-- `Statement.traceBramble` with `EvenHoleFree G` added. -/
def traceBramble : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), EHFInterfaces.EvenHoleFree G → LocalHyp G J a →
      ∀ F : Finset V → Prop, Bramble G (J.erase a) F → (∃ M, F M) →
        (∀ M, F M → (M ∩ nbhdIn G J a).Nonempty) →
          ∀ Z, Z ⊆ outsideIn G J a →
            (∀ S, S ⊆ J.erase a → Joined G S → Disjoint S Z → (S ∩ nbhdIn G J a).Nonempty →
              Joined (supportGraph G J a Z) (S ∩ nbhdIn G J a)) ∧
            Bramble (supportGraph G J a Z) (nbhdIn G J a) (traceFamily F (nbhdIn G J a) Z)

/-- `Statement.localnesting` with `EvenHoleFree G` added. -/
def localnesting : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V), EHFInterfaces.EvenHoleFree G → LocalHyp G J a →
      ∀ F : Finset V → Prop, Bramble G (J.erase a) F → (∃ M, F M) →
        (∀ M, F M → (M ∩ nbhdIn G J a).Nonempty) →
          ∃ C : Finset V → Finset V,
            (∀ Z, InZFamily G J a F Z → Piece G (outsideIn G J a \ Z) (C Z)) ∧
            ∀ Z Z', InZFamily G J a F Z → InZFamily G J a F Z' → Z' ⊆ Z → C Z ⊆ C Z'

end Global

end

end EHFPaper
