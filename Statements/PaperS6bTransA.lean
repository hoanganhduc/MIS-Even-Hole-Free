import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperS6bGlobal
import Statements.PaperS6bRes

/-!
# Section 6.1: from the whole-graph form to the form of `PaperSec6`

For each statement `S` of Section 6.1 listed below, `Global.S → Statement.S`: the statement with
the extra hypothesis "the whole graph is even-hole-free" is applied to `restrictTo G H`, and the
hypotheses and the conclusion are translated between `G` and `restrictTo G H`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Tools

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem t2_adj {H : Finset V} {u v : V} (hu : u ∈ H) (hv : v ∈ H) :
    (restrictTo G H).Adj u v ↔ G.Adj u v :=
  restrictTo_adj_of_mem hu hv

theorem t2_adj_mp {H : Finset V} {u v : V} (h : (restrictTo G H).Adj u v) : G.Adj u v :=
  (restrictTo_adj.mp h).1

theorem t2_rtg_map {α β : Type*} {r : α → α → Prop} {q : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → q (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen q (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (h _ _ hbc)

/-- Connectedness depends only on the adjacency inside the set. -/
theorem t2_joined_congr {U : Type*} [Fintype U] [DecidableEq U] {K₁ K₂ : SimpleGraph U}
    [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] {T : Finset U}
    (agree : ∀ u ∈ T, ∀ v ∈ T, K₁.Adj u v → K₂.Adj u v) (h : Joined K₁ T) : Joined K₂ T := by
  refine ⟨h.1, fun u hu v hv => ?_⟩
  obtain ⟨L, g, g0, gL, inside, adj⟩ := h.2 u hu v hv
  exact ⟨L, g, g0, gL, inside,
    fun k hk => agree _ (inside k (by omega)) _ (inside (k + 1) (by omega)) (adj k hk)⟩

/-- Components depend only on the adjacency inside the host set. -/
theorem t2_piece_congr {U : Type*} [Fintype U] [DecidableEq U] {K₁ K₂ : SimpleGraph U}
    [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] {S D : Finset U}
    (agree : ∀ u ∈ S, ∀ v ∈ S, K₁.Adj u v ↔ K₂.Adj u v) (h : Piece K₁ S D) : Piece K₂ S D := by
  obtain ⟨sub, conn, closed⟩ := h
  refine ⟨sub, t2_joined_congr (fun u hu v hv => (agree u (sub hu) v (sub hv)).mp) conn, ?_⟩
  intro u hu v hv adj
  exact closed u hu v hv ((agree u (sub hu) v hv).mpr adj)

theorem t2_routeW_sub (H : Finset V) (a z : V) : routeW H a z ⊆ H := by
  intro u hu
  have h1 : u ∈ (H.erase a).erase z := hu
  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1)

theorem t2_sdiff_sub {H W : Finset V} (sub : W ⊆ H) (S : Finset V) : W \ S ⊆ H :=
  fun u hu => sub (Finset.mem_sdiff.mp hu).1

theorem t2_ord_mem {H : Finset V} {a x y z : V} (ord : IsNeighborOrdering G H a x y z) :
    x ∈ H ∧ y ∈ H ∧ z ∈ H := by
  have key : ∀ u, u ∈ ({x, y, z} : Finset V) → u ∈ H := by
    intro u hu
    rw [← ord.1] at hu
    have hu' : u ∈ H ∩ nbhd G a := hu
    exact (Finset.mem_inter.mp hu').1
  exact ⟨key x (by simp), key y (by simp), key z (by simp)⟩

theorem t2_route_mem {G₀ : SimpleGraph V} {H W : Finset V} {x y : V} (sub : W ⊆ H)
    (P : Route G₀ W x y) : ∀ i ≤ P.n, P.p i ∈ H :=
  fun i hi => sub (P.path.1 i (by omega))

theorem t2_off_mem {G₀ : SimpleGraph V} {H W S : Finset V} {f : ℕ → V} {m : ℕ} (sub : W ⊆ H)
    (path : OnPath G₀ (W \ S) f (m + 1)) : ∀ j ≤ m, f j ∈ H :=
  fun j hj => sub (Finset.mem_sdiff.mp (path.1 j (by omega))).1

theorem t2_pv_of {H : Finset V} {p : ℕ → V} {n : ℕ} (hp : ∀ i ≤ n, p i ∈ H) :
    pathVertices p n ⊆ H := by
  intro u hu
  obtain ⟨j, _, hj, rfl⟩ := mem_pathPortion.mp hu
  exact hp j (by omega)

theorem t2_pv_sub {G₀ : SimpleGraph V} {H W : Finset V} {x y : V} (sub : W ⊆ H)
    (P : Route G₀ W x y) : pathVertices P.p P.n ⊆ H :=
  t2_pv_of (t2_route_mem sub P)

theorem t2_ofRes_toRes {H W : Finset V} {x y : V} (sub : W ⊆ H) (P : Route G W x y) :
    ofRes sub (toRes sub P) = P := by
  cases P
  rfl

theorem t2_sees {H : Finset V} {z : V} {p : ℕ → V} {n : ℕ} (hz : z ∈ H)
    (hp : ∀ i ≤ n, p i ∈ H) : SeesPath (restrictTo G H) z p n ↔ SeesPath G z p n := by
  constructor
  · rintro ⟨i, hi, adj⟩
    exact ⟨i, hi, t2_adj_mp adj⟩
  · rintro ⟨i, hi, adj⟩
    exact ⟨i, hi, (t2_adj hz (hp i hi)).mpr adj⟩

theorem t2_sees_mp {H : Finset V} {z : V} {p : ℕ → V} {n : ℕ}
    (h : SeesPath (restrictTo G H) z p n) : SeesPath G z p n := by
  obtain ⟨i, hi, adj⟩ := h
  exact ⟨i, hi, t2_adj_mp adj⟩

theorem t2_armAt {H W : Finset V} {z : V} {p : ℕ → V} {n k : ℕ} {f : ℕ → V} {m : ℕ}
    (sub : W ⊆ H) (hz : z ∈ H) (hp : ∀ i ≤ n, p i ∈ H) :
    IsArmAt (restrictTo G H) W z p n k f m ↔ IsArmAt G W z p n k f m := by
  constructor
  · rintro ⟨hk, path, first, contacts⟩
    have path' : OnPath G (W \ pathVertices p n) f (m + 1) :=
      (onPath_restrictTo (t2_sdiff_sub sub _)).mp path
    have fH : ∀ j ≤ m, f j ∈ H := t2_off_mem sub path'
    exact ⟨hk, path', fun j hj => (t2_adj hz (fH j hj)).symm.trans (first j hj),
      fun j hj i hi => (t2_adj (fH j hj) (hp i hi)).symm.trans (contacts j hj i hi)⟩
  · rintro ⟨hk, path, first, contacts⟩
    have fH : ∀ j ≤ m, f j ∈ H := t2_off_mem sub path
    have path' : OnPath (restrictTo G H) (W \ pathVertices p n) f (m + 1) :=
      (onPath_restrictTo (t2_sdiff_sub sub _)).mpr path
    exact ⟨hk, path', fun j hj => (t2_adj hz (fH j hj)).trans (first j hj),
      fun j hj i hi => (t2_adj (fH j hj) (hp i hi)).trans (contacts j hj i hi)⟩

theorem t2_armOn {H W : Finset V} {z : V} {p : ℕ → V} {n : ℕ} {f : ℕ → V} {m : ℕ}
    (sub : W ⊆ H) (hz : z ∈ H) (hp : ∀ i ≤ n, p i ∈ H) :
    IsArmOn (restrictTo G H) W z p n f m ↔ IsArmOn G W z p n f m := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k, (t2_armAt sub hz hp).mp h⟩
  · rintro ⟨k, h⟩
    exact ⟨k, (t2_armAt sub hz hp).mpr h⟩

theorem t2_twoArms {H W : Finset V} {z : V} {p : ℕ → V} {n : ℕ}
    (sub : W ⊆ H) (hz : z ∈ H) (hp : ∀ i ≤ n, p i ∈ H) :
    TwoArms (restrictTo G H) W z p n ↔ TwoArms G W z p n := by
  constructor
  · rintro ⟨k, k', f, m, f', m', ne, h1, h2⟩
    exact ⟨k, k', f, m, f', m', ne, (t2_armAt sub hz hp).mp h1, (t2_armAt sub hz hp).mp h2⟩
  · rintro ⟨k, k', f, m, f', m', ne, h1, h2⟩
    exact ⟨k, k', f, m, f', m', ne, (t2_armAt sub hz hp).mpr h1, (t2_armAt sub hz hp).mpr h2⟩

theorem t2_double {H : Finset V} {a x y z : V} (hz : z ∈ H) :
    DoubleOrdering (restrictTo G H) H a x y z ↔ DoubleOrdering G H a x y z := by
  have sub := t2_routeW_sub H a z
  constructor
  · rintro ⟨P, ns, two⟩
    have hp := t2_route_mem sub P
    exact ⟨ofRes sub P, fun s => ns ((t2_sees hz hp).mpr s), (t2_twoArms sub hz hp).mp two⟩
  · rintro ⟨P, ns, two⟩
    have hp := t2_route_mem sub P
    exact ⟨toRes sub P, fun s => ns ((t2_sees hz hp).mp s), (t2_twoArms sub hz hp).mpr two⟩

theorem t2_elemAt {H W : Finset V} {x y : V} (sub : W ⊆ H)
    (A B : Route (restrictTo G H) W x y) (P P' : Route G W x y)
    (hn : A.n = P.n) (hp : A.p = P.p) (hn' : B.n = P'.n) (hp' : B.p = P'.p)
    {s h m e₁ e₂ : ℕ} :
    ElementaryAt (restrictTo G H) A B s h m e₁ e₂ ↔ ElementaryAt G P P' s h m e₁ e₂ := by
  unfold ElementaryAt
  rw [hn, hp, hn', hp']
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨a1, a2, a3, a4, a5, a6, a7, fun i j hi hih hj hjm => ?_⟩
    have m1 : P.p (s + i) ∈ H := sub (P.path.1 (s + i) (by omega))
    have m2 : P'.p (s + j) ∈ H := sub (P'.path.1 (s + j) (by omega))
    exact (t2_adj m1 m2).symm.trans (a8 i j hi hih hj hjm)
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨a1, a2, a3, a4, a5, a6, a7, fun i j hi hih hj hjm => ?_⟩
    have m1 : P.p (s + i) ∈ H := sub (P.path.1 (s + i) (by omega))
    have m2 : P'.p (s + j) ∈ H := sub (P'.path.1 (s + j) (by omega))
    exact (t2_adj m1 m2).trans (a8 i j hi hih hj hjm)

theorem t2_isElem_of {H W : Finset V} {x y : V} (sub : W ⊆ H)
    (A B : Route (restrictTo G H) W x y) (e : IsElementary (restrictTo G H) A B) :
    IsElementary G (ofRes sub A) (ofRes sub B) := by
  obtain ⟨s, h, m, f | b⟩ := e
  · exact ⟨s, h, m, Or.inl ((t2_elemAt sub A B (ofRes sub A) (ofRes sub B) rfl rfl rfl rfl
      (s := s) (h := h) (m := m) (e₁ := 1) (e₂ := 1)).mp f)⟩
  · exact ⟨s, h, m, Or.inr ((t2_elemAt sub A B (ofRes sub A) (ofRes sub B) rfl rfl rfl rfl
      (s := s) (h := h) (m := m) (e₁ := h - 1) (e₂ := m)).mp b)⟩

theorem t2_isElem_to {H W : Finset V} {x y : V} (sub : W ⊆ H)
    (P P' : Route G W x y) (e : IsElementary G P P') :
    IsElementary (restrictTo G H) (toRes sub P) (toRes sub P') := by
  obtain ⟨s, h, m, f | b⟩ := e
  · exact ⟨s, h, m, Or.inl ((t2_elemAt sub (toRes sub P) (toRes sub P') P P' rfl rfl rfl rfl
      (s := s) (h := h) (m := m) (e₁ := 1) (e₂ := 1)).mpr f)⟩
  · exact ⟨s, h, m, Or.inr ((t2_elemAt sub (toRes sub P) (toRes sub P') P P' rfl rfl rfl rfl
      (s := s) (h := h) (m := m) (e₁ := h - 1) (e₂ := m)).mpr b)⟩

theorem t2_front_to {H W : Finset V} {x y : V} (sub : W ⊆ H)
    (P P' : Route G W x y) {s h m : ℕ} (e : ElementaryFront G P P' s h m) :
    ElementaryFront (restrictTo G H) (toRes sub P) (toRes sub P') s h m :=
  (t2_elemAt sub (toRes sub P) (toRes sub P') P P' rfl rfl rfl rfl
    (s := s) (h := h) (m := m) (e₁ := 1) (e₂ := 1)).mpr e

theorem t2_namingProps {H : Finset V} {a x y z : V} (hz : z ∈ H) :
    NamingProps (restrictTo G H) H a x y z ↔ NamingProps G H a x y z := by
  have sub := t2_routeW_sub H a z
  constructor
  · rintro ⟨A, B, C⟩
    refine ⟨fun P s => A (toRes sub P) ((t2_sees hz (t2_route_mem sub P)).mpr s), ?_, ?_⟩
    · intro P Q f m arm
      exact (t2_armOn sub hz (t2_route_mem sub Q)).mp
        (B (toRes sub P) (toRes sub Q) f m ((t2_armOn sub hz (t2_route_mem sub P)).mpr arm))
    · intro P e d path first bad
      have hp := t2_route_mem sub P
      have he : ∀ j ≤ d, e j ∈ H := t2_off_mem sub path
      have path' : OnPath (restrictTo G H) (routeW H a z \ pathVertices P.p P.n) e (d + 1) :=
        (onPath_restrictTo (t2_sdiff_sub sub _)).mpr path
      apply C (toRes sub P) e d path' (fun j hj => (t2_adj hz (he j hj)).trans (first j hj))
      rcases bad with b | b
      · exact Or.inl fun j hj i hi => (t2_adj (he j hj) (hp i hi)).trans (b j hj i hi)
      · exact Or.inr fun j hj i hi => (t2_adj (he j hj) (hp i hi)).trans (b j hj i hi)
  · rintro ⟨A, B, C⟩
    refine ⟨fun P s => A (ofRes sub P) ((t2_sees hz (t2_route_mem sub P)).mp s), ?_, ?_⟩
    · intro P Q f m arm
      exact (t2_armOn sub hz (t2_route_mem sub Q)).mpr
        (B (ofRes sub P) (ofRes sub Q) f m ((t2_armOn sub hz (t2_route_mem sub P)).mp arm))
    · intro P e d path first bad
      have hp := t2_route_mem sub P
      have path' : OnPath G (routeW H a z \ pathVertices P.p P.n) e (d + 1) :=
        (onPath_restrictTo (t2_sdiff_sub sub _)).mp path
      have he : ∀ j ≤ d, e j ∈ H := t2_off_mem sub path'
      apply C (ofRes sub P) e d path'
        (fun j hj => (t2_adj hz (he j hj)).symm.trans (first j hj))
      rcases bad with b | b
      · exact Or.inl fun j hj i hi => (t2_adj (he j hj) (hp i hi)).symm.trans (b j hj i hi)
      · exact Or.inr fun j hj i hi => (t2_adj (he j hj) (hp i hi)).symm.trans (b j hj i hi)

theorem t2_rimNeighbors {J : Finset V} {p : ℕ → V} {n : ℕ} {c : V} (cJ : c ∈ J)
    (hp : ∀ i < n, p i ∈ J) :
    rimNeighbors (restrictTo G J) p n c = rimNeighbors G p n c := by
  show ((Finset.range n).image p).filter (fun u => (restrictTo G J).Adj c u) =
    ((Finset.range n).image p).filter (fun u => G.Adj c u)
  apply Finset.filter_congr
  intro u hu
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  exact t2_adj cJ (hp i (Finset.mem_range.mp hi))

theorem t2_zoneU_sub {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {W : Finset V} {p : ℕ → V}
    {n : ℕ} {t : V} : zoneU G₀ W p n t ⊆ W := by
  unfold zoneU
  by_cases s : SeesPath G₀ t p n
  · rw [if_pos s]
    exact Finset.empty_subset _
  · rw [if_neg s]
    exact (region_sub G₀ _ t).trans Finset.sdiff_subset

theorem t2_zoneT_sub {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {W : Finset V} {p : ℕ → V}
    {n : ℕ} {t : V} (tW : t ∈ W) : zoneT G₀ W p n t ⊆ W := by
  unfold zoneT
  by_cases s : SeesPath G₀ t p n
  · rw [if_pos s]
    exact Finset.singleton_subset_iff.mpr tW
  · rw [if_neg s]
    intro u hu
    have hu' : u ∈ W ∩ setNbhd G₀ (zoneU G₀ W p n t) := hu
    exact (Finset.mem_inter.mp hu').1

theorem t2_zoneM_sub {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {W : Finset V} {p : ℕ → V}
    {n : ℕ} {t : V} (tW : t ∈ W) : zoneM G₀ W p n t ⊆ W := by
  unfold zoneM
  exact Finset.union_subset t2_zoneU_sub (t2_zoneT_sub tW)

theorem t2_zoneU {H W : Finset V} {p : ℕ → V} {n : ℕ} {t : V} (sub : W ⊆ H) (tH : t ∈ H)
    (hp : ∀ i ≤ n, p i ∈ H) : zoneU (restrictTo G H) W p n t = zoneU G W p n t := by
  have hpv := t2_pv_of hp
  by_cases s : SeesPath G t p n
  · have s' : SeesPath (restrictTo G H) t p n := (t2_sees tH hp).mpr s
    unfold zoneU
    rw [if_pos s, if_pos s']
  · have s' : ¬ SeesPath (restrictTo G H) t p n := fun q => s ((t2_sees tH hp).mp q)
    unfold zoneU
    rw [if_neg s, if_neg s', closedSetNbhdIn_restrictTo sub hpv,
      region_restrictTo (t2_sdiff_sub sub _) t]

theorem t2_zoneT {H W : Finset V} {p : ℕ → V} {n : ℕ} {t : V} (sub : W ⊆ H) (tH : t ∈ H)
    (hp : ∀ i ≤ n, p i ∈ H) : zoneT (restrictTo G H) W p n t = zoneT G W p n t := by
  by_cases s : SeesPath G t p n
  · have s' : SeesPath (restrictTo G H) t p n := (t2_sees tH hp).mpr s
    unfold zoneT
    rw [if_pos s, if_pos s']
  · have s' : ¬ SeesPath (restrictTo G H) t p n := fun q => s ((t2_sees tH hp).mp q)
    unfold zoneT
    rw [if_neg s, if_neg s', t2_zoneU sub tH hp,
      rimSet_restrictTo sub (t2_zoneU_sub.trans sub)]

theorem t2_zoneM {H W : Finset V} {p : ℕ → V} {n : ℕ} {t : V} (sub : W ⊆ H) (tH : t ∈ H)
    (hp : ∀ i ≤ n, p i ∈ H) : zoneM (restrictTo G H) W p n t = zoneM G W p n t := by
  unfold zoneM
  rw [t2_zoneU sub tH hp, t2_zoneT sub tH hp]

theorem t2_pendant_adj {H : Finset V} (c : Fin 3 → V) {u v : V ⊕ Fin 3}
    (hu : ∀ w, u = Sum.inl w → w ∈ H) (hv : ∀ w, v = Sum.inl w → w ∈ H) :
    (pendantGraph G c).Adj u v ↔ (pendantGraph (restrictTo G H) c).Adj u v := by
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      have e1 : (restrictTo G H).Adj u v ↔ G.Adj u v := t2_adj (hu u rfl) (hv v rfl)
      have e2 : (restrictTo G H).Adj v u ↔ G.Adj v u := t2_adj (hv v rfl) (hu u rfl)
      show ((Sum.inl u : V ⊕ Fin 3) ≠ Sum.inl v ∧ (G.Adj u v ∨ G.Adj v u)) ↔
        ((Sum.inl u : V ⊕ Fin 3) ≠ Sum.inl v ∧
          ((restrictTo G H).Adj u v ∨ (restrictTo G H).Adj v u))
      rw [e1, e2]
    | inr j => exact Iff.rfl
  | inr i =>
    cases v with
    | inl v => exact Iff.rfl
    | inr j => exact Iff.rfl

theorem t2_pendant {H W S : Finset V} {c : Fin 3 → V} (sub : W ⊆ H)
    (h : PendantSeparated (restrictTo G H) W S c) : PendantSeparated G W S c := by
  intro C piece
  have agree : ∀ u ∈ (W \ S).disjSum (Finset.univ : Finset (Fin 3)),
      ∀ v ∈ (W \ S).disjSum (Finset.univ : Finset (Fin 3)),
      (pendantGraph G c).Adj u v ↔ (pendantGraph (restrictTo G H) c).Adj u v := by
    intro u hu v hv
    apply t2_pendant_adj c
    · intro w e
      subst e
      exact sub (Finset.mem_sdiff.mp (Finset.inl_mem_disjSum.mp hu)).1
    · intro w e
      subst e
      exact sub (Finset.mem_sdiff.mp (Finset.inl_mem_disjSum.mp hv)).1
  exact h C (t2_piece_congr agree piece)

end Tools

/-! ## The transfers -/

theorem routes_transfer : Global.routes → Statement.routes := by
  intro glob V _ _ G _ J a A hf ef aJ Asub atom ex
  obtain ⟨s, e, R, sp, far⟩ := ex
  have rfl' : J ⊆ J := Finset.Subset.refl J
  have AJ : A ⊆ J := fun v hv => (Finset.mem_inter.mp (Asub hv)).1
  have Asub' : A ⊆ outsideIn (restrictTo G J) J a := by
    rw [outsideIn_restrictTo rfl' aJ]
    exact Asub
  refine glob (restrictTo G J) J a A (evenHoleFree_restrictTo ef)
    ((hubFree_restrictTo rfl').mpr hf) ((evenHoleFreeOn_restrictTo rfl').mpr ef) aJ Asub'
    ((isAtom_restrictTo AJ).mpr atom) ⟨s, e, fun i => toRes rfl' (R i), ?_, ?_⟩
  · intro i
    rw [nbhdIn_restrictTo rfl' aJ]
    exact sp i
  · intro i j ij k hk l hl
    exact ⟨(far i j ij k hk l hl).1, fun adj => (far i j ij k hk l hl).2 (t2_adj_mp adj)⟩

theorem namingWConnected_transfer : Global.namingWConnected → Statement.namingWConnected := by
  intro glob V _ _ G _ H a x y z hyp ord
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  exact (joined_restrictTo (t2_routeW_sub H a z)).mp (glob (restrictTo G H) H a x y z ehf' hyp' ord')

theorem routeNaming_transfer : Global.routeNaming → Statement.routeNaming := by
  intro glob V _ _ G _ H a hyp
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  obtain ⟨x, y, z, ord', props'⟩ := glob (restrictTo G H) H a ehf' hyp'
  have ord : IsNeighborOrdering G H a x y z := (isNeighborOrdering_restrictTo aH).mp ord'
  exact ⟨x, y, z, ord, (t2_namingProps (t2_ord_mem ord).2.2).mp props'⟩

theorem threeOnHole_transfer : Global.threeOnHole → Statement.threeOnHole := by
  intro glob V _ _ G _ J p n c hf ef wheel
  obtain ⟨hole, cJ, off, three⟩ := wheel
  have rfl' : J ⊆ J := Finset.Subset.refl J
  have hp : ∀ i < n, p i ∈ J := hole.inside
  have eq : rimNeighbors (restrictTo G J) p n c = rimNeighbors G p n c := t2_rimNeighbors cJ hp
  have three' : 3 ≤ (rimNeighbors (restrictTo G J) p n c).card := by
    rw [eq]
    exact three
  have r := glob (restrictTo G J) J p n c (evenHoleFree_restrictTo ef)
    ((hubFree_restrictTo rfl').mpr hf) ((evenHoleFreeOn_restrictTo rfl').mpr ef)
    ⟨(rim_restrictTo rfl').mpr hole, cJ, off, three'⟩
  rw [eq] at r
  obtain ⟨card, i, hi, a1, a2⟩ := r
  exact ⟨card, i, hi, t2_adj_mp a1, t2_adj_mp a2⟩

theorem pathHole_transfer : Global.pathHole → Statement.pathHole := by
  intro glob V _ _ G _ H a x y z hyp ord P
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  have subW := t2_routeW_sub H a z
  have r := glob (restrictTo G H) H a x y z ehf' hyp' ord' (toRes subW P)
  exact ⟨(rim_restrictTo (Finset.Subset.refl H)).mp r.1, r.2⟩

theorem pathNeighbors_transfer : Global.pathNeighbors → Statement.pathNeighbors := by
  intro glob V _ _ G _ H a x y z hyp ord P sees
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have hp := t2_route_mem subW P
  obtain ⟨c, c0, c1, h⟩ := glob (restrictTo G H) H a x y z ehf' hyp' ord' (toRes subW P)
    ((t2_sees zH hp).mpr sees)
  exact ⟨c, c0, c1, fun i hi => (t2_adj zH (hp i hi)).symm.trans (h i hi)⟩

theorem routeChanges_transfer : Global.routeChanges → Statement.routeChanges := by
  intro glob V _ _ G _ H a x y z hyp ord P Q
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  have subW := t2_routeW_sub H a z
  have r : Relation.ReflTransGen
      (fun A B : Route (restrictTo G H) (routeW H a z) x y =>
        IsElementary (restrictTo G H) A B ∨ SamePath (restrictTo G H) A B)
      (toRes subW P) (toRes subW Q) :=
    glob (restrictTo G H) H a x y z ehf' hyp' ord' (toRes subW P) (toRes subW Q)
  have r2 : Relation.ReflTransGen
      (fun A B : Route G (routeW H a z) x y => IsElementary G A B ∨ SamePath G A B)
      (ofRes subW (toRes subW P)) (ofRes subW (toRes subW Q)) :=
    t2_rtg_map (ofRes subW)
      (fun A B h => h.elim (fun e => Or.inl (t2_isElem_of subW A B e))
        (fun s => Or.inr ⟨s.1, s.2⟩)) r
  simp only [t2_ofRes_toRes] at r2
  exact r2

theorem routeLost_transfer : Global.routeLost → Statement.routeLost := by
  intro glob V _ _ G _ H a x y z hyp ord P P' s h m front g d i hd path g0 g1 notin hi hi2 adj
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have hpP := t2_pv_sub subW P
  have hpP' := t2_pv_sub subW P'
  have gH : ∀ j ≤ d, g j ∈ H := fun j hj => path.1 j (by omega)
  obtain ⟨eq, dbl⟩ := glob (restrictTo G H) H a x y z ehf' hyp' ord' (toRes subW P)
    (toRes subW P') s h m (t2_front_to subW P P' front) g d i hd
    ((onPath_restrictTo (Finset.Subset.refl H)).mpr path) g0 g1 notin hi hi2
    (fun j hj u hu => (t2_adj (gH j hj)
      ((Finset.mem_union.mp hu).elim (fun q => hpP q) (fun q => hpP' q))).trans (adj j hj u hu))
  exact ⟨eq, (t2_double yH).mp dbl⟩

theorem routeUniform_transfer : Global.routeUniform → Statement.routeUniform := by
  intro glob V _ _ G _ H a hyp nodbl x y z ord ex P
  obtain ⟨P0, h0⟩ := ex
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have nodbl' : ∀ x' y' z', IsNeighborOrdering (restrictTo G H) H a x' y' z' →
      ¬ DoubleOrdering (restrictTo G H) H a x' y' z' := by
    intro x' y' z' o' d'
    have o : IsNeighborOrdering G H a x' y' z' := (isNeighborOrdering_restrictTo aH).mp o'
    exact nodbl x' y' z' o ((t2_double (t2_ord_mem o).2.2).mp d')
  have r := glob (restrictTo G H) H a ehf' hyp' nodbl' x y z ord'
    ⟨toRes subW P0, fun s => h0 ((t2_sees zH (t2_route_mem subW P0)).mp s)⟩ (toRes subW P)
  exact fun s => r ((t2_sees zH (t2_route_mem subW P)).mpr s)

theorem routeFirst_transfer : Global.routeFirst → Statement.routeFirst := by
  intro glob V _ _ G _ H a x y z hyp ord Q nsee f m path first sees
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have hq := t2_route_mem subW Q
  have fH : ∀ j ≤ m, f j ∈ H := t2_off_mem subW path
  have path' : OnPath (restrictTo G H) (routeW H a z \ pathVertices Q.p Q.n) f (m + 1) :=
    (onPath_restrictTo (t2_sdiff_sub subW _)).mpr path
  have r := glob (restrictTo G H) H a x y z ehf' hyp' ord' (toRes subW Q)
    (fun s => nsee ((t2_sees zH hq).mp s)) f m path'
    (fun j hj => (t2_adj zH (fH j hj)).trans (first j hj))
    (fun j hj => (t2_sees (fH j hj) hq).trans (sees j hj))
  rcases r with r | r | r
  · exact Or.inl ((t2_armOn subW zH hq).mp r)
  · exact Or.inr (Or.inl fun i hi => (t2_adj (fH m le_rfl) (hq i hi)).symm.trans (r i hi))
  · exact Or.inr (Or.inr fun i hi => (t2_adj (fH m le_rfl) (hq i hi)).symm.trans (r i hi))

theorem routeLoss_transfer : Global.routeLoss → Statement.routeLoss := by
  intro glob V _ _ G _ H a x y z hyp ord P P' s h m ns ns' front k f l arm noinit
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have hp := t2_route_mem subW P
  have hp' := t2_route_mem subW P'
  have arm' : IsArmAt (restrictTo G H) (routeW H a z) z P.p P.n k f l :=
    (t2_armAt subW zH hp).mpr arm
  have fH : ∀ j ≤ l, f j ∈ H := t2_off_mem subW arm.2.1
  obtain ⟨r1, r2, r3⟩ := glob (restrictTo G H) H a x y z ehf' hyp' ord' (toRes subW P)
    (toRes subW P') s h m (fun q => ns ((t2_sees zH hp).mp q))
    (fun q => ns' ((t2_sees zH hp').mp q)) (t2_front_to subW P P' front) k f l arm'
    (fun l' hl' q => noinit l' hl' ((t2_armOn subW zH hp').mp q))
  exact ⟨fun j hj i hi => ⟨(r1 j hj i hi).1,
      fun adj => (r1 j hj i hi).2 ((t2_adj (fH j hj) (hp' i hi)).mpr adj)⟩,
    r2, (t2_double yH).mp r3⟩

theorem routeEnd_transfer : Global.routeEnd → Statement.routeEnd := by
  intro glob V _ _ G _ H a x y z hyp ord P ns f m arm e d path first only
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have hp := t2_route_mem subW P
  have eH : ∀ j ≤ d, e j ∈ H := t2_off_mem subW path
  have path' : OnPath (restrictTo G H) (routeW H a z \ pathVertices P.p P.n) e (d + 1) :=
    (onPath_restrictTo (t2_sdiff_sub subW _)).mpr path
  have r := glob (restrictTo G H) H a x y z ehf' hyp' ord' (toRes subW P)
    (fun q => ns ((t2_sees zH hp).mp q)) f m ((t2_armOn subW zH hp).mpr arm) e d path'
    (fun j hj => (t2_adj zH (eH j hj)).trans (first j hj))
    (fun j hj i hi => (t2_adj (eH j hj) (hp i hi)).trans (only j hj i hi))
  rcases r with r | ⟨j, hj, l, hl, adj⟩
  · exact Or.inl r
  · exact Or.inr ⟨j, hj, l, hl, t2_adj_mp adj⟩

theorem routeDouble_transfer : Global.routeDouble → Statement.routeDouble := by
  intro glob V _ _ G _ H a x y z hyp ord P P' ns ns' elem k k' f m f' m' ne arm1 arm2
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have hp := t2_route_mem subW P
  have hp' := t2_route_mem subW P'
  obtain ⟨t, ht, t', ht', l, l', nl, a1, a2⟩ := glob (restrictTo G H) H a x y z ehf' hyp' ord'
    (toRes subW P) (toRes subW P') (fun q => ns ((t2_sees zH hp).mp q))
    (fun q => ns' ((t2_sees zH hp').mp q)) (t2_isElem_to subW P P' elem) k k' f m f' m' ne
    ((t2_armAt subW zH hp).mpr arm1) ((t2_armAt subW zH hp).mpr arm2)
  exact ⟨t, ht, t', ht', l, l', nl, (t2_armAt subW zH hp').mp a1, (t2_armAt subW zH hp').mp a2⟩

theorem zoneFacts_transfer : Global.zoneFacts → Statement.zoneFacts := by
  intro glob V _ _ G _ H a x y z hyp ord props t tW zt P
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have props' : NamingProps (restrictTo G H) H a x y z := (t2_namingProps zH).mpr props
  have tH : t ∈ H := subW tW
  have hp := t2_route_mem subW P
  have r := glob (restrictTo G H) H a x y z ehf' hyp' ord' props' t tW
    ((t2_adj zH tH).mpr zt) (toRes subW P)
  simp only [toRes_n, toRes_p] at r
  rw [t2_zoneU subW tH hp, t2_zoneT subW tH hp, t2_zoneM subW tH hp] at r
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  refine ⟨fun Q i hi => r1 (toRes subW Q) i hi,
    fun ne w hw => ⟨(r2 ne w hw).1, t2_sees_mp (r2 ne w hw).2⟩, r3,
    (joined_restrictTo ((t2_zoneM_sub tW).trans subW)).mp r4, r5⟩

theorem routeBoundary_transfer : Global.routeBoundary → Statement.routeBoundary := by
  intro glob V _ _ G _ H a x y z hyp ord props t tW zt P Q
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have props' : NamingProps (restrictTo G H) H a x y z := (t2_namingProps zH).mpr props
  have tH : t ∈ H := subW tW
  have hp := t2_route_mem subW P
  have hq := t2_route_mem subW Q
  have r := glob (restrictTo G H) H a x y z ehf' hyp' ord' props' t tW
    ((t2_adj zH tH).mpr zt) (toRes subW P) (toRes subW Q)
  simp only [toRes_n, toRes_p] at r
  rw [t2_zoneU subW tH hp, t2_zoneT subW tH hp, t2_zoneM subW tH hp] at r
  obtain ⟨r1, r2, k, hk, r3⟩ := r
  exact ⟨r1,
    fun u hu i hi adj => r2 u hu i hi ((t2_adj (subW (t2_zoneU_sub hu)) (hq i hi)).mpr adj),
    k, hk,
    fun w hw i hi => (t2_adj (subW (t2_zoneT_sub tW hw)) (hq i hi)).symm.trans (r3 w hw i hi)⟩

theorem routeCut_transfer : Global.routeCut → Statement.routeCut := by
  intro glob V _ _ G _ H a x y z hyp ord props t tW zt
  have ehf' := evenHoleFree_restrictTo hyp.2.1
  have hyp' : NamingHyp (restrictTo G H) H a := namingHyp_restrictTo.mpr hyp
  have aH : a ∈ H := hyp.2.2.1
  have ord' : IsNeighborOrdering (restrictTo G H) H a x y z :=
    (isNeighborOrdering_restrictTo aH).mpr ord
  obtain ⟨xH, yH, zH⟩ := t2_ord_mem ord
  have subW := t2_routeW_sub H a z
  have props' : NamingProps (restrictTo G H) H a x y z := (t2_namingProps zH).mpr props
  have tH : t ∈ H := subW tW
  obtain ⟨S, sS, comp, sep⟩ := glob (restrictTo G H) H a x y z ehf' hyp' ord' props' t tW
    ((t2_adj zH tH).mpr zt)
  exact ⟨S, sS, fun u hu v hv ne => t2_adj_mp (comp u hu v hv ne), t2_pendant subW sep⟩

end EHFPaper
