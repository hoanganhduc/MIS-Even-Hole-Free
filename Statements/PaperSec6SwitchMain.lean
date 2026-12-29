import Statements.PaperSec6Switch

/-!
# lem:route-switch (paper.tex 2329-2366)

`routeSwitch_of`: `Statement.routeSwitch`, given that even-hole-free induced subgraphs contain
no theta (`Sec6.LocalThetaFree`). The proof follows the paper: an attachment path `F` from `t`
whose last vertex `f` is its only vertex with a neighbor in `X ∪ Y`; `f` cannot see both sides
(theta with ends `f`, `a`); if it sees `X`, no vertex of `F - t` is adjacent to `q` (theta with
ends `q`, `a`), `t` is adjacent to `q` (otherwise `z` is a loaded pyramid corner), and the
path through `X`, `F`, `q`, `Y` is the new path. The other side is the mirror image.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

section Core

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The reverse of a route. -/
def routeRev {W : Finset V} {x y : V} (P : Route G W x y) : Route G W y x :=
  ⟨P.n, fun i => P.p (P.n - i), onPath_back G P.path (le_refl _), P.last, by
    show P.p (P.n - P.n) = x
    rw [Nat.sub_self]
    exact P.first⟩

/-- Three paths from `s`, each followed by an edge to `a`, pairwise disjoint and anticomplete
after `s`, form a theta with ends `s` and `a`. -/
theorem theta_of_spokes {H : Finset V} {a s : V} (aH : a ∈ H) (sp : Fin 3 → ℕ → V)
    (m : Fin 3 → ℕ)
    (hp : ∀ l, OnPath G H (sp l) (m l + 1)) (h0 : ∀ l, sp l 0 = s) (pos : ∀ l, 1 ≤ m l)
    (apex : ∀ l i, i ≤ m l → (sp l i ≠ a ∧ (G.Adj a (sp l i) ↔ i = m l)))
    (apart : ∀ l l', l ≠ l' → ∀ k, 1 ≤ k → k ≤ m l → ∀ k', 1 ≤ k' → k' ≤ m l' →
      sp l k ≠ sp l' k' ∧ ¬ G.Adj (sp l k) (sp l' k')) : IsTheta G H s a := by
  have hpath : ∀ l, OnPath G H (fun i => if i ≤ m l then sp l i else a) (m l + 1 + 1) := by
    intro l
    refine onPath_append G (hp l) (q := fun _ => a) (b := 0)
      ⟨fun _ _ => aH, fun i j ij jn => absurd jn (by omega)⟩ ?_ (by omega)
    intro i hi r hr
    refine ⟨(apex l i hi).1, ?_⟩
    show G.Adj (sp l i) a ↔ i = m l ∧ r = 0
    constructor
    · intro ad
      exact ⟨(apex l i hi).2.mp ad.symm, by omega⟩
    · intro h
      exact ((apex l i hi).2.mpr h.1).symm
  refine theta_mk G (fun l i => if i ≤ m l then sp l i else a) (fun l => m l + 1) hpath
    ?_ ?_ ?_ ?_
  · intro l
    show (if 0 ≤ m l then sp l 0 else a) = s
    rw [if_pos (Nat.zero_le _)]
    exact h0 l
  · intro l
    show (if m l + 1 ≤ m l then sp l (m l + 1) else a) = a
    rw [if_neg (show ¬ m l + 1 ≤ m l by omega)]
  · intro l
    have := pos l
    show 2 ≤ m l + 1
    omega
  · intro i j ne k l k0 kl l0 ll
    have kl' : k < m i + 1 := kl
    have ll' : l < m j + 1 := ll
    show (if k ≤ m i then sp i k else a) ≠ (if l ≤ m j then sp j l else a) ∧
      ¬ G.Adj (if k ≤ m i then sp i k else a) (if l ≤ m j then sp j l else a)
    rw [if_pos (show k ≤ m i by omega), if_pos (show l ≤ m j by omega)]
    exact apart i j ne k (by omega) (by omega) l (by omega) (by omega)

/-- `theta_of_spokes` for three paths given one by one. -/
theorem theta_of_three {H : Finset V} {a s : V} (aH : a ∈ H) (p0 p1 p2 : ℕ → V)
    (m0 m1 m2 : ℕ)
    (h0 : OnPath G H p0 (m0 + 1)) (h1 : OnPath G H p1 (m1 + 1)) (h2 : OnPath G H p2 (m2 + 1))
    (s0 : p0 0 = s) (s1 : p1 0 = s) (s2 : p2 0 = s)
    (pos0 : 1 ≤ m0) (pos1 : 1 ≤ m1) (pos2 : 1 ≤ m2)
    (a0 : ∀ i, i ≤ m0 → (p0 i ≠ a ∧ (G.Adj a (p0 i) ↔ i = m0)))
    (a1 : ∀ i, i ≤ m1 → (p1 i ≠ a ∧ (G.Adj a (p1 i) ↔ i = m1)))
    (a2 : ∀ i, i ≤ m2 → (p2 i ≠ a ∧ (G.Adj a (p2 i) ↔ i = m2)))
    (X01 : ∀ k, 1 ≤ k → k ≤ m0 → ∀ k', 1 ≤ k' → k' ≤ m1 →
      p0 k ≠ p1 k' ∧ ¬ G.Adj (p0 k) (p1 k'))
    (X02 : ∀ k, 1 ≤ k → k ≤ m0 → ∀ k', 1 ≤ k' → k' ≤ m2 →
      p0 k ≠ p2 k' ∧ ¬ G.Adj (p0 k) (p2 k'))
    (X12 : ∀ k, 1 ≤ k → k ≤ m1 → ∀ k', 1 ≤ k' → k' ≤ m2 →
      p1 k ≠ p2 k' ∧ ¬ G.Adj (p1 k) (p2 k')) : IsTheta G H s a := by
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨sp, e0, e1, e2⟩ := fin3_fun 0 1 2 d01 d02 d12 p0 p1 p2
  obtain ⟨m, f0, f1, f2⟩ := fin3_fun 0 1 2 d01 d02 d12 m0 m1 m2
  refine theta_of_spokes G aH sp m ?_ ?_ ?_ ?_ ?_
  · intro l
    rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
    · rw [e, e0, f0]
      exact h0
    · rw [e, e1, f1]
      exact h1
    · rw [e, e2, f2]
      exact h2
  · intro l
    rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
    · rw [e, e0]
      exact s0
    · rw [e, e1]
      exact s1
    · rw [e, e2]
      exact s2
  · intro l
    rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
    · rw [e, f0]
      exact pos0
    · rw [e, f1]
      exact pos1
    · rw [e, f2]
      exact pos2
  · intro l i hi
    rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
    · rw [e, f0] at hi
      rw [e, e0, f0]
      exact a0 i hi
    · rw [e, f1] at hi
      rw [e, e1, f1]
      exact a1 i hi
    · rw [e, f2] at hi
      rw [e, e2, f2]
      exact a2 i hi
  · intro l l' ne k k1 kl k' k1' kl'
    rcases fin3_cases 0 1 2 l d01 d02 d12 with el | el | el
    · rcases fin3_cases 0 1 2 l' d01 d02 d12 with el' | el' | el'
      · exact absurd (el.trans el'.symm) ne
      · rw [el, f0] at kl
        rw [el', f1] at kl'
        rw [el, el', e0, e1]
        exact X01 k k1 kl k' k1' kl'
      · rw [el, f0] at kl
        rw [el', f2] at kl'
        rw [el, el', e0, e2]
        exact X02 k k1 kl k' k1' kl'
    · rcases fin3_cases 0 1 2 l' d01 d02 d12 with el' | el' | el'
      · rw [el, f1] at kl
        rw [el', f0] at kl'
        rw [el, el', e0, e1]
        exact flip_apart G (X01 k' k1' kl' k k1 kl)
      · exact absurd (el.trans el'.symm) ne
      · rw [el, f1] at kl
        rw [el', f2] at kl'
        rw [el, el', e1, e2]
        exact X12 k k1 kl k' k1' kl'
    · rcases fin3_cases 0 1 2 l' d01 d02 d12 with el' | el' | el'
      · rw [el, f2] at kl
        rw [el', f0] at kl'
        rw [el, el', e0, e2]
        exact flip_apart G (X02 k' k1' kl' k k1 kl)
      · rw [el, f2] at kl
        rw [el', f1] at kl'
        rw [el, el', e1, e2]
        exact flip_apart G (X12 k' k1' kl' k k1 kl)
      · exact absurd (el.trans el'.symm) ne

/-- The last vertex of the attachment path cannot have neighbors on both sides. -/
theorem switch_both (thetaFree : LocalThetaFree) {H : Finset V} {a x y z : V}
    (hyp : NamingHyp G H a) (ord : IsNeighborOrdering G H a x y z)
    (P : Route G (routeW H a z) x y) {c : ℕ} (c0 : 0 < c) (cn : c + 1 < P.n)
    (zc : ∀ i, i ≤ P.n → (G.Adj z (P.p i) ↔ i = c ∨ i = c + 1))
    {g : ℕ → V} {e : ℕ} (gpath : OnPath G (routeW H a z) g (e + 1))
    (goff : ∀ j, j ≤ e → ∀ i, i ≤ P.n → g j ≠ P.p i)
    (gz : ∀ j, j ≤ e → (G.Adj z (g j) ↔ j = 0))
    (gX : ∀ j, j < e → ∀ i, i ≤ P.n → (i < c ∨ c + 1 < i) → ¬ G.Adj (g j) (P.p i))
    (fX : ∃ i, i < c ∧ G.Adj (g e) (P.p i))
    (fY : ∃ i, i ≤ P.n ∧ c + 1 < i ∧ G.Adj (g e) (P.p i)) : False := by
  classical
  obtain ⟨hub, ehf, aH, card, indep, conn, nb⟩ := hyp
  obtain ⟨aP, n2⟩ := route_apex G ord indep P
  have nbr := ordering_nbr G ord
  have zN := (nbr z).mpr (Or.inr (Or.inr rfl))
  have Pp : ∀ i, i ≤ P.n → P.p i ∈ routeW H a z := fun i hi => P.path.1 i (by omega)
  have PH : OnPath G H P.p (P.n + 1) :=
    ⟨fun i hi => (mem_routeW (Pp i (by omega))).2.2, P.path.2⟩
  have zoff : ∀ i, i ≤ P.n → z ≠ P.p i := fun i hi h => (mem_routeW (Pp i hi)).1 h.symm
  have aoff : ∀ i, i ≤ P.n → P.p i ≠ a := fun i hi => (mem_routeW (Pp i hi)).2.1
  have za : z ≠ a := (G.ne_of_adj zN.2).symm
  have gW : ∀ j, j ≤ e → g j ∈ routeW H a z := fun j hj => gpath.1 j (by omega)
  have gH : OnPath G H g (e + 1) := ⟨fun j hj => (mem_routeW (gW j (by omega))).2.2, gpath.2⟩
  have ga : ∀ j, j ≤ e → g j ≠ a ∧ ¬ G.Adj a (g j) := by
    intro j hj
    refine ⟨(mem_routeW (gW j hj)).2.1, fun h => ?_⟩
    rcases (nbr (g j)).mp ⟨(mem_routeW (gW j hj)).2.2, h⟩ with h' | h' | h'
    · exact goff j hj 0 (Nat.zero_le _) (h'.trans P.first.symm)
    · exact goff j hj P.n le_rfl (h'.trans P.last.symm)
    · exact (mem_routeW (gW j hj)).1 h'
  have gzne : ∀ j, j ≤ e → g j ≠ z := fun j hj => (mem_routeW (gW j hj)).1
  obtain ⟨i1, ⟨i1c, i1adj⟩, i1min⟩ : ∃ i1, (i1 < c ∧ G.Adj (g e) (P.p i1)) ∧
      ∀ i, i < c → G.Adj (g e) (P.p i) → i1 ≤ i :=
    ⟨Nat.find fX, Nat.find_spec fX, fun i u v => Nat.find_min' fX ⟨u, v⟩⟩
  obtain ⟨i2, ⟨i2n, i2c, i2adj⟩, i2max⟩ :=
    exists_max_nat (fun i => i ≤ P.n ∧ c + 1 < i ∧ G.Adj (g e) (P.p i)) (P.n + 1)
      (fun i h => Nat.lt_succ_of_le h.1) fY
  have singleZ : OnPath G H (fun _ : ℕ => z) (0 + 1) :=
    ⟨fun _ _ => zN.1, fun i j ij jn => absurd jn (by omega)⟩
  have hp0 : OnPath G H (fun i => if i ≤ e then g (e - i) else z) (e + 1 + 1) := by
    refine onPath_append G (onPath_back G gH (le_refl e)) singleZ ?_ (by omega)
    intro s hs r hr
    refine ⟨gzne (e - s) (by omega), ?_⟩
    show G.Adj (g (e - s)) z ↔ s = e ∧ r = 0
    constructor
    · intro ad
      have := (gz (e - s) (by omega)).mp ad.symm
      omega
    · intro h
      exact ((gz (e - s) (by omega)).mpr (by omega)).symm
  have hp1 : OnPath G H (fun i => if i = 0 then g e else P.p (i1 - (i - 1))) (i1 + 1 + 1) := by
    refine onPath_cons G (gH.1 e (by omega)) (onPath_back G PH (show i1 ≤ P.n by omega)) ?_
      (by omega)
    intro u hu
    refine ⟨goff e le_rfl (i1 - u) (by omega), ?_⟩
    show G.Adj (g e) (P.p (i1 - u)) ↔ u = 0
    constructor
    · intro ad
      have := i1min (i1 - u) (by omega) ad
      omega
    · intro h
      rw [h, Nat.sub_zero]
      exact i1adj
  have hp2 : OnPath G H (fun i => if i = 0 then g e else P.p (i2 + (i - 1)))
      (P.n - i2 + 1 + 1) := by
    refine onPath_cons G (gH.1 e (by omega))
      (onPath_fwd G PH (t := i2) (l := P.n - i2) (by omega)) ?_ (by omega)
    intro u hu
    refine ⟨goff e le_rfl (i2 + u) (by omega), ?_⟩
    show G.Adj (g e) (P.p (i2 + u)) ↔ u = 0
    constructor
    · intro ad
      have := i2max (i2 + u) ⟨by omega, by omega, ad⟩
      omega
    · intro h
      rw [h, Nat.add_zero]
      exact i2adj
  apply thetaFree G H ehf (g e) a
  refine theta_of_three G aH _ _ _ (e + 1) (i1 + 1) (P.n - i2 + 1) hp0 hp1 hp2 ?_ ?_ ?_
    (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · show (if 0 ≤ e then g (e - 0) else z) = g e
    rw [if_pos (Nat.zero_le e), Nat.sub_zero]
  · show (if (0 : ℕ) = 0 then g e else P.p (i1 - (0 - 1))) = g e
    rw [if_pos rfl]
  · show (if (0 : ℕ) = 0 then g e else P.p (i2 + (0 - 1))) = g e
    rw [if_pos rfl]
  · intro i hi
    show (if i ≤ e then g (e - i) else z) ≠ a ∧
      (G.Adj a (if i ≤ e then g (e - i) else z) ↔ i = e + 1)
    by_cases ie : i ≤ e
    · rw [if_pos ie]
      exact ⟨(ga (e - i) (by omega)).1,
        ⟨fun h => absurd h (ga (e - i) (by omega)).2, fun h => by omega⟩⟩
    · rw [if_neg ie]
      exact ⟨za, ⟨fun _ => by omega, fun _ => zN.2⟩⟩
  · intro i hi
    show (if i = 0 then g e else P.p (i1 - (i - 1))) ≠ a ∧
      (G.Adj a (if i = 0 then g e else P.p (i1 - (i - 1))) ↔ i = i1 + 1)
    by_cases iz : i = 0
    · rw [if_pos iz]
      exact ⟨(ga e le_rfl).1, ⟨fun h => absurd h (ga e le_rfl).2, fun h => by omega⟩⟩
    · rw [if_neg iz]
      refine ⟨aoff _ (by omega), ?_⟩
      rw [aP (i1 - (i - 1)) (by omega)]
      omega
  · intro i hi
    show (if i = 0 then g e else P.p (i2 + (i - 1))) ≠ a ∧
      (G.Adj a (if i = 0 then g e else P.p (i2 + (i - 1))) ↔ i = P.n - i2 + 1)
    by_cases iz : i = 0
    · rw [if_pos iz]
      exact ⟨(ga e le_rfl).1, ⟨fun h => absurd h (ga e le_rfl).2, fun h => by omega⟩⟩
    · rw [if_neg iz]
      refine ⟨aoff _ (by omega), ?_⟩
      rw [aP (i2 + (i - 1)) (by omega)]
      omega
  · intro k k1 kl k' k1' kl'
    show (if k ≤ e then g (e - k) else z) ≠ (if k' = 0 then g e else P.p (i1 - (k' - 1))) ∧
      ¬ G.Adj (if k ≤ e then g (e - k) else z) (if k' = 0 then g e else P.p (i1 - (k' - 1)))
    rw [if_neg (show ¬ k' = 0 by omega)]
    by_cases ke : k ≤ e
    · rw [if_pos ke]
      exact ⟨goff (e - k) (by omega) _ (by omega),
        gX (e - k) (by omega) _ (by omega) (Or.inl (by omega))⟩
    · rw [if_neg ke]
      refine ⟨zoff _ (by omega), fun h => ?_⟩
      have := (zc (i1 - (k' - 1)) (by omega)).mp h
      omega
  · intro k k1 kl k' k1' kl'
    show (if k ≤ e then g (e - k) else z) ≠ (if k' = 0 then g e else P.p (i2 + (k' - 1))) ∧
      ¬ G.Adj (if k ≤ e then g (e - k) else z) (if k' = 0 then g e else P.p (i2 + (k' - 1)))
    rw [if_neg (show ¬ k' = 0 by omega)]
    by_cases ke : k ≤ e
    · rw [if_pos ke]
      exact ⟨goff (e - k) (by omega) _ (by omega),
        gX (e - k) (by omega) _ (by omega) (Or.inr (by omega))⟩
    · rw [if_neg ke]
      refine ⟨zoff _ (by omega), fun h => ?_⟩
      have := (zc (i2 + (k' - 1)) (by omega)).mp h
      omega
  · intro k k1 kl k' k1' kl'
    show (if k = 0 then g e else P.p (i1 - (k - 1))) ≠
        (if k' = 0 then g e else P.p (i2 + (k' - 1))) ∧
      ¬ G.Adj (if k = 0 then g e else P.p (i1 - (k - 1)))
        (if k' = 0 then g e else P.p (i2 + (k' - 1)))
    rw [if_neg (show ¬ k = 0 by omega), if_neg (show ¬ k' = 0 by omega)]
    have h := PH.2 (i1 - (k - 1)) (i2 + (k' - 1)) (by omega) (by omega)
    refine ⟨h.1, fun ad => ?_⟩
    have := h.2.mp ad
    omega

/-- The case where the last vertex of the attachment path sees the side of `x` only. -/
theorem switch_core (thetaFree : LocalThetaFree) {H : Finset V} {a x y z : V}
    (hyp : NamingHyp G H a) (ord : IsNeighborOrdering G H a x y z)
    (P : Route G (routeW H a z) x y) {c : ℕ} (c0 : 0 < c) (cn : c + 1 < P.n)
    (zc : ∀ i, i ≤ P.n → (G.Adj z (P.p i) ↔ i = c ∨ i = c + 1))
    {g : ℕ → V} {e : ℕ} (gpath : OnPath G (routeW H a z) g (e + 1))
    (goff : ∀ j, j ≤ e → ∀ i, i ≤ P.n → g j ≠ P.p i)
    (gz : ∀ j, j ≤ e → (G.Adj z (g j) ↔ j = 0))
    (gX : ∀ j, j < e → ∀ i, i ≤ P.n → (i < c ∨ c + 1 < i) → ¬ G.Adj (g j) (P.p i))
    (fX : ∃ i, i < c ∧ G.Adj (g e) (P.p i))
    (fY : ∀ i, i ≤ P.n → c + 1 < i → ¬ G.Adj (g e) (P.p i)) :
    G.Adj (g 0) (P.p (c + 1)) ∧
      ∃ Q : Route G (routeW H a z) x y, (∃ i ≤ Q.n, Q.p i = g 0) ∧
        (∃ i ≤ Q.n, Q.p i = P.p (c + 1)) ∧
        ∀ i ≤ Q.n, G.Adj z (Q.p i) → Q.p i = g 0 ∨ Q.p i = P.p (c + 1) := by
  classical
  obtain ⟨hub, ehf, aH, card, indep, conn, nb⟩ := hyp
  obtain ⟨aP, n2⟩ := route_apex G ord indep P
  have nbr := ordering_nbr G ord
  have zN := (nbr z).mpr (Or.inr (Or.inr rfl))
  have Pp : ∀ i, i ≤ P.n → P.p i ∈ routeW H a z := fun i hi => P.path.1 i (by omega)
  have PH : OnPath G H P.p (P.n + 1) :=
    ⟨fun i hi => (mem_routeW (Pp i (by omega))).2.2, P.path.2⟩
  have zoff : ∀ i, i ≤ P.n → z ≠ P.p i := fun i hi h => (mem_routeW (Pp i hi)).1 h.symm
  have aoff : ∀ i, i ≤ P.n → P.p i ≠ a := fun i hi => (mem_routeW (Pp i hi)).2.1
  have za : z ≠ a := (G.ne_of_adj zN.2).symm
  have gW : ∀ j, j ≤ e → g j ∈ routeW H a z := fun j hj => gpath.1 j (by omega)
  have gH : OnPath G H g (e + 1) := ⟨fun j hj => (mem_routeW (gW j (by omega))).2.2, gpath.2⟩
  have ga : ∀ j, j ≤ e → g j ≠ a ∧ ¬ G.Adj a (g j) := by
    intro j hj
    refine ⟨(mem_routeW (gW j hj)).2.1, fun h => ?_⟩
    rcases (nbr (g j)).mp ⟨(mem_routeW (gW j hj)).2.2, h⟩ with h' | h' | h'
    · exact goff j hj 0 (Nat.zero_le _) (h'.trans P.first.symm)
    · exact goff j hj P.n le_rfl (h'.trans P.last.symm)
    · exact (mem_routeW (gW j hj)).1 h'
  have gzne : ∀ j, j ≤ e → g j ≠ z := fun j hj => (mem_routeW (gW j hj)).1
  have gY : ∀ j, j ≤ e → ∀ i, i ≤ P.n → c + 1 < i → ¬ G.Adj (g j) (P.p i) := by
    intro j hj i hi ci
    by_cases je : j = e
    · rw [je]
      exact fY i hi ci
    · exact gX j (by omega) i hi (Or.inr ci)
  obtain ⟨i1, ⟨i1c, i1adj⟩, i1min⟩ : ∃ i1, (i1 < c ∧ G.Adj (g e) (P.p i1)) ∧
      ∀ i, i < c → G.Adj (g e) (P.p i) → i1 ≤ i :=
    ⟨Nat.find fX, Nat.find_spec fX, fun i u v => Nat.find_min' fX ⟨u, v⟩⟩
  have gXe : ∀ j, j ≤ e → ∀ i, i ≤ i1 → (G.Adj (g j) (P.p i) ↔ j = e ∧ i = i1) := by
    intro j hj i hi
    constructor
    · intro ad
      by_cases je : j = e
      · rw [je] at ad
        have := i1min i (by omega) ad
        exact ⟨je, by omega⟩
      · exact absurd ad (gX j (by omega) i (by omega) (Or.inl (by omega)))
    · intro h
      rw [h.1, h.2]
      exact i1adj
  have zq : G.Adj z (P.p (c + 1)) := (zc (c + 1) (by omega)).mpr (Or.inr rfl)
  have qH : P.p (c + 1) ∈ H := PH.1 (c + 1) (by omega)
  have singleZ : OnPath G H (fun _ : ℕ => z) (0 + 1) :=
    ⟨fun _ _ => zN.1, fun i j ij jn => absurd jn (by omega)⟩
  -- no vertex of the path after `t` is adjacent to `q`
  have gq : ∀ j, 1 ≤ j → j ≤ e → ¬ G.Adj (g j) (P.p (c + 1)) := by
    intro j0 j01 j0e bad
    have exq : ∃ j, j ≤ e ∧ 1 ≤ j ∧ G.Adj (g j) (P.p (c + 1)) := ⟨j0, j0e, j01, bad⟩
    obtain ⟨js, ⟨jse, js1, jsadj⟩, jsmax⟩ :=
      exists_max_nat (fun j => j ≤ e ∧ 1 ≤ j ∧ G.Adj (g j) (P.p (c + 1))) (e + 1)
        (fun j h => Nat.lt_succ_of_le h.1) exq
    have hA : OnPath G H (fun i => if i = 0 then P.p (c + 1) else z) (1 + 1) := by
      refine onPath_cons G qH singleZ ?_ rfl
      intro u hu
      exact ⟨fun h => zoff (c + 1) (by omega) h.symm, ⟨fun _ => by omega, fun _ => zq.symm⟩⟩
    have hB : OnPath G H (fun i => P.p (c + 1 + i)) (P.n - (c + 1) + 1) :=
      onPath_fwd G PH (by omega)
    have inner : OnPath G H
        (fun s => if s ≤ e - js then g (js + s) else P.p (i1 - (s - (e - js + 1))))
        (e - js + i1 + 1 + 1) := by
      refine onPath_append G (onPath_fwd G gH (t := js) (l := e - js) (by omega))
        (onPath_back G PH (show i1 ≤ P.n by omega)) ?_ (by omega)
      intro s hs u hu
      refine ⟨goff (js + s) (by omega) (i1 - u) (by omega), ?_⟩
      show G.Adj (g (js + s)) (P.p (i1 - u)) ↔ s = e - js ∧ u = 0
      rw [gXe (js + s) (by omega) (i1 - u) (by omega)]
      omega
    have hC : OnPath G H
        (fun i => if i = 0 then P.p (c + 1)
          else (if i - 1 ≤ e - js then g (js + (i - 1))
            else P.p (i1 - (i - 1 - (e - js + 1))))) (e - js + i1 + 2 + 1) := by
      refine onPath_cons G qH inner ?_ (by omega)
      intro u hu
      show P.p (c + 1) ≠ (if u ≤ e - js then g (js + u) else P.p (i1 - (u - (e - js + 1)))) ∧
        (G.Adj (P.p (c + 1))
          (if u ≤ e - js then g (js + u) else P.p (i1 - (u - (e - js + 1)))) ↔ u = 0)
      by_cases ue : u ≤ e - js
      · rw [if_pos ue]
        refine ⟨fun h => goff (js + u) (by omega) (c + 1) (by omega) h.symm, ?_⟩
        constructor
        · intro ad
          have := jsmax (js + u) ⟨by omega, by omega, ad.symm⟩
          omega
        · intro h
          rw [h, Nat.add_zero]
          exact jsadj.symm
      · rw [if_neg ue]
        have h := PH.2 (i1 - (u - (e - js + 1))) (c + 1) (by omega) (by omega)
        refine ⟨fun h' => h.1 h'.symm, ?_⟩
        constructor
        · intro ad
          have := h.2.mp ad.symm
          omega
        · intro h'
          omega
    apply thetaFree G H ehf (P.p (c + 1)) a
    refine theta_of_three G aH _ _ _ 1 (P.n - (c + 1)) (e - js + i1 + 2) hA hB hC ?_ ?_ ?_
      (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · show (if (0 : ℕ) = 0 then P.p (c + 1) else z) = P.p (c + 1)
      rw [if_pos rfl]
    · show P.p (c + 1 + 0) = P.p (c + 1)
      rw [Nat.add_zero]
    · show (if (0 : ℕ) = 0 then P.p (c + 1)
        else (if 0 - 1 ≤ e - js then g (js + (0 - 1))
          else P.p (i1 - (0 - 1 - (e - js + 1))))) = P.p (c + 1)
      rw [if_pos rfl]
    · intro i hi
      show (if i = 0 then P.p (c + 1) else z) ≠ a ∧
        (G.Adj a (if i = 0 then P.p (c + 1) else z) ↔ i = 1)
      by_cases iz : i = 0
      · rw [if_pos iz]
        refine ⟨aoff _ (by omega), ?_⟩
        rw [aP (c + 1) (by omega)]
        omega
      · rw [if_neg iz]
        exact ⟨za, ⟨fun _ => by omega, fun _ => zN.2⟩⟩
    · intro i hi
      refine ⟨aoff _ (by omega), ?_⟩
      show G.Adj a (P.p (c + 1 + i)) ↔ i = P.n - (c + 1)
      rw [aP (c + 1 + i) (by omega)]
      omega
    · intro i hi
      show (if i = 0 then P.p (c + 1)
          else (if i - 1 ≤ e - js then g (js + (i - 1))
            else P.p (i1 - (i - 1 - (e - js + 1))))) ≠ a ∧
        (G.Adj a (if i = 0 then P.p (c + 1)
          else (if i - 1 ≤ e - js then g (js + (i - 1))
            else P.p (i1 - (i - 1 - (e - js + 1))))) ↔ i = e - js + i1 + 2)
      by_cases iz : i = 0
      · rw [if_pos iz]
        refine ⟨aoff _ (by omega), ?_⟩
        rw [aP (c + 1) (by omega)]
        omega
      · rw [if_neg iz]
        by_cases ie : i - 1 ≤ e - js
        · rw [if_pos ie]
          exact ⟨(ga _ (by omega)).1,
            ⟨fun h => absurd h (ga _ (by omega)).2, fun h => by omega⟩⟩
        · rw [if_neg ie]
          refine ⟨aoff _ (by omega), ?_⟩
          rw [aP (i1 - (i - 1 - (e - js + 1))) (by omega)]
          omega
    · intro k k1 kl k' k1' kl'
      show (if k = 0 then P.p (c + 1) else z) ≠ P.p (c + 1 + k') ∧
        ¬ G.Adj (if k = 0 then P.p (c + 1) else z) (P.p (c + 1 + k'))
      rw [if_neg (show ¬ k = 0 by omega)]
      refine ⟨zoff _ (by omega), fun h => ?_⟩
      have := (zc (c + 1 + k') (by omega)).mp h
      omega
    · intro k k1 kl k' k1' kl'
      show (if k = 0 then P.p (c + 1) else z) ≠
          (if k' = 0 then P.p (c + 1)
            else (if k' - 1 ≤ e - js then g (js + (k' - 1))
              else P.p (i1 - (k' - 1 - (e - js + 1))))) ∧
        ¬ G.Adj (if k = 0 then P.p (c + 1) else z)
          (if k' = 0 then P.p (c + 1)
            else (if k' - 1 ≤ e - js then g (js + (k' - 1))
              else P.p (i1 - (k' - 1 - (e - js + 1)))))
      rw [if_neg (show ¬ k = 0 by omega), if_neg (show ¬ k' = 0 by omega)]
      by_cases ke : k' - 1 ≤ e - js
      · rw [if_pos ke]
        refine ⟨fun h => gzne _ (by omega) h.symm, fun h => ?_⟩
        have := (gz (js + (k' - 1)) (by omega)).mp h
        omega
      · rw [if_neg ke]
        refine ⟨zoff _ (by omega), fun h => ?_⟩
        have := (zc (i1 - (k' - 1 - (e - js + 1))) (by omega)).mp h
        omega
    · intro k k1 kl k' k1' kl'
      show P.p (c + 1 + k) ≠
          (if k' = 0 then P.p (c + 1)
            else (if k' - 1 ≤ e - js then g (js + (k' - 1))
              else P.p (i1 - (k' - 1 - (e - js + 1))))) ∧
        ¬ G.Adj (P.p (c + 1 + k))
          (if k' = 0 then P.p (c + 1)
            else (if k' - 1 ≤ e - js then g (js + (k' - 1))
              else P.p (i1 - (k' - 1 - (e - js + 1)))))
      rw [if_neg (show ¬ k' = 0 by omega)]
      by_cases ke : k' - 1 ≤ e - js
      · rw [if_pos ke]
        exact ⟨fun h => goff _ (by omega) _ (by omega) h.symm,
          fun h => gY _ (by omega) _ (by omega) (by omega) h.symm⟩
      · rw [if_neg ke]
        have h := PH.2 (i1 - (k' - 1 - (e - js + 1))) (c + 1 + k) (by omega) (by omega)
        refine ⟨fun h' => h.1 h'.symm, fun ad => ?_⟩
        have := h.2.mp ad.symm
        omega
  -- `t` is adjacent to `q`: otherwise `z` is a loaded pyramid corner
  have tq : G.Adj (g 0) (P.p (c + 1)) := by
    by_contra ntq
    have gqall : ∀ j, j ≤ e → ¬ G.Adj (g j) (P.p (c + 1)) := by
      intro j hj
      by_cases j0 : j = 0
      · rw [j0]
        exact ntq
      · exact gq j (by omega) hj
    have path1 : OnPath G H (fun i => if i = 0 then a else P.p (i - 1)) (c + 1 + 1) := by
      refine onPath_cons G aH (q := P.p) (b := c)
        ⟨fun i hi => PH.1 i (by omega), fun i j ij jn => PH.2 i j ij (by omega)⟩ ?_ (by omega)
      intro u hu
      refine ⟨fun h => aoff u (by omega) h.symm, ?_⟩
      rw [aP u (by omega)]
      omega
    have backP := onPath_back G PH (le_refl P.n)
    have path3 : OnPath G H (fun i => if i = 0 then a else P.p (P.n - (i - 1)))
        (P.n - c + 1) := by
      refine onPath_cons G aH (q := fun s => P.p (P.n - s)) (b := P.n - c - 1)
        ⟨fun i hi => backP.1 i (by omega), fun i j ij jn => backP.2 i j ij (by omega)⟩ ?_
        (by omega)
      intro u hu
      refine ⟨fun h => aoff (P.n - u) (by omega) h.symm, ?_⟩
      show G.Adj a (P.p (P.n - u)) ↔ u = 0
      rw [aP (P.n - u) (by omega)]
      omega
    have first1 : (fun i => if i = 0 then a else P.p (i - 1)) 0 = a := if_pos rfl
    have first3 : (fun i => if i = 0 then a else P.p (P.n - (i - 1))) 0 = a := if_pos rfl
    have last1 : (fun i => if i = 0 then a else P.p (i - 1)) (c + 1) = P.p c := by
      show (if c + 1 = 0 then a else P.p (c + 1 - 1)) = P.p c
      rw [if_neg (Nat.succ_ne_zero c), Nat.add_sub_cancel]
    have last3 : (fun i => if i = 0 then a else P.p (P.n - (i - 1))) (P.n - c) =
        P.p (c + 1) := by
      show (if P.n - c = 0 then a else P.p (P.n - (P.n - c - 1))) = P.p (c + 1)
      rw [if_neg (show ¬ P.n - c = 0 by omega), show P.n - (P.n - c - 1) = c + 1 by omega]
    have off1 : ∀ i ≤ c + 1, z ≠ (fun i => if i = 0 then a else P.p (i - 1)) i ∧
        (G.Adj z ((fun i => if i = 0 then a else P.p (i - 1)) i) ↔ i = 0 ∨ i = c + 1) := by
      intro i hi
      show z ≠ (if i = 0 then a else P.p (i - 1)) ∧
        (G.Adj z (if i = 0 then a else P.p (i - 1)) ↔ i = 0 ∨ i = c + 1)
      by_cases iz : i = 0
      · rw [if_pos iz]
        exact ⟨za, ⟨fun _ => Or.inl iz, fun _ => zN.2.symm⟩⟩
      · rw [if_neg iz]
        refine ⟨zoff _ (by omega), ?_⟩
        rw [zc (i - 1) (by omega)]
        omega
    have off3 : ∀ j ≤ P.n - c, z ≠ (fun i => if i = 0 then a else P.p (P.n - (i - 1))) j ∧
        (G.Adj z ((fun i => if i = 0 then a else P.p (P.n - (i - 1))) j) ↔
          j = 0 ∨ j = P.n - c) := by
      intro i hi
      show z ≠ (if i = 0 then a else P.p (P.n - (i - 1))) ∧
        (G.Adj z (if i = 0 then a else P.p (P.n - (i - 1))) ↔ i = 0 ∨ i = P.n - c)
      by_cases iz : i = 0
      · rw [if_pos iz]
        exact ⟨za, ⟨fun _ => Or.inl iz, fun _ => zN.2.symm⟩⟩
      · rw [if_neg iz]
        refine ⟨zoff _ (by omega), ?_⟩
        rw [zc (P.n - (i - 1)) (by omega)]
        omega
    have apart : ∀ i, 1 ≤ i → i ≤ c + 1 → ∀ j, 1 ≤ j → j ≤ P.n - c →
        (fun i => if i = 0 then a else P.p (i - 1)) i ≠
          (fun i => if i = 0 then a else P.p (P.n - (i - 1))) j ∧
        (G.Adj ((fun i => if i = 0 then a else P.p (i - 1)) i)
          ((fun i => if i = 0 then a else P.p (P.n - (i - 1))) j) ↔
          i = c + 1 ∧ j = P.n - c) := by
      intro i i1' ic j j1 jc
      show (if i = 0 then a else P.p (i - 1)) ≠ (if j = 0 then a else P.p (P.n - (j - 1))) ∧
        (G.Adj (if i = 0 then a else P.p (i - 1))
          (if j = 0 then a else P.p (P.n - (j - 1))) ↔ i = c + 1 ∧ j = P.n - c)
      rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ j = 0 by omega)]
      have h := PH.2 (i - 1) (P.n - (j - 1)) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega
    have fresh : ∀ i ≤ e, ∀ j ≤ c + 1,
        g i ≠ (fun i => if i = 0 then a else P.p (i - 1)) j := by
      intro i hi j hj
      show g i ≠ (if j = 0 then a else P.p (j - 1))
      by_cases jz : j = 0
      · rw [if_pos jz]
        exact (ga i hi).1
      · rw [if_neg jz]
        exact goff i hi _ (by omega)
    have clear : ∀ i ≤ e, ∀ j ≤ P.n - c,
        g i ≠ (fun i => if i = 0 then a else P.p (P.n - (i - 1))) j ∧
        ¬ G.Adj (g i) ((fun i => if i = 0 then a else P.p (P.n - (i - 1))) j) := by
      intro i hi j hj
      show g i ≠ (if j = 0 then a else P.p (P.n - (j - 1))) ∧
        ¬ G.Adj (g i) (if j = 0 then a else P.p (P.n - (j - 1)))
      by_cases jz : j = 0
      · rw [if_pos jz]
        exact ⟨(ga i hi).1, fun h => (ga i hi).2 h.symm⟩
      · rw [if_neg jz]
        by_cases jq : P.n - (j - 1) = c + 1
        · rw [jq]
          exact ⟨goff i hi _ (by omega), gqall i hi⟩
        · exact ⟨goff i hi _ (by omega), gY i hi _ (by omega) (by omega)⟩
    have atC : ∀ i ≤ e, g i ≠ z ∧ (G.Adj z (g i) ↔ i = 0) :=
      fun i hi => ⟨gzne i hi, gz i hi⟩
    have touch : ∃ j, 1 ≤ j ∧ j < c + 1 ∧
        G.Adj (g e) ((fun i => if i = 0 then a else P.p (i - 1)) j) := by
      refine ⟨i1 + 1, by omega, by omega, ?_⟩
      show G.Adj (g e) (if i1 + 1 = 0 then a else P.p (i1 + 1 - 1))
      rw [if_neg (Nat.succ_ne_zero i1), Nat.add_sub_cancel]
      exact i1adj
    have prior : ∀ i < e, ∀ j < c + 1,
        ¬ G.Adj (g i) ((fun i => if i = 0 then a else P.p (i - 1)) j) := by
      intro i hi j hj
      show ¬ G.Adj (g i) (if j = 0 then a else P.p (j - 1))
      by_cases jz : j = 0
      · rw [if_pos jz]
        exact fun h => (ga i (by omega)).2 h.symm
      · rw [if_neg jz]
        exact gX i hi _ (by omega) (Or.inl (by omega))
    exact hub z zN.1 (Or.inr ⟨a, P.p c, P.p (c + 1),
      ⟨c + 1, _, P.n - c, _, zN.1, path1, path3, first1, last1, first3, last3,
        by omega, by omega, off1, off3, apart⟩,
      g, e, ⟨gH, fresh, clear, atC, touch, prior⟩⟩)
  -- the new path
  have preW : OnPath G (routeW H a z) P.p (i1 + 1) :=
    ⟨fun i hi => Pp i (by omega), fun i j ij jn => P.path.2 i j ij (by omega)⟩
  have ab : OnPath G (routeW H a z)
      (fun s => if s ≤ i1 then P.p s else g (e - (s - (i1 + 1)))) (i1 + e + 1 + 1) := by
    refine onPath_append G preW (onPath_back G gpath (le_refl e)) ?_ (by omega)
    intro s hs u hu
    refine ⟨fun h => goff (e - u) (by omega) s (by omega) h.symm, ?_⟩
    show G.Adj (P.p s) (g (e - u)) ↔ s = i1 ∧ u = 0
    constructor
    · intro ad
      have := (gXe (e - u) (by omega) s hs).mp ad.symm
      omega
    · intro h
      exact ((gXe (e - u) (by omega) s hs).mpr (by omega)).symm
  obtain ⟨N, hN⟩ : ∃ N, N = i1 + e + 1 + (P.n - (c + 1)) + 1 := ⟨_, rfl⟩
  obtain ⟨Qf, hQf⟩ : ∃ Qf : ℕ → V, Qf = fun s =>
      if s ≤ i1 + e + 1 then (if s ≤ i1 then P.p s else g (e - (s - (i1 + 1))))
      else P.p (c + 1 + (s - (i1 + e + 1 + 1))) := ⟨_, rfl⟩
  have qpath : OnPath G (routeW H a z) Qf (N + 1) := by
    rw [hQf, hN]
    refine onPath_append G ab
      (onPath_fwd G P.path (t := c + 1) (l := P.n - (c + 1)) (by omega)) ?_ (by omega)
    intro s hs u hu
    show (if s ≤ i1 then P.p s else g (e - (s - (i1 + 1)))) ≠ P.p (c + 1 + u) ∧
      (G.Adj (if s ≤ i1 then P.p s else g (e - (s - (i1 + 1)))) (P.p (c + 1 + u)) ↔
        s = i1 + e + 1 ∧ u = 0)
    by_cases si : s ≤ i1
    · rw [if_pos si]
      have h := P.path.2 s (c + 1 + u) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega
    · rw [if_neg si]
      refine ⟨goff _ (by omega) _ (by omega), ?_⟩
      constructor
      · intro ad
        by_cases u0 : u = 0
        · rw [u0, Nat.add_zero] at ad
          by_cases j0 : e - (s - (i1 + 1)) = 0
          · exact ⟨by omega, u0⟩
          · exact absurd ad (gq _ (by omega) (by omega))
        · exact absurd ad (gY _ (by omega) _ (by omega) (by omega))
      · intro h
        rw [h.1, h.2, show e - (i1 + e + 1 - (i1 + 1)) = 0 by omega, Nat.add_zero]
        exact tq
  have Qa : ∀ s, s ≤ i1 → Qf s = P.p s := by
    intro s h
    rw [hQf]
    show (if s ≤ i1 + e + 1 then (if s ≤ i1 then P.p s else g (e - (s - (i1 + 1))))
      else P.p (c + 1 + (s - (i1 + e + 1 + 1)))) = P.p s
    rw [if_pos (show s ≤ i1 + e + 1 by omega), if_pos h]
  have Qb : ∀ s, i1 < s → s ≤ i1 + e + 1 → Qf s = g (e - (s - (i1 + 1))) := by
    intro s h h'
    rw [hQf]
    show (if s ≤ i1 + e + 1 then (if s ≤ i1 then P.p s else g (e - (s - (i1 + 1))))
      else P.p (c + 1 + (s - (i1 + e + 1 + 1)))) = g (e - (s - (i1 + 1)))
    rw [if_pos h', if_neg (show ¬ s ≤ i1 by omega)]
  have Qc : ∀ s, i1 + e + 1 < s → Qf s = P.p (c + 1 + (s - (i1 + e + 1 + 1))) := by
    intro s h
    rw [hQf]
    show (if s ≤ i1 + e + 1 then (if s ≤ i1 then P.p s else g (e - (s - (i1 + 1))))
      else P.p (c + 1 + (s - (i1 + e + 1 + 1)))) = P.p (c + 1 + (s - (i1 + e + 1 + 1)))
    rw [if_neg (show ¬ s ≤ i1 + e + 1 by omega)]
  have qfirst : Qf 0 = x := (Qa 0 (Nat.zero_le _)).trans P.first
  have qlast : Qf N = y := by
    rw [Qc N (by omega), show c + 1 + (N - (i1 + e + 1 + 1)) = P.n by omega]
    exact P.last
  refine ⟨tq, ⟨N, Qf, qpath, qfirst, qlast⟩,
    ⟨i1 + e + 1, show i1 + e + 1 ≤ N by omega, ?_⟩,
    ⟨i1 + e + 2, show i1 + e + 2 ≤ N by omega, ?_⟩, ?_⟩
  · show Qf (i1 + e + 1) = g 0
    rw [Qb _ (by omega) (by omega), show e - (i1 + e + 1 - (i1 + 1)) = 0 by omega]
  · show Qf (i1 + e + 2) = P.p (c + 1)
    rw [Qc _ (by omega), show c + 1 + (i1 + e + 2 - (i1 + e + 1 + 1)) = c + 1 by omega]
  · intro s hs ad
    have hs' : s ≤ N := hs
    have ad' : G.Adj z (Qf s) := ad
    show Qf s = g 0 ∨ Qf s = P.p (c + 1)
    by_cases s1 : s ≤ i1
    · rw [Qa s s1] at ad'
      have := (zc s (by omega)).mp ad'
      omega
    · by_cases s2 : s ≤ i1 + e + 1
      · rw [Qb s (by omega) s2] at ad' ⊢
        have := (gz _ (by omega)).mp ad'
        left
        rw [this]
      · rw [Qc s (by omega)] at ad' ⊢
        have := (zc _ (by omega)).mp ad'
        right
        rw [show c + 1 + (s - (i1 + e + 1 + 1)) = c + 1 by omega]

end Core

/-- lem:route-switch, paper.tex 2329-2332, given that even-hole-free induced subgraphs contain
no theta. -/
theorem routeSwitch_of (thetaFree : LocalThetaFree) : Statement.routeSwitch := by
  intro V _ _ G _ H a x y z hyp ord P sees
  classical
  obtain ⟨c, c0, cn, zc⟩ := pathNeighbors_of thetaFree G H a x y z hyp ord P sees
  refine ⟨c, by omega, zc, ?_⟩
  intro t tW tp tq zt reach
  obtain ⟨g, d, gpath, g0, gz, i0, hi0, side, gd⟩ := reach
  have d1 : 1 ≤ d := by
    by_contra h
    have dz : d = 0 := by omega
    rw [dz, g0] at gd
    rw [gd] at zt
    have := (zc i0 hi0).mp zt
    omega
  have ex : ∃ j, j < d ∧ ∃ i, i ≤ P.n ∧ (i < c ∨ c + 1 < i) ∧ G.Adj (g j) (P.p i) := by
    refine ⟨d - 1, by omega, i0, hi0, side, ?_⟩
    rw [← gd]
    exact (gpath.2 (d - 1) d (by omega) (by omega)).2.mpr (by omega)
  obtain ⟨e, ⟨ed, i3, hi3, side3, adj3⟩, emin⟩ : ∃ e,
      (e < d ∧ ∃ i, i ≤ P.n ∧ (i < c ∨ c + 1 < i) ∧ G.Adj (g e) (P.p i)) ∧
      ∀ j, j < d → (∃ i, i ≤ P.n ∧ (i < c ∨ c + 1 < i) ∧ G.Adj (g j) (P.p i)) → e ≤ j :=
    ⟨Nat.find ex, Nat.find_spec ex, fun j u v => Nat.find_min' ex ⟨u, v⟩⟩
  have gX : ∀ j, j < e → ∀ i, i ≤ P.n → (i < c ∨ c + 1 < i) → ¬ G.Adj (g j) (P.p i) := by
    intro j hj i hi s ad
    have := emin j (by omega) ⟨i, hi, s, ad⟩
    omega
  have gz' : ∀ j, j ≤ e → (G.Adj z (g j) ↔ j = 0) := fun j hj => gz j (by omega)
  have goff : ∀ j, j ≤ e → ∀ i, i ≤ P.n → g j ≠ P.p i := by
    intro j hj i hi h
    by_cases ic : i = c ∨ i = c + 1
    · have zj : G.Adj z (g j) := by
        rw [h]
        exact (zc i hi).mpr ic
      have j0 := (gz j (by omega)).mp zj
      rw [j0, g0] at h
      rcases ic with ic | ic
      · rw [ic] at h
        exact tp h
      · rw [ic] at h
        exact tq h
    · by_cases j0 : j = 0
      · rw [j0, g0] at h
        rw [h] at zt
        exact ic ((zc i hi).mp zt)
      · have ad := (gpath.2 (j - 1) j (by omega) (by omega)).2.mpr (by omega)
        rw [h] at ad
        have := emin (j - 1) (by omega) ⟨i, hi, by omega, ad⟩
        omega
  have gpath' : OnPath G (routeW H a z) g (e + 1) :=
    ⟨fun j hj => gpath.1 j (by omega), fun i j ij jn => gpath.2 i j ij (by omega)⟩
  by_cases fY : ∃ i, i ≤ P.n ∧ c + 1 < i ∧ G.Adj (g e) (P.p i)
  · by_cases fX : ∃ i, i < c ∧ G.Adj (g e) (P.p i)
    · exact (switch_both G thetaFree hyp ord P c0 cn zc gpath' goff gz' gX fX fY).elim
    · -- the mirror image
      have ord' : IsNeighborOrdering G H a y x z := by
        obtain ⟨hN, xy, xz, yz⟩ := ord
        refine ⟨?_, xy.symm, yz, xz⟩
        rw [hN]
        exact Finset.insert_comm x y {z}
      have zc' : ∀ i, i ≤ (routeRev G P).n →
          (G.Adj z ((routeRev G P).p i) ↔ i = P.n - c - 1 ∨ i = P.n - c - 1 + 1) := by
        intro i hi
        have hi' : i ≤ P.n := hi
        show G.Adj z (P.p (P.n - i)) ↔ i = P.n - c - 1 ∨ i = P.n - c - 1 + 1
        rw [zc (P.n - i) (by omega)]
        omega
      have goff' : ∀ j, j ≤ e → ∀ i, i ≤ (routeRev G P).n → g j ≠ (routeRev G P).p i :=
        fun j hj i hi => goff j hj (P.n - i) (Nat.sub_le _ _)
      have gX' : ∀ j, j < e → ∀ i, i ≤ (routeRev G P).n →
          (i < P.n - c - 1 ∨ P.n - c - 1 + 1 < i) → ¬ G.Adj (g j) ((routeRev G P).p i) := by
        intro j hj i hi s
        have hi' : i ≤ P.n := hi
        exact gX j hj (P.n - i) (by omega) (by omega)
      have fX' : ∃ i, i < P.n - c - 1 ∧ G.Adj (g e) ((routeRev G P).p i) := by
        obtain ⟨i, hi, ci, ad⟩ := fY
        refine ⟨P.n - i, by omega, ?_⟩
        show G.Adj (g e) (P.p (P.n - (P.n - i)))
        rw [show P.n - (P.n - i) = i by omega]
        exact ad
      have fY' : ∀ i, i ≤ (routeRev G P).n → P.n - c - 1 + 1 < i →
          ¬ G.Adj (g e) ((routeRev G P).p i) := by
        intro i hi ci ad
        have hi' : i ≤ P.n := hi
        exact fX ⟨P.n - i, by omega, ad⟩
      have cn' : P.n - c - 1 + 1 < (routeRev G P).n := by
        show P.n - c - 1 + 1 < P.n
        omega
      obtain ⟨adj, Q, ht, hq, only⟩ := switch_core G thetaFree hyp ord' (routeRev G P)
        (c := P.n - c - 1) (by omega) cn' zc' gpath' goff' gz' gX' fX' fY'
      have adj' : G.Adj (g 0) (P.p (P.n - (P.n - c - 1 + 1))) := adj
      rw [show P.n - (P.n - c - 1 + 1) = c by omega, g0] at adj'
      have qe : (routeRev G P).p (P.n - c - 1 + 1) = P.p c := by
        show P.p (P.n - (P.n - c - 1 + 1)) = P.p c
        rw [show P.n - (P.n - c - 1 + 1) = c by omega]
      rw [g0] at ht
      rw [qe] at hq
      rw [qe, g0] at only
      refine ⟨Or.inl adj', routeRev G Q, P.p c, Or.inl rfl, ?_, ?_, ?_⟩
      · obtain ⟨i, hi, h⟩ := ht
        refine ⟨Q.n - i, Nat.sub_le _ _, ?_⟩
        show Q.p (Q.n - (Q.n - i)) = t
        rw [show Q.n - (Q.n - i) = i by omega]
        exact h
      · obtain ⟨i, hi, h⟩ := hq
        refine ⟨Q.n - i, Nat.sub_le _ _, ?_⟩
        show Q.p (Q.n - (Q.n - i)) = P.p c
        rw [show Q.n - (Q.n - i) = i by omega]
        exact h
      · intro i hi ad
        exact only (Q.n - i) (Nat.sub_le _ _) ad
  · have fX : ∃ i, i < c ∧ G.Adj (g e) (P.p i) := by
      rcases side3 with s | s
      · exact ⟨i3, s, adj3⟩
      · exact absurd ⟨i3, hi3, s, adj3⟩ fY
    obtain ⟨adj, Q, ht, hq, only⟩ := switch_core G thetaFree hyp ord P c0 cn zc gpath' goff
      gz' gX fX (fun i hi ci ad => fY ⟨i, hi, ci, ad⟩)
    rw [g0] at adj ht only
    exact ⟨Or.inr adj, Q, P.p (c + 1), Or.inr rfl, ht, hq, only⟩

end Sec6

end EHFPaper
