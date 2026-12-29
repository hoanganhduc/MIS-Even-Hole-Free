import Statements.PaperSec6

/-!
# Proofs for Section 6: the connector lemma and two in-text assertions

`EHFPaper.connector_holds : Cited.connector` (lem:connector, paper.tex 2072-2080), proved as in
its source: a path between two of the three vertices through `M`; if the third vertex sees its
interior, the interior is `M`; otherwise a path from the third vertex attaches to the interior
at one vertex, at two adjacent vertices, or (impossible by minimality) at two nonadjacent ones.

`armPyramid_holds` (paper.tex 1998-2001): an arm gives a pyramid with apex `a`.
`routesFirstVertices_holds` (paper.tex 1972): the first vertices of three pairwise disjoint,
pairwise anticomplete paths are distinct and pairwise nonadjacent.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

/-! ## Tools -/

theorem fin3_cases : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by
  decide

theorem fin3_fun {α : Type*} (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a b c : α) : ∃ f : Fin 3 → α, f i = a ∧ f j = b ∧ f k = c :=
  ⟨fun l => if l = i then a else if l = j then b else c, by simp, by simp [ij.symm],
    by simp [ik.symm, jk.symm]⟩

theorem exists_max_nat (P : ℕ → Prop) :
    ∀ L : ℕ, (∀ t, P t → t < L) → (∃ t, P t) → ∃ t, P t ∧ ∀ s, P s → s ≤ t := by
  classical
  intro L
  induction L with
  | zero =>
    intro bound ex
    obtain ⟨t, ht⟩ := ex
    exact absurd (bound t ht) (Nat.not_lt_zero t)
  | succ L ih =>
    intro bound ex
    by_cases h : P L
    · refine ⟨L, h, ?_⟩
      intro s hs
      have := bound s hs
      omega
    · apply ih _ ex
      intro t ht
      have h1 := bound t ht
      have h2 : t ≠ L := fun e => h (e ▸ ht)
      omega

section Paths

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem onPath_inj {J : Finset V} {p : ℕ → V} {n i j : ℕ} (path : OnPath G J p n)
    (hi : i < n) (hj : j < n) (e : p i = p j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact absurd e (path.2 i j lt hj).1
  · exact eq
  · exact absurd e.symm (path.2 j i gt hi).1

theorem onPath_of_chordless {J : Finset V} {g : ℕ → V} {L : ℕ}
    (inJ : ∀ k, k ≤ L → g k ∈ J) (step : ∀ k, k < L → G.Adj (g k) (g (k + 1)))
    (inj : ∀ i j, i ≤ L → j ≤ L → g i = g j → i = j)
    (chord : ∀ i j, i + 2 ≤ j → j ≤ L → ¬ G.Adj (g i) (g j)) : OnPath G J g (L + 1) := by
  refine ⟨fun i hi => inJ i (by omega), ?_⟩
  intro i j ij jn
  constructor
  · intro e
    have := inj i j (by omega) (by omega) e
    omega
  · constructor
    · intro adj
      by_contra ne
      exact chord i j (by omega) (by omega) adj
    · intro e
      subst e
      exact step i (by omega)

theorem onPath_back {J : Finset V} {p : ℕ → V} {n t : ℕ} (path : OnPath G J p (n + 1))
    (h : t ≤ n) : OnPath G J (fun s => p (t - s)) (t + 1) := by
  refine ⟨fun s hs => path.1 (t - s) (by omega), ?_⟩
  intro a b ab bn
  have h2 := path.2 (t - b) (t - a) (by omega) (by omega)
  constructor
  · intro e
    exact h2.1 e.symm
  · constructor
    · intro ad
      have := h2.2.mp ad.symm
      omega
    · intro e
      exact (h2.2.mpr (by omega)).symm

theorem onPath_fwd {J : Finset V} {p : ℕ → V} {n t l : ℕ} (path : OnPath G J p (n + 1))
    (h : t + l ≤ n) : OnPath G J (fun s => p (t + s)) (l + 1) := by
  refine ⟨fun s hs => path.1 (t + s) (by omega), ?_⟩
  intro a b ab bn
  have h2 := path.2 (t + a) (t + b) (by omega) (by omega)
  constructor
  · exact h2.1
  · constructor
    · intro ad
      have := h2.2.mp ad
      omega
    · intro e
      exact h2.2.mpr (by omega)

theorem onPath_append {J : Finset V} {p q : ℕ → V} {a b N : ℕ}
    (hp : OnPath G J p (a + 1)) (hq : OnPath G J q (b + 1))
    (cross : ∀ i ≤ a, ∀ j ≤ b, p i ≠ q j ∧ (G.Adj (p i) (q j) ↔ i = a ∧ j = 0))
    (hN : N = a + b + 2) :
    OnPath G J (fun s => if s ≤ a then p s else q (s - (a + 1))) N := by
  subst hN
  constructor
  · intro s hs
    show (if s ≤ a then p s else q (s - (a + 1))) ∈ J
    by_cases c : s ≤ a
    · rw [if_pos c]
      exact hp.1 s (by omega)
    · rw [if_neg c]
      exact hq.1 _ (by omega)
  · intro i j ij jn
    show (if i ≤ a then p i else q (i - (a + 1))) ≠ (if j ≤ a then p j else q (j - (a + 1))) ∧
      (G.Adj (if i ≤ a then p i else q (i - (a + 1)))
        (if j ≤ a then p j else q (j - (a + 1))) ↔ i + 1 = j)
    by_cases ci : i ≤ a
    · by_cases cj : j ≤ a
      · rw [if_pos ci, if_pos cj]
        exact hp.2 i j ij (by omega)
      · rw [if_pos ci, if_neg cj]
        have h := cross i ci (j - (a + 1)) (by omega)
        refine ⟨h.1, ?_⟩
        rw [h.2]
        omega
    · have cj : ¬ j ≤ a := by omega
      rw [if_neg ci, if_neg cj]
      have h := hq.2 (i - (a + 1)) (j - (a + 1)) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega

theorem onPath_cons {J : Finset V} {q : ℕ → V} {b N : ℕ} {c : V}
    (hc : c ∈ J) (hq : OnPath G J q (b + 1))
    (cross : ∀ u ≤ b, c ≠ q u ∧ (G.Adj c (q u) ↔ u = 0)) (hN : N = b + 2) :
    OnPath G J (fun s => if s = 0 then c else q (s - 1)) N := by
  subst hN
  constructor
  · intro s hs
    show (if s = 0 then c else q (s - 1)) ∈ J
    by_cases z : s = 0
    · rw [if_pos z]
      exact hc
    · rw [if_neg z]
      exact hq.1 _ (by omega)
  · intro i j ij jn
    show (if i = 0 then c else q (i - 1)) ≠ (if j = 0 then c else q (j - 1)) ∧
      (G.Adj (if i = 0 then c else q (i - 1)) (if j = 0 then c else q (j - 1)) ↔ i + 1 = j)
    have jz : ¬ j = 0 := by omega
    rw [if_neg jz]
    by_cases iz : i = 0
    · rw [if_pos iz]
      have h := cross (j - 1) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega
    · rw [if_neg iz]
      have h := hq.2 (i - 1) (j - 1) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega

end Paths

/-! ## The connector lemma -/

section Connector

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {J M : Finset V} {x : Fin 3 → V}

theorem mem_cover {pth : Fin 3 → ℕ → V} {len : Fin 3 → ℕ} {v : V} :
    v ∈ (Finset.univ.biUnion fun l : Fin 3 => pathVertices (pth l) (len l)) \
        Finset.univ.image x ↔
      (∃ l s, s ≤ len l ∧ v = pth l s) ∧ ∀ l, v ≠ x l := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, _, hv⟩, hx⟩
    obtain ⟨s, _, hs, e⟩ := mem_pathPortion.mp hv
    exact ⟨⟨l, s, by omega, e⟩, fun l' e' => hx ⟨l', Finset.mem_univ _, e'.symm⟩⟩
  · rintro ⟨⟨l, s, hs, e⟩, hx⟩
    exact ⟨⟨l, Finset.mem_univ _, mem_pathPortion.mpr ⟨s, Nat.zero_le _, by omega, e⟩⟩,
      fun ⟨l', _, e'⟩ => hx l' e'.symm⟩

theorem connectorB_mk (c : V) (cM : c ∈ M) (pth : Fin 3 → ℕ → V) (len : Fin 3 → ℕ)
    (hp : ∀ l, OnPath G J (pth l) (len l + 1)) (h0 : ∀ l, pth l 0 = c)
    (h1 : ∀ l, pth l (len l) = x l)
    (cover : M = (Finset.univ.biUnion fun l => pathVertices (pth l) (len l)) \
      Finset.univ.image x)
    (cross : ∀ i j, i ≠ j → ∀ k, 1 ≤ k → k ≤ len i → ∀ l, 1 ≤ l → l ≤ len j →
      pth i k ≠ pth j l ∧ ¬ G.Adj (pth i k) (pth j l)) : Cited.ConnectorB G J x M :=
  ⟨c, cM, fun l => ⟨len l, pth l, hp l, h0 l, h1 l⟩, cover, cross⟩

theorem connectorC_mk (c : Fin 3 → V) (cM : ∀ l, c l ∈ M) (pth : Fin 3 → ℕ → V)
    (len : Fin 3 → ℕ)
    (hp : ∀ l, OnPath G J (pth l) (len l + 1)) (h0 : ∀ l, pth l 0 = c l)
    (h1 : ∀ l, pth l (len l) = x l)
    (cover : M = (Finset.univ.biUnion fun l => pathVertices (pth l) (len l)) \
      Finset.univ.image x)
    (cross : ∀ i j, i ≠ j → ∀ k ≤ len i, ∀ l ≤ len j,
      pth i k ≠ pth j l ∧ (G.Adj (pth i k) (pth j l) ↔ k = 0 ∧ l = 0)) :
    Cited.ConnectorC G J x M :=
  ⟨c, cM, fun l => ⟨len l, pth l, hp l, h0 l, h1 l⟩, cover, cross⟩

/-- A path between two of the three vertices with interior in `M`. -/
theorem connector_path (hJ : ∀ i, x i ∈ J) (conn : Cited.ConnectsThree G J x M)
    (i j : Fin 3) :
    ∃ (g : ℕ → V) (L : ℕ), OnPath G J g (L + 1) ∧ g 0 = x i ∧ g L = x j ∧
      ∀ t, 0 < t → t < L → g t ∈ M := by
  classical
  obtain ⟨Msub, Mconn, Mnbr⟩ := conn
  have MJ : M ⊆ J := fun v h => (Finset.mem_sdiff.mp (Msub h)).1
  obtain ⟨mi, miM, miadj⟩ := Mnbr i
  obtain ⟨mj, mjM, mjadj⟩ := Mnbr j
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ z, P z ↔ (z = x i ∨ z = x j ∨ z ∈ M) :=
    ⟨fun z => z = x i ∨ z = x j ∨ z ∈ M, fun _ => Iff.rfl⟩
  have r1 : Reach G P mi mj :=
    walk_lift G (Mconn.2 mi miM mj mjM) (fun u hu => (hP u).mpr (Or.inr (Or.inr hu)))
  have r0 : Reach G P (x i) mi :=
    reach_step G P (reach_refl G P ((hP _).mpr (Or.inl rfl)))
      ((hP _).mpr (Or.inr (Or.inr miM))) miadj
  have r2 : Reach G P (x i) (x j) :=
    reach_step G P (walk_join G r0 r1) ((hP _).mpr (Or.inr (Or.inl rfl))) mjadj.symm
  obtain ⟨L, g, g0, gL, gP, step, inj, chord⟩ := exists_chordless G P r2
  have inJ : ∀ k, k ≤ L → g k ∈ J := by
    intro k hk
    rcases (hP _).mp (gP k hk) with e | e | h
    · rw [e]
      exact hJ i
    · rw [e]
      exact hJ j
    · exact MJ h
  refine ⟨g, L, onPath_of_chordless G inJ step inj chord, g0, gL, ?_⟩
  intro t t0 tL
  rcases (hP _).mp (gP t (by omega)) with e | e | h
  · have := inj t 0 (by omega) (by omega) (e.trans g0.symm)
    omega
  · have := inj t L (by omega) le_rfl (e.trans gL.symm)
    omega
  · exact h

/-- The third vertex has a neighbor in the interior of the path: outcome (a) or (b). -/
theorem connector_interior (hinj : Function.Injective x)
    (hJ : ∀ i, x i ∈ J) (hnon : ∀ i j, ¬ G.Adj (x i) (x j))
    (conn : Cited.ConnectsThree G J x M)
    (hmin : ∀ M', M' ⊆ M → Cited.ConnectsThree G J x M' → M' = M)
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {g : ℕ → V} {L : ℕ}
    (path : OnPath G J g (L + 1)) (g0 : g 0 = x i) (gL : g L = x j)
    (inM : ∀ t, 0 < t → t < L → g t ∈ M) {t : ℕ} (t0 : 0 < t) (tL : t < L)
    (adj : G.Adj (x k) (g t)) : Cited.ConnectorA G J x M ∨ Cited.ConnectorB G J x M := by
  classical
  obtain ⟨Msub, Mconn, Mnbr⟩ := conn
  have xM : ∀ l, x l ∉ M := fun l h =>
    (Finset.mem_sdiff.mp (Msub h)).2 (Finset.mem_image_of_mem x (Finset.mem_univ l))
  have MJ : M ⊆ J := fun v h => (Finset.mem_sdiff.mp (Msub h)).1
  have IM : pathPortion g 1 L ⊆ M := by
    intro v hv
    obtain ⟨s, s1, sL, e⟩ := mem_pathPortion.mp hv
    rw [e]
    exact inM s (by omega) sL
  have Ieq : pathPortion g 1 L = M := by
    apply hmin _ IM
    refine ⟨fun v hv => Msub (IM hv), portion_joined G path (by omega) (by omega), ?_⟩
    intro l
    rcases fin3_cases i j k l ij ik jk with e | e | e
    · refine ⟨g 1, mem_pathPortion.mpr ⟨1, le_rfl, by omega, rfl⟩, ?_⟩
      rw [e, ← g0]
      exact (path.2 0 1 (by omega) (by omega)).2.mpr rfl
    · refine ⟨g (L - 1), mem_pathPortion.mpr ⟨L - 1, by omega, by omega, rfl⟩, ?_⟩
      rw [e, ← gL]
      exact ((path.2 (L - 1) L (by omega) (by omega)).2.mpr (by omega)).symm
    · refine ⟨g t, mem_pathPortion.mpr ⟨t, by omega, tL, rfl⟩, ?_⟩
      rw [e]
      exact adj
  have nbrM : ∀ w ∈ M, ∃ s, 0 < s ∧ s < L ∧ w = g s := by
    intro w hw
    rw [← Ieq] at hw
    obtain ⟨s, s1, sL, e⟩ := mem_pathPortion.mp hw
    exact ⟨s, by omega, sL, e⟩
  by_cases h1 : ∃ t1 t2, 0 < t1 ∧ t1 + 2 ≤ t2 ∧ t2 < L ∧
      G.Adj (x k) (g t1) ∧ G.Adj (x k) (g t2)
  · obtain ⟨t1, t2, a1, a2, a3, a4, a5⟩ := h1
    left
    refine ⟨i, j, k, ij, ik, jk, ⟨⟨L, g, path, g0, gL⟩, Ieq⟩, Or.inl ?_⟩
    refine ⟨g t1, inM t1 a1 (by omega), g t2, inM t2 (by omega) a3, ?_, a4, a5, ?_⟩
    · exact (path.2 t1 t2 (by omega) (by omega)).1
    · intro h
      have := (path.2 t1 t2 (by omega) (by omega)).2.mp h
      omega
  by_cases h2 : ∃ t1, 0 < t1 ∧ t1 + 1 < L ∧ G.Adj (x k) (g t1) ∧ G.Adj (x k) (g (t1 + 1))
  · obtain ⟨t1, b1, b2, b3, b4⟩ := h2
    left
    refine ⟨i, j, k, ij, ik, jk, ⟨⟨L, g, path, g0, gL⟩, Ieq⟩, Or.inr ?_⟩
    refine ⟨g t1, inM t1 b1 (by omega), g (t1 + 1), inM (t1 + 1) (by omega) b2,
      (path.2 t1 (t1 + 1) (by omega) (by omega)).1,
      (path.2 t1 (t1 + 1) (by omega) (by omega)).2.mpr rfl, ?_⟩
    intro w hw
    constructor
    · intro aw
      obtain ⟨s, s0, sL, e⟩ := nbrM w hw
      rw [e] at aw ⊢
      by_cases e1 : s = t1
      · left
        rw [e1]
      by_cases e2 : s = t1 + 1
      · right
        rw [e2]
      exfalso
      apply h1
      by_cases lt : s < t1
      · exact ⟨s, t1 + 1, s0, by omega, b2, aw, b4⟩
      · exact ⟨t1, s, b1, by omega, sL, b3, aw⟩
    · intro h
      rcases h with e | e
      · rw [e]
        exact b3
      · rw [e]
        exact b4
  have uniq : ∀ s, 0 < s → s < L → G.Adj (x k) (g s) → s = t := by
    intro s s0 sL as
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · by_cases c : s + 1 = t
      · exact h2 ⟨s, s0, by omega, as, by rw [c]; exact adj⟩
      · exact h1 ⟨s, t, s0, by omega, tL, as, adj⟩
    · by_cases c : t + 1 = s
      · exact h2 ⟨t, t0, by omega, adj, by rw [c]; exact as⟩
      · exact h1 ⟨t, s, t0, by omega, sL, adj, as⟩
  right
  obtain ⟨pth, hpi, hpj, hpk⟩ := fin3_fun i j k ij ik jk
    (fun s : ℕ => g (t - s)) (fun s : ℕ => g (t + s)) (fun s : ℕ => if s = 0 then g t else x k)
  obtain ⟨len, hli, hlj, hlk⟩ := fin3_fun i j k ij ik jk t (L - t) 1
  have Pi : ∀ s, pth i s = g (t - s) := fun s => congrFun hpi s
  have Pj : ∀ s, pth j s = g (t + s) := fun s => congrFun hpj s
  have Pk0 : pth k 0 = g t := (congrFun hpk 0).trans (if_pos rfl)
  have Pk1 : ∀ s, 1 ≤ s → pth k s = x k := fun s s1 =>
    (congrFun hpk s).trans (if_neg (show ¬ s = 0 by omega))
  have Xij : ∀ p, 1 ≤ p → p ≤ t → ∀ q, 1 ≤ q → q ≤ L - t →
      g (t - p) ≠ g (t + q) ∧ ¬ G.Adj (g (t - p)) (g (t + q)) := by
    intro p p1 pt q q1 qL
    have h := path.2 (t - p) (t + q) (by omega) (by omega)
    refine ⟨h.1, fun a => ?_⟩
    have := h.2.mp a
    omega
  have Xik : ∀ p, 1 ≤ p → p ≤ t → g (t - p) ≠ x k ∧ ¬ G.Adj (g (t - p)) (x k) := by
    intro p p1 pt
    by_cases z : t - p = 0
    · rw [z, g0]
      exact ⟨fun e => ik (hinj e), hnon i k⟩
    · refine ⟨fun e => xM k (e ▸ inM (t - p) (by omega) (by omega)), fun a => ?_⟩
      have := uniq (t - p) (by omega) (by omega) a.symm
      omega
  have Xjk : ∀ q, 1 ≤ q → q ≤ L - t → g (t + q) ≠ x k ∧ ¬ G.Adj (g (t + q)) (x k) := by
    intro q q1 qL
    by_cases z : t + q = L
    · rw [z, gL]
      exact ⟨fun e => jk (hinj e), hnon j k⟩
    · refine ⟨fun e => xM k (e ▸ inM (t + q) (by omega) (by omega)), fun a => ?_⟩
      have := uniq (t + q) (by omega) (by omega) a.symm
      omega
  refine connectorB_mk G (g t) (inM t t0 tL) pth len ?_ ?_ ?_ ?_ ?_
  · intro l
    rcases fin3_cases i j k l ij ik jk with e | e | e
    · rw [e, hpi, hli]
      exact onPath_back G path (by omega)
    · rw [e, hpj, hlj]
      exact onPath_fwd G path (by omega)
    · rw [e, hpk, hlk]
      refine ⟨?_, ?_⟩
      · intro s hs
        show (if s = 0 then g t else x k) ∈ J
        by_cases z : s = 0
        · rw [if_pos z]
          exact MJ (inM t t0 tL)
        · rw [if_neg z]
          exact hJ k
      · intro a b ab bn
        have ea : a = 0 := by omega
        have eb : b = 1 := by omega
        subst ea
        subst eb
        show (if (0 : ℕ) = 0 then g t else x k) ≠ (if (1 : ℕ) = 0 then g t else x k) ∧
          (G.Adj (if (0 : ℕ) = 0 then g t else x k) (if (1 : ℕ) = 0 then g t else x k) ↔
            0 + 1 = 1)
        rw [if_pos rfl, if_neg (show ¬ (1 : ℕ) = 0 by omega)]
        refine ⟨fun e' => xM k (e' ▸ inM t t0 tL), ?_⟩
        constructor
        · intro _
          rfl
        · intro _
          exact adj.symm
  · intro l
    rcases fin3_cases i j k l ij ik jk with e | e | e
    · rw [e, Pi, Nat.sub_zero]
    · rw [e, Pj, Nat.add_zero]
    · rw [e, Pk0]
  · intro l
    rcases fin3_cases i j k l ij ik jk with e | e | e
    · rw [e, hli, Pi, Nat.sub_self]
      exact g0
    · rw [e, hlj, Pj, show t + (L - t) = L by omega]
      exact gL
    · rw [e, hlk, Pk1 1 le_rfl]
  · ext v
    rw [mem_cover]
    constructor
    · intro hv
      refine ⟨?_, fun l e => xM l (e ▸ hv)⟩
      obtain ⟨s, s0, sL, e⟩ := nbrM v hv
      by_cases st : s ≤ t
      · refine ⟨i, t - s, by rw [hli]; omega, ?_⟩
        rw [Pi, show t - (t - s) = s by omega]
        exact e
      · refine ⟨j, s - t, by rw [hlj]; omega, ?_⟩
        rw [Pj, show t + (s - t) = s by omega]
        exact e
    · rintro ⟨⟨l, s, hs, e⟩, hx⟩
      rcases fin3_cases i j k l ij ik jk with el | el | el
      · rw [el, hli] at hs
        rw [el, Pi] at e
        by_cases z : t - s = 0
        · rw [z, g0] at e
          exact absurd e (hx i)
        · rw [e]
          exact inM (t - s) (by omega) (by omega)
      · rw [el, hlj] at hs
        rw [el, Pj] at e
        by_cases z : t + s = L
        · rw [z, gL] at e
          exact absurd e (hx j)
        · rw [e]
          exact inM (t + s) (by omega) (by omega)
      · rw [el] at e
        by_cases z : s = 0
        · rw [z, Pk0] at e
          rw [e]
          exact inM t t0 tL
        · rw [Pk1 s (by omega)] at e
          exact absurd e (hx k)
  · intro a b ab p p1 pa q q1 qb
    rcases fin3_cases i j k a ij ik jk with ea | ea | ea
    · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
      · exact absurd (ea.trans eb.symm) ab
      · rw [ea, hli] at pa
        rw [eb, hlj] at qb
        rw [ea, eb, Pi, Pj]
        exact Xij p p1 pa q q1 qb
      · rw [ea, hli] at pa
        rw [ea, eb, Pi, Pk1 q q1]
        exact Xik p p1 pa
    · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
      · rw [ea, hlj] at pa
        rw [eb, hli] at qb
        rw [ea, eb, Pi, Pj]
        have h := Xij q q1 qb p p1 pa
        exact ⟨fun e => h.1 e.symm, fun ad => h.2 ad.symm⟩
      · exact absurd (ea.trans eb.symm) ab
      · rw [ea, hlj] at pa
        rw [ea, eb, Pj, Pk1 q q1]
        exact Xjk p p1 pa
    · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
      · rw [eb, hli] at qb
        rw [ea, eb, Pi, Pk1 p p1]
        have h := Xik q q1 qb
        exact ⟨fun e => h.1 e.symm, fun ad => h.2 ad.symm⟩
      · rw [eb, hlj] at qb
        rw [ea, eb, Pj, Pk1 p p1]
        have h := Xjk q q1 qb
        exact ⟨fun e => h.1 e.symm, fun ad => h.2 ad.symm⟩
      · exact absurd (ea.trans eb.symm) ab

/-- The third vertex is anticomplete to the interior of the path; a path `f` from it reaches
the interior, and the end `x j` of the path sees nothing on `f`: outcome (b) or (c). -/
theorem connector_step (hinj : Function.Injective x)
    (hJ : ∀ i, x i ∈ J) (hnon : ∀ i j, ¬ G.Adj (x i) (x j))
    (conn : Cited.ConnectsThree G J x M)
    (hmin : ∀ M', M' ⊆ M → Cited.ConnectsThree G J x M' → M' = M)
    (star : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → ∀ (g : ℕ → V) (L : ℕ),
      OnPath G J g (L + 1) → g 0 = x i → g L = x j → (∀ t, 0 < t → t < L → g t ∈ M) →
      ∀ t, 0 < t → t < L → ¬ G.Adj (x k) (g t))
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {g : ℕ → V} {L : ℕ}
    (path : OnPath G J g (L + 1)) (g0 : g 0 = x i) (gL : g L = x j)
    (inM : ∀ t, 0 < t → t < L → g t ∈ M)
    {f : ℕ → V} {m : ℕ} (fpath : OnPath G (insert (x k) M) f (m + 1)) (f0 : f 0 = x k)
    (fM : ∀ s, 0 < s → s ≤ m → f s ∈ M)
    (fI : ∀ s ≤ m, ∀ t, 0 < t → t < L → f s ≠ g t)
    (touch : ∃ t, 0 < t ∧ t < L ∧ G.Adj (f m) (g t))
    (none : ∀ s < m, ∀ t, 0 < t → t < L → ¬ G.Adj (f s) (g t))
    (m1 : 1 ≤ m) (L2 : 2 ≤ L)
    (jQ : ∀ s, 1 ≤ s → s ≤ m → ¬ G.Adj (x j) (f s)) :
    Cited.ConnectorB G J x M ∨ Cited.ConnectorC G J x M := by
  classical
  obtain ⟨Msub, Mconn, Mnbr⟩ := conn
  have xM : ∀ l, x l ∉ M := fun l h =>
    (Finset.mem_sdiff.mp (Msub h)).2 (Finset.mem_image_of_mem x (Finset.mem_univ l))
  have MJ : M ⊆ J := fun v h => (Finset.mem_sdiff.mp (Msub h)).1
  have fJ : ∀ s, s ≤ m → f s ∈ J := by
    intro s hs
    rcases Finset.mem_insert.mp (fpath.1 s (by omega)) with e | h
    · rw [e]
      exact hJ k
    · exact MJ h
  have fpathJ : OnPath G J f (m + 1) := ⟨fun s hs => fJ s (by omega), fpath.2⟩
  have IM : pathPortion g 1 L ⊆ M := by
    intro v hv
    obtain ⟨s, s1, sL, e⟩ := mem_pathPortion.mp hv
    rw [e]
    exact inM s (by omega) sL
  have QM : pathPortion f 1 (m + 1) ⊆ M := by
    intro v hv
    obtain ⟨s, s1, sL, e⟩ := mem_pathPortion.mp hv
    rw [e]
    exact fM s (by omega) (by omega)
  have Qjoin : Joined G (pathPortion f 1 (m + 1)) := portion_joined G fpath (by omega) le_rfl
  have fmQ : f m ∈ pathPortion f 1 (m + 1) := mem_pathPortion.mpr ⟨m, m1, by omega, rfl⟩
  have f1Q : f 1 ∈ pathPortion f 1 (m + 1) := mem_pathPortion.mpr ⟨1, le_rfl, by omega, rfl⟩
  have k1 : G.Adj (x k) (f 1) := by
    rw [← f0]
    exact (fpath.2 0 1 (by omega) (by omega)).2.mpr rfl
  have i1 : G.Adj (x i) (g 1) := by
    rw [← g0]
    exact (path.2 0 1 (by omega) (by omega)).2.mpr rfl
  have jL : G.Adj (x j) (g (L - 1)) := by
    rw [← gL]
    exact ((path.2 (L - 1) L (by omega) (by omega)).2.mpr (by omega)).symm
  obtain ⟨t0, t0p, t0L, t0adj⟩ := touch
  by_cases iQ : ∃ s, 1 ≤ s ∧ s ≤ m ∧ G.Adj (x i) (f s)
  · -- impossible: a path from `x k` to `x j` whose interior contains the neighbor `g 1` of `x i`
    exfalso
    obtain ⟨s0, s01, s0m, s0adj⟩ := iQ
    have only1 : ∀ t, 0 < t → t < L → G.Adj (f m) (g t) → t = 1 := by
      intro t tp tL tadj
      by_contra ne
      have sub : pathPortion f 1 (m + 1) ∪ pathPortion g t L ⊆ M := by
        apply Finset.union_subset QM
        intro v hv
        obtain ⟨u, a, b, e⟩ := mem_pathPortion.mp hv
        rw [e]
        exact inM u (by omega) b
      have c3 : Cited.ConnectsThree G J x (pathPortion f 1 (m + 1) ∪ pathPortion g t L) := by
        refine ⟨fun v hv => Msub (sub hv), ?_, ?_⟩
        · exact joined_edge Qjoin (portion_joined G path tL (by omega)) fmQ
            (mem_pathPortion.mpr ⟨t, le_rfl, tL, rfl⟩) tadj
        · intro l
          rcases fin3_cases i j k l ij ik jk with e | e | e
          · rw [e]
            exact ⟨f s0, Finset.mem_union_left _
              (mem_pathPortion.mpr ⟨s0, s01, by omega, rfl⟩), s0adj⟩
          · rw [e]
            exact ⟨g (L - 1), Finset.mem_union_right _
              (mem_pathPortion.mpr ⟨L - 1, by omega, by omega, rfl⟩), jL⟩
          · rw [e]
            exact ⟨f 1, Finset.mem_union_left _ f1Q, k1⟩
      have eq := hmin _ sub c3
      have g1M : g 1 ∈ M := inM 1 (by omega) (by omega)
      rw [← eq] at g1M
      rcases Finset.mem_union.mp g1M with h | h
      · obtain ⟨s, a, b, e⟩ := mem_pathPortion.mp h
        exact fI s (by omega) 1 (by omega) (by omega) e.symm
      · obtain ⟨u, a, b, e⟩ := mem_pathPortion.mp h
        have := onPath_inj G path (i := 1) (j := u) (by omega) (by omega) e
        omega
    have t01 : t0 = 1 := only1 t0 t0p t0L t0adj
    have m1adj : G.Adj (f m) (g 1) := by
      rw [t01] at t0adj
      exact t0adj
    have cross : ∀ s ≤ m, ∀ u ≤ L - 1,
        f s ≠ g (1 + u) ∧ (G.Adj (f s) (g (1 + u)) ↔ s = m ∧ u = 0) := by
      intro s hs u hu
      by_cases uL : 1 + u = L
      · rw [uL, gL]
        constructor
        · by_cases z : s = 0
          · rw [z, f0]
            exact fun e => jk (hinj e).symm
          · exact fun e => xM j (e ▸ fM s (by omega) hs)
        · constructor
          · intro a
            exfalso
            by_cases z : s = 0
            · rw [z, f0] at a
              exact hnon k j a
            · exact jQ s (by omega) hs a.symm
          · intro h
            omega
      · refine ⟨fI s hs (1 + u) (by omega) (by omega), ?_⟩
        constructor
        · intro a
          by_cases sm : s = m
          · rw [sm] at a
            have := only1 (1 + u) (by omega) (by omega) a
            exact ⟨sm, by omega⟩
          · exact absurd a (none s (by omega) (1 + u) (by omega) (by omega))
        · intro h
          rw [h.1, h.2]
          exact m1adj
    have hpath : OnPath G J (fun s => if s ≤ m then f s else g (1 + (s - (m + 1))))
        (m + L + 1) :=
      onPath_append G fpathJ (onPath_fwd G path (t := 1) (l := L - 1) (by omega)) cross
        (by omega)
    have e0 : (if (0 : ℕ) ≤ m then f 0 else g (1 + (0 - (m + 1)))) = x k := by
      rw [if_pos (Nat.zero_le m)]
      exact f0
    have eL : (if m + L ≤ m then f (m + L) else g (1 + (m + L - (m + 1)))) = x j := by
      rw [if_neg (show ¬ m + L ≤ m by omega), show 1 + (m + L - (m + 1)) = L by omega]
      exact gL
    have eIn : ∀ t, 0 < t → t < m + L →
        (if t ≤ m then f t else g (1 + (t - (m + 1)))) ∈ M := by
      intro t tp tl
      by_cases c : t ≤ m
      · rw [if_pos c]
        exact fM t tp c
      · rw [if_neg c]
        exact inM _ (by omega) (by omega)
    have bad := star k j i (Ne.symm jk) (Ne.symm ik) (Ne.symm ij) _ (m + L) hpath e0 eL eIn
      (m + 1) (by omega) (by omega)
    apply bad
    show G.Adj (x i) (if m + 1 ≤ m then f (m + 1) else g (1 + (m + 1 - (m + 1))))
    rw [if_neg (show ¬ m + 1 ≤ m by omega), show 1 + (m + 1 - (m + 1)) = 1 by omega]
    exact i1
  have iQ' : ∀ s, 1 ≤ s → s ≤ m → ¬ G.Adj (x i) (f s) := fun s a b c => iQ ⟨s, a, b, c⟩
  have ex : ∃ t, 0 < t ∧ t < L ∧ G.Adj (f m) (g t) := ⟨t0, t0p, t0L, t0adj⟩
  obtain ⟨lo, ⟨lo0, loL, loadj⟩, lomin⟩ : ∃ lo, (0 < lo ∧ lo < L ∧ G.Adj (f m) (g lo)) ∧
      ∀ t, 0 < t → t < L → G.Adj (f m) (g t) → lo ≤ t :=
    ⟨Nat.find ex, Nat.find_spec ex, fun t a b c => Nat.find_min' ex ⟨a, b, c⟩⟩
  obtain ⟨hi, ⟨hi0, hiL, hiadj⟩, himax⟩ :=
    exists_max_nat (fun t => 0 < t ∧ t < L ∧ G.Adj (f m) (g t)) L (fun t h => h.2.1) ex
  have lohi : lo ≤ hi := lomin hi hi0 hiL hiadj
  have F1 : ∀ s, s ≤ m → ∀ t, t ≤ L → f s ≠ g t := by
    intro s hs t ht
    by_cases tz : t = 0
    · rw [tz, g0]
      by_cases z : s = 0
      · rw [z, f0]
        exact fun e => ik (hinj e).symm
      · exact fun e => xM i (e ▸ fM s (by omega) hs)
    · by_cases tl : t = L
      · rw [tl, gL]
        by_cases z : s = 0
        · rw [z, f0]
          exact fun e => jk (hinj e).symm
        · exact fun e => xM j (e ▸ fM s (by omega) hs)
      · exact fI s hs t (by omega) (by omega)
  have F2 : ∀ s, s ≤ m → ∀ t, t ≤ L → G.Adj (f s) (g t) → s = m ∧ lo ≤ t ∧ t ≤ hi := by
    intro s hs t ht a
    by_cases tz : t = 0
    · exfalso
      rw [tz, g0] at a
      by_cases z : s = 0
      · rw [z, f0] at a
        exact hnon k i a
      · exact iQ' s (by omega) hs a.symm
    · by_cases tl : t = L
      · exfalso
        rw [tl, gL] at a
        by_cases z : s = 0
        · rw [z, f0] at a
          exact hnon k j a
        · exact jQ s (by omega) hs a.symm
      · by_cases sm : s = m
        · rw [sm] at a
          exact ⟨sm, lomin t (by omega) (by omega) a, himax t ⟨by omega, by omega, a⟩⟩
        · exact absurd a (none s (by omega) t (by omega) (by omega))
  have nbrM : ∀ v ∈ M, (∃ t, 0 < t ∧ t < L ∧ v = g t) ∨ (∃ s, 0 < s ∧ s ≤ m ∧ v = f s) := by
    have UM : pathPortion g 1 L ∪ pathPortion f 1 (m + 1) = M := by
      apply hmin _ (Finset.union_subset IM QM)
      refine ⟨fun v hv => Msub (Finset.union_subset IM QM hv), ?_, ?_⟩
      · rw [Finset.union_comm]
        exact joined_edge Qjoin (portion_joined G path (by omega) (by omega)) fmQ
          (mem_pathPortion.mpr ⟨t0, by omega, t0L, rfl⟩) t0adj
      · intro l
        rcases fin3_cases i j k l ij ik jk with e | e | e
        · rw [e]
          exact ⟨g 1, Finset.mem_union_left _
            (mem_pathPortion.mpr ⟨1, le_rfl, by omega, rfl⟩), i1⟩
        · rw [e]
          exact ⟨g (L - 1), Finset.mem_union_left _
            (mem_pathPortion.mpr ⟨L - 1, by omega, by omega, rfl⟩), jL⟩
        · rw [e]
          exact ⟨f 1, Finset.mem_union_right _ f1Q, k1⟩
    intro v hv
    rw [← UM] at hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨t, a, b, e⟩ := mem_pathPortion.mp h
      exact Or.inl ⟨t, by omega, b, e⟩
    · obtain ⟨s, a, b, e⟩ := mem_pathPortion.mp h
      exact Or.inr ⟨s, by omega, by omega, e⟩
  by_cases far : lo + 2 ≤ hi
  · -- two nonadjacent neighbors: the part of the path strictly between them can be deleted
    exfalso
    have sub : (pathPortion g 1 (lo + 1) ∪ pathPortion f 1 (m + 1)) ∪ pathPortion g hi L ⊆ M := by
      apply Finset.union_subset
      · apply Finset.union_subset _ QM
        intro v hv
        obtain ⟨u, a, b, e⟩ := mem_pathPortion.mp hv
        rw [e]
        exact inM u (by omega) (by omega)
      · intro v hv
        obtain ⟨u, a, b, e⟩ := mem_pathPortion.mp hv
        rw [e]
        exact inM u (by omega) b
    have c3 : Cited.ConnectsThree G J x
        ((pathPortion g 1 (lo + 1) ∪ pathPortion f 1 (m + 1)) ∪ pathPortion g hi L) := by
      refine ⟨fun v hv => Msub (sub hv), ?_, ?_⟩
      · exact joined_edge
          (joined_edge (portion_joined G path (by omega) (by omega)) Qjoin
            (mem_pathPortion.mpr ⟨lo, by omega, by omega, rfl⟩) fmQ loadj.symm)
          (portion_joined G path hiL (by omega))
          (Finset.mem_union_right _ fmQ) (mem_pathPortion.mpr ⟨hi, le_rfl, hiL, rfl⟩) hiadj
      · intro l
        rcases fin3_cases i j k l ij ik jk with e | e | e
        · rw [e]
          exact ⟨g 1, Finset.mem_union_left _ (Finset.mem_union_left _
            (mem_pathPortion.mpr ⟨1, le_rfl, by omega, rfl⟩)), i1⟩
        · rw [e]
          exact ⟨g (L - 1), Finset.mem_union_right _
            (mem_pathPortion.mpr ⟨L - 1, by omega, by omega, rfl⟩), jL⟩
        · rw [e]
          exact ⟨f 1, Finset.mem_union_left _ (Finset.mem_union_right _ f1Q), k1⟩
    have eq := hmin _ sub c3
    have gM : g (lo + 1) ∈ M := inM (lo + 1) (by omega) (by omega)
    rw [← eq] at gM
    rcases Finset.mem_union.mp gM with h | h
    · rcases Finset.mem_union.mp h with h' | h'
      · obtain ⟨u, a, b, e⟩ := mem_pathPortion.mp h'
        have := onPath_inj G path (i := lo + 1) (j := u) (by omega) (by omega) e
        omega
      · obtain ⟨s, a, b, e⟩ := mem_pathPortion.mp h'
        exact F1 s (by omega) (lo + 1) (by omega) e.symm
    · obtain ⟨u, a, b, e⟩ := mem_pathPortion.mp h
      have := onPath_inj G path (i := lo + 1) (j := u) (by omega) (by omega) e
      omega
  by_cases same : lo = hi
  · -- one neighbor: outcome (b)
    left
    have hk : OnPath G J (fun s => if s = 0 then g lo else f (m - (s - 1))) (m + 1 + 1) := by
      refine onPath_cons G (MJ (inM lo lo0 loL)) (onPath_back G fpathJ (le_refl m)) ?_ (by omega)
      intro u hu
      refine ⟨fun e => F1 (m - u) (by omega) lo (by omega) e.symm, ?_⟩
      constructor
      · intro ad
        have := (F2 (m - u) (by omega) lo (by omega) ad.symm).1
        omega
      · intro h
        rw [h]
        exact loadj.symm
    obtain ⟨pth, hpi, hpj, hpk⟩ := fin3_fun i j k ij ik jk
      (fun s : ℕ => g (lo - s)) (fun s : ℕ => g (lo + s))
      (fun s : ℕ => if s = 0 then g lo else f (m - (s - 1)))
    obtain ⟨len, hli, hlj, hlk⟩ := fin3_fun i j k ij ik jk lo (L - lo) (m + 1)
    have Pi : ∀ s, pth i s = g (lo - s) := fun s => congrFun hpi s
    have Pj : ∀ s, pth j s = g (lo + s) := fun s => congrFun hpj s
    have Pk0 : pth k 0 = g lo := (congrFun hpk 0).trans (if_pos rfl)
    have Pk1 : ∀ s, 1 ≤ s → pth k s = f (m - (s - 1)) := fun s s1 =>
      (congrFun hpk s).trans (if_neg (show ¬ s = 0 by omega))
    have Xij : ∀ p, 1 ≤ p → p ≤ lo → ∀ q, 1 ≤ q → q ≤ L - lo →
        g (lo - p) ≠ g (lo + q) ∧ ¬ G.Adj (g (lo - p)) (g (lo + q)) := by
      intro p p1 pt q q1 qL
      have h := path.2 (lo - p) (lo + q) (by omega) (by omega)
      refine ⟨h.1, fun a => ?_⟩
      have := h.2.mp a
      omega
    have Xik : ∀ p, 1 ≤ p → p ≤ lo → ∀ q, 1 ≤ q → q ≤ m + 1 →
        g (lo - p) ≠ f (m - (q - 1)) ∧ ¬ G.Adj (g (lo - p)) (f (m - (q - 1))) := by
      intro p p1 pt q q1 qm
      refine ⟨fun e => F1 (m - (q - 1)) (by omega) (lo - p) (by omega) e.symm, fun a => ?_⟩
      have := (F2 (m - (q - 1)) (by omega) (lo - p) (by omega) a.symm).2.1
      omega
    have Xjk : ∀ p, 1 ≤ p → p ≤ L - lo → ∀ q, 1 ≤ q → q ≤ m + 1 →
        g (lo + p) ≠ f (m - (q - 1)) ∧ ¬ G.Adj (g (lo + p)) (f (m - (q - 1))) := by
      intro p p1 pt q q1 qm
      refine ⟨fun e => F1 (m - (q - 1)) (by omega) (lo + p) (by omega) e.symm, fun a => ?_⟩
      have := (F2 (m - (q - 1)) (by omega) (lo + p) (by omega) a.symm).2.2
      omega
    refine connectorB_mk G (g lo) (inM lo lo0 loL) pth len ?_ ?_ ?_ ?_ ?_
    · intro l
      rcases fin3_cases i j k l ij ik jk with e | e | e
      · rw [e, hpi, hli]
        exact onPath_back G path (by omega)
      · rw [e, hpj, hlj]
        exact onPath_fwd G path (by omega)
      · rw [e, hpk, hlk]
        exact hk
    · intro l
      rcases fin3_cases i j k l ij ik jk with e | e | e
      · rw [e, Pi, Nat.sub_zero]
      · rw [e, Pj, Nat.add_zero]
      · rw [e, Pk0]
    · intro l
      rcases fin3_cases i j k l ij ik jk with e | e | e
      · rw [e, hli, Pi, Nat.sub_self]
        exact g0
      · rw [e, hlj, Pj, show lo + (L - lo) = L by omega]
        exact gL
      · rw [e, hlk, Pk1 (m + 1) (by omega), show m - (m + 1 - 1) = 0 by omega]
        exact f0
    · ext v
      rw [mem_cover]
      constructor
      · intro hv
        refine ⟨?_, fun l e => xM l (e ▸ hv)⟩
        rcases nbrM v hv with ⟨s, s0, sL, e⟩ | ⟨s, s0, sm, e⟩
        · by_cases st : s ≤ lo
          · refine ⟨i, lo - s, by rw [hli]; omega, ?_⟩
            rw [Pi, show lo - (lo - s) = s by omega]
            exact e
          · refine ⟨j, s - lo, by rw [hlj]; omega, ?_⟩
            rw [Pj, show lo + (s - lo) = s by omega]
            exact e
        · refine ⟨k, m + 1 - s, by rw [hlk]; omega, ?_⟩
          rw [Pk1 (m + 1 - s) (by omega), show m - (m + 1 - s - 1) = s by omega]
          exact e
      · rintro ⟨⟨l, s, hs, e⟩, hx⟩
        rcases fin3_cases i j k l ij ik jk with el | el | el
        · rw [el, hli] at hs
          rw [el, Pi] at e
          by_cases z : lo - s = 0
          · rw [z, g0] at e
            exact absurd e (hx i)
          · rw [e]
            exact inM (lo - s) (by omega) (by omega)
        · rw [el, hlj] at hs
          rw [el, Pj] at e
          by_cases z : lo + s = L
          · rw [z, gL] at e
            exact absurd e (hx j)
          · rw [e]
            exact inM (lo + s) (by omega) (by omega)
        · rw [el, hlk] at hs
          rw [el] at e
          by_cases z : s = 0
          · rw [z, Pk0] at e
            rw [e]
            exact inM lo lo0 loL
          · rw [Pk1 s (by omega)] at e
            by_cases z2 : m - (s - 1) = 0
            · rw [z2, f0] at e
              exact absurd e (hx k)
            · rw [e]
              exact fM _ (by omega) (by omega)
    · intro a b ab p p1 pa q q1 qb
      rcases fin3_cases i j k a ij ik jk with ea | ea | ea
      · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
        · exact absurd (ea.trans eb.symm) ab
        · rw [ea, hli] at pa
          rw [eb, hlj] at qb
          rw [ea, eb, Pi, Pj]
          exact Xij p p1 pa q q1 qb
        · rw [ea, hli] at pa
          rw [eb, hlk] at qb
          rw [ea, eb, Pi, Pk1 q q1]
          exact Xik p p1 pa q q1 qb
      · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
        · rw [ea, hlj] at pa
          rw [eb, hli] at qb
          rw [ea, eb, Pi, Pj]
          have h := Xij q q1 qb p p1 pa
          exact ⟨fun e => h.1 e.symm, fun ad => h.2 ad.symm⟩
        · exact absurd (ea.trans eb.symm) ab
        · rw [ea, hlj] at pa
          rw [eb, hlk] at qb
          rw [ea, eb, Pj, Pk1 q q1]
          exact Xjk p p1 pa q q1 qb
      · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
        · rw [ea, hlk] at pa
          rw [eb, hli] at qb
          rw [ea, eb, Pi, Pk1 p p1]
          have h := Xik q q1 qb p p1 pa
          exact ⟨fun e => h.1 e.symm, fun ad => h.2 ad.symm⟩
        · rw [ea, hlk] at pa
          rw [eb, hlj] at qb
          rw [ea, eb, Pj, Pk1 p p1]
          have h := Xjk q q1 qb p p1 pa
          exact ⟨fun e => h.1 e.symm, fun ad => h.2 ad.symm⟩
        · exact absurd (ea.trans eb.symm) ab
  · -- two adjacent neighbors: outcome (c)
    right
    have hilo : hi = lo + 1 := by omega
    obtain ⟨cc, hci, hcj, hck⟩ := fin3_fun i j k ij ik jk (g lo) (g hi) (f m)
    obtain ⟨pth, hpi, hpj, hpk⟩ := fin3_fun i j k ij ik jk
      (fun s : ℕ => g (lo - s)) (fun s : ℕ => g (hi + s)) (fun s : ℕ => f (m - s))
    obtain ⟨len, hli, hlj, hlk⟩ := fin3_fun i j k ij ik jk lo (L - hi) m
    have Pi : ∀ s, pth i s = g (lo - s) := fun s => congrFun hpi s
    have Pj : ∀ s, pth j s = g (hi + s) := fun s => congrFun hpj s
    have Pk : ∀ s, pth k s = f (m - s) := fun s => congrFun hpk s
    have Yij : ∀ p, p ≤ lo → ∀ q, q ≤ L - hi →
        g (lo - p) ≠ g (hi + q) ∧ (G.Adj (g (lo - p)) (g (hi + q)) ↔ p = 0 ∧ q = 0) := by
      intro p pt q qL
      have h := path.2 (lo - p) (hi + q) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega
    have Yik : ∀ p, p ≤ lo → ∀ q, q ≤ m →
        g (lo - p) ≠ f (m - q) ∧ (G.Adj (g (lo - p)) (f (m - q)) ↔ p = 0 ∧ q = 0) := by
      intro p pt q qm
      refine ⟨fun e => F1 (m - q) (by omega) (lo - p) (by omega) e.symm, ?_⟩
      constructor
      · intro a
        have := F2 (m - q) (by omega) (lo - p) (by omega) a.symm
        omega
      · intro h
        rw [h.1, h.2]
        exact loadj.symm
    have Yjk : ∀ p, p ≤ L - hi → ∀ q, q ≤ m →
        g (hi + p) ≠ f (m - q) ∧ (G.Adj (g (hi + p)) (f (m - q)) ↔ p = 0 ∧ q = 0) := by
      intro p pt q qm
      refine ⟨fun e => F1 (m - q) (by omega) (hi + p) (by omega) e.symm, ?_⟩
      constructor
      · intro a
        have := F2 (m - q) (by omega) (hi + p) (by omega) a.symm
        omega
      · intro h
        rw [h.1, h.2]
        exact hiadj.symm
    have flip : ∀ {u v : V} {p q : ℕ}, (u ≠ v ∧ (G.Adj u v ↔ p = 0 ∧ q = 0)) →
        (v ≠ u ∧ (G.Adj v u ↔ q = 0 ∧ p = 0)) := by
      intro u v p q h
      refine ⟨fun e => h.1 e.symm, ?_⟩
      constructor
      · intro a
        have := h.2.mp a.symm
        exact ⟨this.2, this.1⟩
      · intro a
        exact (h.2.mpr ⟨a.2, a.1⟩).symm
    refine connectorC_mk G cc ?_ pth len ?_ ?_ ?_ ?_ ?_
    · intro l
      rcases fin3_cases i j k l ij ik jk with e | e | e
      · rw [e, hci]
        exact inM lo lo0 loL
      · rw [e, hcj]
        exact inM hi hi0 hiL
      · rw [e, hck]
        exact fM m (by omega) le_rfl
    · intro l
      rcases fin3_cases i j k l ij ik jk with e | e | e
      · rw [e, hpi, hli]
        exact onPath_back G path (by omega)
      · rw [e, hpj, hlj]
        exact onPath_fwd G path (by omega)
      · rw [e, hpk, hlk]
        exact onPath_back G fpathJ (le_refl m)
    · intro l
      rcases fin3_cases i j k l ij ik jk with e | e | e
      · rw [e, Pi, Nat.sub_zero, hci]
      · rw [e, Pj, Nat.add_zero, hcj]
      · rw [e, Pk, Nat.sub_zero, hck]
    · intro l
      rcases fin3_cases i j k l ij ik jk with e | e | e
      · rw [e, hli, Pi, Nat.sub_self]
        exact g0
      · rw [e, hlj, Pj, show hi + (L - hi) = L by omega]
        exact gL
      · rw [e, hlk, Pk, Nat.sub_self]
        exact f0
    · ext v
      rw [mem_cover]
      constructor
      · intro hv
        refine ⟨?_, fun l e => xM l (e ▸ hv)⟩
        rcases nbrM v hv with ⟨s, s0, sL, e⟩ | ⟨s, s0, sm, e⟩
        · by_cases st : s ≤ lo
          · refine ⟨i, lo - s, by rw [hli]; omega, ?_⟩
            rw [Pi, show lo - (lo - s) = s by omega]
            exact e
          · refine ⟨j, s - hi, by rw [hlj]; omega, ?_⟩
            rw [Pj, show hi + (s - hi) = s by omega]
            exact e
        · refine ⟨k, m - s, by rw [hlk]; omega, ?_⟩
          rw [Pk, show m - (m - s) = s by omega]
          exact e
      · rintro ⟨⟨l, s, hs, e⟩, hx⟩
        rcases fin3_cases i j k l ij ik jk with el | el | el
        · rw [el, hli] at hs
          rw [el, Pi] at e
          by_cases z : lo - s = 0
          · rw [z, g0] at e
            exact absurd e (hx i)
          · rw [e]
            exact inM (lo - s) (by omega) (by omega)
        · rw [el, hlj] at hs
          rw [el, Pj] at e
          by_cases z : hi + s = L
          · rw [z, gL] at e
            exact absurd e (hx j)
          · rw [e]
            exact inM (hi + s) (by omega) (by omega)
        · rw [el, hlk] at hs
          rw [el, Pk] at e
          by_cases z : m - s = 0
          · rw [z, f0] at e
            exact absurd e (hx k)
          · rw [e]
            exact fM _ (by omega) (by omega)
    · intro a b ab p pa q qb
      rcases fin3_cases i j k a ij ik jk with ea | ea | ea
      · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
        · exact absurd (ea.trans eb.symm) ab
        · rw [ea, hli] at pa
          rw [eb, hlj] at qb
          rw [ea, eb, Pi, Pj]
          exact Yij p pa q qb
        · rw [ea, hli] at pa
          rw [eb, hlk] at qb
          rw [ea, eb, Pi, Pk]
          exact Yik p pa q qb
      · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
        · rw [ea, hlj] at pa
          rw [eb, hli] at qb
          rw [ea, eb, Pi, Pj]
          exact flip (Yij q qb p pa)
        · exact absurd (ea.trans eb.symm) ab
        · rw [ea, hlj] at pa
          rw [eb, hlk] at qb
          rw [ea, eb, Pj, Pk]
          exact Yjk p pa q qb
      · rcases fin3_cases i j k b ij ik jk with eb | eb | eb
        · rw [ea, hlk] at pa
          rw [eb, hli] at qb
          rw [ea, eb, Pi, Pk]
          exact flip (Yik q qb p pa)
        · rw [ea, hlk] at pa
          rw [eb, hlj] at qb
          rw [ea, eb, Pj, Pk]
          exact flip (Yjk q qb p pa)
        · exact absurd (ea.trans eb.symm) ab

end Connector

end Sec6

open Sec6

/-- lem:connector, paper.tex 2072-2080. -/
theorem connector_holds : Cited.connector := by
  intro V _ _ G _ J x M hinj hJ hnon conn hmin
  classical
  by_cases viol : ∃ (i j k : Fin 3) (g : ℕ → V) (L t : ℕ), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      OnPath G J g (L + 1) ∧ g 0 = x i ∧ g L = x j ∧ (∀ t, 0 < t → t < L → g t ∈ M) ∧
      0 < t ∧ t < L ∧ G.Adj (x k) (g t)
  · obtain ⟨i, j, k, g, L, t, ij, ik, jk, path, g0, gL, inM, t0, tL, adj⟩ := viol
    rcases connector_interior G hinj hJ hnon conn hmin ij ik jk path g0 gL inM t0 tL adj
      with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have star : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → ∀ (g : ℕ → V) (L : ℕ),
      OnPath G J g (L + 1) → g 0 = x i → g L = x j → (∀ t, 0 < t → t < L → g t ∈ M) →
      ∀ t, 0 < t → t < L → ¬ G.Adj (x k) (g t) :=
    fun i j k ij ik jk g L path g0 gL inM t t0 tL adj =>
      viol ⟨i, j, k, g, L, t, ij, ik, jk, path, g0, gL, inM, t0, tL, adj⟩
  obtain ⟨g, L, path, g0, gL, inM⟩ := connector_path G hJ conn 0 1
  have conn' := conn
  obtain ⟨Msub, Mconn, Mnbr⟩ := conn
  have xM : ∀ l, x l ∉ M := fun l h =>
    (Finset.mem_sdiff.mp (Msub h)).2 (Finset.mem_image_of_mem x (Finset.mem_univ l))
  have L0 : L ≠ 0 := by
    intro e
    rw [e] at gL
    exact absurd (hinj (g0.symm.trans gL)) (by decide)
  have L1 : L ≠ 1 := by
    intro e
    have h := (path.2 0 1 (by omega) (by omega)).2.mpr rfl
    rw [e] at gL
    rw [g0, gL] at h
    exact hnon 0 1 h
  have L2 : 2 ≤ L := by omega
  have kI : ∀ t, 0 < t → t < L → ¬ G.Adj (x 2) (g t) :=
    star 0 1 2 (by decide) (by decide) (by decide) g L path g0 gL inM
  have IM : pathPortion g 1 L ⊆ M := by
    intro v hv
    obtain ⟨s, s1, sL, e⟩ := mem_pathPortion.mp hv
    rw [e]
    exact inM s (by omega) sL
  obtain ⟨m2, m2M, m2adj⟩ := Mnbr 2
  obtain ⟨f, m, fpath, f0, fM, fI, ⟨d, dI, dadj⟩, none⟩ :=
    bridge_route G Mconn IM ⟨g 1, mem_pathPortion.mpr ⟨1, le_rfl, by omega, rfl⟩⟩ (xM 2)
      ⟨m2, m2M, m2adj⟩
  obtain ⟨t0, t01, t0L, de⟩ := mem_pathPortion.mp dI
  rw [de] at dadj
  have m1 : 1 ≤ m := by
    by_contra h
    have mz : m = 0 := by omega
    rw [mz, f0] at dadj
    exact kI t0 (by omega) t0L dadj
  have fI' : ∀ s ≤ m, ∀ t, 0 < t → t < L → f s ≠ g t := fun s hs t a b e =>
    fI s hs (mem_pathPortion.mpr ⟨t, by omega, b, e⟩)
  have none' : ∀ s < m, ∀ t, 0 < t → t < L → ¬ G.Adj (f s) (g t) := fun s hs t a b =>
    none s hs (g t) (mem_pathPortion.mpr ⟨t, by omega, b, rfl⟩)
  have k1 : G.Adj (x 2) (f 1) := by
    rw [← f0]
    exact (fpath.2 0 1 (by omega) (by omega)).2.mpr rfl
  by_cases j1 : ∃ s, 1 ≤ s ∧ s ≤ m ∧ G.Adj (x 1) (f s)
  · obtain ⟨s1, s11, s1m, s1adj⟩ := j1
    have i0 : ∀ s, 1 ≤ s → s ≤ m → ¬ G.Adj (x 0) (f s) := by
      intro s a b adj0
      have QM : pathPortion f 1 (m + 1) ⊆ M := by
        intro v hv
        obtain ⟨u, u1, uL, e⟩ := mem_pathPortion.mp hv
        rw [e]
        exact fM u (by omega) (by omega)
      have c3 : Cited.ConnectsThree G J x (pathPortion f 1 (m + 1)) := by
        refine ⟨fun v hv => Msub (QM hv), portion_joined G fpath (by omega) le_rfl, ?_⟩
        intro l
        rcases fin3_cases 0 1 2 l (by decide) (by decide) (by decide) with e | e | e
        · rw [e]
          exact ⟨f s, mem_pathPortion.mpr ⟨s, a, by omega, rfl⟩, adj0⟩
        · rw [e]
          exact ⟨f s1, mem_pathPortion.mpr ⟨s1, s11, by omega, rfl⟩, s1adj⟩
        · rw [e]
          exact ⟨f 1, mem_pathPortion.mpr ⟨1, le_rfl, by omega, rfl⟩, k1⟩
      have eq := hmin _ QM c3
      have g1M : g 1 ∈ M := inM 1 (by omega) (by omega)
      rw [← eq] at g1M
      obtain ⟨u, u1, uL, e⟩ := mem_pathPortion.mp g1M
      exact fI' u (by omega) 1 (by omega) (by omega) e.symm
    have path' : OnPath G J (fun s => g (L - s)) (L + 1) := onPath_back G path (le_refl L)
    have g0' : g (L - 0) = x 1 := gL
    have gL' : g (L - L) = x 0 := by
      rw [Nat.sub_self]
      exact g0
    rcases connector_step G hinj hJ hnon conn' hmin star (i := 1) (j := 0) (k := 2)
        (by decide) (by decide) (by decide) path' g0' gL'
        (fun t a b => inM (L - t) (by omega) (by omega)) fpath f0 fM
        (fun s hs t a b => fI' s hs (L - t) (by omega) (by omega))
        ⟨L - t0, by omega, by omega, by
          show G.Adj (f m) (g (L - (L - t0)))
          rw [show L - (L - t0) = t0 by omega]
          exact dadj⟩
        (fun s hs t a b => none' s hs (L - t) (by omega) (by omega)) m1 L2 i0 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rcases connector_step G hinj hJ hnon conn' hmin star (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide) path g0 gL inM fpath f0 fM fI'
        ⟨t0, by omega, t0L, dadj⟩ none' m1 L2 (fun s a b c => j1 ⟨s, a, b, c⟩) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)


namespace Sec6

/-! ## An arm gives a pyramid (paper.tex 1998-2001) -/

section ArmPyramid

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem paired_symm {J : Finset V} {a : V} {X Y : Leg G J a} (h : Paired G X Y) :
    Paired G Y X := by
  intro j hj i hi
  have t := h i hi j hj
  refine ⟨fun e => t.1 e.symm, ?_⟩
  constructor
  · intro ad
    have u := t.2.mp ad.symm
    exact ⟨u.2, u.1⟩
  · intro u
    exact (t.2.mpr ⟨u.2, u.1⟩).symm

theorem mem_routeW {H : Finset V} {a z v : V} (hv : v ∈ routeW H a z) :
    v ≠ z ∧ v ≠ a ∧ v ∈ H := by
  have h : v ∈ (H.erase a).erase z := hv
  have h1 := Finset.mem_erase.mp h
  have h2 := Finset.mem_erase.mp h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

/-- The neighbors of `a` in `H` are exactly `x, y, z`. -/
theorem ordering_nbr {H : Finset V} {a x y z : V} (ord : IsNeighborOrdering G H a x y z)
    (v : V) : (v ∈ H ∧ G.Adj a v) ↔ (v = x ∨ v = y ∨ v = z) := by
  have e : v ∈ nbhdIn G H a ↔ (v = x ∨ v = y ∨ v = z) := by
    rw [ord.1]
    simp
  rw [← e]
  show (v ∈ H ∧ G.Adj a v) ↔ v ∈ H ∩ nbhd G a
  rw [Finset.mem_inter, mem_nbhd G]

end ArmPyramid

end Sec6

/-- paper.tex 1998-2001. -/
theorem armPyramid_holds : Statement.armPyramid := by
  intro V _ _ G _ H a x y z hyp ord P k f m miss arm
  classical
  obtain ⟨hub, ehf, aH, card, indep, conn, nb⟩ := hyp
  have nbr := ordering_nbr G ord
  obtain ⟨hN, xy, xz, yz⟩ := ord
  obtain ⟨kn, fpath, fz, fP⟩ := arm
  have xN := (nbr x).mpr (Or.inl rfl)
  have yN := (nbr y).mpr (Or.inr (Or.inl rfl))
  have zN := (nbr z).mpr (Or.inr (Or.inr rfl))
  have Pp : ∀ i, i ≤ P.n → P.p i ∈ routeW H a z := fun i hi => P.path.1 i (by omega)
  have fW : ∀ j, j ≤ m → f j ∈ routeW H a z ∧ ∀ i, i ≤ P.n → f j ≠ P.p i := by
    intro j hj
    have h := Finset.mem_sdiff.mp (fpath.1 j (by omega))
    exact ⟨h.1, fun i hi e => h.2 (mem_pathPortion.mpr ⟨i, Nat.zero_le _, by omega, e⟩)⟩
  have fpathH : OnPath G H f (m + 1) :=
    ⟨fun j hj => (mem_routeW (fW j (by omega)).1).2.2, fpath.2⟩
  have PpathH : OnPath G H P.p (P.n + 1) :=
    ⟨fun i hi => (mem_routeW (Pp i (by omega))).2.2, P.path.2⟩
  have af : ∀ j, j ≤ m → ¬ G.Adj a (f j) := by
    intro j hj h
    rcases (nbr (f j)).mp ⟨(mem_routeW (fW j hj).1).2.2, h⟩ with e | e | e
    · exact (fW j hj).2 0 (Nat.zero_le _) (e.trans P.first.symm)
    · exact (fW j hj).2 P.n le_rfl (e.trans P.last.symm)
    · exact (mem_routeW (fW j hj).1).1 e
  have aP : ∀ i, i ≤ P.n → (G.Adj a (P.p i) ↔ i = 0 ∨ i = P.n) := by
    intro i hi
    constructor
    · intro h
      rcases (nbr (P.p i)).mp ⟨(mem_routeW (Pp i hi)).2.2, h⟩ with e | e | e
      · left
        exact route_inj P hi (Nat.zero_le _) (e.trans P.first.symm)
      · right
        exact route_inj P hi le_rfl (e.trans P.last.symm)
      · exact absurd e (mem_routeW (Pp i hi)).1
    · intro h
      rcases h with e | e
      · rw [e, P.first]
        exact xN.2
      · rw [e, P.last]
        exact yN.2
  have nxy : ¬ G.Adj x y := by
    have hx : x ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨xN.1, (mem_nbhd G).mpr xN.2⟩
    have hy : y ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨yN.1, (mem_nbhd G).mpr yN.2⟩
    exact indep x hx y hy
  have n2 : 2 ≤ P.n := by
    have h0 : P.n ≠ 0 := by
      intro e
      have l := P.last
      rw [e, P.first] at l
      exact xy l
    have h1 : P.n ≠ 1 := by
      intro e
      have h := (P.path.2 0 1 (by omega) (by omega)).2.mpr rfl
      have l := P.last
      rw [e] at l
      rw [P.first, l] at h
      exact nxy h
    omega
  have za : z ≠ a := (G.ne_of_adj zN.2).symm
  -- the three legs
  have path0 : OnPath G H (fun s => if s = 0 then z else f (s - 1)) (m + 1 + 1) :=
    onPath_cons G zN.1 fpathH
      (fun u hu => ⟨fun e => (mem_routeW (fW u hu).1).1 e.symm, fz u hu⟩) (by omega)
  have avoid0 : ∀ i, i ≤ m + 1 → (fun s => if s = 0 then z else f (s - 1)) i ≠ a := by
    intro i hi
    show (if i = 0 then z else f (i - 1)) ≠ a
    by_cases iz : i = 0
    · rw [if_pos iz]
      exact za
    · rw [if_neg iz]
      exact (mem_routeW (fW (i - 1) (by omega)).1).2.1
  have apex0 : ∀ i, i ≤ m + 1 →
      (G.Adj a ((fun s => if s = 0 then z else f (s - 1)) i) ↔ i = 0) := by
    intro i hi
    show G.Adj a (if i = 0 then z else f (i - 1)) ↔ i = 0
    by_cases iz : i = 0
    · rw [if_pos iz]
      exact ⟨fun _ => iz, fun _ => zN.2⟩
    · rw [if_neg iz]
      exact ⟨fun h => absurd h (af (i - 1) (by omega)), fun h => absurd h iz⟩
  have path1 : OnPath G H P.p (k + 1) :=
    ⟨fun i hi => PpathH.1 i (by omega), fun i j ij jn => PpathH.2 i j ij (by omega)⟩
  have apex1 : ∀ i, i ≤ k → (G.Adj a (P.p i) ↔ i = 0) := by
    intro i hi
    rw [aP i (by omega)]
    omega
  have back := onPath_back G PpathH (le_refl P.n)
  have path2 : OnPath G H (fun s => P.p (P.n - s)) (P.n - k - 1 + 1) :=
    ⟨fun i hi => back.1 i (by omega), fun i j ij jn => back.2 i j ij (by omega)⟩
  have apex2 : ∀ i, i ≤ P.n - k - 1 → (G.Adj a ((fun s => P.p (P.n - s)) i) ↔ i = 0) := by
    intro i hi
    show G.Adj a (P.p (P.n - i)) ↔ i = 0
    rw [aP (P.n - i) (by omega)]
    omega
  let L0 : Leg G H a :=
    ⟨fun s => if s = 0 then z else f (s - 1), m + 1, path0, avoid0, apex0⟩
  let L1 : Leg G H a :=
    ⟨P.p, k, path1, fun i hi => (mem_routeW (Pp i (by omega))).2.1, apex1⟩
  let L2 : Leg G H a :=
    ⟨fun s => P.p (P.n - s), P.n - k - 1, path2,
      fun i hi => (mem_routeW (Pp (P.n - i) (by omega))).2.1, apex2⟩
  have Z : ∀ i, i ≤ m + 1 → ∀ j, j ≤ P.n →
      (if i = 0 then z else f (i - 1)) ≠ P.p j ∧
      (G.Adj (if i = 0 then z else f (i - 1)) (P.p j) ↔ i = m + 1 ∧ (j = k ∨ j = k + 1)) := by
    intro i hi j hj
    by_cases iz : i = 0
    · rw [if_pos iz]
      refine ⟨fun e => (mem_routeW (Pp j hj)).1 e.symm, ?_⟩
      constructor
      · intro h
        exact absurd (show ∃ i ≤ P.n, G.Adj z (P.p i) from ⟨j, hj, h⟩) miss
      · intro h
        omega
    · rw [if_neg iz]
      refine ⟨(fW (i - 1) (by omega)).2 j hj, ?_⟩
      rw [fP (i - 1) (by omega) j hj]
      omega
  have h01 : Paired G L0 L1 := by
    intro i hi j hj
    have hi' : i ≤ m + 1 := hi
    have hj' : j ≤ k := hj
    have t := Z i hi' j (by omega)
    refine ⟨t.1, ?_⟩
    show G.Adj (if i = 0 then z else f (i - 1)) (P.p j) ↔ i = m + 1 ∧ j = k
    rw [t.2]
    omega
  have h02 : Paired G L0 L2 := by
    intro i hi j hj
    have hi' : i ≤ m + 1 := hi
    have hj' : j ≤ P.n - k - 1 := hj
    have t := Z i hi' (P.n - j) (by omega)
    refine ⟨t.1, ?_⟩
    show G.Adj (if i = 0 then z else f (i - 1)) (P.p (P.n - j)) ↔ i = m + 1 ∧ j = P.n - k - 1
    rw [t.2]
    omega
  have h12 : Paired G L1 L2 := by
    intro i hi j hj
    have hi' : i ≤ k := hi
    have hj' : j ≤ P.n - k - 1 := hj
    have t := P.path.2 i (P.n - j) (by omega) (by omega)
    refine ⟨t.1, ?_⟩
    show G.Adj (P.p i) (P.p (P.n - j)) ↔ i = k ∧ j = P.n - k - 1
    rw [t.2]
    omega
  have l12 : 0 < k ∨ 0 < P.n - k - 1 := by omega
  have paired : ∀ i j : Fin 3, i ≠ j → Paired G (![L0, L1, L2] i) (![L0, L1, L2] j) := by
    intro i j ne
    rcases fin3_cases 0 1 2 i (by decide) (by decide) (by decide) with ei | ei | ei
    · rcases fin3_cases 0 1 2 j (by decide) (by decide) (by decide) with ej | ej | ej
      · exact absurd (ei.trans ej.symm) ne
      · rw [ei, ej]
        exact h01
      · rw [ei, ej]
        exact h02
    · rcases fin3_cases 0 1 2 j (by decide) (by decide) (by decide) with ej | ej | ej
      · rw [ei, ej]
        exact paired_symm G h01
      · exact absurd (ei.trans ej.symm) ne
      · rw [ei, ej]
        exact h12
    · rcases fin3_cases 0 1 2 j (by decide) (by decide) (by decide) with ej | ej | ej
      · rw [ei, ej]
        exact paired_symm G h02
      · rw [ei, ej]
        exact paired_symm G h12
      · exact absurd (ei.trans ej.symm) ne
  have long : ∀ i j : Fin 3, i ≠ j →
      0 < (![L0, L1, L2] i).n ∨ 0 < (![L0, L1, L2] j).n := by
    intro i j ne
    have p0 : 0 < L0.n := Nat.succ_pos m
    have q12 : 0 < L1.n ∨ 0 < L2.n := l12
    rcases fin3_cases 0 1 2 i (by decide) (by decide) (by decide) with ei | ei | ei
    · rw [ei]
      exact Or.inl p0
    · rcases fin3_cases 0 1 2 j (by decide) (by decide) (by decide) with ej | ej | ej
      · rw [ej]
        exact Or.inr p0
      · exact absurd (ei.trans ej.symm) ne
      · rw [ei, ej]
        exact q12
    · rcases fin3_cases 0 1 2 j (by decide) (by decide) (by decide) with ej | ej | ej
      · rw [ej]
        exact Or.inr p0
      · rw [ei, ej]
        exact q12.symm
      · exact absurd (ei.trans ej.symm) ne
  refine ⟨⟨aH, ![L0, L1, L2], paired, long⟩, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · show (if (0 : ℕ) = 0 then z else f (0 - 1)) = z
    exact if_pos rfl
  · intro j hj
    show (if j + 1 = 0 then z else f (j + 1 - 1)) = f j
    rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
  · intro i hi
    rfl
  · show P.n - k - 1 + k + 1 = P.n
    omega
  · intro i hi
    rfl

/-- paper.tex 1972. -/
theorem routesFirstVertices_holds : Statement.routesFirstVertices := by
  intro V _ _ G _ J s e R far i j ne
  have h := far i j ne 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rw [(R i).first, (R j).first] at h
  exact h

end EHFPaper
