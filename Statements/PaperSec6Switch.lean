import Statements.PaperSec6Pair

/-!
# The neighbors of `z` on an `xy`-path (paper.tex 2063-2066)

`pathNeighbors_of`: `Statement.pathNeighbors`, given that even-hole-free induced subgraphs
contain no theta (`LocalThetaFree`). If `z` has a neighbor on the path, the first and the last
neighbor are not equal (that would give a theta with ends this neighbor and `a`) and not at
distance at least two (that would give a proper wheel with center `z`), so they are
consecutive.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

section Theta

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A theta from three paths given as plain index functions. -/
theorem theta_mk {J : Finset V} {s t : V} (pth : Fin 3 → ℕ → V) (len : Fin 3 → ℕ)
    (hp : ∀ l, OnPath G J (pth l) (len l + 1)) (h0 : ∀ l, pth l 0 = s)
    (h1 : ∀ l, pth l (len l) = t) (long : ∀ l, 2 ≤ len l)
    (apart : ∀ i j, i ≠ j → ∀ k l, 0 < k → k < len i → 0 < l → l < len j →
      pth i k ≠ pth j l ∧ ¬ G.Adj (pth i k) (pth j l)) : IsTheta G J s t :=
  ⟨fun l => ⟨len l, pth l, hp l, h0 l, h1 l⟩, long, apart⟩

theorem flip_apart {u v : V} (h : u ≠ v ∧ ¬ G.Adj u v) : v ≠ u ∧ ¬ G.Adj v u :=
  ⟨fun e => h.1 e.symm, fun a => h.2 a.symm⟩

end Theta

/-- paper.tex 2063-2066, given that even-hole-free induced subgraphs contain no theta. -/
theorem pathNeighbors_of (thetaFree : LocalThetaFree) : Statement.pathNeighbors := by
  intro V _ _ G _ H a x y z hyp ord P sees
  classical
  obtain ⟨hub, ehf, aH, card, indep, conn, nb⟩ := hyp
  obtain ⟨aP, n2⟩ := route_apex G ord indep P
  have hole := route_hole G aH ord indep P
  have nbr := ordering_nbr G ord
  have xN := (nbr x).mpr (Or.inl rfl)
  have yN := (nbr y).mpr (Or.inr (Or.inl rfl))
  have zN := (nbr z).mpr (Or.inr (Or.inr rfl))
  have Pp : ∀ i, i ≤ P.n → P.p i ∈ routeW H a z := fun i hi => P.path.1 i (by omega)
  have PH : OnPath G H P.p (P.n + 1) :=
    ⟨fun i hi => (mem_routeW (Pp i (by omega))).2.2, P.path.2⟩
  have zoff : ∀ i, i ≤ P.n → z ≠ P.p i := fun i hi e => (mem_routeW (Pp i hi)).1 e.symm
  have aoff : ∀ i, i ≤ P.n → a ≠ P.p i := fun i hi e => (mem_routeW (Pp i hi)).2.1 e.symm
  have za : z ≠ a := (G.ne_of_adj zN.2).symm
  have hx : x ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨xN.1, (mem_nbhd G).mpr xN.2⟩
  have hy : y ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨yN.1, (mem_nbhd G).mpr yN.2⟩
  have hz : z ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨zN.1, (mem_nbhd G).mpr zN.2⟩
  have nzx : ¬ G.Adj z (P.p 0) := by
    rw [P.first]
    exact indep z hz x hx
  have nzy : ¬ G.Adj z (P.p P.n) := by
    rw [P.last]
    exact indep z hz y hy
  have ex : ∃ i, i ≤ P.n ∧ G.Adj z (P.p i) := by
    obtain ⟨i, hi, ad⟩ := sees
    exact ⟨i, hi, ad⟩
  obtain ⟨lo, ⟨loN, loadj⟩, lomin⟩ : ∃ lo, (lo ≤ P.n ∧ G.Adj z (P.p lo)) ∧
      ∀ i, i ≤ P.n → G.Adj z (P.p i) → lo ≤ i :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i a b => Nat.find_min' ex ⟨a, b⟩⟩
  obtain ⟨hi, ⟨hiN, hiadj⟩, himax⟩ :=
    exists_max_nat (fun i => i ≤ P.n ∧ G.Adj z (P.p i)) (P.n + 1)
      (fun i h => Nat.lt_succ_of_le h.1) ex
  have lohi : lo ≤ hi := lomin hi hiN hiadj
  have lo0 : lo ≠ 0 := by
    intro e
    rw [e] at loadj
    exact nzx loadj
  have hin : hi ≠ P.n := by
    intro e
    rw [e] at hiadj
    exact nzy hiadj
  have naP : ∀ i, 0 < i → i < P.n → ¬ G.Adj a (P.p i) := by
    intro i i0 iN h
    have := (aP i (by omega)).mp h
    omega
  by_cases far : lo + 2 ≤ hi
  · -- a proper wheel with center `z`
    exfalso
    have off : ∀ s, s < P.n + 2 → z ≠ (fun s => if s = 0 then a else P.p (s - 1)) s := by
      intro s hs
      show z ≠ (if s = 0 then a else P.p (s - 1))
      by_cases sz : s = 0
      · rw [if_pos sz]
        exact za
      · rw [if_neg sz]
        exact zoff (s - 1) (by omega)
    have ha : a ∈ rimNeighbors G (fun s => if s = 0 then a else P.p (s - 1)) (P.n + 2) z :=
      mem_rimNeighbors.mpr ⟨⟨0, by omega, if_pos rfl⟩, zN.2.symm⟩
    have hu : P.p lo ∈ rimNeighbors G (fun s => if s = 0 then a else P.p (s - 1)) (P.n + 2) z := by
      refine mem_rimNeighbors.mpr ⟨⟨lo + 1, by omega, ?_⟩, loadj⟩
      show (if lo + 1 = 0 then a else P.p (lo + 1 - 1)) = P.p lo
      rw [if_neg (Nat.succ_ne_zero lo), Nat.add_sub_cancel]
    have hv : P.p hi ∈ rimNeighbors G (fun s => if s = 0 then a else P.p (s - 1)) (P.n + 2) z := by
      refine mem_rimNeighbors.mpr ⟨⟨hi + 1, by omega, ?_⟩, hiadj⟩
      show (if hi + 1 = 0 then a else P.p (hi + 1 - 1)) = P.p hi
      rw [if_neg (Nat.succ_ne_zero hi), Nat.add_sub_cancel]
    have wheel := properWheel_of_stable_triple hole zN.1 off ha hu hv
      (aoff lo loN) (aoff hi hiN) (PH.2 lo hi (by omega) (by omega)).1
      (naP lo (by omega) (by omega)) (naP hi (by omega) (by omega))
      (fun h => by
        have := (PH.2 lo hi (by omega) (by omega)).2.mp h
        omega)
    exact hub z zN.1 (Or.inl ⟨_, _, wheel⟩)
  by_cases same : lo = hi
  · -- a theta with ends `P lo` and `a`
    exfalso
    have single : OnPath G H (fun _ : ℕ => a) (0 + 1) :=
      ⟨fun _ _ => aH, fun i j ij jn => absurd jn (by omega)⟩
    have q0 : OnPath G H (fun s => if s ≤ lo then P.p (lo - s) else a) (lo + 1 + 1) := by
      refine onPath_append G (onPath_back G PH loN) single ?_ (by omega)
      intro s hs r hr
      refine ⟨fun e => aoff (lo - s) (by omega) e.symm, ?_⟩
      show G.Adj (P.p (lo - s)) a ↔ s = lo ∧ r = 0
      constructor
      · intro ad
        have := (aP (lo - s) (by omega)).mp ad.symm
        omega
      · intro h
        exact ((aP (lo - s) (by omega)).mpr (by omega)).symm
    have q1 : OnPath G H (fun s => if s ≤ P.n - lo then P.p (lo + s) else a)
        (P.n - lo + 1 + 1) := by
      refine onPath_append G (onPath_fwd G PH (t := lo) (l := P.n - lo) (by omega)) single ?_
        (by omega)
      intro s hs r hr
      refine ⟨fun e => aoff (lo + s) (by omega) e.symm, ?_⟩
      show G.Adj (P.p (lo + s)) a ↔ s = P.n - lo ∧ r = 0
      constructor
      · intro ad
        have := (aP (lo + s) (by omega)).mp ad.symm
        omega
      · intro h
        exact ((aP (lo + s) (by omega)).mpr (by omega)).symm
    have qz : OnPath G H (fun s => if s = 0 then z else a) (1 + 1) := by
      refine onPath_cons G zN.1 single ?_ rfl
      intro u hu
      exact ⟨za, ⟨fun _ => by omega, fun _ => zN.2.symm⟩⟩
    have q2 : OnPath G H (fun s => if s = 0 then P.p lo else (if s - 1 = 0 then z else a))
        (1 + 2) := by
      refine onPath_cons G (PH.1 lo (by omega)) qz ?_ rfl
      intro u hu
      show P.p lo ≠ (if u = 0 then z else a) ∧ (G.Adj (P.p lo) (if u = 0 then z else a) ↔ u = 0)
      by_cases uz : u = 0
      · rw [if_pos uz]
        exact ⟨fun e => zoff lo loN e.symm, ⟨fun _ => uz, fun _ => loadj.symm⟩⟩
      · rw [if_neg uz]
        exact ⟨fun e => aoff lo loN e.symm,
          ⟨fun h => absurd h.symm (naP lo (by omega) (by omega)), fun h => absurd h uz⟩⟩
    have d01 : (0 : Fin 3) ≠ 1 := by decide
    have d02 : (0 : Fin 3) ≠ 2 := by decide
    have d12 : (1 : Fin 3) ≠ 2 := by decide
    obtain ⟨pth, hp0, hp1, hp2⟩ := fin3_fun 0 1 2 d01 d02 d12
      (fun s : ℕ => if s ≤ lo then P.p (lo - s) else a)
      (fun s : ℕ => if s ≤ P.n - lo then P.p (lo + s) else a)
      (fun s : ℕ => if s = 0 then P.p lo else (if s - 1 = 0 then z else a))
    obtain ⟨len, hl0, hl1, hl2⟩ := fin3_fun 0 1 2 d01 d02 d12 (lo + 1) (P.n - lo + 1) 2
    have V0 : ∀ k, 0 < k → k < lo + 1 → pth 0 k = P.p (lo - k) := by
      intro k k0 kl
      rw [hp0]
      show (if k ≤ lo then P.p (lo - k) else a) = P.p (lo - k)
      rw [if_pos (show k ≤ lo by omega)]
    have V1 : ∀ k, 0 < k → k < P.n - lo + 1 → pth 1 k = P.p (lo + k) := by
      intro k k0 kl
      rw [hp1]
      show (if k ≤ P.n - lo then P.p (lo + k) else a) = P.p (lo + k)
      rw [if_pos (show k ≤ P.n - lo by omega)]
    have V2 : ∀ k, 0 < k → k < 2 → pth 2 k = z := by
      intro k k0 kl
      rw [hp2]
      show (if k = 0 then P.p lo else (if k - 1 = 0 then z else a)) = z
      rw [if_neg (show ¬ k = 0 by omega), if_pos (show k - 1 = 0 by omega)]
    have X01 : ∀ k, 0 < k → k < lo + 1 → ∀ l, 0 < l → l < P.n - lo + 1 →
        P.p (lo - k) ≠ P.p (lo + l) ∧ ¬ G.Adj (P.p (lo - k)) (P.p (lo + l)) := by
      intro k k0 kl l l0 ll
      have h := PH.2 (lo - k) (lo + l) (by omega) (by omega)
      refine ⟨h.1, fun ad => ?_⟩
      have := h.2.mp ad
      omega
    have X02 : ∀ k, 0 < k → k < lo + 1 → P.p (lo - k) ≠ z ∧ ¬ G.Adj (P.p (lo - k)) z := by
      intro k k0 kl
      refine ⟨fun e => zoff (lo - k) (by omega) e.symm, fun ad => ?_⟩
      have := lomin (lo - k) (by omega) ad.symm
      omega
    have X12 : ∀ k, 0 < k → k < P.n - lo + 1 → P.p (lo + k) ≠ z ∧ ¬ G.Adj (P.p (lo + k)) z := by
      intro k k0 kl
      refine ⟨fun e => zoff (lo + k) (by omega) e.symm, fun ad => ?_⟩
      have := himax (lo + k) ⟨by omega, ad.symm⟩
      omega
    apply thetaFree G H ehf (P.p lo) a
    refine theta_mk G pth len ?_ ?_ ?_ ?_ ?_
    · intro l
      rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
      · rw [e, hp0, hl0]
        exact q0
      · rw [e, hp1, hl1]
        exact q1
      · rw [e, hp2, hl2]
        exact q2
    · intro l
      rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
      · rw [e, hp0]
        show (if 0 ≤ lo then P.p (lo - 0) else a) = P.p lo
        rw [if_pos (Nat.zero_le lo), Nat.sub_zero]
      · rw [e, hp1]
        show (if 0 ≤ P.n - lo then P.p (lo + 0) else a) = P.p lo
        rw [if_pos (Nat.zero_le _), Nat.add_zero]
      · rw [e, hp2]
        show (if (0 : ℕ) = 0 then P.p lo else (if 0 - 1 = 0 then z else a)) = P.p lo
        rw [if_pos rfl]
    · intro l
      rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
      · rw [e, hl0, hp0]
        show (if lo + 1 ≤ lo then P.p (lo - (lo + 1)) else a) = a
        rw [if_neg (show ¬ lo + 1 ≤ lo by omega)]
      · rw [e, hl1, hp1]
        show (if P.n - lo + 1 ≤ P.n - lo then P.p (lo + (P.n - lo + 1)) else a) = a
        rw [if_neg (show ¬ P.n - lo + 1 ≤ P.n - lo by omega)]
      · rw [e, hl2, hp2]
        show (if (2 : ℕ) = 0 then P.p lo else (if 2 - 1 = 0 then z else a)) = a
        rw [if_neg (show ¬ (2 : ℕ) = 0 by omega), if_neg (show ¬ 2 - 1 = 0 by omega)]
    · intro l
      rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
      · rw [e, hl0]
        omega
      · rw [e, hl1]
        omega
      · rw [e, hl2]
    · intro i j ne k l k0 kl l0 ll
      rcases fin3_cases 0 1 2 i d01 d02 d12 with ei | ei | ei
      · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
        · exact absurd (ei.trans ej.symm) ne
        · rw [ei, hl0] at kl
          rw [ej, hl1] at ll
          rw [ei, ej, V0 k k0 kl, V1 l l0 ll]
          exact X01 k k0 kl l l0 ll
        · rw [ei, hl0] at kl
          rw [ej, hl2] at ll
          rw [ei, ej, V0 k k0 kl, V2 l l0 ll]
          exact X02 k k0 kl
      · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
        · rw [ei, hl1] at kl
          rw [ej, hl0] at ll
          rw [ei, ej, V1 k k0 kl, V0 l l0 ll]
          exact flip_apart G (X01 l l0 ll k k0 kl)
        · exact absurd (ei.trans ej.symm) ne
        · rw [ei, hl1] at kl
          rw [ej, hl2] at ll
          rw [ei, ej, V1 k k0 kl, V2 l l0 ll]
          exact X12 k k0 kl
      · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
        · rw [ei, hl2] at kl
          rw [ej, hl0] at ll
          rw [ei, ej, V2 k k0 kl, V0 l l0 ll]
          exact flip_apart G (X02 l l0 ll)
        · rw [ei, hl2] at kl
          rw [ej, hl1] at ll
          rw [ei, ej, V2 k k0 kl, V1 l l0 ll]
          exact flip_apart G (X12 l l0 ll)
        · exact absurd (ei.trans ej.symm) ne
  · -- consecutive
    have hl : hi = lo + 1 := by omega
    refine ⟨lo, by omega, by omega, ?_⟩
    intro i hi'
    constructor
    · intro ad
      have h1 := lomin i hi' ad
      have h2 := himax i ⟨hi', ad⟩
      omega
    · intro h
      rcases h with e | e
      · rw [e]
        exact loadj
      · rw [e, ← hl]
        exact hiadj

end Sec6

end EHFPaper
