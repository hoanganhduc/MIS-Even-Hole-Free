import Statements.PaperSec6SwitchMain

/-!
# lem:route-pair, part (a) (paper.tex 2371-2374, proof 2383-2406)

`routePairA_of`: if disjoint anticomplete paths in `W` lead from `x` and from `y` to neighbors
of `z`, no `xy`-path in `W` contains a neighbor of `z`; given that even-hole-free induced
subgraphs contain no theta. The proof follows the paper: lem:route-switch twice gives a
neighbor `r` of `z` adjacent to the first neighbors `t₁`, `t₂` of `z` on the two paths; the
path through `r` has exactly two consecutive neighbors of `z`, so `r` reaches exactly one of
the two paths at its end, and then `z` is a loaded pyramid corner.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

section PairA

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The last step: `r` first reaches the path from `x` strictly before its end and reaches
the path from `y` only at its end; then `z` is a loaded pyramid corner. -/
theorem pair_final {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) {g₁ g₂ : ℕ → V} {e1 e2 s1 : ℕ} {r : V}
    (p1 : OnPath G (routeW H a z) g₁ (e1 + 1)) (p2 : OnPath G (routeW H a z) g₂ (e2 + 1))
    (x0 : g₁ 0 = x) (y0 : g₂ 0 = y)
    (z1 : ∀ j, j ≤ e1 → (G.Adj z (g₁ j) ↔ j = e1))
    (z2 : ∀ j, j ≤ e2 → (G.Adj z (g₂ j) ↔ j = e2))
    (far : ∀ i, i ≤ e1 → ∀ j, j ≤ e2 → g₁ i ≠ g₂ j ∧ ¬ G.Adj (g₁ i) (g₂ j))
    (rW : r ∈ routeW H a z) (zr : G.Adj z r)
    (r1 : ∀ j, j ≤ e1 → r ≠ g₁ j) (r2 : ∀ j, j ≤ e2 → r ≠ g₂ j)
    (s1e : s1 < e1) (rs1 : ∀ j, j ≤ s1 → (G.Adj r (g₁ j) ↔ j = s1))
    (rs2 : ∀ j, j ≤ e2 → (G.Adj r (g₂ j) ↔ j = e2)) : False := by
  classical
  obtain ⟨hub, ehf, aH, card, indep, conn, nb⟩ := hyp
  have nbr := ordering_nbr G ord
  have xN := (nbr x).mpr (Or.inl rfl)
  have yN := (nbr y).mpr (Or.inr (Or.inl rfl))
  have zN := (nbr z).mpr (Or.inr (Or.inr rfl))
  have za : z ≠ a := (G.ne_of_adj zN.2).symm
  have hy : y ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨yN.1, (mem_nbhd G).mpr yN.2⟩
  have hz : z ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨zN.1, (mem_nbhd G).mpr zN.2⟩
  have nzy : ¬ G.Adj z y := indep z hz y hy
  have e2pos : 1 ≤ e2 := by
    by_contra h
    have e : e2 = 0 := by omega
    have := (z2 0 (Nat.zero_le _)).mpr e.symm
    rw [y0] at this
    exact nzy this
  have g1W : ∀ j, j ≤ e1 → g₁ j ∈ routeW H a z := fun j hj => p1.1 j (by omega)
  have g2W : ∀ j, j ≤ e2 → g₂ j ∈ routeW H a z := fun j hj => p2.1 j (by omega)
  have g1H : OnPath G H g₁ (e1 + 1) := ⟨fun j hj => (mem_routeW (g1W j (by omega))).2.2, p1.2⟩
  have g2H : OnPath G H g₂ (e2 + 1) := ⟨fun j hj => (mem_routeW (g2W j (by omega))).2.2, p2.2⟩
  have rH : r ∈ H := (mem_routeW rW).2.2
  have A1 : ∀ j, j ≤ e1 → g₁ j ≠ a ∧ (G.Adj a (g₁ j) ↔ j = 0) := by
    intro j hj
    refine ⟨(mem_routeW (g1W j hj)).2.1, ?_⟩
    constructor
    · intro h
      rcases (nbr (g₁ j)).mp ⟨(mem_routeW (g1W j hj)).2.2, h⟩ with h' | h' | h'
      · exact onPath_inj G p1 (by omega) (by omega) (h'.trans x0.symm)
      · exact absurd (h'.trans y0.symm) (far j hj 0 (Nat.zero_le _)).1
      · exact absurd h' (mem_routeW (g1W j hj)).1
    · intro h
      rw [h, x0]
      exact xN.2
  have A2 : ∀ j, j ≤ e2 → g₂ j ≠ a ∧ (G.Adj a (g₂ j) ↔ j = 0) := by
    intro j hj
    refine ⟨(mem_routeW (g2W j hj)).2.1, ?_⟩
    constructor
    · intro h
      rcases (nbr (g₂ j)).mp ⟨(mem_routeW (g2W j hj)).2.2, h⟩ with h' | h' | h'
      · exact absurd (x0.trans h'.symm) (far 0 (Nat.zero_le _) j hj).1
      · exact onPath_inj G p2 (by omega) (by omega) (h'.trans y0.symm)
      · exact absurd h' (mem_routeW (g2W j hj)).1
    · intro h
      rw [h, y0]
      exact yN.2
  have Ar : r ≠ a ∧ ¬ G.Adj a r := by
    refine ⟨(mem_routeW rW).2.1, fun h => ?_⟩
    rcases (nbr r).mp ⟨rH, h⟩ with h' | h' | h'
    · exact r1 0 (Nat.zero_le _) (h'.trans x0.symm)
    · exact r2 0 (Nat.zero_le _) (h'.trans y0.symm)
    · exact (mem_routeW rW).1 h'
  have zg1 : ∀ j, j ≤ e1 → z ≠ g₁ j := fun j hj h => (mem_routeW (g1W j hj)).1 h.symm
  have zg2 : ∀ j, j ≤ e2 → z ≠ g₂ j := fun j hj h => (mem_routeW (g2W j hj)).1 h.symm
  have zr' : z ≠ r := fun h => (mem_routeW rW).1 h.symm
  -- the path `a, g₁ 0, …, g₁ s1, r`
  have AR : OnPath G H (fun s => if s ≤ s1 then g₁ s else r) (s1 + 1 + 1) := by
    refine onPath_append G (p := g₁) (a := s1) (q := fun _ => r) (b := 0)
      ⟨fun j hj => g1H.1 j (by omega), fun i j ij jn => g1H.2 i j ij (by omega)⟩
      ⟨fun _ _ => rH, fun i j ij jn => absurd jn (by omega)⟩ ?_ (by omega)
    intro s hs u hu
    refine ⟨fun h => r1 s (by omega) h.symm, ?_⟩
    show G.Adj (g₁ s) r ↔ s = s1 ∧ u = 0
    constructor
    · intro ad
      exact ⟨(rs1 s hs).mp ad.symm, by omega⟩
    · intro h
      exact ((rs1 s hs).mpr h.1).symm
  have path1 : OnPath G H
      (fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) (s1 + 2 + 1) := by
    refine onPath_cons G aH AR ?_ (by omega)
    intro u hu
    show a ≠ (if u ≤ s1 then g₁ u else r) ∧ (G.Adj a (if u ≤ s1 then g₁ u else r) ↔ u = 0)
    by_cases us : u ≤ s1
    · rw [if_pos us]
      exact ⟨fun h => (A1 u (by omega)).1 h.symm, (A1 u (by omega)).2⟩
    · rw [if_neg us]
      exact ⟨fun h => Ar.1 h.symm, ⟨fun h => absurd h Ar.2, fun h => by omega⟩⟩
  have path3 : OnPath G H (fun i => if i = 0 then a else g₂ (i - 1)) (e2 + 1 + 1) := by
    refine onPath_cons G aH g2H ?_ (by omega)
    intro u hu
    exact ⟨fun h => (A2 u hu).1 h.symm, (A2 u hu).2⟩
  have first1 : (fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) 0 = a :=
    if_pos rfl
  have first3 : (fun i => if i = 0 then a else g₂ (i - 1)) 0 = a := if_pos rfl
  have last1 : (fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r))
      (s1 + 2) = r := by
    show (if s1 + 2 = 0 then a else (if s1 + 2 - 1 ≤ s1 then g₁ (s1 + 2 - 1) else r)) = r
    rw [if_neg (show ¬ s1 + 2 = 0 by omega), if_neg (show ¬ s1 + 2 - 1 ≤ s1 by omega)]
  have last3 : (fun i => if i = 0 then a else g₂ (i - 1)) (e2 + 1) = g₂ e2 := by
    show (if e2 + 1 = 0 then a else g₂ (e2 + 1 - 1)) = g₂ e2
    rw [if_neg (Nat.succ_ne_zero e2), Nat.add_sub_cancel]
  have off1 : ∀ i ≤ s1 + 2,
      z ≠ (fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) i ∧
      (G.Adj z ((fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) i) ↔
        i = 0 ∨ i = s1 + 2) := by
    intro i hi
    show z ≠ (if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) ∧
      (G.Adj z (if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) ↔
        i = 0 ∨ i = s1 + 2)
    by_cases iz : i = 0
    · rw [if_pos iz]
      exact ⟨za, ⟨fun _ => Or.inl iz, fun _ => zN.2.symm⟩⟩
    · rw [if_neg iz]
      by_cases is : i - 1 ≤ s1
      · rw [if_pos is]
        refine ⟨zg1 _ (by omega), ?_⟩
        rw [z1 (i - 1) (by omega)]
        omega
      · rw [if_neg is]
        exact ⟨zr', ⟨fun _ => by omega, fun _ => zr⟩⟩
  have off3 : ∀ j ≤ e2 + 1, z ≠ (fun i => if i = 0 then a else g₂ (i - 1)) j ∧
      (G.Adj z ((fun i => if i = 0 then a else g₂ (i - 1)) j) ↔ j = 0 ∨ j = e2 + 1) := by
    intro i hi
    show z ≠ (if i = 0 then a else g₂ (i - 1)) ∧
      (G.Adj z (if i = 0 then a else g₂ (i - 1)) ↔ i = 0 ∨ i = e2 + 1)
    by_cases iz : i = 0
    · rw [if_pos iz]
      exact ⟨za, ⟨fun _ => Or.inl iz, fun _ => zN.2.symm⟩⟩
    · rw [if_neg iz]
      refine ⟨zg2 _ (by omega), ?_⟩
      rw [z2 (i - 1) (by omega)]
      omega
  have apart : ∀ i, 1 ≤ i → i ≤ s1 + 2 → ∀ j, 1 ≤ j → j ≤ e2 + 1 →
      (fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) i ≠
        (fun i => if i = 0 then a else g₂ (i - 1)) j ∧
      (G.Adj ((fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) i)
        ((fun i => if i = 0 then a else g₂ (i - 1)) j) ↔ i = s1 + 2 ∧ j = e2 + 1) := by
    intro i i1 is j j1 je
    show (if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) ≠
        (if j = 0 then a else g₂ (j - 1)) ∧
      (G.Adj (if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r))
        (if j = 0 then a else g₂ (j - 1)) ↔ i = s1 + 2 ∧ j = e2 + 1)
    rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ j = 0 by omega)]
    by_cases ii : i - 1 ≤ s1
    · rw [if_pos ii]
      have h := far (i - 1) (by omega) (j - 1) (by omega)
      exact ⟨h.1, ⟨fun ad => absurd ad h.2, fun h' => by omega⟩⟩
    · rw [if_neg ii]
      refine ⟨r2 (j - 1) (by omega), ?_⟩
      rw [rs2 (j - 1) (by omega)]
      omega
  -- the loading path `g₁ e1, …, g₁ (s1 + 1)`
  have backG := onPath_back G g1H (le_refl e1)
  have lpath : OnPath G H (fun i => g₁ (e1 - i)) (e1 - (s1 + 1) + 1) :=
    ⟨fun i hi => backG.1 i (by omega), fun i j ij jn => backG.2 i j ij (by omega)⟩
  have fresh : ∀ i ≤ e1 - (s1 + 1), ∀ j ≤ s1 + 2,
      (fun i => g₁ (e1 - i)) i ≠
        (fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) j := by
    intro i hi j hj
    show g₁ (e1 - i) ≠ (if j = 0 then a else (if j - 1 ≤ s1 then g₁ (j - 1) else r))
    by_cases jz : j = 0
    · rw [if_pos jz]
      exact (A1 _ (by omega)).1
    · rw [if_neg jz]
      by_cases js : j - 1 ≤ s1
      · rw [if_pos js]
        intro h
        have := onPath_inj G p1 (i := e1 - i) (j := j - 1) (by omega) (by omega) h
        omega
      · rw [if_neg js]
        exact fun h => r1 _ (by omega) h.symm
  have clear : ∀ i ≤ e1 - (s1 + 1), ∀ j ≤ e2 + 1,
      (fun i => g₁ (e1 - i)) i ≠ (fun i => if i = 0 then a else g₂ (i - 1)) j ∧
      ¬ G.Adj ((fun i => g₁ (e1 - i)) i) ((fun i => if i = 0 then a else g₂ (i - 1)) j) := by
    intro i hi j hj
    show g₁ (e1 - i) ≠ (if j = 0 then a else g₂ (j - 1)) ∧
      ¬ G.Adj (g₁ (e1 - i)) (if j = 0 then a else g₂ (j - 1))
    by_cases jz : j = 0
    · rw [if_pos jz]
      refine ⟨(A1 _ (by omega)).1, fun h => ?_⟩
      have := (A1 (e1 - i) (by omega)).2.mp h.symm
      omega
    · rw [if_neg jz]
      exact far _ (by omega) _ (by omega)
  have atC : ∀ i ≤ e1 - (s1 + 1), (fun i => g₁ (e1 - i)) i ≠ z ∧
      (G.Adj z ((fun i => g₁ (e1 - i)) i) ↔ i = 0) := by
    intro i hi
    refine ⟨fun h => zg1 _ (by omega) h.symm, ?_⟩
    show G.Adj z (g₁ (e1 - i)) ↔ i = 0
    rw [z1 (e1 - i) (by omega)]
    omega
  have touch : ∃ j, 1 ≤ j ∧ j < s1 + 2 ∧
      G.Adj ((fun i => g₁ (e1 - i)) (e1 - (s1 + 1)))
        ((fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) j) := by
    refine ⟨s1 + 1, by omega, by omega, ?_⟩
    show G.Adj (g₁ (e1 - (e1 - (s1 + 1))))
      (if s1 + 1 = 0 then a else (if s1 + 1 - 1 ≤ s1 then g₁ (s1 + 1 - 1) else r))
    rw [if_neg (Nat.succ_ne_zero s1), if_pos (show s1 + 1 - 1 ≤ s1 by omega),
      show e1 - (e1 - (s1 + 1)) = s1 + 1 by omega, Nat.add_sub_cancel]
    exact ((g1H.2 s1 (s1 + 1) (by omega) (by omega)).2.mpr rfl).symm
  have prior : ∀ i < e1 - (s1 + 1), ∀ j < s1 + 2,
      ¬ G.Adj ((fun i => g₁ (e1 - i)) i)
        ((fun i => if i = 0 then a else (if i - 1 ≤ s1 then g₁ (i - 1) else r)) j) := by
    intro i hi j hj
    show ¬ G.Adj (g₁ (e1 - i)) (if j = 0 then a else (if j - 1 ≤ s1 then g₁ (j - 1) else r))
    by_cases jz : j = 0
    · rw [if_pos jz]
      intro h
      have := (A1 (e1 - i) (by omega)).2.mp h.symm
      omega
    · rw [if_neg jz, if_pos (show j - 1 ≤ s1 by omega)]
      intro h
      have := (g1H.2 (j - 1) (e1 - i) (by omega) (by omega)).2.mp h.symm
      omega
  exact hub z zN.1 (Or.inr ⟨a, r, g₂ e2,
    ⟨s1 + 2, _, e2 + 1, _, zN.1, path1, path3, first1, last1, first3, last3,
      by omega, by omega, off1, off3, apart⟩,
    _, e1 - (s1 + 1), ⟨lpath, fresh, clear, atC, touch, prior⟩⟩)

end PairA

/-- lem:route-pair, part (a), paper.tex 2374, given that even-hole-free induced subgraphs
contain no theta. -/
theorem routePairA_of (thetaFree : LocalThetaFree) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : Finset V) (a x y z : V),
      NamingHyp G H a → IsNeighborOrdering G H a x y z →
        (∃ (g₁ : ℕ → V) (d₁ : ℕ) (g₂ : ℕ → V) (d₂ : ℕ),
          OnPath G (routeW H a z) g₁ (d₁ + 1) ∧ OnPath G (routeW H a z) g₂ (d₂ + 1) ∧
          g₁ 0 = x ∧ g₂ 0 = y ∧ G.Adj z (g₁ d₁) ∧ G.Adj z (g₂ d₂) ∧
          ∀ i ≤ d₁, ∀ j ≤ d₂, g₁ i ≠ g₂ j ∧ ¬ G.Adj (g₁ i) (g₂ j)) →
        ∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n := by
  intro V _ _ G _ H a x y z hyp ord ex P0 sees0
  classical
  obtain ⟨g₁, d₁, g₂, d₂, p1, p2, x0, y0, za1, za2, far⟩ := ex
  have hyp0 := hyp
  obtain ⟨hub, ehf, aH, card, indep, conn, nb⟩ := hyp
  have nbr := ordering_nbr G ord
  have xN := (nbr x).mpr (Or.inl rfl)
  have yN := (nbr y).mpr (Or.inr (Or.inl rfl))
  have zN := (nbr z).mpr (Or.inr (Or.inr rfl))
  have hx : x ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨xN.1, (mem_nbhd G).mpr xN.2⟩
  have hy : y ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨yN.1, (mem_nbhd G).mpr yN.2⟩
  have hz : z ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨zN.1, (mem_nbhd G).mpr zN.2⟩
  have nzx : ¬ G.Adj z x := indep z hz x hx
  have nzy : ¬ G.Adj z y := indep z hz y hy
  have ord' : IsNeighborOrdering G H a y x z := by
    obtain ⟨hN, xy, xz, yz⟩ := ord
    refine ⟨?_, xy.symm, yz, xz⟩
    rw [hN]
    exact Finset.insert_comm x y {z}
  have sw : Statement.routeSwitch := routeSwitch_of thetaFree
  have pn : Statement.pathNeighbors := pathNeighbors_of thetaFree
  -- the first neighbors of `z` on the two paths
  have ex1 : ∃ j, j ≤ d₁ ∧ G.Adj z (g₁ j) := ⟨d₁, le_rfl, za1⟩
  have ex2 : ∃ j, j ≤ d₂ ∧ G.Adj z (g₂ j) := ⟨d₂, le_rfl, za2⟩
  obtain ⟨e1, ⟨e1d, e1adj⟩, e1min⟩ : ∃ e1, (e1 ≤ d₁ ∧ G.Adj z (g₁ e1)) ∧
      ∀ j, j ≤ d₁ → G.Adj z (g₁ j) → e1 ≤ j :=
    ⟨Nat.find ex1, Nat.find_spec ex1, fun j u v => Nat.find_min' ex1 ⟨u, v⟩⟩
  obtain ⟨e2, ⟨e2d, e2adj⟩, e2min⟩ : ∃ e2, (e2 ≤ d₂ ∧ G.Adj z (g₂ e2)) ∧
      ∀ j, j ≤ d₂ → G.Adj z (g₂ j) → e2 ≤ j :=
    ⟨Nat.find ex2, Nat.find_spec ex2, fun j u v => Nat.find_min' ex2 ⟨u, v⟩⟩
  have z1 : ∀ j, j ≤ e1 → (G.Adj z (g₁ j) ↔ j = e1) := by
    intro j hj
    constructor
    · intro ad
      have := e1min j (by omega) ad
      omega
    · intro h
      rw [h]
      exact e1adj
  have z2 : ∀ j, j ≤ e2 → (G.Adj z (g₂ j) ↔ j = e2) := by
    intro j hj
    constructor
    · intro ad
      have := e2min j (by omega) ad
      omega
    · intro h
      rw [h]
      exact e2adj
  have q1 : OnPath G (routeW H a z) g₁ (e1 + 1) :=
    ⟨fun j hj => p1.1 j (by omega), fun i j ij jn => p1.2 i j ij (by omega)⟩
  have q2 : OnPath G (routeW H a z) g₂ (e2 + 1) :=
    ⟨fun j hj => p2.1 j (by omega), fun i j ij jn => p2.2 i j ij (by omega)⟩
  have far' : ∀ i, i ≤ e1 → ∀ j, j ≤ e2 → g₁ i ≠ g₂ j ∧ ¬ G.Adj (g₁ i) (g₂ j) :=
    fun i hi j hj => far i (by omega) j (by omega)
  have t12 := far' e1 le_rfl e2 le_rfl
  have back1 : ∀ j ≤ e1, (G.Adj z ((fun j => g₁ (e1 - j)) j) ↔ j = 0) := by
    intro j hj
    show G.Adj z (g₁ (e1 - j)) ↔ j = 0
    rw [z1 (e1 - j) (by omega)]
    omega
  have back2 : ∀ j ≤ e2, (G.Adj z ((fun j => g₂ (e2 - j)) j) ↔ j = 0) := by
    intro j hj
    show G.Adj z (g₂ (e2 - j)) ↔ j = 0
    rw [z2 (e2 - j) (by omega)]
    omega
  -- a path whose neighbors of `z` are `t₁` and a vertex `r`
  have S1 : ∃ (P1 : Route G (routeW H a z) x y) (r : V), r ≠ g₁ e1 ∧ G.Adj z r ∧
      (∃ i ≤ P1.n, P1.p i = g₁ e1) ∧ (∃ i ≤ P1.n, P1.p i = r) ∧
      ∀ i ≤ P1.n, G.Adj z (P1.p i) → P1.p i = g₁ e1 ∨ P1.p i = r := by
    obtain ⟨c, cn, zc, swc⟩ := sw G H a x y z hyp0 ord P0 sees0
    have c0 : c ≠ 0 := by
      intro h
      have := (zc 0 (Nat.zero_le _)).mpr (Or.inl h.symm)
      rw [P0.first] at this
      exact nzx this
    have pq : P0.p c ≠ P0.p (c + 1) := (P0.path.2 c (c + 1) (by omega) (by omega)).1
    have zp : G.Adj z (P0.p c) := (zc c (by omega)).mpr (Or.inl rfl)
    have zq : G.Adj z (P0.p (c + 1)) := (zc (c + 1) cn).mpr (Or.inr rfl)
    by_cases h1 : g₁ e1 = P0.p c
    · refine ⟨P0, P0.p (c + 1), fun h => pq (h.trans h1).symm, zq, ⟨c, by omega, h1.symm⟩,
        ⟨c + 1, cn, rfl⟩, ?_⟩
      intro i hi ad
      rcases (zc i hi).mp ad with h | h
      · left
        rw [h]
        exact h1.symm
      · right
        rw [h]
    · by_cases h2 : g₁ e1 = P0.p (c + 1)
      · refine ⟨P0, P0.p c, fun h => pq (h.trans h2), zp, ⟨c + 1, cn, h2.symm⟩,
          ⟨c, by omega, rfl⟩, ?_⟩
        intro i hi ad
        rcases (zc i hi).mp ad with h | h
        · right
          rw [h]
        · left
          rw [h]
          exact h2.symm
      · have last : (fun j => g₁ (e1 - j)) e1 = P0.p 0 := by
          show g₁ (e1 - e1) = P0.p 0
          rw [Nat.sub_self, x0, P0.first]
        have res := swc (g₁ e1) (q1.1 e1 (by omega)) h1 h2 e1adj
          ⟨fun j => g₁ (e1 - j), e1, onPath_back G q1 (le_refl e1), rfl, back1,
            0, Nat.zero_le _, Or.inl (by omega), last⟩
        obtain ⟨_, Q, r, hr, ht, hrq, only⟩ := res
        refine ⟨Q, r, ?_, ?_, ht, hrq, only⟩
        · rcases hr with h | h
          · rw [h]
            exact fun h' => h1 h'.symm
          · rw [h]
            exact fun h' => h2 h'.symm
        · rcases hr with h | h
          · rw [h]
            exact zp
          · rw [h]
            exact zq
  obtain ⟨P1, r, rt1, zr, ht1, hr1, only1⟩ := S1
  obtain ⟨it, hit, et⟩ := ht1
  obtain ⟨ir, hir, er⟩ := hr1
  have sees1 : SeesPath G z P1.p P1.n := ⟨ir, hir, by rw [er]; exact zr⟩
  obtain ⟨c1, c10, c1n, zc1⟩ := pn G H a x y z hyp0 ord P1 sees1
  have hit' := (zc1 it hit).mp (by rw [et]; exact e1adj)
  have hir' := (zc1 ir hir).mp (by rw [er]; exact zr)
  have itir : it ≠ ir := by
    intro h
    rw [h] at et
    exact rt1 (er.symm.trans et)
  have t1r : G.Adj (g₁ e1) r := by
    rw [← et, ← er]
    rcases Nat.lt_or_gt_of_ne itir with lt | gt
    · exact (P1.path.2 it ir lt (by omega)).2.mpr (by omega)
    · exact ((P1.path.2 ir it gt (by omega)).2.mpr (by omega)).symm
  have rW : r ∈ routeW H a z := by
    rw [← er]
    exact P1.path.1 ir (by omega)
  have t2r_ne : g₂ e2 ≠ r := by
    intro h
    apply t12.2
    rw [h]
    exact t1r
  -- `t₂` is adjacent to `r`
  have t2r : G.Adj (g₂ e2) r := by
    obtain ⟨c, cn, zc, swc⟩ := sw G H a x y z hyp0 ord P1 sees1
    have hp := only1 c (by omega) ((zc c (by omega)).mpr (Or.inl rfl))
    have hq := only1 (c + 1) cn ((zc (c + 1) cn).mpr (Or.inr rfl))
    have cN : c + 1 ≠ P1.n := by
      intro h
      have := (zc P1.n le_rfl).mpr (Or.inr h.symm)
      rw [P1.last] at this
      exact nzy this
    have ne1 : g₂ e2 ≠ P1.p c := by
      rcases hp with h | h
      · rw [h]
        exact fun h' => t12.1 h'.symm
      · rw [h]
        exact t2r_ne
    have ne2 : g₂ e2 ≠ P1.p (c + 1) := by
      rcases hq with h | h
      · rw [h]
        exact fun h' => t12.1 h'.symm
      · rw [h]
        exact t2r_ne
    have last : (fun j => g₂ (e2 - j)) e2 = P1.p P1.n := by
      show g₂ (e2 - e2) = P1.p P1.n
      rw [Nat.sub_self, y0, P1.last]
    have res := (swc (g₂ e2) (q2.1 e2 (by omega)) ne1 ne2 e2adj
      ⟨fun j => g₂ (e2 - j), e2, onPath_back G q2 (le_refl e2), rfl, back2,
        P1.n, le_rfl, Or.inr (by omega), last⟩).1
    rcases res with ad | ad
    · rcases hp with h | h
      · rw [h] at ad
        exact absurd ad.symm t12.2
      · rw [h] at ad
        exact ad
    · rcases hq with h | h
      · rw [h] at ad
        exact absurd ad.symm t12.2
      · rw [h] at ad
        exact ad
  have r1 : ∀ j, j ≤ e1 → r ≠ g₁ j := by
    intro j hj h
    have ad : G.Adj z (g₁ j) := by
      rw [← h]
      exact zr
    have := (z1 j hj).mp ad
    rw [this] at h
    exact rt1 h
  have r2 : ∀ j, j ≤ e2 → r ≠ g₂ j := by
    intro j hj h
    have ad : G.Adj z (g₂ j) := by
      rw [← h]
      exact zr
    have := (z2 j hj).mp ad
    rw [this] at h
    exact t2r_ne h.symm
  -- the first neighbors of `r` on the two paths
  have exs1 : ∃ j, j ≤ e1 ∧ G.Adj r (g₁ j) := ⟨e1, le_rfl, t1r.symm⟩
  have exs2 : ∃ j, j ≤ e2 ∧ G.Adj r (g₂ j) := ⟨e2, le_rfl, t2r.symm⟩
  obtain ⟨s1, ⟨s1e, s1adj⟩, s1min⟩ : ∃ s, (s ≤ e1 ∧ G.Adj r (g₁ s)) ∧
      ∀ j, j ≤ e1 → G.Adj r (g₁ j) → s ≤ j :=
    ⟨Nat.find exs1, Nat.find_spec exs1, fun j u v => Nat.find_min' exs1 ⟨u, v⟩⟩
  obtain ⟨s2, ⟨s2e, s2adj⟩, s2min⟩ : ∃ s, (s ≤ e2 ∧ G.Adj r (g₂ s)) ∧
      ∀ j, j ≤ e2 → G.Adj r (g₂ j) → s ≤ j :=
    ⟨Nat.find exs2, Nat.find_spec exs2, fun j u v => Nat.find_min' exs2 ⟨u, v⟩⟩
  have rs1 : ∀ j, j ≤ s1 → (G.Adj r (g₁ j) ↔ j = s1) := by
    intro j hj
    constructor
    · intro ad
      have := s1min j (by omega) ad
      omega
    · intro h
      rw [h]
      exact s1adj
  have rs2 : ∀ j, j ≤ s2 → (G.Adj r (g₂ j) ↔ j = s2) := by
    intro j hj
    constructor
    · intro ad
      have := s2min j (by omega) ad
      omega
    · intro h
      rw [h]
      exact s2adj
  -- the path `g₁ 0, …, g₁ s1, r, g₂ s2, …, g₂ 0`
  have AR : OnPath G (routeW H a z) (fun s => if s ≤ s1 then g₁ s else r) (s1 + 1 + 1) := by
    refine onPath_append G (p := g₁) (a := s1) (q := fun _ => r) (b := 0)
      ⟨fun j hj => q1.1 j (by omega), fun i j ij jn => q1.2 i j ij (by omega)⟩
      ⟨fun _ _ => rW, fun i j ij jn => absurd jn (by omega)⟩ ?_ (by omega)
    intro s hs u hu
    refine ⟨fun h => r1 s (by omega) h.symm, ?_⟩
    show G.Adj (g₁ s) r ↔ s = s1 ∧ u = 0
    constructor
    · intro ad
      exact ⟨(rs1 s hs).mp ad.symm, by omega⟩
    · intro h
      exact ((rs1 s hs).mpr h.1).symm
  obtain ⟨Qf, hQf⟩ : ∃ Qf : ℕ → V, Qf = fun s =>
      if s ≤ s1 + 1 then (if s ≤ s1 then g₁ s else r) else g₂ (s2 - (s - (s1 + 1 + 1))) :=
    ⟨_, rfl⟩
  have qpath : OnPath G (routeW H a z) Qf (s1 + s2 + 2 + 1) := by
    rw [hQf]
    refine onPath_append G AR
      (onPath_back G (n := e2) q2 (show s2 ≤ e2 from s2e)) ?_ (by omega)
    intro s hs u hu
    show (if s ≤ s1 then g₁ s else r) ≠ g₂ (s2 - u) ∧
      (G.Adj (if s ≤ s1 then g₁ s else r) (g₂ (s2 - u)) ↔ s = s1 + 1 ∧ u = 0)
    by_cases ss : s ≤ s1
    · rw [if_pos ss]
      have h := far' s (by omega) (s2 - u) (by omega)
      exact ⟨h.1, ⟨fun ad => absurd ad h.2, fun h' => by omega⟩⟩
    · rw [if_neg ss]
      refine ⟨r2 (s2 - u) (by omega), ?_⟩
      rw [rs2 (s2 - u) (by omega)]
      omega
  have Qa : ∀ s, s ≤ s1 → Qf s = g₁ s := by
    intro s h
    rw [hQf]
    show (if s ≤ s1 + 1 then (if s ≤ s1 then g₁ s else r)
      else g₂ (s2 - (s - (s1 + 1 + 1)))) = g₁ s
    rw [if_pos (show s ≤ s1 + 1 by omega), if_pos h]
  have Qr : Qf (s1 + 1) = r := by
    rw [hQf]
    show (if s1 + 1 ≤ s1 + 1 then (if s1 + 1 ≤ s1 then g₁ (s1 + 1) else r)
      else g₂ (s2 - (s1 + 1 - (s1 + 1 + 1)))) = r
    rw [if_pos (le_refl _), if_neg (show ¬ s1 + 1 ≤ s1 by omega)]
  have Qb : ∀ s, s1 + 1 < s → Qf s = g₂ (s2 - (s - (s1 + 1 + 1))) := by
    intro s h
    rw [hQf]
    show (if s ≤ s1 + 1 then (if s ≤ s1 then g₁ s else r)
      else g₂ (s2 - (s - (s1 + 1 + 1)))) = g₂ (s2 - (s - (s1 + 1 + 1)))
    rw [if_neg (show ¬ s ≤ s1 + 1 by omega)]
  have qfirst : Qf 0 = x := (Qa 0 (Nat.zero_le _)).trans x0
  have qlast : Qf (s1 + s2 + 2) = y := by
    rw [Qb _ (by omega), show s2 - (s1 + s2 + 2 - (s1 + 1 + 1)) = 0 by omega]
    exact y0
  have sees2 : SeesPath G z Qf (s1 + s2 + 2) := ⟨s1 + 1, by omega, by rw [Qr]; exact zr⟩
  obtain ⟨c2, c20, c2n, zc2⟩ := pn G H a x y z hyp0 ord
    ⟨s1 + s2 + 2, Qf, qpath, qfirst, qlast⟩ sees2
  have zc2' : ∀ i, i ≤ s1 + s2 + 2 → (G.Adj z (Qf i) ↔ i = c2 ∨ i = c2 + 1) := zc2
  have h0 := (zc2' (s1 + 1) (by omega)).mp (by rw [Qr]; exact zr)
  have hA : s1 = e1 ↔ (s1 = c2 ∨ s1 = c2 + 1) := by
    rw [← zc2' s1 (by omega), Qa s1 le_rfl, z1 s1 s1e]
  have hB : s2 = e2 ↔ (s1 + 2 = c2 ∨ s1 + 2 = c2 + 1) := by
    rw [← zc2' (s1 + 2) (by omega), Qb (s1 + 2) (by omega),
      show s2 - (s1 + 2 - (s1 + 1 + 1)) = s2 by omega, z2 s2 s2e]
  have key : (s1 = e1 ∧ s2 < e2) ∨ (s1 < e1 ∧ s2 = e2) := by omega
  rcases key with ⟨u1, u2⟩ | ⟨u1, u2⟩
  · -- the mirror image
    have rs1' : ∀ j, j ≤ e1 → (G.Adj r (g₁ j) ↔ j = e1) := by
      intro j hj
      rw [← u1]
      exact rs1 j (by omega)
    exact pair_final G hyp0 ord' q2 q1 y0 x0 z2 z1
      (fun i hi j hj => flip_apart G (far' j hj i hi)) rW zr r2 r1 u2 rs2 rs1'
  · have rs2' : ∀ j, j ≤ e2 → (G.Adj r (g₂ j) ↔ j = e2) := by
      intro j hj
      rw [← u2]
      exact rs2 j (by omega)
    exact pair_final G hyp0 ord q1 q2 x0 y0 z1 z2 far' rW zr r1 r2 u1 rs1 rs2'

end Sec6

end EHFPaper
