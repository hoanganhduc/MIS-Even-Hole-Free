import Statements.PaperSec6Pyramid

/-!
# lem:route-pair, part (b) (paper.tex 2371-2377, proof of (b) 2407-2412)

`routePairB_of`: from two `z`-arms at distinct edges of an `xy`-path with no neighbor of `z`,
two disjoint anticomplete paths from `x` and from `y` to neighbors of `z`. The arms are
disjoint and anticomplete by lem:route-separated applied to the hole `C(P)`; that lemma is an
explicit hypothesis (`Statement.routeSeparated`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

section Pair

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For an `xy`-path `P` in `W = H - {a, z}`: `a` is adjacent exactly to the two ends of `P`,
and `P` has length at least two. -/
theorem route_apex {H : Finset V} {a x y z : V} (ord : IsNeighborOrdering G H a x y z)
    (indep : Independent G (nbhdIn G H a)) (P : Route G (routeW H a z) x y) :
    (∀ i, i ≤ P.n → (G.Adj a (P.p i) ↔ i = 0 ∨ i = P.n)) ∧ 2 ≤ P.n := by
  have nbr := ordering_nbr G ord
  obtain ⟨hN, xy, xz, yz⟩ := ord
  have xN := (nbr x).mpr (Or.inl rfl)
  have yN := (nbr y).mpr (Or.inr (Or.inl rfl))
  have Pp : ∀ i, i ≤ P.n → P.p i ∈ routeW H a z := fun i hi => P.path.1 i (by omega)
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
  refine ⟨aP, ?_⟩
  have nxy : ¬ G.Adj x y := by
    have hx : x ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨xN.1, (mem_nbhd G).mpr xN.2⟩
    have hy : y ∈ H ∩ nbhd G a := Finset.mem_inter.mpr ⟨yN.1, (mem_nbhd G).mpr yN.2⟩
    exact indep x hx y hy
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

/-- paper.tex 2059: `V(P) ∪ {a}` induces the hole `a, P 0, …, P n`. -/
theorem route_hole {H : Finset V} {a x y z : V} (aH : a ∈ H)
    (ord : IsNeighborOrdering G H a x y z) (indep : Independent G (nbhdIn G H a))
    (P : Route G (routeW H a z) x y) :
    Rim G H (fun s => if s = 0 then a else P.p (s - 1)) (P.n + 2) := by
  obtain ⟨aP, n2⟩ := route_apex G ord indep P
  refine ⟨by omega, ?_, ?_⟩
  · intro s hs
    show (if s = 0 then a else P.p (s - 1)) ∈ H
    by_cases sz : s = 0
    · rw [if_pos sz]
      exact aH
    · rw [if_neg sz]
      exact (mem_routeW (P.path.1 (s - 1) (by omega))).2.2
  · intro s r sr rn
    show (if s = 0 then a else P.p (s - 1)) ≠ (if r = 0 then a else P.p (r - 1)) ∧
      (G.Adj (if s = 0 then a else P.p (s - 1)) (if r = 0 then a else P.p (r - 1)) ↔
        s + 1 = r ∨ s = 0 ∧ r + 1 = P.n + 2)
    rw [if_neg (show ¬ r = 0 by omega)]
    by_cases sz : s = 0
    · rw [if_pos sz]
      refine ⟨fun e => (mem_routeW (P.path.1 (r - 1) (by omega))).2.1 e.symm, ?_⟩
      rw [aP (r - 1) (by omega)]
      omega
    · rw [if_neg sz]
      have h := P.path.2 (s - 1) (r - 1) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega

/-- Part (b) of lem:route-pair for two arms at the edges `k < k'`. -/
theorem pair_of_arms (sep : Statement.routeSeparated) {H : Finset V} {a x y z : V}
    (hyp : NamingHyp G H a) (ord : IsNeighborOrdering G H a x y z)
    (P : Route G (routeW H a z) x y) {k k' : ℕ} {f f' : ℕ → V} {m m' : ℕ} (lt : k < k')
    (arm : IsArmAt G (routeW H a z) z P.p P.n k f m)
    (arm' : IsArmAt G (routeW H a z) z P.p P.n k' f' m') :
    ∃ (g₁ : ℕ → V) (d₁ : ℕ) (g₂ : ℕ → V) (d₂ : ℕ),
      OnPath G (routeW H a z) g₁ (d₁ + 1) ∧ OnPath G (routeW H a z) g₂ (d₂ + 1) ∧
      g₁ 0 = x ∧ g₂ 0 = y ∧ G.Adj z (g₁ d₁) ∧ G.Adj z (g₂ d₂) ∧
      ∀ i ≤ d₁, ∀ j ≤ d₂, g₁ i ≠ g₂ j ∧ ¬ G.Adj (g₁ i) (g₂ j) := by
  classical
  obtain ⟨hub, ehf, aH, card, indep, conn, nb⟩ := hyp
  obtain ⟨aP, n2⟩ := route_apex G ord indep P
  have hole := route_hole G aH ord indep P
  have nbr := ordering_nbr G ord
  obtain ⟨kn, fpath, fz, fP⟩ := arm
  obtain ⟨kn', fpath', fz', fP'⟩ := arm'
  have Pp : ∀ i, i ≤ P.n → P.p i ∈ routeW H a z := fun i hi => P.path.1 i (by omega)
  have fW : ∀ j, j ≤ m → f j ∈ routeW H a z ∧ ∀ i, i ≤ P.n → f j ≠ P.p i := by
    intro j hj
    have h := Finset.mem_sdiff.mp (fpath.1 j (by omega))
    exact ⟨h.1, fun i hi e => h.2 (mem_pathPortion.mpr ⟨i, Nat.zero_le _, by omega, e⟩)⟩
  have fW' : ∀ j, j ≤ m' → f' j ∈ routeW H a z ∧ ∀ i, i ≤ P.n → f' j ≠ P.p i := by
    intro j hj
    have h := Finset.mem_sdiff.mp (fpath'.1 j (by omega))
    exact ⟨h.1, fun i hi e => h.2 (mem_pathPortion.mpr ⟨i, Nat.zero_le _, by omega, e⟩)⟩
  have notNbr : ∀ v, v ∈ routeW H a z → (∀ i, i ≤ P.n → v ≠ P.p i) → ¬ G.Adj a v := by
    intro v hv offP h
    rcases (nbr v).mp ⟨(mem_routeW hv).2.2, h⟩ with e | e | e
    · exact offP 0 (Nat.zero_le _) (e.trans P.first.symm)
    · exact offP P.n le_rfl (e.trans P.last.symm)
    · exact (mem_routeW hv).1 e
  have fWpath : OnPath G (routeW H a z) f (m + 1) :=
    ⟨fun j hj => (fW j (by omega)).1, fpath.2⟩
  have fWpath' : OnPath G (routeW H a z) f' (m' + 1) :=
    ⟨fun j hj => (fW' j (by omega)).1, fpath'.2⟩
  -- the arms are disjoint and anticomplete
  have attach : ∀ (e : ℕ) (h : ℕ → V) (l : ℕ), e < P.n →
      OnPath G (routeW H a z) h (l + 1) →
      (∀ j, j ≤ l → h j ∈ routeW H a z ∧ ∀ i, i ≤ P.n → h j ≠ P.p i) →
      (∀ j ≤ l, ∀ i ≤ P.n, G.Adj (h j) (P.p i) ↔ j = l ∧ (i = e ∨ i = e + 1)) →
      ∀ u ∈ pathVertices h l, ∀ i, i < P.n + 2 →
        (G.Adj u ((fun s => if s = 0 then a else P.p (s - 1)) i) ↔
          u = h l ∧ (i = e + 1 ∨ i = (e + 1 + 1) % (P.n + 2))) := by
    intro e h l en hpath hW hP u hu i hi
    obtain ⟨j, _, hj, eu⟩ := mem_pathPortion.mp hu
    rw [Nat.mod_eq_of_lt (show e + 1 + 1 < P.n + 2 by omega), eu]
    show G.Adj (h j) (if i = 0 then a else P.p (i - 1)) ↔ h j = h l ∧ (i = e + 1 ∨ i = e + 1 + 1)
    by_cases iz : i = 0
    · rw [if_pos iz]
      constructor
      · intro ad
        exact absurd ad.symm (notNbr (h j) (hW j (by omega)).1 (hW j (by omega)).2)
      · intro x
        omega
    · rw [if_neg iz, hP j (by omega) (i - 1) (by omega)]
      constructor
      · intro x
        refine ⟨by rw [x.1], ?_⟩
        omega
      · intro x
        refine ⟨onPath_inj G hpath (by omega) (by omega) x.1, ?_⟩
        omega
  have offHole : ∀ (h : ℕ → V) (l : ℕ),
      (∀ j, j ≤ l → h j ∈ routeW H a z ∧ ∀ i, i ≤ P.n → h j ≠ P.p i) →
      ∀ i, i < P.n + 2 → (fun s => if s = 0 then a else P.p (s - 1)) i ∉ pathVertices h l := by
    intro h l hW i hi hmem
    obtain ⟨j, _, hj, e⟩ := mem_pathPortion.mp hmem
    have e' : (if i = 0 then a else P.p (i - 1)) = h j := e
    by_cases iz : i = 0
    · rw [if_pos iz] at e'
      exact (mem_routeW (hW j (by omega)).1).2.1 e'.symm
    · rw [if_neg iz] at e'
      exact (hW j (by omega)).2 (i - 1) (by omega) e'.symm
  have subH : ∀ (h : ℕ → V) (l : ℕ),
      (∀ j, j ≤ l → h j ∈ routeW H a z ∧ ∀ i, i ≤ P.n → h j ≠ P.p i) →
      pathVertices h l ⊆ H := by
    intro h l hW v hv
    obtain ⟨j, _, hj, e⟩ := mem_pathPortion.mp hv
    rw [e]
    exact (mem_routeW (hW j (by omega)).1).2.2
  have far := (sep G H (fun s => if s = 0 then a else P.p (s - 1)) (P.n + 2)
    (pathVertices f m) (pathVertices f' m') (f m) (f' m') (k + 1) (k' + 1) ehf hole
    (subH f m fW) (subH f' m' fW')
    (portion_joined G fWpath (by omega) le_rfl) (portion_joined G fWpath' (by omega) le_rfl)
    (offHole f m fW) (offHole f' m' fW')
    (mem_pathPortion.mpr ⟨m, Nat.zero_le _, by omega, rfl⟩)
    (mem_pathPortion.mpr ⟨m', Nat.zero_le _, by omega, rfl⟩)
    (by omega) (by omega)
    (attach k f m kn fWpath fW fP) (attach k' f' m' kn' fWpath' fW' fP') (by omega)).1
  have ff : ∀ j, j ≤ m → ∀ j', j' ≤ m' → f j ≠ f' j' ∧ ¬ G.Adj (f j) (f' j') :=
    fun j hj j' hj' => far (f j) (mem_pathPortion.mpr ⟨j, Nat.zero_le _, by omega, rfl⟩)
      (f' j') (mem_pathPortion.mpr ⟨j', Nat.zero_le _, by omega, rfl⟩)
  -- the two paths
  have pre : OnPath G (routeW H a z) P.p (k + 1) :=
    ⟨fun i hi => Pp i (by omega), fun i j ij jn => P.path.2 i j ij (by omega)⟩
  have backP := onPath_back G P.path (le_refl P.n)
  have suf : OnPath G (routeW H a z) (fun s => P.p (P.n - s)) (P.n - (k' + 1) + 1) :=
    ⟨fun i hi => backP.1 i (by omega), fun i j ij jn => backP.2 i j ij (by omega)⟩
  have path1 : OnPath G (routeW H a z)
      (fun s => if s ≤ k then P.p s else f (m - (s - (k + 1)))) (k + m + 1 + 1) := by
    refine onPath_append G pre (onPath_back G fWpath (le_refl m)) ?_ (by omega)
    intro i hi u hu
    refine ⟨fun e => (fW (m - u) (by omega)).2 i (by omega) e.symm, ?_⟩
    show G.Adj (P.p i) (f (m - u)) ↔ i = k ∧ u = 0
    constructor
    · intro ad
      have := (fP (m - u) (by omega) i (by omega)).mp ad.symm
      omega
    · intro h
      exact ((fP (m - u) (by omega) i (by omega)).mpr (by omega)).symm
  have path2 : OnPath G (routeW H a z)
      (fun s => if s ≤ P.n - (k' + 1) then P.p (P.n - s)
        else f' (m' - (s - (P.n - (k' + 1) + 1)))) (P.n - (k' + 1) + m' + 1 + 1) := by
    refine onPath_append G suf (onPath_back G fWpath' (le_refl m')) ?_ (by omega)
    intro i hi u hu
    refine ⟨fun e => (fW' (m' - u) (by omega)).2 (P.n - i) (by omega) e.symm, ?_⟩
    show G.Adj (P.p (P.n - i)) (f' (m' - u)) ↔ i = P.n - (k' + 1) ∧ u = 0
    constructor
    · intro ad
      have := (fP' (m' - u) (by omega) (P.n - i) (by omega)).mp ad.symm
      omega
    · intro h
      exact ((fP' (m' - u) (by omega) (P.n - i) (by omega)).mpr (by omega)).symm
  refine ⟨_, k + m + 1, _, P.n - (k' + 1) + m' + 1, path1, path2, ?_, ?_, ?_, ?_, ?_⟩
  · show (if 0 ≤ k then P.p 0 else f (m - (0 - (k + 1)))) = x
    rw [if_pos (Nat.zero_le k)]
    exact P.first
  · show (if 0 ≤ P.n - (k' + 1) then P.p (P.n - 0)
      else f' (m' - (0 - (P.n - (k' + 1) + 1)))) = y
    rw [if_pos (Nat.zero_le _)]
    exact P.last
  · show G.Adj z (if k + m + 1 ≤ k then P.p (k + m + 1) else f (m - (k + m + 1 - (k + 1))))
    rw [if_neg (show ¬ k + m + 1 ≤ k by omega), show m - (k + m + 1 - (k + 1)) = 0 by omega]
    exact (fz 0 (Nat.zero_le _)).mpr rfl
  · show G.Adj z (if P.n - (k' + 1) + m' + 1 ≤ P.n - (k' + 1)
        then P.p (P.n - (P.n - (k' + 1) + m' + 1))
      else f' (m' - (P.n - (k' + 1) + m' + 1 - (P.n - (k' + 1) + 1))))
    rw [if_neg (show ¬ P.n - (k' + 1) + m' + 1 ≤ P.n - (k' + 1) by omega),
      show m' - (P.n - (k' + 1) + m' + 1 - (P.n - (k' + 1) + 1)) = 0 by omega]
    exact (fz' 0 (Nat.zero_le _)).mpr rfl
  · intro i hi j hj
    show (if i ≤ k then P.p i else f (m - (i - (k + 1)))) ≠
        (if j ≤ P.n - (k' + 1) then P.p (P.n - j)
          else f' (m' - (j - (P.n - (k' + 1) + 1)))) ∧
      ¬ G.Adj (if i ≤ k then P.p i else f (m - (i - (k + 1))))
        (if j ≤ P.n - (k' + 1) then P.p (P.n - j)
          else f' (m' - (j - (P.n - (k' + 1) + 1))))
    by_cases ci : i ≤ k
    · by_cases cj : j ≤ P.n - (k' + 1)
      · rw [if_pos ci, if_pos cj]
        have h := P.path.2 i (P.n - j) (by omega) (by omega)
        refine ⟨h.1, fun ad => ?_⟩
        have := h.2.mp ad
        omega
      · rw [if_pos ci, if_neg cj]
        refine ⟨fun e => (fW' _ (by omega)).2 i (by omega) e.symm, fun ad => ?_⟩
        have := (fP' _ (by omega) i (by omega)).mp ad.symm
        omega
    · by_cases cj : j ≤ P.n - (k' + 1)
      · rw [if_neg ci, if_pos cj]
        refine ⟨(fW _ (by omega)).2 (P.n - j) (by omega), fun ad => ?_⟩
        have := (fP _ (by omega) (P.n - j) (by omega)).mp ad
        omega
      · rw [if_neg ci, if_neg cj]
        exact ff _ (by omega) _ (by omega)

end Pair

/-- lem:route-pair, part (b), paper.tex 2375, given lem:route-separated. -/
theorem routePairB_of (sep : Statement.routeSeparated) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : Finset V) (a x y z : V),
      NamingHyp G H a → IsNeighborOrdering G H a x y z →
        ∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n →
          TwoArms G (routeW H a z) z P.p P.n →
            ∃ (g₁ : ℕ → V) (d₁ : ℕ) (g₂ : ℕ → V) (d₂ : ℕ),
              OnPath G (routeW H a z) g₁ (d₁ + 1) ∧ OnPath G (routeW H a z) g₂ (d₂ + 1) ∧
              g₁ 0 = x ∧ g₂ 0 = y ∧ G.Adj z (g₁ d₁) ∧ G.Adj z (g₂ d₂) ∧
              ∀ i ≤ d₁, ∀ j ≤ d₂, g₁ i ≠ g₂ j ∧ ¬ G.Adj (g₁ i) (g₂ j) := by
  intro V _ _ G _ H a x y z hyp ord P miss two
  obtain ⟨k, k', f, m, f', m', ne, arm, arm'⟩ := two
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact pair_of_arms G sep hyp ord P lt arm arm'
  · exact pair_of_arms G sep hyp ord P gt arm' arm

end Sec6

end EHFPaper
