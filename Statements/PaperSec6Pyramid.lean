import Statements.PaperSec6Proofs
import Statements.PaperBridge

/-!
# lem:route-pyramid (paper.tex 2086-2128)

`routePyramid_of`: the statement `Statement.routePyramid`, from the connector lemma
(`connector_holds`) and the absence of thetas in an even-hole-free induced subgraph, which is
taken as an explicit hypothesis here (`localThetaFree` in `PaperSec6Local` proves it from
`Wheel.no_theta`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

/-- The absence of thetas in every even-hole-free induced subgraph (Lemma 4.3 of the paper,
local form). -/
def LocalThetaFree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), EvenHoleFreeOn G J → ∀ s t, ¬ IsTheta G J s t

section Tools

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exists_minimal_set (Q : Finset V → Prop) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → Q S →
      ∃ M, M ⊆ S ∧ Q M ∧ ∀ M', M' ⊆ M → Q M' → M' = M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hQ
    by_cases h : ∀ M', M' ⊆ S → Q M' → M' = S
    · exact ⟨S, Finset.Subset.refl S, hQ, h⟩
    · have h' : ∃ M', M' ⊆ S ∧ Q M' ∧ M' ≠ S := by
        by_contra no
        apply h
        intro M' sub q
        by_contra ne
        exact no ⟨M', sub, q, ne⟩
      obtain ⟨M', sub, q, ne⟩ := h'
      have lt : M'.card < n := by
        rw [← hS]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
      obtain ⟨M, hMsub, hMQ, hMmin⟩ := ih M'.card lt M' rfl q
      exact ⟨M, hMsub.trans sub, hMQ, hMmin⟩

theorem onPath_mono {J K : Finset V} {p : ℕ → V} {n : ℕ} (sub : J ⊆ K)
    (path : OnPath G J p n) : OnPath G K p n :=
  ⟨fun i hi => sub (path.1 i hi), path.2⟩

/-- Reversing a route keeps "no neighbor of `z`" and every `z`-arm. -/
theorem arm_reverse {W : Finset V} {x y z : V} (P : Route G W x y) {f : ℕ → V} {m : ℕ}
    (miss : ¬ SeesPath G z P.p P.n) (arm : IsArmOn G W z P.p P.n f m) :
    ∃ Q : Route G W y x, ¬ SeesPath G z Q.p Q.n ∧ IsArmOn G W z Q.p Q.n f m := by
  have hs : pathVertices (fun i => P.p (P.n - i)) P.n = pathVertices P.p P.n := by
    ext v
    constructor
    · intro h
      obtain ⟨s, _, hs, e⟩ := mem_pathPortion.mp h
      exact mem_pathPortion.mpr ⟨P.n - s, Nat.zero_le _, by omega, e⟩
    · intro h
      obtain ⟨s, _, hs, e⟩ := mem_pathPortion.mp h
      refine mem_pathPortion.mpr ⟨P.n - s, Nat.zero_le _, by omega, ?_⟩
      show v = P.p (P.n - (P.n - s))
      rw [show P.n - (P.n - s) = s by omega]
      exact e
  have first : (fun i => P.p (P.n - i)) 0 = y := P.last
  have last : (fun i => P.p (P.n - i)) P.n = x := by
    show P.p (P.n - P.n) = x
    rw [Nat.sub_self]
    exact P.first
  refine ⟨⟨P.n, fun i => P.p (P.n - i), onPath_back G P.path (le_refl _), first, last⟩, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi, ad⟩ := h
    exact miss ⟨P.n - i, by omega, ad⟩
  · obtain ⟨k, kn, fpath, fz, fP⟩ := arm
    refine ⟨P.n - 1 - k, ?_, ?_, fz, ?_⟩
    · show P.n - 1 - k < P.n
      omega
    · show OnPath G (W \ pathVertices (fun i => P.p (P.n - i)) P.n) f (m + 1)
      rw [hs]
      exact fpath
    · intro j hj i hi
      have hi' : i ≤ P.n := hi
      show G.Adj (f j) (P.p (P.n - i)) ↔ j = m ∧ (i = P.n - 1 - k ∨ i = P.n - 1 - k + 1)
      rw [fP j hj (P.n - i) (by omega)]
      omega

/-- A path `g` from `u` to `v` and a vertex `w` off it whose neighbors on it are exactly
`g t`, `g (t+1)`, two internal vertices: the route `w, g (t+1), …, g L` has no neighbor of `u`
and carries the arm `g 1, …, g t`. -/
theorem arm_of_pair {H : Finset V} {a u v w : V} {g : ℕ → V} {L t : ℕ}
    (path : OnPath G (H.erase a) g (L + 1)) (g0 : g 0 = u) (gL : g L = v)
    (t0 : 0 < t) (tL : t + 1 < L)
    (wH : w ∈ H) (wa : w ≠ a) (woff : ∀ s, s ≤ L → w ≠ g s)
    (wadj : ∀ s, s ≤ L → (G.Adj w (g s) ↔ s = t ∨ s = t + 1)) :
    ∃ P : Route G (routeW H a u) w v, ¬ SeesPath G u P.p P.n ∧
      IsArmOn G (routeW H a u) u P.p P.n (fun s => g (s + 1)) (t - 1) := by
  have gW : ∀ s, 1 ≤ s → s ≤ L → g s ∈ routeW H a u := by
    intro s s1 sL
    show g s ∈ (H.erase a).erase u
    refine Finset.mem_erase.mpr ⟨?_, path.1 s (by omega)⟩
    intro e
    have := onPath_inj G path (i := s) (j := 0) (by omega) (by omega) (e.trans g0.symm)
    omega
  have wW : w ∈ routeW H a u := by
    show w ∈ (H.erase a).erase u
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨wa, wH⟩⟩
    intro e
    exact woff 0 (Nat.zero_le _) (e.trans g0.symm)
  have qpath : OnPath G (routeW H a u) (fun s => g (t + 1 + s)) (L - (t + 1) + 1) := by
    refine ⟨fun s hs => gW (t + 1 + s) (by omega) (by omega), ?_⟩
    intro i j ij jn
    have h := path.2 (t + 1 + i) (t + 1 + j) (by omega) (by omega)
    refine ⟨h.1, ?_⟩
    show G.Adj (g (t + 1 + i)) (g (t + 1 + j)) ↔ i + 1 = j
    rw [h.2]
    omega
  have ppath : OnPath G (routeW H a u) (fun s => if s = 0 then w else g (t + 1 + (s - 1)))
      (L - t + 1) := by
    refine onPath_cons G wW qpath ?_ (by omega)
    intro s hs
    refine ⟨woff (t + 1 + s) (by omega), ?_⟩
    show G.Adj w (g (t + 1 + s)) ↔ s = 0
    rw [wadj (t + 1 + s) (by omega)]
    omega
  have first : (fun s => if s = 0 then w else g (t + 1 + (s - 1))) 0 = w := if_pos rfl
  have last : (fun s => if s = 0 then w else g (t + 1 + (s - 1))) (L - t) = v := by
    show (if L - t = 0 then w else g (t + 1 + (L - t - 1))) = v
    rw [if_neg (show ¬ L - t = 0 by omega), show t + 1 + (L - t - 1) = L by omega]
    exact gL
  have pval : ∀ r, 1 ≤ r →
      (if r = 0 then w else g (t + 1 + (r - 1))) = g (t + r) := by
    intro r r1
    rw [if_neg (show ¬ r = 0 by omega), show t + 1 + (r - 1) = t + r by omega]
  refine ⟨⟨L - t, _, ppath, first, last⟩, ?_, ?_⟩
  · intro h
    obtain ⟨r, hr, ad⟩ := h
    have hr' : r ≤ L - t := hr
    have ad' : G.Adj u (if r = 0 then w else g (t + 1 + (r - 1))) := ad
    by_cases rz : r = 0
    · rw [if_pos rz] at ad'
      have := (wadj 0 (Nat.zero_le _)).mp (by rw [g0]; exact ad'.symm)
      omega
    · rw [pval r (by omega), ← g0] at ad'
      have := (path.2 0 (t + r) (by omega) (by omega)).2.mp ad'
      omega
  · refine ⟨0, ?_, ?_, ?_, ?_⟩
    · show 0 < L - t
      omega
    · refine ⟨?_, ?_⟩
      · intro s hs
        refine Finset.mem_sdiff.mpr ⟨gW (s + 1) (by omega) (by omega), ?_⟩
        intro h
        obtain ⟨r, _, hr, e⟩ := mem_pathPortion.mp h
        have hr' : r < L - t + 1 := hr
        have e' : g (s + 1) = (if r = 0 then w else g (t + 1 + (r - 1))) := e
        by_cases rz : r = 0
        · rw [if_pos rz] at e'
          exact woff (s + 1) (by omega) e'.symm
        · rw [pval r (by omega)] at e'
          have := onPath_inj G path (i := s + 1) (j := t + r) (by omega) (by omega) e'
          omega
      · intro i j ij jn
        have h := path.2 (i + 1) (j + 1) (by omega) (by omega)
        refine ⟨h.1, ?_⟩
        show G.Adj (g (i + 1)) (g (j + 1)) ↔ i + 1 = j
        rw [h.2]
        omega
    · intro s hs
      show G.Adj u (g (s + 1)) ↔ s = 0
      rw [← g0, (path.2 0 (s + 1) (by omega) (by omega)).2]
      omega
    · intro s hs r hr
      have hr' : r ≤ L - t := hr
      show G.Adj (g (s + 1)) (if r = 0 then w else g (t + 1 + (r - 1))) ↔
        s = t - 1 ∧ (r = 0 ∨ r = 0 + 1)
      by_cases rz : r = 0
      · rw [if_pos rz]
        constructor
        · intro ad
          have := (wadj (s + 1) (by omega)).mp ad.symm
          omega
        · intro h
          exact ((wadj (s + 1) (by omega)).mpr (by omega)).symm
      · rw [pval r (by omega), (path.2 (s + 1) (t + r) (by omega) (by omega)).2]
        omega

end Tools

/-- lem:route-pyramid, paper.tex 2086-2090, given that even-hole-free induced subgraphs contain
no theta. -/
theorem routePyramid_of (thetaFree : LocalThetaFree) : Statement.routePyramid := by
  intro V _ _ G _ H a hyp
  classical
  obtain ⟨hub, ehf, aH, card, indep, conn, nb⟩ := hyp
  obtain ⟨x0, x1, x2, n01, n02, n12, hN⟩ := Finset.card_eq_three.mp card
  have nbr := ordering_nbr G (show IsNeighborOrdering G H a x0 x1 x2 from ⟨hN, n01, n02, n12⟩)
  obtain ⟨xs, e0, e1, e2⟩ := fin3_fun 0 1 2 (by decide) (by decide) (by decide) x0 x1 x2
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have xsN : ∀ l, xs l ∈ H ∧ G.Adj a (xs l) := by
    intro l
    rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
    · rw [e, e0]
      exact (nbr x0).mpr (Or.inl rfl)
    · rw [e, e1]
      exact (nbr x1).mpr (Or.inr (Or.inl rfl))
    · rw [e, e2]
      exact (nbr x2).mpr (Or.inr (Or.inr rfl))
  have nbrX : ∀ v, v ∈ H → G.Adj a v → ∃ l, v = xs l := by
    intro v hv ad
    rcases (nbr v).mp ⟨hv, ad⟩ with e | e | e
    · exact ⟨0, e.trans e0.symm⟩
    · exact ⟨1, e.trans e1.symm⟩
    · exact ⟨2, e.trans e2.symm⟩
  have xne : ∀ i j : Fin 3, i ≠ j → xs i ≠ xs j := by
    intro i j ne
    rcases fin3_cases 0 1 2 i d01 d02 d12 with ei | ei | ei
    · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
      · exact absurd (ei.trans ej.symm) ne
      · rw [ei, ej, e0, e1]
        exact n01
      · rw [ei, ej, e0, e2]
        exact n02
    · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
      · rw [ei, ej, e0, e1]
        exact n01.symm
      · exact absurd (ei.trans ej.symm) ne
      · rw [ei, ej, e1, e2]
        exact n12
    · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
      · rw [ei, ej, e0, e2]
        exact n02.symm
      · rw [ei, ej, e1, e2]
        exact n12.symm
      · exact absurd (ei.trans ej.symm) ne
  have xinj : Function.Injective xs := by
    intro i j e
    by_contra ne
    exact xne i j ne e
  have xnon : ∀ i j, ¬ G.Adj (xs i) (xs j) := by
    intro i j
    have hi : xs i ∈ H ∩ nbhd G a :=
      Finset.mem_inter.mpr ⟨(xsN i).1, (mem_nbhd G).mpr (xsN i).2⟩
    have hj : xs j ∈ H ∩ nbhd G a :=
      Finset.mem_inter.mpr ⟨(xsN j).1, (mem_nbhd G).mpr (xsN j).2⟩
    exact indep (xs i) hi (xs j) hj
  have xa : ∀ l, xs l ≠ a := fun l => (G.ne_of_adj (xsN l).2).symm
  have xJ : ∀ l, xs l ∈ H.erase a := fun l => Finset.mem_erase.mpr ⟨xa l, (xsN l).1⟩
  -- the set outside the closed neighborhood of `a`
  have memD : ∀ v, v ∈ outsideIn G H a → v ∈ H ∧ v ≠ a ∧ ¬ G.Adj a v := by
    intro v hv
    have h : v ∈ H ∩ exterior G a := hv
    have h2 := (mem_exterior G).mp (Finset.mem_inter.mp h).2
    exact ⟨(Finset.mem_inter.mp h).1, h2.1, h2.2⟩
  have DJ : outsideIn G H a ⊆ H.erase a \ Finset.univ.image xs := by
    intro v hv
    obtain ⟨vH, va, vn⟩ := memD v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨va, vH⟩, ?_⟩
    intro h
    obtain ⟨l, _, e⟩ := Finset.mem_image.mp h
    rw [← e] at vn
    exact vn (xsN l).2
  have cD : Cited.ConnectsThree G (H.erase a) xs (outsideIn G H a) := by
    refine ⟨DJ, conn, ?_⟩
    intro l
    have hl : xs l ∈ H ∩ nbhd G a :=
      Finset.mem_inter.mpr ⟨(xsN l).1, (mem_nbhd G).mpr (xsN l).2⟩
    exact nb (xs l) hl
  obtain ⟨M, MD, cM, hmin⟩ :=
    exists_minimal_set (Cited.ConnectsThree G (H.erase a) xs) _ (outsideIn G H a) rfl cD
  have Mfact : ∀ v, v ∈ M → v ∈ H ∧ v ≠ a ∧ ¬ G.Adj a v := fun v hv => memD v (MD hv)
  have xM : ∀ l, xs l ∉ M := fun l h => (Mfact _ h).2.2 (xsN l).2
  have eraseH : H.erase a ⊆ H := Finset.erase_subset a H
  have firstN : ∀ legs : Fin 3 → Leg G H a, (∀ l, (legs l).p 0 = xs l) →
      nbhdIn G H a = {(legs 0).p 0, (legs 1).p 0, (legs 2).p 0} := by
    intro legs hf
    rw [hf 0, hf 1, hf 2, e0, e1, e2]
    exact hN
  rcases connector_holds G (H.erase a) xs M xinj xJ xnon cM hmin with outA | outB | outC
  · -- outcome (a)
    obtain ⟨i, j, k, ij, ik, jk, ⟨R, hR⟩, alt⟩ := outA
    have hR' : pathPortion R.p 1 R.n = M := hR
    have inM : ∀ s, 0 < s → s < R.n → R.p s ∈ M := by
      intro s s0 sn
      rw [← hR']
      exact mem_pathPortion.mpr ⟨s, s0, sn, rfl⟩
    have ofM : ∀ v, v ∈ M → ∃ s, 0 < s ∧ s < R.n ∧ v = R.p s := by
      intro v hv
      rw [← hR'] at hv
      obtain ⟨s, s1, sn, e⟩ := mem_pathPortion.mp hv
      exact ⟨s, by omega, sn, e⟩
    have Ra : ∀ s, s ≤ R.n → (G.Adj a (R.p s) ↔ s = 0 ∨ s = R.n) := by
      intro s hs
      constructor
      · intro ad
        by_contra no
        exact (Mfact _ (inM s (by omega) (by omega))).2.2 ad
      · intro h
        rcases h with e | e
        · rw [e, R.first]
          exact (xsN i).2
        · rw [e, R.last]
          exact (xsN j).2
    have koff : ∀ s, s ≤ R.n → xs k ≠ R.p s := by
      intro s hs e
      by_cases s0 : s = 0
      · rw [s0, R.first] at e
        exact ik (xinj e).symm
      · by_cases sn : s = R.n
        · rw [sn, R.last] at e
          exact jk (xinj e).symm
        · exact xM k (e ▸ inM s (by omega) (by omega))
    have RH : OnPath G H R.p (R.n + 1) := onPath_mono G eraseH R.path
    -- the claim: the neighbors of `xs k` on `R` are two consecutive internal vertices
    have claim : ∃ t, 0 < t ∧ t + 1 < R.n ∧
        ∀ s, s ≤ R.n → (G.Adj (xs k) (R.p s) ↔ s = t ∨ s = t + 1) := by
      rcases alt with ⟨u, uM, v, vM, uv, ku, kv, nuv⟩ | ⟨u, uM, v, vM, uv, auv, only⟩
      · -- two nonadjacent neighbors: a proper wheel with center `xs k`
        exfalso
        obtain ⟨t1, t10, t1n, eu⟩ := ofM u uM
        obtain ⟨t2, t20, t2n, ev⟩ := ofM v vM
        have hole : Rim G H (fun s => if s = 0 then a else R.p (s - 1)) (R.n + 2) := by
          refine ⟨by omega, ?_, ?_⟩
          · intro s hs
            show (if s = 0 then a else R.p (s - 1)) ∈ H
            by_cases sz : s = 0
            · rw [if_pos sz]
              exact aH
            · rw [if_neg sz]
              exact RH.1 _ (by omega)
          · intro s r sr rn
            show (if s = 0 then a else R.p (s - 1)) ≠ (if r = 0 then a else R.p (r - 1)) ∧
              (G.Adj (if s = 0 then a else R.p (s - 1)) (if r = 0 then a else R.p (r - 1)) ↔
                s + 1 = r ∨ s = 0 ∧ r + 1 = R.n + 2)
            rw [if_neg (show ¬ r = 0 by omega)]
            by_cases sz : s = 0
            · rw [if_pos sz]
              refine ⟨fun e => (Finset.mem_erase.mp (R.path.1 (r - 1) (by omega))).1 e.symm, ?_⟩
              rw [Ra (r - 1) (by omega)]
              omega
            · rw [if_neg sz]
              have h := R.path.2 (s - 1) (r - 1) (by omega) (by omega)
              refine ⟨h.1, ?_⟩
              rw [h.2]
              omega
        have off : ∀ s, s < R.n + 2 → xs k ≠ (fun s => if s = 0 then a else R.p (s - 1)) s := by
          intro s hs
          show xs k ≠ (if s = 0 then a else R.p (s - 1))
          by_cases sz : s = 0
          · rw [if_pos sz]
            exact xa k
          · rw [if_neg sz]
            exact koff (s - 1) (by omega)
        have ha : a ∈ rimNeighbors G (fun s => if s = 0 then a else R.p (s - 1)) (R.n + 2) (xs k) :=
          mem_rimNeighbors.mpr ⟨⟨0, by omega, if_pos rfl⟩, (xsN k).2.symm⟩
        have hu : u ∈ rimNeighbors G (fun s => if s = 0 then a else R.p (s - 1)) (R.n + 2) (xs k) := by
          refine mem_rimNeighbors.mpr ⟨⟨t1 + 1, by omega, ?_⟩, ku⟩
          show (if t1 + 1 = 0 then a else R.p (t1 + 1 - 1)) = u
          rw [if_neg (Nat.succ_ne_zero t1), Nat.add_sub_cancel]
          exact eu.symm
        have hv : v ∈ rimNeighbors G (fun s => if s = 0 then a else R.p (s - 1)) (R.n + 2) (xs k) := by
          refine mem_rimNeighbors.mpr ⟨⟨t2 + 1, by omega, ?_⟩, kv⟩
          show (if t2 + 1 = 0 then a else R.p (t2 + 1 - 1)) = v
          rw [if_neg (Nat.succ_ne_zero t2), Nat.add_sub_cancel]
          exact ev.symm
        have wheel := properWheel_of_stable_triple hole (xsN k).1 off ha hu hv
          (fun e => (Mfact u uM).2.1 e.symm) (fun e => (Mfact v vM).2.1 e.symm) uv
          (Mfact u uM).2.2 (Mfact v vM).2.2 nuv
        exact hub (xs k) (xsN k).1 (Or.inl ⟨_, _, wheel⟩)
      · obtain ⟨t1, t10, t1n, eu⟩ := ofM u uM
        obtain ⟨t2, t20, t2n, ev⟩ := ofM v vM
        have tne : t1 ≠ t2 := by
          intro e
          rw [e] at eu
          exact uv (eu.trans ev.symm)
        have kR : ∀ s, s ≤ R.n → (G.Adj (xs k) (R.p s) ↔ s = t1 ∨ s = t2) := by
          intro s hs
          constructor
          · intro ad
            by_cases s0 : s = 0
            · rw [s0, R.first] at ad
              exact absurd ad (xnon k i)
            · by_cases sn : s = R.n
              · rw [sn, R.last] at ad
                exact absurd ad (xnon k j)
              · rcases (only (R.p s) (inM s (by omega) (by omega))).mp ad with e | e
                · left
                  exact onPath_inj G R.path (by omega) (by omega) (e.trans eu)
                · right
                  exact onPath_inj G R.path (by omega) (by omega) (e.trans ev)
          · intro h
            rcases h with e | e
            · rw [e, ← eu]
              exact (only u uM).mpr (Or.inl rfl)
            · rw [e, ← ev]
              exact (only v vM).mpr (Or.inr rfl)
        rw [eu, ev] at auv
        rcases Nat.lt_or_gt_of_ne tne with lt | gt
        · have := (R.path.2 t1 t2 lt (by omega)).2.mp auv
          refine ⟨t1, t10, by omega, ?_⟩
          intro s hs
          rw [kR s hs]
          omega
        · have := (R.path.2 t2 t1 gt (by omega)).2.mp auv.symm
          refine ⟨t2, t20, by omega, ?_⟩
          intro s hs
          rw [kR s hs]
          omega
    obtain ⟨t, t0, tn, kadj⟩ := claim
    -- the three legs
    obtain ⟨Li, hLip, hLin⟩ : ∃ L : Leg G H a, L.p = (fun s => R.p s) ∧ L.n = t := by
      refine ⟨⟨fun s => R.p s, t, ⟨fun s hs => RH.1 s (by omega),
        fun s r sr rn => RH.2 s r sr (by omega)⟩, ?_, ?_⟩, rfl, rfl⟩
      · intro s hs
        exact (Finset.mem_erase.mp (R.path.1 s (by omega))).1
      · intro s hs
        show G.Adj a (R.p s) ↔ s = 0
        rw [Ra s (by omega)]
        omega
    have backR := onPath_back G RH (le_refl R.n)
    obtain ⟨Lj, hLjp, hLjn⟩ : ∃ L : Leg G H a,
        L.p = (fun s => R.p (R.n - s)) ∧ L.n = R.n - (t + 1) := by
      refine ⟨⟨fun s => R.p (R.n - s), R.n - (t + 1), ⟨fun s hs => backR.1 s (by omega),
        fun s r sr rn => backR.2 s r sr (by omega)⟩, ?_, ?_⟩, rfl, rfl⟩
      · intro s hs
        exact (Finset.mem_erase.mp (R.path.1 (R.n - s) (by omega))).1
      · intro s hs
        show G.Adj a (R.p (R.n - s)) ↔ s = 0
        rw [Ra (R.n - s) (by omega)]
        omega
    obtain ⟨Lk, hLkp, hLkn⟩ : ∃ L : Leg G H a, L.p = (fun _ => xs k) ∧ L.n = 0 := by
      refine ⟨⟨fun _ => xs k, 0, ⟨fun s hs => (xsN k).1,
        fun s r sr rn => absurd rn (by omega)⟩, ?_, ?_⟩, rfl, rfl⟩
      · intro s hs
        exact xa k
      · intro s hs
        show G.Adj a (xs k) ↔ s = 0
        exact ⟨fun _ => by omega, fun _ => (xsN k).2⟩
    have pij : Paired G Li Lj := by
      intro s hs r hr
      rw [hLin] at hs
      rw [hLjn] at hr
      rw [hLip, hLjp, hLin, hLjn]
      have h := R.path.2 s (R.n - r) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      show G.Adj (R.p s) (R.p (R.n - r)) ↔ s = t ∧ r = R.n - (t + 1)
      rw [h.2]
      omega
    have pik : Paired G Li Lk := by
      intro s hs r hr
      rw [hLin] at hs
      rw [hLkn] at hr
      rw [hLip, hLkp, hLin, hLkn]
      refine ⟨fun e => koff s (by omega) e.symm, ?_⟩
      show G.Adj (R.p s) (xs k) ↔ s = t ∧ r = 0
      constructor
      · intro ad
        have := (kadj s (by omega)).mp ad.symm
        omega
      · intro h
        exact ((kadj s (by omega)).mpr (Or.inl h.1)).symm
    have pjk : Paired G Lj Lk := by
      intro s hs r hr
      rw [hLjn] at hs
      rw [hLkn] at hr
      rw [hLjp, hLkp, hLjn, hLkn]
      refine ⟨fun e => koff (R.n - s) (by omega) e.symm, ?_⟩
      show G.Adj (R.p (R.n - s)) (xs k) ↔ s = R.n - (t + 1) ∧ r = 0
      constructor
      · intro ad
        have := (kadj (R.n - s) (by omega)).mp ad.symm
        omega
      · intro h
        exact ((kadj (R.n - s) (by omega)).mpr (by omega)).symm
    obtain ⟨legs, hli, hlj, hlk⟩ := fin3_fun i j k ij ik jk Li Lj Lk
    have paired : ∀ p q : Fin 3, p ≠ q → Paired G (legs p) (legs q) := by
      intro p q ne
      rcases fin3_cases i j k p ij ik jk with ep | ep | ep
      · rcases fin3_cases i j k q ij ik jk with eq | eq | eq
        · exact absurd (ep.trans eq.symm) ne
        · rw [ep, eq, hli, hlj]
          exact pij
        · rw [ep, eq, hli, hlk]
          exact pik
      · rcases fin3_cases i j k q ij ik jk with eq | eq | eq
        · rw [ep, eq, hli, hlj]
          exact paired_symm G pij
        · exact absurd (ep.trans eq.symm) ne
        · rw [ep, eq, hlj, hlk]
          exact pjk
      · rcases fin3_cases i j k q ij ik jk with eq | eq | eq
        · rw [ep, eq, hli, hlk]
          exact paired_symm G pik
        · rw [ep, eq, hlj, hlk]
          exact paired_symm G pjk
        · exact absurd (ep.trans eq.symm) ne
    have posi : 0 < (legs i).n := by
      rw [hli, hLin]
      exact t0
    have posj : 0 < (legs j).n := by
      rw [hlj, hLjn]
      omega
    have long : ∀ p q : Fin 3, p ≠ q → 0 < (legs p).n ∨ 0 < (legs q).n := by
      intro p q ne
      rcases fin3_cases i j k p ij ik jk with ep | ep | ep
      · rw [ep]
        exact Or.inl posi
      · rw [ep]
        exact Or.inl posj
      · rcases fin3_cases i j k q ij ik jk with eq | eq | eq
        · rw [eq]
          exact Or.inr posi
        · rw [eq]
          exact Or.inr posj
        · exact absurd (ep.trans eq.symm) ne
    have hfi : (legs i).p 0 = xs i := by
      rw [hli, hLip]
      exact R.first
    have hfj : (legs j).p 0 = xs j := by
      rw [hlj, hLjp]
      exact R.last
    have hfk : (legs k).p 0 = xs k := by
      rw [hlk, hLkp]
    have hfirst : ∀ l, (legs l).p 0 = xs l := by
      intro l
      rcases fin3_cases i j k l ij ik jk with e | e | e
      · rw [e]
        exact hfi
      · rw [e]
        exact hfj
      · rw [e]
        exact hfk
    -- the arms
    have Ai0 := arm_of_pair G (u := xs i) (v := xs j) (w := xs k) R.path R.first R.last t0 tn
      (xsN k).1 (xa k) koff kadj
    have armi : (fun s => (legs i).p (s + 1)) = fun s => R.p (s + 1) := by
      rw [hli, hLip]
    have leni : (legs i).n - 1 = t - 1 := by
      rw [hli, hLin]
    have Ai : ∃ P : Route G (routeW H a ((legs i).p 0)) ((legs k).p 0) ((legs j).p 0),
        ¬ SeesPath G ((legs i).p 0) P.p P.n ∧
        IsArmOn G (routeW H a ((legs i).p 0)) ((legs i).p 0) P.p P.n
          (fun s => (legs i).p (s + 1)) ((legs i).n - 1) := by
      rw [armi, leni, hfi, hfj, hfk]
      exact Ai0
    have Ai' : ∃ P : Route G (routeW H a ((legs i).p 0)) ((legs j).p 0) ((legs k).p 0),
        ¬ SeesPath G ((legs i).p 0) P.p P.n ∧
        IsArmOn G (routeW H a ((legs i).p 0)) ((legs i).p 0) P.p P.n
          (fun s => (legs i).p (s + 1)) ((legs i).n - 1) := by
      obtain ⟨P, miss, arm⟩ := Ai
      exact arm_reverse G P miss arm
    have lastR : R.p (R.n - R.n) = xs i := by
      rw [Nat.sub_self]
      exact R.first
    have Aj0 := arm_of_pair G (u := xs j) (v := xs i) (w := xs k) (g := fun s => R.p (R.n - s))
      (t := R.n - t - 1)
      (onPath_back G R.path (le_refl R.n)) R.last lastR (by omega) (by omega)
      (xsN k).1 (xa k) (fun s hs => koff (R.n - s) (by omega))
      (fun s hs => by
        show G.Adj (xs k) (R.p (R.n - s)) ↔ s = R.n - t - 1 ∨ s = R.n - t - 1 + 1
        rw [kadj (R.n - s) (by omega)]
        omega)
    have armj : (fun s => (legs j).p (s + 1)) = fun s => R.p (R.n - (s + 1)) := by
      rw [hlj, hLjp]
    have lenj : (legs j).n - 1 = R.n - t - 1 - 1 := by
      rw [hlj, hLjn]
      omega
    have Aj : ∃ P : Route G (routeW H a ((legs j).p 0)) ((legs k).p 0) ((legs i).p 0),
        ¬ SeesPath G ((legs j).p 0) P.p P.n ∧
        IsArmOn G (routeW H a ((legs j).p 0)) ((legs j).p 0) P.p P.n
          (fun s => (legs j).p (s + 1)) ((legs j).n - 1) := by
      rw [armj, lenj, hfi, hfj, hfk]
      exact Aj0
    have Aj' : ∃ P : Route G (routeW H a ((legs j).p 0)) ((legs i).p 0) ((legs k).p 0),
        ¬ SeesPath G ((legs j).p 0) P.p P.n ∧
        IsArmOn G (routeW H a ((legs j).p 0)) ((legs j).p 0) P.p P.n
          (fun s => (legs j).p (s + 1)) ((legs j).n - 1) := by
      obtain ⟨P, miss, arm⟩ := Aj
      exact arm_reverse G P miss arm
    refine ⟨⟨aH, legs, paired, long⟩, firstN legs hfirst, ?_⟩
    intro p q l pq pl ql lng
    have lng' : 0 < (legs l).n := lng
    rcases fin3_cases i j k l ij ik jk with el | el | el
    · rcases fin3_cases i j k p ij ik jk with ep | ep | ep
      · exact absurd (ep.trans el.symm) pl
      · rcases fin3_cases i j k q ij ik jk with eq | eq | eq
        · exact absurd (eq.trans el.symm) ql
        · exact absurd (ep.trans eq.symm) pq
        · rw [el, ep, eq]
          exact Ai'
      · rcases fin3_cases i j k q ij ik jk with eq | eq | eq
        · exact absurd (eq.trans el.symm) ql
        · rw [el, ep, eq]
          exact Ai
        · exact absurd (ep.trans eq.symm) pq
    · rcases fin3_cases i j k p ij ik jk with ep | ep | ep
      · rcases fin3_cases i j k q ij ik jk with eq | eq | eq
        · exact absurd (ep.trans eq.symm) pq
        · exact absurd (eq.trans el.symm) ql
        · rw [el, ep, eq]
          exact Aj'
      · exact absurd (ep.trans el.symm) pl
      · rcases fin3_cases i j k q ij ik jk with eq | eq | eq
        · rw [el, ep, eq]
          exact Aj
        · exact absurd (eq.trans el.symm) ql
        · exact absurd (ep.trans eq.symm) pq
    · exfalso
      rw [el, hlk, hLkn] at lng'
      omega
  · -- outcome (b): a theta with ends `c` and `a`
    exfalso
    obtain ⟨c, cM', P, cover, cross⟩ := outB
    have pos : ∀ l, 0 < (P l).n := by
      intro l
      by_contra h
      have z : (P l).n = 0 := by omega
      have e := (P l).last
      rw [z, (P l).first] at e
      exact xM l (e ▸ cM')
    have inMpos : ∀ l s, s < (P l).n → (P l).p s ∈ M := by
      intro l s hs
      rw [cover, mem_cover]
      refine ⟨⟨l, s, by omega, rfl⟩, ?_⟩
      intro l' e
      by_cases ll : l = l'
      · rw [← ll] at e
        have := route_inj (P l) (by omega) le_rfl (e.trans (P l).last.symm)
        omega
      · by_cases s0 : s = 0
        · rw [s0, (P l).first] at e
          exact xM l' (e ▸ cM')
        · have h := cross l l' ll s (by omega) (by omega) (P l').n (pos l') le_rfl
          rw [(P l').last] at h
          exact h.1 e
    have hpath : ∀ l, OnPath G H (fun s => if s ≤ (P l).n then (P l).p s else a)
        ((P l).n + 1 + 1) := by
      intro l
      refine onPath_append G (onPath_mono G eraseH (P l).path)
        (q := fun _ => a) (b := 0)
        ⟨fun _ _ => aH, fun s r sr rn => absurd rn (by omega)⟩ ?_ (by omega)
      intro s hs r hr
      refine ⟨(Finset.mem_erase.mp ((P l).path.1 s (by omega))).1, ?_⟩
      show G.Adj ((P l).p s) a ↔ s = (P l).n ∧ r = 0
      constructor
      · intro ad
        by_contra no
        exact (Mfact _ (inMpos l s (by omega))).2.2 ad.symm
      · intro h
        rw [h.1, (P l).last]
        exact (xsN l).2.symm
    have hfirst : ∀ l, (fun s => if s ≤ (P l).n then (P l).p s else a) 0 = c := by
      intro l
      show (if 0 ≤ (P l).n then (P l).p 0 else a) = c
      rw [if_pos (Nat.zero_le _)]
      exact (P l).first
    have hlast : ∀ l, (fun s => if s ≤ (P l).n then (P l).p s else a) ((P l).n + 1) = a := by
      intro l
      show (if (P l).n + 1 ≤ (P l).n then (P l).p ((P l).n + 1) else a) = a
      rw [if_neg (show ¬ (P l).n + 1 ≤ (P l).n by omega)]
    apply thetaFree G H ehf c a
    refine ⟨fun l => ⟨(P l).n + 1, fun s => if s ≤ (P l).n then (P l).p s else a,
      hpath l, hfirst l, hlast l⟩, ?_, ?_⟩
    · intro l
      show 2 ≤ (P l).n + 1
      have := pos l
      omega
    · intro p q pq s r s0 sn r0 rn
      have sn' : s < (P p).n + 1 := sn
      have rn' : r < (P q).n + 1 := rn
      show (if s ≤ (P p).n then (P p).p s else a) ≠ (if r ≤ (P q).n then (P q).p r else a) ∧
        ¬ G.Adj (if s ≤ (P p).n then (P p).p s else a) (if r ≤ (P q).n then (P q).p r else a)
      rw [if_pos (show s ≤ (P p).n by omega), if_pos (show r ≤ (P q).n by omega)]
      exact cross p q pq s (by omega) (by omega) r (by omega) (by omega)
  · -- outcome (c): the pyramid is given by the three paths
    obtain ⟨c, cM', P, cover, cross⟩ := outC
    have pos : ∀ l, 0 < (P l).n := by
      intro l
      by_contra h
      have z : (P l).n = 0 := by omega
      have e := (P l).last
      rw [z, (P l).first] at e
      exact xM l (e ▸ cM' l)
    have inMpos : ∀ l s, s < (P l).n → (P l).p s ∈ M := by
      intro l s hs
      rw [cover, mem_cover]
      refine ⟨⟨l, s, by omega, rfl⟩, ?_⟩
      intro l' e
      by_cases ll : l = l'
      · rw [← ll] at e
        have := route_inj (P l) (by omega) le_rfl (e.trans (P l).last.symm)
        omega
      · have h := cross l l' ll s (by omega) (P l').n le_rfl
        rw [(P l').last] at h
        exact h.1 e
    have Pa : ∀ l s, s ≤ (P l).n → (G.Adj a ((P l).p s) ↔ s = (P l).n) := by
      intro l s hs
      constructor
      · intro ad
        by_contra no
        exact (Mfact _ (inMpos l s (by omega))).2.2 ad
      · intro h
        rw [h, (P l).last]
        exact (xsN l).2
    have legpath : ∀ l, OnPath G H (fun s => (P l).p ((P l).n - s)) ((P l).n + 1) :=
      fun l => onPath_back G (onPath_mono G eraseH (P l).path) (le_refl _)
    have legav : ∀ l s, s ≤ (P l).n → (fun s => (P l).p ((P l).n - s)) s ≠ a :=
      fun l s hs => (Finset.mem_erase.mp ((P l).path.1 ((P l).n - s) (by omega))).1
    have legapex : ∀ l s, s ≤ (P l).n →
        (G.Adj a ((fun s => (P l).p ((P l).n - s)) s) ↔ s = 0) := by
      intro l s hs
      show G.Adj a ((P l).p ((P l).n - s)) ↔ s = 0
      rw [Pa l ((P l).n - s) (by omega)]
      omega
    obtain ⟨legs, hlp, hln⟩ : ∃ legs : Fin 3 → Leg G H a,
        (∀ l, (legs l).p = fun s => (P l).p ((P l).n - s)) ∧ ∀ l, (legs l).n = (P l).n :=
      ⟨fun l => ⟨fun s => (P l).p ((P l).n - s), (P l).n, legpath l, legav l, legapex l⟩,
        fun _ => rfl, fun _ => rfl⟩
    have paired : ∀ p q : Fin 3, p ≠ q → Paired G (legs p) (legs q) := by
      intro p q ne s hs r hr
      rw [hln] at hs hr
      rw [hlp, hlp, hln, hln]
      have h := cross p q ne ((P p).n - s) (by omega) ((P q).n - r) (by omega)
      refine ⟨h.1, ?_⟩
      show G.Adj ((P p).p ((P p).n - s)) ((P q).p ((P q).n - r)) ↔ s = (P p).n ∧ r = (P q).n
      rw [h.2]
      omega
    have long : ∀ p q : Fin 3, p ≠ q → 0 < (legs p).n ∨ 0 < (legs q).n := by
      intro p q _
      left
      rw [hln]
      exact pos p
    have hfirst : ∀ l, (legs l).p 0 = xs l := by
      intro l
      rw [hlp]
      exact (P l).last
    refine ⟨⟨aH, legs, paired, long⟩, firstN legs hfirst, ?_⟩
    intro p q l pq pl ql lng
    show ∃ R : Route G (routeW H a ((legs l).p 0)) ((legs p).p 0) ((legs q).p 0),
      ¬ SeesPath G ((legs l).p 0) R.p R.n ∧
      IsArmOn G (routeW H a ((legs l).p 0)) ((legs l).p 0) R.p R.n
        (fun s => (legs l).p (s + 1)) ((legs l).n - 1)
    have arml : (fun s => (legs l).p (s + 1)) = fun s => (P l).p ((P l).n - (s + 1)) := by
      rw [hlp]
    rw [arml, hln, hfirst l, hfirst p, hfirst q]
    -- vertices of the paths `p`, `q` lie in `W`
    have inW : ∀ r : Fin 3, r ≠ l → ∀ s, s ≤ (P r).n → (P r).p s ∈ routeW H a (xs l) := by
      intro r rl s hs
      show (P r).p s ∈ (H.erase a).erase (xs l)
      refine Finset.mem_erase.mpr ⟨?_, (P r).path.1 s (by omega)⟩
      have h := cross r l rl s hs (P l).n le_rfl
      rw [(P l).last] at h
      exact h.1
    have ppath : OnPath G (routeW H a (xs l)) (fun s => (P p).p ((P p).n - s)) ((P p).n + 1) :=
      onPath_back G ⟨fun s hs => inW p pl s (by omega), (P p).path.2⟩ (le_refl _)
    have qpath : OnPath G (routeW H a (xs l)) (P q).p ((P q).n + 1) :=
      ⟨fun s hs => inW q ql s (by omega), (P q).path.2⟩
    have rpath : OnPath G (routeW H a (xs l))
        (fun s => if s ≤ (P p).n then (P p).p ((P p).n - s) else (P q).p (s - ((P p).n + 1)))
        ((P p).n + (P q).n + 1 + 1) := by
      refine onPath_append G ppath qpath ?_ (by omega)
      intro s hs r hr
      have h := cross p q pq ((P p).n - s) (by omega) r hr
      refine ⟨h.1, ?_⟩
      show G.Adj ((P p).p ((P p).n - s)) ((P q).p r) ↔ s = (P p).n ∧ r = 0
      rw [h.2]
      omega
    have rfirst : (fun s => if s ≤ (P p).n then (P p).p ((P p).n - s)
        else (P q).p (s - ((P p).n + 1))) 0 = xs p := by
      show (if 0 ≤ (P p).n then (P p).p ((P p).n - 0) else (P q).p (0 - ((P p).n + 1))) = xs p
      rw [if_pos (Nat.zero_le _)]
      exact (P p).last
    have rlast : (fun s => if s ≤ (P p).n then (P p).p ((P p).n - s)
        else (P q).p (s - ((P p).n + 1))) ((P p).n + (P q).n + 1) = xs q := by
      show (if (P p).n + (P q).n + 1 ≤ (P p).n then
          (P p).p ((P p).n - ((P p).n + (P q).n + 1))
        else (P q).p ((P p).n + (P q).n + 1 - ((P p).n + 1))) = xs q
      rw [if_neg (show ¬ (P p).n + (P q).n + 1 ≤ (P p).n by omega),
        show (P p).n + (P q).n + 1 - ((P p).n + 1) = (P q).n by omega]
      exact (P q).last
    have lp := pos l
    refine ⟨⟨(P p).n + (P q).n + 1, _, rpath, rfirst, rlast⟩, ?_, ?_⟩
    · intro h
      obtain ⟨s, hs, ad⟩ := h
      have ad' : G.Adj (xs l) (if s ≤ (P p).n then (P p).p ((P p).n - s)
          else (P q).p (s - ((P p).n + 1))) := ad
      rw [← (P l).last] at ad'
      by_cases c1 : s ≤ (P p).n
      · rw [if_pos c1] at ad'
        have := (cross l p (Ne.symm pl) (P l).n le_rfl ((P p).n - s) (by omega)).2.mp ad'
        omega
      · rw [if_neg c1] at ad'
        have hs' : s ≤ (P p).n + (P q).n + 1 := hs
        have := (cross l q (Ne.symm ql) (P l).n le_rfl (s - ((P p).n + 1)) (by omega)).2.mp ad'
        omega
    · refine ⟨(P p).n, ?_, ?_, ?_, ?_⟩
      · show (P p).n < (P p).n + (P q).n + 1
        omega
      · refine ⟨?_, ?_⟩
        · intro s hs
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · show (P l).p ((P l).n - (s + 1)) ∈ (H.erase a).erase (xs l)
            refine Finset.mem_erase.mpr ⟨?_, (P l).path.1 _ (by omega)⟩
            intro e
            have := route_inj (P l) (by omega) le_rfl (e.trans (P l).last.symm)
            omega
          · intro h
            obtain ⟨r, _, hr, e⟩ := mem_pathPortion.mp h
            have hr' : r < (P p).n + (P q).n + 1 + 1 := hr
            have e' : (P l).p ((P l).n - (s + 1)) = (if r ≤ (P p).n then (P p).p ((P p).n - r)
                else (P q).p (r - ((P p).n + 1))) := e
            by_cases c1 : r ≤ (P p).n
            · rw [if_pos c1] at e'
              exact (cross l p (Ne.symm pl) _ (by omega) _ (by omega)).1 e'
            · rw [if_neg c1] at e'
              exact (cross l q (Ne.symm ql) _ (by omega) _ (by omega)).1 e'
        · intro s r sr rn
          have h := (P l).path.2 ((P l).n - (r + 1)) ((P l).n - (s + 1)) (by omega) (by omega)
          refine ⟨fun e => h.1 e.symm, ?_⟩
          show G.Adj ((P l).p ((P l).n - (s + 1))) ((P l).p ((P l).n - (r + 1))) ↔ s + 1 = r
          constructor
          · intro ad
            have := h.2.mp ad.symm
            omega
          · intro e
            exact (h.2.mpr (by omega)).symm
      · intro s hs
        show G.Adj (xs l) ((P l).p ((P l).n - (s + 1))) ↔ s = 0
        have h := (P l).path.2 ((P l).n - (s + 1)) (P l).n (by omega) (by omega)
        have key : G.Adj ((P l).p (P l).n) ((P l).p ((P l).n - (s + 1))) ↔ s = 0 := by
          constructor
          · intro ad
            have := h.2.mp ad.symm
            omega
          · intro e
            exact (h.2.mpr (by omega)).symm
        have hl := (P l).last
        rw [hl] at key
        exact key
      · intro s hs r hr
        have hr' : r ≤ (P p).n + (P q).n + 1 := hr
        show G.Adj ((P l).p ((P l).n - (s + 1)))
            (if r ≤ (P p).n then (P p).p ((P p).n - r) else (P q).p (r - ((P p).n + 1))) ↔
          s = (P l).n - 1 ∧ (r = (P p).n ∨ r = (P p).n + 1)
        by_cases c1 : r ≤ (P p).n
        · rw [if_pos c1, (cross l p (Ne.symm pl) _ (by omega) _ (by omega)).2]
          omega
        · rw [if_neg c1, (cross l q (Ne.symm ql) _ (by omega) _ (by omega)).2]
          omega

end Sec6

end EHFPaper
