import Statements.PaperSec6Proofs

/-!
# lem:route-separated for a general hole (paper.tex 2274-2291)

`routeSeparated_of`: the statement `Statement.routeSeparated`, given that an even-hole-free
induced subgraph contains no near-prism (`LocalNearPrismFree`, Lemma 4.3 of the paper in
local form; an explicit hypothesis here).

The proof follows the paper: a shortest path between the two attaching vertices and the two
paths of the hole left after deleting the two edges form a near-prism. The hole is first
rotated so that the first edge joins its positions `0` and `1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

/-- The absence of near-prisms in every even-hole-free induced subgraph (Lemma 4.3 of the
paper, local form). -/
def LocalNearPrismFree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), EvenHoleFreeOn G J → ∀ a b, ¬ IsNearPrism G J a b

section Sep

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjacency of two distinct positions of a hole. -/
theorem rim_adj {J : Finset V} {c : ℕ → V} {n : ℕ} (rim : Rim G J c n) :
    ∀ u v, u < n → v < n → u ≠ v →
      c u ≠ c v ∧ (G.Adj (c u) (c v) ↔
        u + 1 = v ∨ v + 1 = u ∨ (u = 0 ∧ v + 1 = n) ∨ (v = 0 ∧ u + 1 = n)) := by
  intro u v hu hv ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have h := rim.pair u v lt hv
    refine ⟨h.1, ?_⟩
    rw [h.2]
    omega
  · have h := rim.pair v u gt hu
    refine ⟨fun e => h.1 e.symm, ?_⟩
    constructor
    · intro a
      have := h.2.mp a.symm
      omega
    · intro a
      exact (h.2.mpr (by omega)).symm

/-- A hole read from its position `r` on. -/
theorem rim_rotate {J : Finset V} {c : ℕ → V} {n r : ℕ} (rim : Rim G J c n) (rn : r < n) :
    Rim G J (fun s => if s + r < n then c (s + r) else c (s + r - n)) n := by
  have radj := rim_adj G rim
  refine ⟨rim.long, ?_, ?_⟩
  · intro s hs
    show (if s + r < n then c (s + r) else c (s + r - n)) ∈ J
    by_cases h : s + r < n
    · rw [if_pos h]
      exact rim.inside _ h
    · rw [if_neg h]
      exact rim.inside _ (by omega)
  · intro i j ij jn
    show (if i + r < n then c (i + r) else c (i + r - n)) ≠
        (if j + r < n then c (j + r) else c (j + r - n)) ∧
      (G.Adj (if i + r < n then c (i + r) else c (i + r - n))
        (if j + r < n then c (j + r) else c (j + r - n)) ↔ i + 1 = j ∨ i = 0 ∧ j + 1 = n)
    by_cases hi : i + r < n
    · by_cases hj : j + r < n
      · rw [if_pos hi, if_pos hj]
        have h := radj (i + r) (j + r) hi hj (by omega)
        refine ⟨h.1, ?_⟩
        rw [h.2]
        omega
      · rw [if_pos hi, if_neg hj]
        have h := radj (i + r) (j + r - n) hi (by omega) (by omega)
        refine ⟨h.1, ?_⟩
        rw [h.2]
        omega
    · have hj : ¬ j + r < n := by omega
      rw [if_neg hi, if_neg hj]
      have h := radj (i + r - n) (j + r - n) (by omega) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega

theorem flip_prism {u v : V} {s t m m' : ℕ}
    (h : u ≠ v ∧ (G.Adj u v ↔ (s = 0 ∧ t = 0) ∨ (s = m ∧ t = m'))) :
    v ≠ u ∧ (G.Adj v u ↔ (t = 0 ∧ s = 0) ∨ (t = m' ∧ s = m)) := by
  refine ⟨fun e => h.1 e.symm, ?_⟩
  constructor
  · intro a
    rcases h.2.mp a.symm with x | x
    · exact Or.inl ⟨x.2, x.1⟩
    · exact Or.inr ⟨x.2, x.1⟩
  · intro a
    rcases a with x | x
    · exact (h.2.mpr (Or.inl ⟨x.2, x.1⟩)).symm
    · exact (h.2.mpr (Or.inr ⟨x.2, x.1⟩)).symm

/-- The core of lem:route-separated in normal form: a connected set `T ⊆ J` disjoint from the
hole contains distinct vertices `w1` and `w2`, the neighbors of `w1` on the hole are exactly
`c 0, c 1`, those of `w2` are exactly the ends of the edge at position `k` with `1 ≤ k < n`,
and no other vertex of `T` has a neighbor on the hole. Then `G[J]` contains a near-prism. -/
theorem near_prism_of_attachments {J T : Finset V} {c : ℕ → V} {n k : ℕ} {w1 w2 : V}
    (rim : Rim G J c n) (TJ : T ⊆ J) (conn : Joined G T) (off : ∀ i, i < n → c i ∉ T)
    (h1 : w1 ∈ T) (h2 : w2 ∈ T) (ne : w1 ≠ w2) (k1 : 1 ≤ k) (kn : k < n)
    (adj1 : ∀ i, i < n → (G.Adj w1 (c i) ↔ i = 0 ∨ i = 1))
    (adj2 : ∀ i, i < n → (G.Adj w2 (c i) ↔ i = k ∨ i = k + 1 ∨ (k + 1 = n ∧ i = 0)))
    (others : ∀ u ∈ T, u ≠ w1 → u ≠ w2 → ∀ i, i < n → ¬ G.Adj u (c i)) :
    ∃ a b, IsNearPrism G J a b := by
  classical
  have n4 := rim.long
  have radj := rim_adj G rim
  obtain ⟨L, g, g0, gL, gT, step, inj, chord⟩ :=
    exists_chordless G (fun z => z ∈ T) (conn.2 w1 h1 w2 h2)
  have gpath : OnPath G J g (L + 1) :=
    onPath_of_chordless G (fun s hs => TJ (gT s hs)) step inj chord
  have L1 : 1 ≤ L := by
    by_contra h
    have z : L = 0 := by omega
    rw [z, g0] at gL
    exact ne gL
  have Gadj : ∀ s, s ≤ L → ∀ i, i < n → g s ≠ c i ∧
      (G.Adj (g s) (c i) ↔
        (s = 0 ∧ (i = 0 ∨ i = 1)) ∨ (s = L ∧ (i = k ∨ i = k + 1 ∨ (k + 1 = n ∧ i = 0)))) := by
    intro s hs i hi
    refine ⟨fun e => off i hi (e ▸ gT s hs), ?_⟩
    by_cases s0 : s = 0
    · rw [s0, g0, adj1 i hi]
      constructor
      · intro h
        exact Or.inl ⟨rfl, h⟩
      · intro h
        rcases h with x | x
        · exact x.2
        · omega
    · by_cases sL : s = L
      · rw [sL, gL, adj2 i hi]
        constructor
        · intro h
          exact Or.inr ⟨rfl, h⟩
        · intro h
          rcases h with x | x
          · omega
          · exact x.2
      · have e1 : g s ≠ w1 := fun e => s0 (inj s 0 hs (Nat.zero_le _) (e.trans g0.symm))
        have e2 : g s ≠ w2 := fun e => sL (inj s L hs le_rfl (e.trans gL.symm))
        constructor
        · intro a
          exact absurd a (others (g s) (gT s hs) e1 e2 i hi)
        · intro h
          omega
  have p1 : OnPath G J (fun s => c (1 + s)) (k - 1 + 1) := by
    refine ⟨fun s hs => rim.inside _ (by omega), ?_⟩
    intro i j ij jn
    have h := radj (1 + i) (1 + j) (by omega) (by omega) (by omega)
    refine ⟨h.1, ?_⟩
    show G.Adj (c (1 + i)) (c (1 + j)) ↔ i + 1 = j
    rw [h.2]
    omega
  have p2 : OnPath G J (fun s => if s = 0 then c 0 else c (n - s)) (n - 1 - k + 1) := by
    refine ⟨?_, ?_⟩
    · intro s hs
      show (if s = 0 then c 0 else c (n - s)) ∈ J
      by_cases z : s = 0
      · rw [if_pos z]
        exact rim.inside 0 (by omega)
      · rw [if_neg z]
        exact rim.inside _ (by omega)
    · intro i j ij jn
      show (if i = 0 then c 0 else c (n - i)) ≠ (if j = 0 then c 0 else c (n - j)) ∧
        (G.Adj (if i = 0 then c 0 else c (n - i)) (if j = 0 then c 0 else c (n - j)) ↔
          i + 1 = j)
      rw [if_neg (show ¬ j = 0 by omega)]
      by_cases z : i = 0
      · rw [if_pos z]
        have h := radj 0 (n - j) (by omega) (by omega) (by omega)
        refine ⟨h.1, ?_⟩
        rw [h.2]
        omega
      · rw [if_neg z]
        have h := radj (n - i) (n - j) (by omega) (by omega) (by omega)
        refine ⟨h.1, ?_⟩
        rw [h.2]
        omega
  have X01 : ∀ s, s ≤ L → ∀ u, u ≤ k - 1 → g s ≠ c (1 + u) ∧
      (G.Adj (g s) (c (1 + u)) ↔ (s = 0 ∧ u = 0) ∨ (s = L ∧ u = k - 1)) := by
    intro s hs u hu
    have h := Gadj s hs (1 + u) (by omega)
    refine ⟨h.1, ?_⟩
    rw [h.2]
    omega
  have X02 : ∀ s, s ≤ L → ∀ u, u ≤ n - 1 - k → g s ≠ (if u = 0 then c 0 else c (n - u)) ∧
      (G.Adj (g s) (if u = 0 then c 0 else c (n - u)) ↔
        (s = 0 ∧ u = 0) ∨ (s = L ∧ u = n - 1 - k)) := by
    intro s hs u hu
    by_cases z : u = 0
    · rw [if_pos z]
      have h := Gadj s hs 0 (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega
    · rw [if_neg z]
      have h := Gadj s hs (n - u) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega
  have X12 : ∀ s, s ≤ k - 1 → ∀ u, u ≤ n - 1 - k →
      c (1 + s) ≠ (if u = 0 then c 0 else c (n - u)) ∧
      (G.Adj (c (1 + s)) (if u = 0 then c 0 else c (n - u)) ↔
        (s = 0 ∧ u = 0) ∨ (s = k - 1 ∧ u = n - 1 - k)) := by
    intro s hs u hu
    by_cases z : u = 0
    · rw [if_pos z]
      have h := radj (1 + s) 0 (by omega) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega
    · rw [if_neg z]
      have h := radj (1 + s) (n - u) (by omega) (by omega) (by omega)
      refine ⟨h.1, ?_⟩
      rw [h.2]
      omega
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨pth, hp0, hp1, hp2⟩ := fin3_fun 0 1 2 d01 d02 d12 g (fun s : ℕ => c (1 + s))
    (fun s : ℕ => if s = 0 then c 0 else c (n - s))
  obtain ⟨len, hl0, hl1, hl2⟩ := fin3_fun 0 1 2 d01 d02 d12 L (k - 1) (n - 1 - k)
  have hp : ∀ l, OnPath G J (pth l) (len l + 1) := by
    intro l
    rcases fin3_cases 0 1 2 l d01 d02 d12 with e | e | e
    · rw [e, hp0, hl0]
      exact gpath
    · rw [e, hp1, hl1]
      exact p1
    · rw [e, hp2, hl2]
      exact p2
  have cross : ∀ i j : Fin 3, i ≠ j → ∀ s, s ≤ len i → ∀ u, u ≤ len j →
      pth i s ≠ pth j u ∧
      (G.Adj (pth i s) (pth j u) ↔ (s = 0 ∧ u = 0) ∨ (s = len i ∧ u = len j)) := by
    intro i j ne s hs u hu
    rcases fin3_cases 0 1 2 i d01 d02 d12 with ei | ei | ei
    · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
      · exact absurd (ei.trans ej.symm) ne
      · rw [ei, hl0] at hs
        rw [ej, hl1] at hu
        rw [ei, ej, hp0, hp1, hl0, hl1]
        exact X01 s hs u hu
      · rw [ei, hl0] at hs
        rw [ej, hl2] at hu
        rw [ei, ej, hp0, hp2, hl0, hl2]
        exact X02 s hs u hu
    · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
      · rw [ei, hl1] at hs
        rw [ej, hl0] at hu
        rw [ei, ej, hp0, hp1, hl0, hl1]
        exact flip_prism G (X01 u hu s hs)
      · exact absurd (ei.trans ej.symm) ne
      · rw [ei, hl1] at hs
        rw [ej, hl2] at hu
        rw [ei, ej, hp1, hp2, hl1, hl2]
        exact X12 s hs u hu
    · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
      · rw [ei, hl2] at hs
        rw [ej, hl0] at hu
        rw [ei, ej, hp0, hp2, hl0, hl2]
        exact flip_prism G (X02 u hu s hs)
      · rw [ei, hl2] at hs
        rw [ej, hl1] at hu
        rw [ei, ej, hp1, hp2, hl1, hl2]
        exact flip_prism G (X12 u hu s hs)
      · exact absurd (ei.trans ej.symm) ne
  have lens : ∀ i j : Fin 3, i ≠ j → 0 < len i ∨ 0 < len j := by
    intro i j ne
    rcases fin3_cases 0 1 2 i d01 d02 d12 with ei | ei | ei
    · left
      rw [ei, hl0]
      exact L1
    · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
      · right
        rw [ej, hl0]
        exact L1
      · exact absurd (ei.trans ej.symm) ne
      · rw [ei, ej, hl1, hl2]
        omega
    · rcases fin3_cases 0 1 2 j d01 d02 d12 with ej | ej | ej
      · right
        rw [ej, hl0]
        exact L1
      · rw [ei, ej, hl1, hl2]
        omega
      · exact absurd (ei.trans ej.symm) ne
  exact ⟨fun i => pth i 0, fun i => pth i (len i),
    fun i => ⟨len i, pth i, hp i, rfl, rfl⟩, cross, lens⟩

end Sep

/-- lem:route-separated, paper.tex 2274-2278, given that even-hole-free induced subgraphs
contain no near-prism. -/
theorem routeSeparated_of (npf : LocalNearPrismFree) : Statement.routeSeparated := by
  intro V _ _ G _ J c n F₁ F₂ w₁ w₂ k₁ k₂ ehf hole F1J F2J conn1 conn2 off1 off2 hw1 hw2
    k1n k2n at1 at2 kne
  classical
  have rim : Rim G J c n := hole
  have n4 := rim.long
  have modσ : ∀ k, k < n → (k + 1) % n = if k + 1 < n then k + 1 else 0 := by
    intro k hk
    by_cases h : k + 1 < n
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · have e : k + 1 = n := by omega
      rw [if_neg h, e, Nat.mod_self]
  -- adjacency to the hole without `%`
  have A1 : ∀ u ∈ F₁, ∀ i, i < n → (G.Adj u (c i) ↔
      u = w₁ ∧ (i = k₁ ∨ (k₁ + 1 < n ∧ i = k₁ + 1) ∨ (k₁ + 1 = n ∧ i = 0))) := by
    intro u hu i hi
    rw [at1 u hu i hi, modσ k₁ k1n]
    by_cases h : k₁ + 1 < n
    · rw [if_pos h]
      constructor
      · intro x
        refine ⟨x.1, ?_⟩
        omega
      · intro x
        refine ⟨x.1, ?_⟩
        omega
    · rw [if_neg h]
      constructor
      · intro x
        refine ⟨x.1, ?_⟩
        omega
      · intro x
        refine ⟨x.1, ?_⟩
        omega
  have A2 : ∀ u ∈ F₂, ∀ i, i < n → (G.Adj u (c i) ↔
      u = w₂ ∧ (i = k₂ ∨ (k₂ + 1 < n ∧ i = k₂ + 1) ∨ (k₂ + 1 = n ∧ i = 0))) := by
    intro u hu i hi
    rw [at2 u hu i hi, modσ k₂ k2n]
    by_cases h : k₂ + 1 < n
    · rw [if_pos h]
      constructor
      · intro x
        refine ⟨x.1, ?_⟩
        omega
      · intro x
        refine ⟨x.1, ?_⟩
        omega
    · rw [if_neg h]
      constructor
      · intro x
        refine ⟨x.1, ?_⟩
        omega
      · intro x
        refine ⟨x.1, ?_⟩
        omega
  have W1 : ∀ i, i < n → (G.Adj w₁ (c i) ↔
      (i = k₁ ∨ (k₁ + 1 < n ∧ i = k₁ + 1) ∨ (k₁ + 1 = n ∧ i = 0))) := by
    intro i hi
    rw [A1 w₁ hw1 i hi]
    exact ⟨fun x => x.2, fun x => ⟨rfl, x⟩⟩
  have W2 : ∀ i, i < n → (G.Adj w₂ (c i) ↔
      (i = k₂ ∨ (k₂ + 1 < n ∧ i = k₂ + 1) ∨ (k₂ + 1 = n ∧ i = 0))) := by
    intro i hi
    rw [A2 w₂ hw2 i hi]
    exact ⟨fun x => x.2, fun x => ⟨rfl, x⟩⟩
  have wne : w₁ ≠ w₂ := by
    intro e
    have a1 := (W1 k₁ k1n).mpr (Or.inl rfl)
    rw [e] at a1
    have b1 := (W2 k₁ k1n).mp a1
    have a2 := (W2 k₂ k2n).mpr (Or.inl rfl)
    rw [← e] at a2
    have b2 := (W1 k₂ k2n).mp a2
    omega
  -- the core: a connected set containing both attaching vertices, off the hole, in which only
  -- `w₁` and `w₂` have neighbors on the hole
  have key : ∀ T : Finset V, T ⊆ J → Joined G T → (∀ i, i < n → c i ∉ T) → w₁ ∈ T → w₂ ∈ T →
      (∀ u ∈ T, u ≠ w₁ → u ≠ w₂ → ∀ i, i < n → ¬ G.Adj u (c i)) → False := by
    intro T TJ conn off t1 t2 others
    have rot := rim_rotate G rim k1n
    have cval : ∀ s, (fun s => if s + k₁ < n then c (s + k₁) else c (s + k₁ - n)) s =
        (if s + k₁ < n then c (s + k₁) else c (s + k₁ - n)) := fun _ => rfl
    have off' : ∀ i, i < n →
        (fun s => if s + k₁ < n then c (s + k₁) else c (s + k₁ - n)) i ∉ T := by
      intro i hi
      rw [cval]
      by_cases h : i + k₁ < n
      · rw [if_pos h]
        exact off _ h
      · rw [if_neg h]
        exact off _ (by omega)
    have others' : ∀ u ∈ T, u ≠ w₁ → u ≠ w₂ → ∀ i, i < n →
        ¬ G.Adj u ((fun s => if s + k₁ < n then c (s + k₁) else c (s + k₁ - n)) i) := by
      intro u hu u1 u2 i hi
      rw [cval]
      by_cases h : i + k₁ < n
      · rw [if_pos h]
        exact others u hu u1 u2 _ h
      · rw [if_neg h]
        exact others u hu u1 u2 _ (by omega)
    have adj1 : ∀ i, i < n →
        (G.Adj w₁ ((fun s => if s + k₁ < n then c (s + k₁) else c (s + k₁ - n)) i) ↔
          i = 0 ∨ i = 1) := by
      intro i hi
      rw [cval]
      by_cases h : i + k₁ < n
      · rw [if_pos h, W1 _ h]
        omega
      · rw [if_neg h, W1 _ (by omega)]
        omega
    rcases Nat.lt_or_gt_of_ne kne with lt | gt
    · have adj2 : ∀ i, i < n →
          (G.Adj w₂ ((fun s => if s + k₁ < n then c (s + k₁) else c (s + k₁ - n)) i) ↔
            i = k₂ - k₁ ∨ i = k₂ - k₁ + 1 ∨ (k₂ - k₁ + 1 = n ∧ i = 0)) := by
        intro i hi
        rw [cval]
        by_cases h : i + k₁ < n
        · rw [if_pos h, W2 _ h]
          omega
        · rw [if_neg h, W2 _ (by omega)]
          omega
      obtain ⟨a, b, prism⟩ := near_prism_of_attachments G rot TJ conn off' t1 t2 wne
        (k := k₂ - k₁) (by omega) (by omega) adj1 adj2 others'
      exact npf G J ehf a b prism
    · have adj2 : ∀ i, i < n →
          (G.Adj w₂ ((fun s => if s + k₁ < n then c (s + k₁) else c (s + k₁ - n)) i) ↔
            i = k₂ + n - k₁ ∨ i = k₂ + n - k₁ + 1 ∨ (k₂ + n - k₁ + 1 = n ∧ i = 0)) := by
        intro i hi
        rw [cval]
        by_cases h : i + k₁ < n
        · rw [if_pos h, W2 _ h]
          omega
        · rw [if_neg h, W2 _ (by omega)]
          omega
      obtain ⟨a, b, prism⟩ := near_prism_of_attachments G rot TJ conn off' t1 t2 wne
        (k := k₂ + n - k₁) (by omega) (by omega) adj1 adj2 others'
      exact npf G J ehf a b prism
  have only12 : ∀ u, u ∈ F₁ ∪ F₂ → u ≠ w₁ → u ≠ w₂ → ∀ i, i < n → ¬ G.Adj u (c i) := by
    intro u hu u1 u2 i hi ad
    rcases Finset.mem_union.mp hu with h | h
    · exact u1 ((A1 u h i hi).mp ad).1
    · exact u2 ((A2 u h i hi).mp ad).1
  have off12 : ∀ i, i < n → c i ∉ F₁ ∪ F₂ := by
    intro i hi h
    rcases Finset.mem_union.mp h with h | h
    · exact off1 i hi h
    · exact off2 i hi h
  constructor
  · intro u hu v hv
    constructor
    · intro e
      exact key (F₁ ∪ F₂) (Finset.union_subset F1J F2J)
        (joined_overlap conn1 conn2 hu (e ▸ hv)) off12
        (Finset.mem_union_left _ hw1) (Finset.mem_union_right _ hw2) only12
    · intro ad
      exact key (F₁ ∪ F₂) (Finset.union_subset F1J F2J)
        (joined_edge conn1 conn2 hu hv ad) off12
        (Finset.mem_union_left _ hw1) (Finset.mem_union_right _ hw2) only12
  · intro S SJ connS offS touch
    obtain ⟨touch1, touch2⟩ := touch
    have j1 : Joined G (S ∪ F₁) := by
      rcases touch1 with nd | ⟨x, xS, y, yF, ad⟩
      · obtain ⟨x, xS, xF⟩ := Finset.not_disjoint_iff.mp nd
        exact joined_overlap connS conn1 xS xF
      · exact joined_edge connS conn1 xS yF ad
    have j2 : Joined G ((S ∪ F₁) ∪ F₂) := by
      rcases touch2 with nd | ⟨x, xS, y, yF, ad⟩
      · obtain ⟨x, xS, xF⟩ := Finset.not_disjoint_iff.mp nd
        exact joined_overlap j1 conn2 (Finset.mem_union_left _ xS) xF
      · exact joined_edge j1 conn2 (Finset.mem_union_left _ xS) yF ad
    refine key ((S ∪ F₁) ∪ F₂)
      (Finset.union_subset (Finset.union_subset SJ F1J) F2J) j2 ?_
      (Finset.mem_union_left _ (Finset.mem_union_right _ hw1))
      (Finset.mem_union_right _ hw2) ?_
    · intro i hi h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (offS i hi).1 h
        · exact off1 i hi h
      · exact off2 i hi h
    · intro u hu u1 u2 i hi ad
      rcases Finset.mem_union.mp hu with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (offS i hi).2 u h ad
        · exact u1 ((A1 u h i hi).mp ad).1
      · exact u2 ((A2 u h i hi).mp ad).1

end Sec6

end EHFPaper
