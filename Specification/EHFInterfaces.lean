import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

/-! Basic definitions on finite graphs: holes, even-hole-free graphs, independent sets and the
largest size of an independent set, with elementary facts about them. -/

namespace EHFInterfaces
open Finset
variable {V : Type*}

/-- Consecutiveness on a cyclically indexed list of `n` distinct vertices. -/
def CycleConsecutive (n : ℕ) (i j : Fin n) : Prop :=
  (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

/-- `G` has an induced cycle on `n` distinct vertices, adjacent iff cyclically consecutive. -/
def InducedCycle (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧
    ∀ i j, G.Adj (f i) (f j) ↔ CycleConsecutive n i j

/-- `G` is even-hole-free: no hole (induced cycle of length at least four) has even length. -/
def EvenHoleFree (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ¬ InducedCycle G n

/-- Vertex-induced subgraphs of an even-hole-free graph are even-hole-free. -/
theorem evenHoleFree_induce (G : SimpleGraph V) (hG : EvenHoleFree G) (S : Set V) :
    EvenHoleFree (G.induce S) := by
  intro n hn he ⟨f, hf, hcycle⟩
  apply hG n hn he
  refine ⟨fun i => (f i).val, ?_, ?_⟩
  · intro i j hij
    exact hf (Subtype.ext hij)
  · exact hcycle

section Finite
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A finite independent set of `G`. -/
def Independent (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

theorem independent_iff_mathlib (I : Finset V) :
    Independent G I ↔ G.IsIndepSet (I : Set V) := by
  constructor
  · intro h x hx y hy _
    exact h x hx y hy
  · intro h x hx y hy hxy
    by_cases heq : x = y
    · subst y
      exact G.loopless.irrefl x hxy
    · exact h hx hy heq hxy

theorem independent_empty : Independent G ∅ := by
  simp [Independent]

theorem independent_mono {I J : Finset V} (hJ : Independent G J) (hIJ : I ⊆ J) :
    Independent G I := by
  intro x hx y hy
  exact hJ x (hIJ hx) y (hIJ hy)

theorem independent_union {I J : Finset V} (hI : Independent G I)
    (hJ : Independent G J) (hcross : ∀ x ∈ I, ∀ y ∈ J, ¬ G.Adj x y) :
    Independent G (I ∪ J) := by
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hI x hx y hy hxy
  · exact hcross x hx y hy hxy
  · exact hcross y hy x hx (G.adj_symm hxy)
  · exact hJ x hx y hy hxy

/-- The independent subsets of `U`. -/
noncomputable def independentFamily (U : Finset V) : Finset (Finset V) := by
  classical
  exact U.powerset.filter (Independent G)

/-- The largest size of an independent subset of `U`, the independence number of `G[U]`. -/
noncomputable def alpha (U : Finset V) : ℕ :=
  (independentFamily G U).sup Finset.card

theorem mem_independentFamily (U I : Finset V) :
    I ∈ independentFamily G U ↔ I ⊆ U ∧ Independent G I := by
  classical
  simp [independentFamily]

theorem alpha_attained (U : Finset V) :
    ∃ I, I ⊆ U ∧ Independent G I ∧ I.card = alpha G U := by
  classical
  have he : (∅ : Finset V) ∈ independentFamily G U :=
    (mem_independentFamily G U ∅).mpr ⟨empty_subset U, independent_empty G⟩
  obtain ⟨I, hI, hval⟩ := Finset.exists_mem_eq_sup
    (independentFamily G U) ⟨∅, he⟩ Finset.card
  obtain ⟨hsub, hind⟩ := (mem_independentFamily G U I).mp hI
  exact ⟨I, hsub, hind, hval.symm⟩

theorem card_le_alpha {U I : Finset V} (hsub : I ⊆ U) (hind : Independent G I) :
    I.card ≤ alpha G U := by
  classical
  exact Finset.le_sup ((mem_independentFamily G U I).mpr ⟨hsub, hind⟩)

theorem alpha_le {U : Finset V} {k : ℕ}
    (h : ∀ I, I ⊆ U → Independent G I → I.card ≤ k) : alpha G U ≤ k := by
  classical
  apply Finset.sup_le
  intro I hI
  obtain ⟨hsub, hind⟩ := (mem_independentFamily G U I).mp hI
  exact h I hsub hind

/-- The weight of `I`: the sum of `w x` over `x ∈ I`. -/
def weight (w : V → ℕ) (I : Finset V) : ℕ := ∑ x ∈ I, w x

theorem unit_weight_eq_card (I : Finset V) : weight (fun _ : V => 1) I = I.card := by
  simp [weight]

/-- The unit-weight threshold and the maximum-cardinality threshold agree. -/
theorem unit_weight_threshold (U : Finset V) (k : ℕ) :
    (∃ I, I ⊆ U ∧ Independent G I ∧ k ≤ weight (fun _ : V => 1) I) ↔
      k ≤ alpha G U := by
  constructor
  · rintro ⟨I, hsub, hind, hk⟩
    rw [unit_weight_eq_card] at hk
    exact hk.trans (card_le_alpha G hsub hind)
  · intro hk
    obtain ⟨I, hsub, hind, hcard⟩ := alpha_attained G U
    refine ⟨I, hsub, hind, ?_⟩
    simpa [unit_weight_eq_card, hcard] using hk

/-- The allowed vertices after deleting the closed neighborhood of `v`. -/
noncomputable def outsideClosed (U : Finset V) (v : V) : Finset V := by
  classical
  exact U.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)

theorem mem_outsideClosed (U : Finset V) (v x : V) :
    x ∈ outsideClosed G U v ↔ x ∈ U ∧ x ≠ v ∧ ¬ G.Adj v x := by
  classical
  simp [outsideClosed]

/-- The recurrence that either deletes a vertex or deletes its closed neighborhood. -/
theorem alpha_delete_recurrence (U : Finset V) (v : V) (hv : v ∈ U) :
    alpha G U = max (alpha G (U.erase v)) (1 + alpha G (outsideClosed G U v)) := by
  classical
  apply Nat.le_antisymm
  · apply alpha_le G
    intro I hsub hind
    by_cases hvi : v ∈ I
    · have hrest : I.erase v ⊆ outsideClosed G U v := by
        intro x hx
        obtain ⟨hxv, hxI⟩ := mem_erase.mp hx
        exact (mem_outsideClosed G U v x).mpr
          ⟨hsub hxI, hxv, hind v hvi x hxI⟩
      have hbound := card_le_alpha G hrest (independent_mono G hind (erase_subset v I))
      have hc := card_erase_add_one hvi
      have hle : I.card ≤ 1 + alpha G (outsideClosed G U v) := by omega
      exact hle.trans (Nat.le_max_right _ _)
    · exact (card_le_alpha G (subset_erase.mpr ⟨hsub, hvi⟩) hind).trans
        (Nat.le_max_left _ _)
  · apply max_le
    · apply alpha_le G
      intro I hsub hind
      exact card_le_alpha G (hsub.trans (erase_subset v U)) hind
    · obtain ⟨I, hsub, hind, hcard⟩ := alpha_attained G (outsideClosed G U v)
      have hvi : v ∉ I := by
        intro hvI
        exact ((mem_outsideClosed G U v v).mp (hsub hvI)).2.1 rfl
      have hind' : Independent G (insert v I) := by
        intro x hx y hy hxy
        rcases mem_insert.mp hx with hxv | hx <;> rcases mem_insert.mp hy with hyv | hy
        · subst x; subst y
          exact G.loopless.irrefl v hxy
        · subst x
          exact ((mem_outsideClosed G U v y).mp (hsub hy)).2.2 hxy
        · subst y
          exact ((mem_outsideClosed G U v x).mp (hsub hx)).2.2 (G.adj_symm hxy)
        · exact hind x hx y hy hxy
      have hsub' : insert v I ⊆ U := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact ((mem_outsideClosed G U v x).mp (hsub hx)).1
      have hbound := card_le_alpha G hsub' hind'
      rw [card_insert_of_notMem hvi, hcard] at hbound
      omega

/-- Two parts are anticomplete when no edge joins them. -/
def Anticomplete (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- Eligible vertices in a part after the boundary subset has been selected. -/
noncomputable def compatiblePart (A K : Finset V) : Finset V := by
  classical
  exact A.filter (fun x => ∀ k ∈ K, ¬ G.Adj k x)

theorem mem_compatiblePart (A K : Finset V) (x : V) :
    x ∈ compatiblePart G A K ↔ x ∈ A ∧ ∀ k ∈ K, ¬ G.Adj k x := by
  classical
  simp [compatiblePart]

/-- Independent sets whose intersection with the separator is exactly `K`. -/
noncomputable def boundaryFamily (U S K : Finset V) : Finset (Finset V) := by
  classical
  exact (independentFamily G U).filter (fun I => I ∩ S = K)

noncomputable def boundaryAlpha (U S K : Finset V) : ℕ :=
  (boundaryFamily G U S K).sup Finset.card

theorem mem_boundaryFamily (U S K I : Finset V) :
    I ∈ boundaryFamily G U S K ↔ I ⊆ U ∧ Independent G I ∧ I ∩ S = K := by
  classical
  simp [boundaryFamily, mem_independentFamily, and_assoc]

/-- The exact optimum for a selected independent boundary subset.
The host is partitioned into a separator and two anticomplete parts.
No assumption that the separator is a clique or a star is used. -/
theorem boundary_separator_composition (S A B K : Finset V)
    (hSA : Disjoint S A) (hSB : Disjoint S B) (hAB : Disjoint A B)
    (hanti : Anticomplete G A B) (hKS : K ⊆ S) (hK : Independent G K) :
    boundaryAlpha G (S ∪ (A ∪ B)) S K =
      K.card + alpha G (compatiblePart G A K) + alpha G (compatiblePart G B K) := by
  classical
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro I hI
    obtain ⟨hsub, hind, hboundary⟩ :=
      (mem_boundaryFamily G (S ∪ (A ∪ B)) S K I).mp hI
    have hIA : I ∩ A ⊆ compatiblePart G A K := by
      intro a ha
      obtain ⟨haI, haA⟩ := mem_inter.mp ha
      refine (mem_compatiblePart G A K a).mpr ⟨haA, ?_⟩
      intro k hk
      have hkI : k ∈ I := (mem_inter.mp (hboundary.symm ▸ hk)).1
      exact hind k hkI a haI
    have hIB : I ∩ B ⊆ compatiblePart G B K := by
      intro b hb
      obtain ⟨hbI, hbB⟩ := mem_inter.mp hb
      refine (mem_compatiblePart G B K b).mpr ⟨hbB, ?_⟩
      intro k hk
      have hkI : k ∈ I := (mem_inter.mp (hboundary.symm ▸ hk)).1
      exact hind k hkI b hbI
    have hA := card_le_alpha G hIA (independent_mono G hind inter_subset_left)
    have hB := card_le_alpha G hIB (independent_mono G hind inter_subset_left)
    have hdecomp : I = K ∪ ((I ∩ A) ∪ (I ∩ B)) := by
      ext x
      have hxU : x ∈ I → x ∈ S ∨ x ∈ A ∨ x ∈ B := by
        intro hx
        simpa only [mem_union] using hsub hx
      have hxK : x ∈ K ↔ x ∈ I ∧ x ∈ S := by
        rw [← hboundary, mem_inter]
      simp only [mem_union, mem_inter]
      tauto
    have hd1 : Disjoint K ((I ∩ A) ∪ (I ∩ B)) := by
      apply disjoint_left.mpr
      intro x hxK hx
      rcases mem_union.mp hx with hx | hx
      · exact disjoint_left.mp hSA (hKS hxK) (mem_inter.mp hx).2
      · exact disjoint_left.mp hSB (hKS hxK) (mem_inter.mp hx).2
    have hd2 : Disjoint (I ∩ A) (I ∩ B) := by
      exact hAB.mono inter_subset_right inter_subset_right
    have hcard : I.card = K.card + (I ∩ A).card + (I ∩ B).card := by
      calc
        I.card = (K ∪ ((I ∩ A) ∪ (I ∩ B))).card := congrArg Finset.card hdecomp
        _ = K.card + (I ∩ A).card + (I ∩ B).card := by
          rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2]
          omega
    omega
  · obtain ⟨IA, hIA, hindA, hcardA⟩ := alpha_attained G (compatiblePart G A K)
    obtain ⟨IB, hIB, hindB, hcardB⟩ := alpha_attained G (compatiblePart G B K)
    have hIAA : IA ⊆ A := by
      intro x hx
      exact ((mem_compatiblePart G A K x).mp (hIA hx)).1
    have hIBB : IB ⊆ B := by
      intro x hx
      exact ((mem_compatiblePart G B K x).mp (hIB hx)).1
    have hindAB : Independent G (IA ∪ IB) :=
      independent_union G hindA hindB (fun a ha b hb => hanti a (hIAA ha) b (hIBB hb))
    have hindall : Independent G (K ∪ (IA ∪ IB)) := by
      apply independent_union G hK hindAB
      intro k hk x hx
      rcases mem_union.mp hx with hx | hx
      · exact ((mem_compatiblePart G A K x).mp (hIA hx)).2 k hk
      · exact ((mem_compatiblePart G B K x).mp (hIB hx)).2 k hk
    have hsuball : K ∪ (IA ∪ IB) ⊆ S ∪ (A ∪ B) := by
      exact union_subset_union hKS (union_subset_union hIAA hIBB)
    have hboundary : (K ∪ (IA ∪ IB)) ∩ S = K := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx, hxS⟩ := mem_inter.mp hx
        rcases mem_union.mp hx with hx | hx
        · exact hx
        · rcases mem_union.mp hx with hx | hx
          · exact False.elim (disjoint_left.mp hSA hxS (hIAA hx))
          · exact False.elim (disjoint_left.mp hSB hxS (hIBB hx))
      · intro hx
        exact mem_inter.mpr ⟨mem_union_left _ hx, hKS hx⟩
    have hd1 : Disjoint K (IA ∪ IB) := by
      apply disjoint_left.mpr
      intro x hxK hx
      rcases mem_union.mp hx with hx | hx
      · exact disjoint_left.mp hSA (hKS hxK) (hIAA hx)
      · exact disjoint_left.mp hSB (hKS hxK) (hIBB hx)
    have hd2 : Disjoint IA IB := hAB.mono hIAA hIBB
    have hmem : K ∪ (IA ∪ IB) ∈ boundaryFamily G (S ∪ (A ∪ B)) S K :=
      (mem_boundaryFamily G _ _ _ _).mpr ⟨hsuball, hindall, hboundary⟩
    have hbound := Finset.le_sup (f := Finset.card) hmem
    change (K ∪ (IA ∪ IB)).card ≤ boundaryAlpha G (S ∪ (A ∪ B)) S K at hbound
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, hcardA, hcardB] at hbound
    omega

end Finite
end EHFInterfaces
