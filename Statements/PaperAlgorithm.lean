import Statements.PaperStatements

/-!
# Correctness of the algorithm of Sections 3-4 in its literal form

Proofs of the statements of `PaperStatements` about the literal procedures of `PaperDefs`:
Lemma 4.1 and its companions, Lemma 4.2, Lemmas 4.11-4.12, the tables, the main loop,
Proposition 4.13 and Theorem 1.1 (functional parts). Helper lemmas are in `EHFPaper.Alg`.
The results that need the hub-free chain take `Statement.noHubSubset` and `Statement.order`
as explicit hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Alg

/-! ## General facts -/

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Membership in a component (copy of a private lemma of OrderedGoal). -/
theorem mem_region_aux {S : Finset V} {x u : V} :
    u ∈ region G S x ↔ Reach G (fun z => z ∈ S) x u := by
  classical
  simp [region]

/-- Membership in `N_U(D)`. -/
theorem mem_rim_aux {U D : Finset V} {t : V} :
    t ∈ rim G U D ↔ t ∈ U ∧ t ∉ D ∧ ∃ z ∈ D, G.Adj z t := by
  rw [rim, Finset.mem_inter, mem_setNbhd G]

/-- The empty set has no neighbors. -/
theorem rim_empty (U : Finset V) : rim G U ∅ = ∅ := by
  ext t
  rw [mem_rim_aux G]
  simp

/-- The neighbors of one vertex inside `U`. -/
theorem mem_rim_singleton {U : Finset V} {v t : V} :
    t ∈ rim G U {v} ↔ t ∈ U ∧ t ≠ v ∧ G.Adj v t := by
  rw [mem_rim_aux G]
  simp

/-- `α(∅) = 0`. -/
theorem alpha_empty_aux : alpha G (∅ : Finset V) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply alpha_le G
  intro I sub _
  simpa using Finset.card_le_card sub

/-- `α({v}) = 1`. -/
theorem alpha_singleton (v : V) : alpha G {v} = 1 := by
  apply Nat.le_antisymm (singleton_bound G v)
  have h := card_le_alpha G (Finset.Subset.refl {v}) (fun a ha b hb ab => by
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at ab
    exact G.loopless.irrefl v ab)
  simpa using h

/-- A maximum of two numbers. -/
theorem max_cases_aux (a b m : ℕ) (h : m = max a b) : a ≤ m ∧ b ≤ m ∧ (m = a ∨ m = b) := by
  subst h
  refine ⟨le_max_left a b, le_max_right a b, ?_⟩
  rcases le_total a b with h | h
  · exact Or.inr (max_eq_right h)
  · exact Or.inl (max_eq_left h)

/-- Two successive deletions. -/
theorem sdiff2 (s t u : Finset V) : (s \ t) \ u = s \ (t ∪ u) := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Deleting the part of `t` inside `s`. -/
theorem sdiff_inter_aux (s t : Finset V) : s \ (s ∩ t) = s \ t := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Deleting a set that contains `v`. -/
theorem sdiff_erase_of_mem {D P : Finset V} {v : V} (h : v ∈ P) : D \ P = D.erase v \ P := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨zD, zP⟩
    exact ⟨⟨fun e => zP (by rw [e]; exact h), zD⟩, zP⟩
  · rintro ⟨⟨_, zD⟩, zP⟩
    exact ⟨zD, zP⟩

/-- Inside a set `S ⊆ U` that misses `v`, the neighbors of `v` in `U` are its neighbors. -/
theorem sdiff_rim_single {U S P : Finset V} {v : V} (SU : S ⊆ U) (vS : v ∉ S) :
    S \ (P ∪ rim G U {v}) = S \ (P ∪ nbhd G v) := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_union, mem_rim_singleton G, mem_nbhd]
  constructor
  · rintro ⟨zS, h⟩
    exact ⟨zS, fun h' => h (h'.imp id
      (fun vz => ⟨SU zS, fun e => vS (by rw [← e]; exact zS), vz⟩))⟩
  · rintro ⟨zS, h⟩
    exact ⟨zS, fun h' => h (h'.imp id (fun t => t.2.2))⟩

/-- Components grow with the host set. -/
theorem region_mono {S T : Finset V} (sub : S ⊆ T) (x : V) : region G S x ⊆ region G T x := by
  intro u hu
  exact (mem_region_aux G).mpr (walk_lift G ((mem_region_aux G).mp hu) (fun z hz => sub hz))

/-- A vertex of a component has the same component. -/
theorem region_eq_of_mem {S : Finset V} {x u : V} (hu : u ∈ region G S x) :
    region G S u = region G S x := by
  have xu := (mem_region_aux G).mp hu
  ext w
  rw [mem_region_aux G, mem_region_aux G]
  exact ⟨fun h => walk_join G xu h, fun h => walk_join G (walk_reverse G xu) h⟩

/-- `α` is additive over a family of pairwise disjoint and anticomplete sets. -/
theorem alpha_biUnion {ι : Type*} [DecidableEq ι] (K : Finset ι) (F : ι → Finset V)
    (dis : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (F a) (F b))
    (anti : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Anticomplete G (F a) (F b)) :
    alpha G (K.biUnion F) = ∑ a ∈ K, alpha G (F a) := by
  induction K using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.sum_empty]
    exact alpha_empty_aux G
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hd : Disjoint (F a) (s.biUnion F) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact dis a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun e => ha (by rw [e]; exact hb))
    have hanti : Anticomplete G (F a) (s.biUnion F) := by
      intro u hu w hw
      obtain ⟨b, hb, wb⟩ := Finset.mem_biUnion.mp hw
      exact anti a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun e => ha (by rw [e]; exact hb)) u hu w wb
    rw [alpha_split G hd hanti,
      ih (fun b hb c hc => dis b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
        (fun b hb c hc => anti b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))]

/-- `α(S \ Q)` is the sum over the parts of a partition of `S` into pairwise far sets. -/
theorem alpha_parts (K : Finset V) (D : V → Finset V) (S : Finset V) (cover : S = K.biUnion D)
    (far : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Far G (D a) (D b)) (Q : Finset V) :
    alpha G (S \ Q) = ∑ u ∈ K, alpha G (D u \ Q) := by
  have eq : S \ Q = K.biUnion (fun u => D u \ Q) := by
    subst cover
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨u, hu, hz⟩, nq⟩
      exact ⟨u, hu, hz, nq⟩
    · rintro ⟨u, hu, hz, nq⟩
      exact ⟨⟨u, hu, hz⟩, nq⟩
  rw [eq]
  apply alpha_biUnion G K (fun u => D u \ Q)
  · intro a ha b hb ne
    exact Finset.disjoint_left.mpr (fun z hz hz' =>
      ((far a ha b hb ne) z (Finset.mem_sdiff.mp hz).1 z (Finset.mem_sdiff.mp hz').1).1 rfl)
  · intro a ha b hb ne x hx y hy
    exact ((far a ha b hb ne) x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1).2

/-- paper.tex 1044: a maximum independent set avoiding `A` exists iff `α(U \ A) = α(U)`. -/
theorem avoid_iff (U A : Finset V) :
    HasMaximumAvoiding G U A ↔ alpha G (U \ A) = alpha G U := by
  constructor
  · rintro ⟨I, ⟨sub, stable, size⟩, dis⟩
    apply Nat.le_antisymm (EHFExchange.alpha_mono G Finset.sdiff_subset)
    rw [← size]
    refine card_le_alpha G ?_ stable
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨sub hu, Finset.disjoint_left.mp dis hu⟩
  · intro eq
    obtain ⟨I, sub, stable, size⟩ := alpha_attained G (U \ A)
    refine ⟨I, ⟨sub.trans Finset.sdiff_subset, stable, size.trans eq⟩, ?_⟩
    exact Finset.disjoint_left.mpr (fun u hu => (Finset.mem_sdiff.mp (sub hu)).2)

/-- paper.tex 1103: replacing `x` by `r` when `N[r] ⊆ N[x]`. -/
theorem replace_endpoint (x r : V) (edge : G.Adj x r)
    (sub : closedNbhd G r ⊆ closedNbhd G x) (I : Finset V) (stable : Independent G I)
    (hx : x ∈ I) :
    Independent G (insert r (I.erase x)) ∧ (insert r (I.erase x)).card = I.card := by
  unfold closedNbhd at sub
  have rI : r ∉ I := fun h => stable x hx r h edge
  have miss (y : V) (hy : y ∈ I.erase x) : ¬ G.Adj r y := by
    intro ry
    obtain ⟨yx, yI⟩ := Finset.mem_erase.mp hy
    have hmem : y ∈ insert x (nbhd G x) :=
      sub (Finset.mem_insert_of_mem ((mem_nbhd G).mpr ry))
    rcases Finset.mem_insert.mp hmem with e | h
    · exact yx e
    · exact stable x hx y yI ((mem_nbhd G).mp h)
  constructor
  · intro a ha b hb ab
    rcases Finset.mem_insert.mp ha with ea | ha'
    · rcases Finset.mem_insert.mp hb with eb | hb'
      · rw [ea, eb] at ab
        exact G.loopless.irrefl _ ab
      · rw [ea] at ab
        exact miss b hb' ab
    · rcases Finset.mem_insert.mp hb with eb | hb'
      · rw [eb] at ab
        exact miss a ha' ab.symm
      · exact stable a (Finset.mem_erase.mp ha').2 b (Finset.mem_erase.mp hb').2 ab
  · rw [Finset.card_insert_of_notMem (fun h => rI (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hx]

/-- Lemma 4.1, paper.tex 1110-1116, for the whole graph. -/
theorem safe_whole (ehf : EvenHoleFree G) (x r : V) (edge : G.Adj x r) :
    (alpha G (touched G x r \ nbhd G r) = alpha G (touched G x r) →
        alpha G (Finset.univ.erase x) = alpha G Finset.univ) ∧
      (alpha G (touched G x r \ nbhd G r) < alpha G (touched G x r) →
        alpha G (Finset.univ.erase r) = alpha G Finset.univ) := by
  have cancel := cancellation G edge (touched_domain G x r)
  constructor
  · intro eq
    exact (erase_left G x r edge (by omega)).symm
  · intro lt
    exact (erase_right G x r edge (noEvenHoleThrough_of_evenHoleFree G ehf x) (by omega)).symm

/-- Eq. (6), paper.tex 1131-1137: the two decompositions. -/
theorem cancel_parts {x r : V} (edge : G.Adj x r) :
    completion G x ∅ = alpha G (touched G x r) + alpha G (exterior G x \ touched G x r) ∧
      completion G x {r} =
        alpha G (touched G x r \ nbhd G r) + alpha G (exterior G x \ touched G x r) := by
  have h := touched_domain G x r
  have dis : Disjoint (touched G x r) (exterior G x \ touched G x r) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    exact (Finset.mem_sdiff.mp hw).2 hv
  have anti : Anticomplete G (touched G x r) (exterior G x \ touched G x r) := by
    intro u hu v hv huv
    obtain ⟨out, no⟩ := Finset.mem_sdiff.mp hv
    exact no (h.closed u hu v out huv)
  have noTouch : ∀ v ∈ exterior G x \ touched G x r, ¬ G.Adj r v := by
    intro v hv hrv
    obtain ⟨out, no⟩ := Finset.mem_sdiff.mp hv
    exact no (h.covers v out hrv)
  have h₀ : exterior G x \ setNbhd G ∅ = touched G x r ∪ (exterior G x \ touched G x r) := by
    ext v
    rw [mem_eligible G (Finset.empty_subset _) v, Finset.mem_union]
    constructor
    · rintro ⟨out, _⟩
      by_cases hv : v ∈ touched G x r
      · exact Or.inl hv
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨(mem_exterior G).mpr out, hv⟩)
    · intro hv
      have out : v ∈ exterior G x :=
        hv.elim (fun h' => h.inside h') (fun h' => (Finset.mem_sdiff.mp h').1)
      exact ⟨(mem_exterior G).mp out, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  have hr : r ∈ nbhd G x := (mem_nbhd G).mpr edge
  have h₁ : exterior G x \ setNbhd G {r} =
      (touched G x r \ nbhd G r) ∪ (exterior G x \ touched G x r) := by
    ext v
    rw [mem_eligible G (Finset.singleton_subset_iff.mpr hr) v, Finset.mem_union]
    constructor
    · rintro ⟨out, avoid⟩
      by_cases hv : v ∈ touched G x r
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, fun hn =>
          avoid r (Finset.mem_singleton_self r) ((mem_nbhd G).mp hn)⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨(mem_exterior G).mpr out, hv⟩)
    · intro hv
      have hh : v ∈ exterior G x ∧ ¬ G.Adj r v := by
        rcases hv with hu | hw
        · obtain ⟨yes, no⟩ := Finset.mem_sdiff.mp hu
          exact ⟨h.inside yes, fun e => no ((mem_nbhd G).mpr e)⟩
        · exact ⟨(Finset.mem_sdiff.mp hw).1, noTouch v hw⟩
      refine ⟨(mem_exterior G).mp hh.1, ?_⟩
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact hh.2
  have dis' : Disjoint (touched G x r \ nbhd G r) (exterior G x \ touched G x r) :=
    dis.mono Finset.sdiff_subset (Finset.Subset.refl _)
  have anti' : Anticomplete G (touched G x r \ nbhd G r) (exterior G x \ touched G x r) :=
    fun u hu => anti u (Finset.mem_sdiff.mp hu).1
  unfold completion
  rw [h₀, h₁, alpha_split G dis anti, alpha_split G dis' anti']
  exact ⟨rfl, rfl⟩

/-- paper.tex 1224-1225: the two forms of "covered" agree. -/
theorem covered_equiv (J : Finset V) (v : V) : CoveredIn G J v ↔ Covered G J v := by
  constructor
  · rintro ⟨vJ, C, piece, eq⟩
    have full : C = J ∩ exterior G v := by
      apply Finset.Subset.antisymm piece.1
      intro w hw
      by_contra out
      have wJ : w ∈ J.erase v := Finset.mem_erase.mpr
        ⟨((mem_exterior G).mp (Finset.mem_inter.mp hw).2).1, (Finset.mem_inter.mp hw).1⟩
      rw [← eq] at wJ
      rcases Finset.mem_union.mp wJ with h | h
      · exact out h
      · obtain ⟨_, _, z, hz, edge⟩ := (mem_rim_aux G).mp h
        exact out (piece.2.2 z hz w hw edge)
    subst full
    refine ⟨vJ, piece.2.1.1, piece.2.1.2, ?_⟩
    intro w wJ vw
    have wE : w ∈ J.erase v := Finset.mem_erase.mpr ⟨(G.ne_of_adj vw).symm, wJ⟩
    rw [← eq] at wE
    rcases Finset.mem_union.mp wE with h | h
    · exact absurd vw ((mem_exterior G).mp (Finset.mem_inter.mp h).2).2
    · obtain ⟨_, _, z, hz, edge⟩ := (mem_rim_aux G).mp h
      exact ⟨z, hz, edge.symm⟩
  · rintro ⟨vJ, ne, conn, sees⟩
    refine ⟨vJ, J ∩ exterior G v,
      ⟨Finset.Subset.refl _, ⟨ne, conn⟩, fun _ _ w hw _ => hw⟩, ?_⟩
    ext w
    rw [Finset.mem_union, mem_rim_aux G, Finset.mem_erase]
    constructor
    · rintro (h | ⟨wJ, out, z, hz, edge⟩)
      · exact ⟨((mem_exterior G).mp (Finset.mem_inter.mp h).2).1, (Finset.mem_inter.mp h).1⟩
      · refine ⟨?_, wJ⟩
        intro e
        rw [e] at edge
        exact ((mem_exterior G).mp (Finset.mem_inter.mp hz).2).2 edge.symm
    · rintro ⟨ne', wJ⟩
      by_cases adj : G.Adj v w
      · obtain ⟨t, ht, wt⟩ := sees w wJ adj
        exact Or.inr ⟨wJ, fun h => ((mem_exterior G).mp (Finset.mem_inter.mp h).2).2 adj,
          t, ht, wt.symm⟩
      · exact Or.inl (Finset.mem_inter.mpr ⟨wJ, (mem_exterior G).mpr ⟨ne', adj⟩⟩)

/-- The recurrence for `α` at a vertex `v ∉ P` of `D`. -/
theorem pivot_value {D P : Finset V} {v : V} (hv : v ∈ D) (hP : v ∉ P) :
    alpha G (D \ P) =
      max (alpha G (D.erase v \ P)) (1 + alpha G (D.erase v \ (P ∪ nbhd G v))) := by
  have e1 : (D \ P).erase v = D.erase v \ P := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    tauto
  have e2 : outsideClosed G (D \ P) v = D.erase v \ (P ∪ nbhd G v) := by
    ext z
    simp only [mem_outsideClosed, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union,
      mem_nbhd]
    tauto
  rw [← e1, ← e2]
  exact alpha_delete_recurrence G (D \ P) v (Finset.mem_sdiff.mpr ⟨hv, hP⟩)

/-- The recurrence for "some maximum independent set avoids `A`" at a vertex `v ∉ P`. -/
theorem pivot_bit {D P : Finset V} {v : V} (hv : v ∈ D) (hP : v ∉ P) (A : Finset V) :
    alpha G ((D \ P) \ A) = alpha G (D \ P) ↔
      (alpha G (D.erase v \ P) = alpha G (D \ P) ∧
          alpha G ((D.erase v \ P) \ A) = alpha G (D.erase v \ P)) ∨
        (1 + alpha G (D.erase v \ (P ∪ nbhd G v)) = alpha G (D \ P) ∧ v ∉ A ∧
          alpha G ((D.erase v \ (P ∪ nbhd G v)) \ A) =
            alpha G (D.erase v \ (P ∪ nbhd G v))) := by
  obtain ⟨m1, m2, m3⟩ := max_cases_aux _ _ _ (pivot_value G hv hP)
  have ma : alpha G ((D.erase v \ P) \ A) ≤ alpha G (D.erase v \ P) :=
    EHFExchange.alpha_mono G Finset.sdiff_subset
  have mb : alpha G ((D.erase v \ (P ∪ nbhd G v)) \ A) ≤
      alpha G (D.erase v \ (P ∪ nbhd G v)) :=
    EHFExchange.alpha_mono G Finset.sdiff_subset
  have mm : alpha G ((D \ P) \ A) ≤ alpha G (D \ P) :=
    EHFExchange.alpha_mono G Finset.sdiff_subset
  by_cases vA : v ∈ A
  · have eq : (D \ P) \ A = (D.erase v \ P) \ A := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨zD, zP⟩, zA⟩
        exact ⟨⟨⟨fun e => zA (by rw [e]; exact vA), zD⟩, zP⟩, zA⟩
      · rintro ⟨⟨⟨_, zD⟩, zP⟩, zA⟩
        exact ⟨⟨zD, zP⟩, zA⟩
    rw [eq]
    constructor
    · intro h
      left
      constructor <;> omega
    · rintro (⟨h1, h2⟩ | ⟨_, hA, _⟩)
      · omega
      · exact absurd vA hA
  · have hPA : v ∉ P ∪ A := fun h => (Finset.mem_union.mp h).elim hP vA
    have hm' := max_cases_aux _ _ _ (pivot_value G hv hPA)
    have q1 : D \ (P ∪ A) = (D \ P) \ A := (sdiff2 D P A).symm
    have q2 : D.erase v \ (P ∪ A) = (D.erase v \ P) \ A := (sdiff2 _ P A).symm
    have q3 : D.erase v \ (P ∪ A ∪ nbhd G v) = (D.erase v \ (P ∪ nbhd G v)) \ A := by
      rw [sdiff2, Finset.union_right_comm]
    rw [q3, q2, q1] at hm'
    obtain ⟨n1, n2, n3⟩ := hm'
    constructor
    · intro h
      rcases n3 with e | e
      · left
        constructor <;> omega
      · right
        exact ⟨by omega, vA, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _, h2⟩)
      · omega
      · omega

end General

/-! ## The ordering: later vertices -/

section Later

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem laterSet_nil (v : V) : laterSet ([] : List V) v = ∅ := by
  simp [laterSet]

theorem laterSet_cons_self (a : V) (t : List V) :
    laterSet (a :: t) a = insert a t.toFinset := by
  simp [laterSet, List.dropWhile]

theorem laterSet_cons_ne {a v : V} (t : List V) (h : a ≠ v) :
    laterSet (a :: t) v = laterSet t v := by
  simp [laterSet, List.dropWhile, h]

theorem laterSet_sub (l : List V) (v : V) : laterSet l v ⊆ l.toFinset := by
  induction l with
  | nil => rw [laterSet_nil]; exact Finset.empty_subset _
  | cons a t ih =>
    by_cases h : a = v
    · rw [← h, laterSet_cons_self, List.toFinset_cons]
    · rw [laterSet_cons_ne t h, List.toFinset_cons]
      exact ih.trans (Finset.subset_insert _ _)

theorem mem_of_mem_laterSet {l : List V} {v w : V} (h : w ∈ laterSet l v) : v ∈ l := by
  induction l with
  | nil => rw [laterSet_nil] at h; exact absurd h (Finset.notMem_empty w)
  | cons a t ih =>
    by_cases ne : a = v
    · rw [ne]; exact List.mem_cons_self
    · rw [laterSet_cons_ne t ne] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem self_mem_laterSet {l : List V} {v : V} (h : v ∈ l) : v ∈ laterSet l v := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ne : a = v
    · rw [← ne, laterSet_cons_self]; exact Finset.mem_insert_self _ _
    · rw [laterSet_cons_ne t ne]
      rcases List.mem_cons.mp h with e | h'
      · exact absurd e.symm ne
      · exact ih h'

/-- Every nonempty set of listed vertices has a first vertex. -/
theorem exists_first (l : List V) (X : Finset V) (ne : X.Nonempty) (sub : X ⊆ l.toFinset) :
    ∃ u ∈ X, X ⊆ laterSet l u := by
  induction l generalizing X with
  | nil =>
    obtain ⟨x, hx⟩ := ne
    have hmem := sub hx
    simp at hmem
  | cons a t ih =>
    by_cases ha : a ∈ X
    · refine ⟨a, ha, ?_⟩
      rw [laterSet_cons_self, ← List.toFinset_cons]
      exact sub
    · have sub' : X ⊆ t.toFinset := by
        intro z hz
        have hmem := sub hz
        rw [List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with e | h
        · exact absurd (by rw [← e]; exact hz) ha
        · exact h
      obtain ⟨u, hu, first⟩ := ih X ne sub'
      refine ⟨u, hu, ?_⟩
      rw [laterSet_cons_ne t (fun e => ha (by rw [e]; exact hu))]
      exact first

theorem laterSet_trans {l : List V} (nd : l.Nodup) {v w : V} (h : w ∈ laterSet l v) :
    laterSet l w ⊆ laterSet l v := by
  induction l with
  | nil => rw [laterSet_nil]; exact Finset.empty_subset _
  | cons a t ih =>
    obtain ⟨hat, ndt⟩ := List.nodup_cons.mp nd
    by_cases ne : a = v
    · rw [← ne, laterSet_cons_self, ← List.toFinset_cons]
      exact laterSet_sub _ _
    · rw [laterSet_cons_ne t ne] at h
      rw [laterSet_cons_ne t ne]
      have wt : w ∈ t := List.mem_toFinset.mp (laterSet_sub t v h)
      rw [laterSet_cons_ne t (fun e => hat (by rw [e]; exact wt))]
      exact ih ndt h

theorem laterSet_antisymm {l : List V} (nd : l.Nodup) {v w : V} (h : w ∈ laterSet l v)
    (h' : v ∈ laterSet l w) : v = w := by
  induction l with
  | nil => rw [laterSet_nil] at h; exact absurd h (Finset.notMem_empty w)
  | cons a t ih =>
    obtain ⟨hat, ndt⟩ := List.nodup_cons.mp nd
    by_cases av : a = v
    · by_cases aw : a = w
      · exact av.symm.trans aw
      · rw [laterSet_cons_ne t aw] at h'
        have vt : v ∈ t := List.mem_toFinset.mp (laterSet_sub t w h')
        exact absurd (by rw [av]; exact vt) hat
    · rw [laterSet_cons_ne t av] at h
      have wt : w ∈ t := List.mem_toFinset.mp (laterSet_sub t v h)
      have aw : a ≠ w := fun e => hat (by rw [e]; exact wt)
      rw [laterSet_cons_ne t aw] at h'
      exact ih ndt h h'

theorem laterSet_card_lt {l : List V} (nd : l.Nodup) {v w : V} (h : w ∈ laterSet l v)
    (ne : w ≠ v) : (laterSet l w).card < (laterSet l v).card := by
  have vv : v ∈ laterSet l v := self_mem_laterSet (mem_of_mem_laterSet h)
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨laterSet_trans nd h, ?_⟩)
  intro e
  exact ne (laterSet_antisymm nd h (by rw [e]; exact vv)).symm

end Later

/-! ## The rooted forest -/

section Forest

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_roots {U : Finset V} {ord : List V} {v : V} :
    v ∈ roots G U ord ↔ v ∈ U ∧ region G U v ⊆ laterSet ord v := by
  unfold roots
  rw [Finset.mem_filter]

theorem mem_children {ord : List V} {v u : V} :
    u ∈ children G ord v ↔ u ∈ (subtreeSet G ord v).erase v ∧
      region G ((subtreeSet G ord v).erase v) u ⊆ laterSet ord u := by
  unfold children
  rw [Finset.mem_filter]

theorem mem_forbidden {U : Finset V} {ord : List V} {v : V} {P : Finset V} :
    P ∈ forbiddenFamily G U ord v ↔ ∃ T, (T ⊆ boundarySet G U ord v ∧ Independent G T) ∧
      subtreeSet G ord v ∩ rim G U T = P := by
  unfold forbiddenFamily
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]

theorem subtree_sub_later (ord : List V) (v : V) : subtreeSet G ord v ⊆ laterSet ord v :=
  region_sub G _ _

theorem subtree_sub (ord : List V) (v : V) : subtreeSet G ord v ⊆ ord.toFinset :=
  (subtree_sub_later G ord v).trans (laterSet_sub ord v)

theorem self_mem_subtree {ord : List V} {v : V} (hv : v ∈ ord) : v ∈ subtreeSet G ord v :=
  region_self G (self_mem_laterSet hv)

/-- The first vertex `u` of its component in `S` has `D_u` equal to this component, if
`D_u ⊆ S`. -/
theorem first_region {ord : List V} {S : Finset V} {u : V} (hu : u ∈ S)
    (first : region G S u ⊆ laterSet ord u) (inS : subtreeSet G ord u ⊆ S) :
    subtreeSet G ord u = region G S u := by
  have uL : u ∈ laterSet ord u := first (region_self G hu)
  apply Finset.Subset.antisymm
  · exact joined_region G (region_piece G uL).2.1 inS (region_self G uL)
  · exact joined_region G (region_piece G hu).2.1 first (region_self G hu)

/-- Every component of `S` has a first vertex. -/
theorem first_exists {ord : List V} {S : Finset V} (sub : S ⊆ ord.toFinset) {w : V}
    (hw : w ∈ S) : ∃ u, u ∈ S ∧ region G S u ⊆ laterSet ord u ∧ w ∈ region G S u := by
  obtain ⟨u, hu, first⟩ := exists_first ord (region G S w) ⟨w, region_self G hw⟩
    ((region_sub G S w).trans sub)
  have eq : region G S u = region G S w := region_eq_of_mem G hu
  refine ⟨u, region_sub G S w hu, ?_, ?_⟩
  · rw [eq]; exact first
  · rw [eq]; exact region_self G hw

/-- Distinct first vertices have distinct, hence far, components. -/
theorem first_far {ord : List V} (nd : ord.Nodup) {S : Finset V} {u w : V} (hu : u ∈ S)
    (fu : region G S u ⊆ laterSet ord u) (hw : w ∈ S) (fw : region G S w ⊆ laterSet ord w)
    (ne : u ≠ w) : Far G (region G S u) (region G S w) := by
  apply pieces_far (region_piece G hu) (region_piece G hw)
  intro eq
  apply ne
  have h1 : w ∈ laterSet ord u := fu (by rw [eq]; exact region_self G hw)
  have h2 : u ∈ laterSet ord w := fw (by rw [← eq]; exact region_self G hu)
  exact laterSet_antisymm nd h1 h2

/-- paper.tex 1009-1010: `D_u ⊆ D_v \ {v}` for a child `u` of `v`. -/
theorem child_in {ord : List V} (nd : ord.Nodup) {v u : V} (hu : u ∈ children G ord v) :
    subtreeSet G ord u ⊆ (subtreeSet G ord v).erase v := by
  obtain ⟨huS, first⟩ := (mem_children G).mp hu
  obtain ⟨uv, uD⟩ := Finset.mem_erase.mp huS
  have uLv : u ∈ laterSet ord v := subtree_sub_later G ord v uD
  have vL : v ∈ laterSet ord v := self_mem_laterSet (mem_of_mem_laterSet uLv)
  have uL : u ∈ laterSet ord u := first (region_self G huS)
  have inD : subtreeSet G ord u ⊆ subtreeSet G ord v :=
    piece_absorbs (region_piece G vL)
      ((subtree_sub_later G ord u).trans (laterSet_trans nd uLv))
      (region_piece G uL).2.1 ⟨u, region_self G uL, uD⟩
  intro z hz
  refine Finset.mem_erase.mpr ⟨?_, inD hz⟩
  intro e
  have hvu : v ∈ laterSet ord u := subtree_sub_later G ord u (by rw [← e]; exact hz)
  exact uv (laterSet_antisymm nd uLv hvu).symm

/-- paper.tex 1009-1010: `D_u` is the component of `H[D_v \ {v}]` containing the child `u`. -/
theorem child_subtree {ord : List V} (nd : ord.Nodup) {v u : V}
    (hu : u ∈ children G ord v) :
    subtreeSet G ord u = region G ((subtreeSet G ord v).erase v) u :=
  first_region G ((mem_children G).mp hu).1 ((mem_children G).mp hu).2 (child_in G nd hu)

/-- Eq. (4), paper.tex 1010-1015: `D_v \ {v}` is the union of the sets `D_u` of the children. -/
theorem children_cover {ord : List V} (nd : ord.Nodup) (v : V) :
    (subtreeSet G ord v).erase v = (children G ord v).biUnion (subtreeSet G ord) := by
  ext w
  rw [Finset.mem_biUnion]
  constructor
  · intro hw
    obtain ⟨u, hu, first, wu⟩ := first_exists G (ord := ord)
      ((Finset.erase_subset _ _).trans (subtree_sub G ord v)) hw
    have child : u ∈ children G ord v := (mem_children G).mpr ⟨hu, first⟩
    exact ⟨u, child, by rw [child_subtree G nd child]; exact wu⟩
  · rintro ⟨u, hu, wu⟩
    exact child_in G nd hu wu

theorem children_far {ord : List V} (nd : ord.Nodup) {v u w : V}
    (hu : u ∈ children G ord v) (hw : w ∈ children G ord v) (ne : u ≠ w) :
    Far G (subtreeSet G ord u) (subtreeSet G ord w) := by
  rw [child_subtree G nd hu, child_subtree G nd hw]
  exact first_far G nd ((mem_children G).mp hu).1 ((mem_children G).mp hu).2
    ((mem_children G).mp hw).1 ((mem_children G).mp hw).2 ne

theorem children_sum {ord : List V} (nd : ord.Nodup) (v : V) (Q : Finset V) :
    alpha G ((subtreeSet G ord v).erase v \ Q) =
      ∑ u ∈ children G ord v, alpha G (subtreeSet G ord u \ Q) :=
  alpha_parts G (children G ord v) (subtreeSet G ord) _ (children_cover G nd v)
    (fun a ha b hb ne => children_far G nd ha hb ne) Q

/-- paper.tex 1653: `D_v` is a component of `H` for a root `v`. -/
theorem root_subtree {U : Finset V} {ord : List V} (ordU : ord.toFinset = U) {v : V}
    (hv : v ∈ roots G U ord) : subtreeSet G ord v = region G U v := by
  obtain ⟨vU, first⟩ := (mem_roots G).mp hv
  exact first_region G vU first (fun z hz => by rw [← ordU]; exact subtree_sub G ord v hz)

theorem roots_cover {U : Finset V} {ord : List V} (ordU : ord.toFinset = U) :
    U = (roots G U ord).biUnion (subtreeSet G ord) := by
  ext w
  rw [Finset.mem_biUnion]
  constructor
  · intro hw
    obtain ⟨u, hu, first, wu⟩ := first_exists G (ord := ord) (S := U)
      (fun z hz => by rw [ordU]; exact hz) hw
    have root : u ∈ roots G U ord := (mem_roots G).mpr ⟨hu, first⟩
    exact ⟨u, root, by rw [root_subtree G ordU root]; exact wu⟩
  · rintro ⟨u, hu, wu⟩
    have hmem := subtree_sub G ord u wu
    rw [ordU] at hmem
    exact hmem

theorem roots_far {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    {u w : V} (hu : u ∈ roots G U ord) (hw : w ∈ roots G U ord) (ne : u ≠ w) :
    Far G (subtreeSet G ord u) (subtreeSet G ord w) := by
  rw [root_subtree G ordU hu, root_subtree G ordU hw]
  exact first_far G nd ((mem_roots G).mp hu).1 ((mem_roots G).mp hu).2
    ((mem_roots G).mp hw).1 ((mem_roots G).mp hw).2 ne

theorem roots_sum {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    (Q : Finset V) :
    alpha G (U \ Q) = ∑ v ∈ roots G U ord, alpha G (subtreeSet G ord v \ Q) :=
  alpha_parts G (roots G U ord) (subtreeSet G ord) U (roots_cover G ordU)
    (fun a ha b hb ne => roots_far G nd ordU ha hb ne) Q

theorem root_boundary {U : Finset V} {ord : List V} (ordU : ord.toFinset = U) {v : V}
    (hv : v ∈ roots G U ord) : boundarySet G U ord v = ∅ := by
  ext t
  constructor
  · intro ht
    exfalso
    unfold boundarySet at ht
    rw [root_subtree G ordU hv] at ht
    obtain ⟨tU, out, z, hz, edge⟩ := (mem_rim_aux G).mp ht
    exact out (region_step G hz tU edge)
  · intro ht
    exact absurd ht (Finset.notMem_empty t)

/-- Eq. (4), paper.tex 1009 and 1015: `B_u ⊆ B_v ∪ {v}` for a child `u` of `v`. -/
theorem child_boundary_sub {U : Finset V} {ord : List V} (nd : ord.Nodup) {v u : V}
    (hu : u ∈ children G ord v) :
    boundarySet G U ord u ⊆ insert v (boundarySet G U ord v) := by
  intro t ht
  unfold boundarySet at ht ⊢
  obtain ⟨tU, out, z, hz, edge⟩ := (mem_rim_aux G).mp ht
  by_cases tv : t = v
  · exact Finset.mem_insert.mpr (Or.inl tv)
  · apply Finset.mem_insert_of_mem
    have zS := child_in G nd hu hz
    have piece : Piece G ((subtreeSet G ord v).erase v) (subtreeSet G ord u) := by
      rw [child_subtree G nd hu]
      exact region_piece G ((mem_children G).mp hu).1
    refine (mem_rim_aux G).mpr ⟨tU, ?_, z, (Finset.mem_erase.mp zS).2, edge⟩
    intro tD
    exact out (piece.2.2 z hz t (Finset.mem_erase.mpr ⟨tv, tD⟩) edge)

theorem child_contacts {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (ordU : ord.toFinset = U) {v u : V} (hv : v ∈ ord) (hu : u ∈ children G ord v) :
    ∀ z ∈ subtreeSet G ord u, ∀ t ∈ insert v (boundarySet G U ord v), G.Adj t z →
      t ∈ boundarySet G U ord u := by
  intro z hz t ht edge
  unfold boundarySet at ht ⊢
  refine (mem_rim_aux G).mpr ⟨?_, ?_, z, hz, edge.symm⟩
  · rcases Finset.mem_insert.mp ht with e | h
    · rw [e, ← ordU]; exact List.mem_toFinset.mpr hv
    · exact ((mem_rim_aux G).mp h).1
  · intro tD
    have tS := child_in G nd hu tD
    rcases Finset.mem_insert.mp ht with e | h
    · exact (Finset.mem_erase.mp tS).1 e
    · exact ((mem_rim_aux G).mp h).2.1 (Finset.mem_erase.mp tS).2

/-- `𝒫_v` in the form used by OrderedGoal. -/
theorem forbidden_iff_key {U : Finset V} {ord : List V} (ordU : ord.toFinset = U) (v : V)
    (P : Finset V) :
    P ∈ forbiddenFamily G U ord v ↔
      Key G (subtreeSet G ord v) (boundarySet G U ord v) P := by
  rw [mem_forbidden G]
  have DU : subtreeSet G ord v ⊆ U := fun z hz => by
    have hmem := subtree_sub G ord v hz
    rw [ordU] at hmem
    exact hmem
  have notT : ∀ T ⊆ boundarySet G U ord v, ∀ z ∈ subtreeSet G ord v, z ∉ T := by
    intro T sub z zD zT
    have hmem := sub zT
    unfold boundarySet at hmem
    exact ((mem_rim_aux G).mp hmem).2.1 zD
  constructor
  · rintro ⟨T, ⟨sub, stable⟩, eq⟩
    refine ⟨T, sub, stable, ?_⟩
    intro z
    rw [← eq, Finset.mem_inter, mem_rim_aux G]
    constructor
    · rintro ⟨zD, _, _, t, ht, tz⟩
      exact ⟨zD, t, ht, tz⟩
    · rintro ⟨zD, t, ht, tz⟩
      exact ⟨zD, DU zD, notT T sub z zD, t, ht, tz⟩
  · rintro ⟨T, sub, stable, key⟩
    refine ⟨T, ⟨sub, stable⟩, ?_⟩
    ext z
    rw [key z, Finset.mem_inter, mem_rim_aux G]
    constructor
    · rintro ⟨zD, _, _, t, ht, tz⟩
      exact ⟨zD, t, ht, tz⟩
    · rintro ⟨zD, t, ht, tz⟩
      exact ⟨zD, DU zD, notT T sub z zD, t, ht, tz⟩

theorem projection_empty {U : Finset V} {ord : List V} (u : V) (P : Finset V) :
    projection G U ord u P ∅ = subtreeSet G ord u ∩ P := by
  unfold projection
  rw [rim_empty G, Finset.union_empty]

theorem projection_single {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (ordU : ord.toFinset = U) {v u : V} (hu : u ∈ children G ord v) (P : Finset V) :
    projection G U ord u P {v} = subtreeSet G ord u ∩ (P ∪ nbhd G v) := by
  unfold projection
  ext z
  simp only [Finset.mem_inter, Finset.mem_union, mem_rim_singleton G, mem_nbhd]
  constructor
  · rintro ⟨zD, h | ⟨_, _, vz⟩⟩
    · exact ⟨zD, Or.inl h⟩
    · exact ⟨zD, Or.inr vz⟩
  · rintro ⟨zD, h | vz⟩
    · exact ⟨zD, Or.inl h⟩
    · refine ⟨zD, Or.inr ⟨?_, ?_, vz⟩⟩
      · have hmem := subtree_sub G ord u zD
        rw [ordU] at hmem
        exact hmem
      · intro e
        exact (Finset.mem_erase.mp (child_in G nd hu zD)).1 e

/-- Lemma 4.11, one step down: a projection of a member of `𝒫_v` is in `𝒫_u`. -/
theorem proj_mem {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    {v u : V} (hv : v ∈ ord) (hu : u ∈ children G ord v) {P E : Finset V}
    (hP : P ∈ forbiddenFamily G U ord v) (hE : E ⊆ {v} \ P) :
    projection G U ord u P E ∈ forbiddenFamily G U ord u := by
  rw [forbidden_iff_key G ordU] at hP
  rw [forbidden_iff_key G ordU]
  have key := child_key G (self_mem_subtree G hv) (child_in G nd hu)
    (child_boundary_sub G (U := U) nd hu) (child_contacts G nd ordU hv hu)
    (projection G U ord u P E)
  refine key.mpr ⟨P, hP, ?_⟩
  rcases Finset.subset_singleton_iff.mp (hE.trans Finset.sdiff_subset) with e | e
  · left
    rw [e]
    exact projection_empty G u P
  · right
    refine ⟨?_, ?_⟩
    · have hmem : v ∈ E := by rw [e]; exact Finset.mem_singleton_self v
      exact (Finset.mem_sdiff.mp (hE hmem)).2
    · rw [e]
      exact projection_single G nd ordU hu P

/-- Lemma 4.11, one step down: every member of `𝒫_u` is a projection of a member of `𝒫_v`. -/
theorem proj_surj {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    {v u : V} (hv : v ∈ ord) (hu : u ∈ children G ord v) {R : Finset V}
    (hR : R ∈ forbiddenFamily G U ord u) :
    ∃ P ∈ forbiddenFamily G U ord v, ∃ E, E ⊆ {v} \ P ∧ R = projection G U ord u P E := by
  rw [forbidden_iff_key G ordU] at hR
  have key := child_key G (self_mem_subtree G hv) (child_in G nd hu)
    (child_boundary_sub G (U := U) nd hu) (child_contacts G nd ordU hv hu) R
  obtain ⟨P, hP, send⟩ := key.mp hR
  refine ⟨P, (forbidden_iff_key G ordU v P).mpr hP, ?_⟩
  rcases send with eq | ⟨permit, eq⟩
  · exact ⟨∅, Finset.empty_subset _, by rw [eq, projection_empty G u P]⟩
  · refine ⟨{v}, ?_, by rw [eq, projection_single G nd ordU hu P]⟩
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self v, permit⟩

/-! ### Lemma 4.12 -/

theorem tableValue_projection {U : Finset V} {ord : List V} (u : V) (P E : Finset V) :
    tableValue G ord u (projection G U ord u P E) =
      alpha G (subtreeSet G ord u \ (P ∪ rim G U E)) := by
  unfold tableValue projection
  rw [sdiff_inter_aux]

theorem choiceValue_eq {U : Finset V} {ord : List V} (nd : ord.Nodup) (v : V)
    (P E : Finset V) :
    choiceValue G U ord v P E =
      E.card + alpha G ((subtreeSet G ord v).erase v \ (P ∪ rim G U E)) := by
  unfold choiceValue
  rw [children_sum G nd v (P ∪ rim G U E)]
  congr 1
  exact Finset.sum_congr rfl (fun u _ => tableValue_projection G u P E)

theorem choice_empty {U : Finset V} {ord : List V} (nd : ord.Nodup) (v : V) (P : Finset V) :
    choiceValue G U ord v P ∅ = alpha G ((subtreeSet G ord v).erase v \ P) := by
  rw [choiceValue_eq G nd, rim_empty G, Finset.union_empty, Finset.card_empty, Nat.zero_add]

theorem choice_single {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (ordU : ord.toFinset = U) (v : V) (P : Finset V) :
    choiceValue G U ord v P {v} =
      1 + alpha G ((subtreeSet G ord v).erase v \ (P ∪ nbhd G v)) := by
  have SU : (subtreeSet G ord v).erase v ⊆ U := fun z hz => by
    have hmem := subtree_sub G ord v (Finset.mem_erase.mp hz).2
    rw [ordU] at hmem
    exact hmem
  rw [choiceValue_eq G nd, sdiff_rim_single G SU (Finset.notMem_erase v _),
    Finset.card_singleton]

/-- Lemma 4.12 (a), paper.tex 1624-1634. -/
theorem score_value {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    {v : V} (hv : v ∈ ord) (P : Finset V) :
    tableValue G ord v P = (({v} \ P).powerset).sup (choiceValue G U ord v P) := by
  have hvD : v ∈ subtreeSet G ord v := self_mem_subtree G hv
  have c0 := choice_empty G (U := U) nd v P
  have c1 := choice_single G nd ordU v P
  unfold tableValue
  by_cases hP : v ∈ P
  · have eq : subtreeSet G ord v \ P = (subtreeSet G ord v).erase v \ P :=
      sdiff_erase_of_mem hP
    have emp : ({v} : Finset V) \ P = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hP)
    rw [emp, Finset.powerset_empty, Finset.sup_singleton, c0, eq]
  · obtain ⟨h1, h2, h3⟩ := max_cases_aux _ _ _ (pivot_value G hvD hP)
    apply le_antisymm
    · rcases h3 with e | e
      · rw [e, ← c0]
        exact Finset.le_sup (f := choiceValue G U ord v P)
          (Finset.mem_powerset.mpr (Finset.empty_subset _))
      · rw [e, ← c1]
        apply Finset.le_sup (f := choiceValue G U ord v P)
        rw [Finset.mem_powerset]
        intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self v, hP⟩
    · apply Finset.sup_le
      intro E hE
      rcases Finset.subset_singleton_iff.mp
        ((Finset.mem_powerset.mp hE).trans Finset.sdiff_subset) with e | e
      · rw [e, c0]; exact h1
      · rw [e, c1]; exact h2

/-- The flags of the children for the choice `E`, as one equation. -/
theorem children_flags {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (ordU : ord.toFinset = U) {v : V} (hv : v ∈ ord) {P E : Finset V}
    (hP : P ∈ forbiddenFamily G U ord v) (hE : E ⊆ {v} \ P) (A : Finset V) :
    (∀ u ∈ children G ord v, InQ G U ord A u (projection G U ord u P E)) ↔
      alpha G (((subtreeSet G ord v).erase v \ (P ∪ rim G U E)) \ A) =
        alpha G ((subtreeSet G ord v).erase v \ (P ∪ rim G U E)) := by
  have le : ∀ u ∈ children G ord v,
      alpha G (subtreeSet G ord u \ (P ∪ rim G U E ∪ A)) ≤
        alpha G (subtreeSet G ord u \ (P ∪ rim G U E)) :=
    fun u _ => EHFExchange.alpha_mono G
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left)
  rw [sdiff2, children_sum G nd v (P ∪ rim G U E ∪ A), children_sum G nd v (P ∪ rim G U E),
    Finset.sum_eq_sum_iff_of_le le]
  constructor
  · intro h u hu
    have hq := (h u hu).2
    rw [avoid_iff G] at hq
    unfold projection at hq
    rw [sdiff_inter_aux, sdiff2] at hq
    exact hq
  · intro h u hu
    refine ⟨proj_mem G nd ordU hv hu hP hE, ?_⟩
    rw [avoid_iff G]
    unfold projection
    rw [sdiff_inter_aux, sdiff2]
    exact h u hu

/-- Lemma 4.12 (b), paper.tex 1624-1634. -/
theorem score_flag {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    {v : V} (hv : v ∈ ord) {P : Finset V} (hP : P ∈ forbiddenFamily G U ord v)
    (A : Finset V) :
    InQ G U ord A v P ↔
      ∃ E, E ⊆ {v} \ P ∧ choiceValue G U ord v P E = tableValue G ord v P ∧
        Disjoint E A ∧ ∀ u ∈ children G ord v, InQ G U ord A u (projection G U ord u P E) := by
  have hvD : v ∈ subtreeSet G ord v := self_mem_subtree G hv
  have SU : (subtreeSet G ord v).erase v ⊆ U := fun z hz => by
    have hmem := subtree_sub G ord v (Finset.mem_erase.mp hz).2
    rw [ordU] at hmem
    exact hmem
  have c0 := choice_empty G (U := U) nd v P
  have c1 := choice_single G nd ordU v P
  have inq : InQ G U ord A v P ↔
      alpha G ((subtreeSet G ord v \ P) \ A) = alpha G (subtreeSet G ord v \ P) := by
    unfold InQ
    rw [avoid_iff G]
    exact and_iff_right hP
  rw [inq]
  unfold tableValue
  by_cases vP : v ∈ P
  · have eq : subtreeSet G ord v \ P = (subtreeSet G ord v).erase v \ P :=
      sdiff_erase_of_mem vP
    have emp : ({v} : Finset V) \ P = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr vP)
    constructor
    · intro h
      refine ⟨∅, Finset.empty_subset _, ?_, Finset.disjoint_empty_left _, ?_⟩
      · rw [c0, eq]
      · rw [children_flags G nd ordU hv hP (Finset.empty_subset _) A, rim_empty G,
          Finset.union_empty, ← eq]
        exact h
    · rintro ⟨E, hE, _, _, flags⟩
      rw [children_flags G nd ordU hv hP hE A] at flags
      have hE' := hE
      rw [emp] at hE'
      rw [Finset.subset_empty.mp hE', rim_empty G, Finset.union_empty, ← eq] at flags
      exact flags
  · have bit := pivot_bit G hvD vP A
    constructor
    · intro h
      rcases bit.mp h with ⟨h1, h2⟩ | ⟨h1, vA, h2⟩
      · refine ⟨∅, Finset.empty_subset _, ?_, Finset.disjoint_empty_left _, ?_⟩
        · rw [c0]; exact h1
        · rw [children_flags G nd ordU hv hP (Finset.empty_subset _) A, rim_empty G,
            Finset.union_empty]
          exact h2
      · have sub : ({v} : Finset V) ⊆ {v} \ P := fun z hz => by
          rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self v, vP⟩
        refine ⟨{v}, sub, ?_, Finset.disjoint_singleton_left.mpr vA, ?_⟩
        · rw [c1]; exact h1
        · rw [children_flags G nd ordU hv hP sub A,
            sdiff_rim_single G SU (Finset.notMem_erase v _)]
          exact h2
    · rintro ⟨E, hE, val, dis, flags⟩
      rw [children_flags G nd ordU hv hP hE A] at flags
      apply bit.mpr
      rcases Finset.subset_singleton_iff.mp (hE.trans Finset.sdiff_subset) with e | e
      · left
        rw [e, rim_empty G, Finset.union_empty] at flags
        rw [e, c0] at val
        exact ⟨val, flags⟩
      · right
        rw [e, sdiff_rim_single G SU (Finset.notMem_erase v _)] at flags
        rw [e, c1] at val
        rw [e] at dis
        exact ⟨val, Finset.disjoint_singleton_left.mp dis, flags⟩

/-! ### Lemma 4.11 -/

theorem root_forbidden {U : Finset V} {ord : List V} (ordU : ord.toFinset = U) {v : V}
    (hv : v ∈ roots G U ord) (P : Finset V) :
    P ∈ forbiddenFamily G U ord v ↔ P = ∅ := by
  rw [forbidden_iff_key G ordU, root_boundary G ordU hv]
  exact root_key G _ P

theorem obtained_sound {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (ordU : ord.toFinset = U) {v : V} {P : Finset V} (h : Obtained G U ord v P) :
    v ∈ ord ∧ P ∈ forbiddenFamily G U ord v := by
  induction h with
  | @root v isRoot =>
    refine ⟨List.mem_toFinset.mp (by rw [ordU]; exact ((mem_roots G).mp isRoot).1), ?_⟩
    exact (root_forbidden G ordU isRoot ∅).mpr rfl
  | @child v u P E prev isChild allowed ih =>
    have uv : u ∈ ord := List.mem_toFinset.mp
      (subtree_sub G ord v (Finset.mem_erase.mp ((mem_children G).mp isChild).1).2)
    exact ⟨uv, proj_mem G nd ordU ih.1 isChild ih.2 allowed⟩

theorem obtained_below {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (ordU : ord.toFinset = U) :
    ∀ n : ℕ, ∀ v ∈ ord, (laterSet ord v).card = n →
      (∀ P ∈ forbiddenFamily G U ord v, Obtained G U ord v P) →
      ∀ w ∈ subtreeSet G ord v, ∀ R ∈ forbiddenFamily G U ord w, Obtained G U ord w R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv card all w hw R hR
    by_cases wv : w = v
    · rw [wv] at hR ⊢
      exact all R hR
    · have hw' : w ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨wv, hw⟩
      rw [children_cover G nd v, Finset.mem_biUnion] at hw'
      obtain ⟨u, hu, wu⟩ := hw'
      have uD := Finset.mem_erase.mp ((mem_children G).mp hu).1
      have uL : u ∈ laterSet ord v := subtree_sub_later G ord v uD.2
      have lt : (laterSet ord u).card < n := by
        rw [← card]
        exact laterSet_card_lt nd uL uD.1
      have allU : ∀ Q ∈ forbiddenFamily G U ord u, Obtained G U ord u Q := by
        intro Q hQ
        obtain ⟨P, hP, E, hE, eq⟩ := proj_surj G nd ordU hv hu hQ
        rw [eq]
        exact Obtained.child (all P hP) hu hE
      exact ih _ lt u (List.mem_toFinset.mp (subtree_sub G ord v uD.2)) rfl allU w wu R hR

theorem obtained_complete {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (ordU : ord.toFinset = U) {v : V} (hv : v ∈ ord) {P : Finset V}
    (hP : P ∈ forbiddenFamily G U ord v) : Obtained G U ord v P := by
  have vU : v ∈ U := by rw [← ordU]; exact List.mem_toFinset.mpr hv
  obtain ⟨r, rU, first, vr⟩ := first_exists G (ord := ord) (S := U)
    (fun z hz => by rw [ordU]; exact hz) vU
  have root : r ∈ roots G U ord := (mem_roots G).mpr ⟨rU, first⟩
  have rOrd : r ∈ ord := List.mem_toFinset.mp (by rw [ordU]; exact rU)
  refine obtained_below G nd ordU _ r rOrd rfl ?_ v
    (by rw [root_subtree G ordU root]; exact vr) P hP
  intro Q hQ
  rw [(root_forbidden G ordU root Q).mp hQ]
  exact Obtained.root root

/-! ### The tables -/

theorem tableEntry_fst {U : Finset V} {ord : List V} {A : Finset V}
    (tbl : V → Finset V → ℕ × Bool) (v : V) (P : Finset V) :
    (tableEntry G U ord A tbl v P).1 =
      (({v} \ P).powerset).sup (fun E => E.card +
        ∑ u ∈ children G ord v, (tbl u (projection G U ord u P E)).1) := by
  unfold tableEntry
  rfl

theorem tableEntry_snd {U : Finset V} {ord : List V} {A : Finset V}
    (tbl : V → Finset V → ℕ × Bool) (v : V) (P : Finset V) :
    (tableEntry G U ord A tbl v P).2 = true ↔
      ∃ E ∈ ({v} \ P).powerset,
        (E.card + ∑ u ∈ children G ord v, (tbl u (projection G U ord u P E)).1 =
          (({v} \ P).powerset).sup (fun E => E.card +
            ∑ u ∈ children G ord v, (tbl u (projection G U ord u P E)).1)) ∧
        Disjoint E A ∧
        ∀ u ∈ children G ord v, (tbl u (projection G U ord u P E)).2 = true := by
  unfold tableEntry
  simp only [decide_eq_true_eq]

/-- paper.tex 1696: the tables hold `f_v` and the flags of `𝒬_v`, by induction from the last
vertex. -/
theorem tables_spec {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    (A : Finset V) :
    ∀ todo : List V, todo.Nodup → (∀ v ∈ todo, v ∈ ord) →
      (∀ v ∈ todo, ∀ u ∈ children G ord v, u ∈ laterSet todo v) →
      ∀ v ∈ todo, ∀ P ∈ forbiddenFamily G U ord v,
        (tablesAfter G U ord A todo v P).1 = tableValue G ord v P ∧
          ((tablesAfter G U ord A todo v P).2 = true ↔ InQ G U ord A v P) := by
  intro todo
  induction todo with
  | nil =>
    intro _ _ _ v hv
    simp at hv
  | cons a t ih =>
    intro ndt inOrd kids v hv P hP
    obtain ⟨hat, ndt'⟩ := List.nodup_cons.mp ndt
    have kids' : ∀ w ∈ t, ∀ u ∈ children G ord w, u ∈ laterSet t w := by
      intro w hw u hu
      have hmem := kids w (List.mem_cons_of_mem _ hw) u hu
      rw [laterSet_cons_ne t (fun e => hat (by rw [e]; exact hw))] at hmem
      exact hmem
    have ih' := ih ndt' (fun w hw => inOrd w (List.mem_cons_of_mem _ hw)) kids'
    by_cases va : v = a
    · subst va
      have step : tablesAfter G U ord A (v :: t) v P =
          tableEntry G U ord A (tablesAfter G U ord A t) v P := by
        show Function.update (tablesAfter G U ord A t) v
          (tableEntry G U ord A (tablesAfter G U ord A t) v) v P = _
        rw [Function.update_self]
      rw [step]
      have kidT : ∀ u ∈ children G ord v, u ∈ t := by
        intro u hu
        have h1 := kids v List.mem_cons_self u hu
        rw [laterSet_cons_self, Finset.mem_insert] at h1
        rcases h1 with e | h
        · exact absurd e (Finset.mem_erase.mp ((mem_children G).mp hu).1).1
        · exact List.mem_toFinset.mp h
      have hv' : v ∈ ord := inOrd v List.mem_cons_self
      have vals : ∀ E ∈ ({v} \ P).powerset,
          (E.card + ∑ u ∈ children G ord v,
            (tablesAfter G U ord A t u (projection G U ord u P E)).1) =
            choiceValue G U ord v P E := by
        intro E hE
        unfold choiceValue
        congr 1
        apply Finset.sum_congr rfl
        intro u hu
        exact (ih' u (kidT u hu) _
          (proj_mem G nd ordU hv' hu hP (Finset.mem_powerset.mp hE))).1
      have supEq : (({v} \ P).powerset).sup (fun E => E.card +
          ∑ u ∈ children G ord v, (tablesAfter G U ord A t u (projection G U ord u P E)).1) =
          tableValue G ord v P := by
        rw [score_value G nd ordU hv' P]
        exact Finset.sup_congr rfl vals
      constructor
      · rw [tableEntry_fst]; exact supEq
      · rw [tableEntry_snd, supEq, score_flag G nd ordU hv' hP A]
        constructor
        · rintro ⟨E, hE, val, dis, flags⟩
          refine ⟨E, Finset.mem_powerset.mp hE, ?_, dis, ?_⟩
          · rw [← vals E hE]; exact val
          · intro u hu
            exact (ih' u (kidT u hu) _
              (proj_mem G nd ordU hv' hu hP (Finset.mem_powerset.mp hE))).2.mp (flags u hu)
        · rintro ⟨E, hE, val, dis, flags⟩
          refine ⟨E, Finset.mem_powerset.mpr hE, ?_, dis, ?_⟩
          · rw [vals E (Finset.mem_powerset.mpr hE)]; exact val
          · intro u hu
            exact (ih' u (kidT u hu) _ (proj_mem G nd ordU hv' hu hP hE)).2.mpr (flags u hu)
    · have vt : v ∈ t := (List.mem_cons.mp hv).resolve_left va
      have step : tablesAfter G U ord A (a :: t) v P = tablesAfter G U ord A t v P := by
        show Function.update (tablesAfter G U ord A t) a
          (tableEntry G U ord A (tablesAfter G U ord A t) a) v P = _
        rw [Function.update_of_ne va]
      rw [step]
      exact ih' v vt P hP

theorem computed_spec {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    (A : Finset V) {v : V} (hv : v ∈ ord) {P : Finset V}
    (hP : P ∈ forbiddenFamily G U ord v) :
    (computedTables G U ord A v P).1 = tableValue G ord v P ∧
      ((computedTables G U ord A v P).2 = true ↔ InQ G U ord A v P) := by
  unfold computedTables
  refine tables_spec G nd ordU A ord nd (fun _ h => h) ?_ v hv P hP
  intro w hw u hu
  exact subtree_sub_later G ord w (Finset.mem_erase.mp ((mem_children G).mp hu).1).2

/-- Eq. (9), paper.tex 1659-1665. -/
theorem result_core {U : Finset V} {ord : List V} (nd : ord.Nodup) (ordU : ord.toFinset = U)
    (A : Finset V) :
    alpha G (U \ A) = alpha G U ↔ ∀ v ∈ roots G U ord, InQ G U ord A v ∅ := by
  have s1 := roots_sum G nd ordU A
  have s2 := roots_sum G nd ordU (∅ : Finset V)
  simp only [Finset.sdiff_empty] at s2
  have le : ∀ v ∈ roots G U ord,
      alpha G (subtreeSet G ord v \ A) ≤ alpha G (subtreeSet G ord v) :=
    fun v _ => EHFExchange.alpha_mono G Finset.sdiff_subset
  rw [s1, s2, Finset.sum_eq_sum_iff_of_le le]
  constructor
  · intro h v hv
    refine ⟨(root_forbidden G ordU hv ∅).mpr rfl, ?_⟩
    rw [Finset.sdiff_empty, avoid_iff G]
    exact h v hv
  · intro h v hv
    have hq := (h v hv).2
    rw [Finset.sdiff_empty, avoid_iff G] at hq
    exact hq

theorem tables_answer {U : Finset V} {ord : List V} (nd : ord.Nodup)
    (ordU : ord.toFinset = U) (A : Finset V) :
    tableAnswer G U ord A ↔ alpha G (U \ A) = alpha G U := by
  rw [result_core G nd ordU A]
  unfold tableAnswer
  have vOrd : ∀ v ∈ roots G U ord, v ∈ ord := fun v hv =>
    List.mem_toFinset.mp (by rw [ordU]; exact ((mem_roots G).mp hv).1)
  constructor
  · intro h v hv
    exact (computed_spec G nd ordU A (vOrd v hv)
      ((root_forbidden G ordU hv ∅).mpr rfl)).2.mp (h v hv)
  · intro h v hv
    exact (computed_spec G nd ordU A (vOrd v hv)
      ((root_forbidden G ordU hv ∅).mpr rfl)).2.mpr (h v hv)

end Forest

/-! ## The ordering procedure returns an ordering -/

section Procedure

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The first components of the pairs of the list are pairwise disjoint with union `W`. -/
inductive Cover : List (Finset V × Finset V) → Finset V → Prop
  | nil : Cover [] ∅
  | cons {C T W : Finset V} {rest : List (Finset V × Finset V)} (dis : Disjoint C W)
      (tail : Cover rest W) : Cover ((C, T) :: rest) (C ∪ W)

theorem cover_append {q1 q2 : List (Finset V × Finset V)} {W1 W2 : Finset V}
    (c1 : Cover q1 W1) (c2 : Cover q2 W2) (dis : Disjoint W1 W2) :
    Cover (q1 ++ q2) (W1 ∪ W2) := by
  induction c1 with
  | nil =>
    rw [List.nil_append, Finset.empty_union]
    exact c2
  | @cons C T W rest d tail ih =>
    rw [List.cons_append, Finset.union_assoc]
    have dW : Disjoint W W2 := dis.mono_left Finset.subset_union_right
    have dC : Disjoint C W2 := dis.mono_left Finset.subset_union_left
    exact Cover.cons (Finset.disjoint_union_right.mpr ⟨d, dC⟩) (ih dW)

theorem cover_queue {cs : List (Finset V)} {S : Finset V} (parts : Parts G cs S)
    (T : Finset V) : Cover (queueWith cs T) S := by
  induction parts with
  | nil => exact Cover.nil
  | @cons C D cs dis anti rest ih => exact Cover.cons dis ih

theorem cover_step {C T' W' : Finset V} {rest : List (Finset V × Finset V)} {out : List V}
    (meet : (C ∩ T').Nonempty) (dis : Disjoint C W') (tail : Cover rest W')
    (ih : ∀ W, Cover (queueWith (scanPieces G (C.erase ((C ∩ T').min' meet))) T' ++ rest) W →
      out.Nodup ∧ out.toFinset = W) :
    ((C ∩ T').min' meet :: out).Nodup ∧ ((C ∩ T').min' meet :: out).toFinset = C ∪ W' := by
  have vC : (C ∩ T').min' meet ∈ C := (Finset.mem_inter.mp (Finset.min'_mem _ meet)).1
  have dis' : Disjoint (C.erase ((C ∩ T').min' meet)) W' :=
    dis.mono_left (Finset.erase_subset _ _)
  obtain ⟨nd, eq⟩ := ih _ (cover_append (cover_queue G (scanPieces_spec G _).1 T') tail dis')
  constructor
  · rw [List.nodup_cons]
    refine ⟨?_, nd⟩
    intro h
    have hmem := List.mem_toFinset.mpr h
    rw [eq, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact Finset.notMem_erase _ _ h1
    · exact Finset.disjoint_left.mp dis vC h2
  · rw [List.toFinset_cons, eq, ← Finset.insert_union, Finset.insert_erase vC]

theorem orderRun_ordering {U : Finset V} {q : List (Finset V × Finset V)} {out : List V}
    (run : OrderRun G U q out) : ∀ W, Cover q W → out.Nodup ∧ out.toFinset = W := by
  induction run with
  | done =>
    intro W c
    cases c
    exact ⟨List.nodup_nil, List.toFinset_nil⟩
  | @keep C T rest out meet run ih =>
    intro W c
    cases c with
    | cons dis tail => exact cover_step G meet dis tail ih
  | @fresh C T T' rest out miss found meet run ih =>
    intro W c
    cases c with
    | cons dis tail => exact cover_step G meet dis tail ih

/-- Every run of the procedure lists every vertex of `U` exactly once. -/
theorem procedure_ordering {U : Finset V} {ord : List V} (run : ProcedureOrder G U ord) :
    ord.Nodup ∧ ord.toFinset = U :=
  orderRun_ordering G run U (cover_queue G (scanPieces_spec G U).1 ∅)

end Procedure

/-! ## The current graph `G[S]` of the main loop -/

section Induced

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_unionIn {S : Finset V} {x r u : V} :
    u ∈ unionIn G S x r ↔
      ∃ w, (w ∈ S ∩ exterior G x ∧ G.Adj r w) ∧ u ∈ region G (S ∩ exterior G x) w := by
  unfold unionIn
  simp only [Finset.mem_biUnion, Finset.mem_filter]

theorem hit_of_unionIn {S : Finset V} (x r : (↑S : Set V)) {u : V}
    (hu : u ∈ unionIn G S x.val r.val) :
    ∃ h : u ∈ S, Hit (G.induce (↑S : Set V)) x r ⟨u, h⟩ := by
  obtain ⟨w, ⟨hw, rAdj⟩, reach⟩ := (mem_unionIn G).mp hu
  obtain ⟨L, g, g0, gL, inside, edges⟩ := (mem_region_aux G).mp reach
  have along : ∀ i, i ≤ L → ∃ h : g i ∈ S, Hit (G.induce (↑S : Set V)) x r ⟨g i, h⟩ := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : g 0 ∈ S ∩ exterior G x.val := inside 0 (Nat.zero_le L)
      obtain ⟨hS, hE⟩ := Finset.mem_inter.mp h0
      obtain ⟨ne, out⟩ := (mem_exterior G).mp hE
      refine ⟨hS, Hit.start (fun e => ne (congrArg Subtype.val e)) out ?_⟩
      show G.Adj r.val (g 0)
      rw [g0]
      exact rAdj
    | succ j ih =>
      intro hj
      obtain ⟨hS', hit⟩ := ih (by omega)
      have h1 : g (j + 1) ∈ S ∩ exterior G x.val := inside (j + 1) hj
      obtain ⟨hS, hE⟩ := Finset.mem_inter.mp h1
      obtain ⟨ne, out⟩ := (mem_exterior G).mp hE
      exact ⟨hS, Hit.step hit (fun e => ne (congrArg Subtype.val e)) out (edges j (by omega))⟩
  subst gL
  exact along L le_rfl

theorem unionIn_of_hit {S : Finset V} (x r : (↑S : Set V)) {z : (↑S : Set V)}
    (hit : Hit (G.induce (↑S : Set V)) x r z) : z.val ∈ unionIn G S x.val r.val := by
  induction hit with
  | @start u ne outside touch =>
    have hu : u.val ∈ S ∩ exterior G x.val :=
      Finset.mem_inter.mpr ⟨u.property,
        (mem_exterior G).mpr ⟨fun e => ne (Subtype.ext e), outside⟩⟩
    exact (mem_unionIn G).mpr ⟨u.val, ⟨hu, touch⟩, region_self G hu⟩
  | @step u v before ne outside edge ih =>
    obtain ⟨w, hw, reach⟩ := (mem_unionIn G).mp ih
    have hv : v.val ∈ S ∩ exterior G x.val :=
      Finset.mem_inter.mpr ⟨v.property,
        (mem_exterior G).mpr ⟨fun e => ne (Subtype.ext e), outside⟩⟩
    exact (mem_unionIn G).mpr ⟨w, hw, region_step G reach hv edge⟩

/-- `U(x,r)` of the induced graph `G[S]` is `unionIn G S x r`. -/
theorem touched_image {S : Finset V} (x r : (↑S : Set V)) :
    (touched (G.induce (↑S : Set V)) x r).image Subtype.val = unionIn G S x.val r.val := by
  ext u
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact unionIn_of_hit G x r ((mem_touched _).mp hz)
  · intro hu
    obtain ⟨h, hit⟩ := hit_of_unionIn G x r hu
    exact ⟨⟨u, h⟩, (mem_touched _).mpr hit, rfl⟩

/-- Copy of a private lemma of OrderedGoal: `α` of the induced graph. -/
theorem alpha_image_aux (S : Finset V) (X : Finset (↑S : Set V)) :
    alpha (G.induce (↑S : Set V)) X = alpha G (X.image Subtype.val) := by
  apply Nat.le_antisymm
  · apply alpha_le (G.induce (↑S : Set V))
    intro I sub stable
    rw [← Finset.card_image_of_injective I Subtype.val_injective]
    apply card_le_alpha G (Finset.image_mono Subtype.val sub)
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact stable a ha b hb
  · apply alpha_le G
    intro I sub stable
    let B := X.filter (fun z => z.val ∈ I)
    have im : B.image Subtype.val = I := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp ha).2
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (sub hx)
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩, rfl⟩
    have bi : Independent (G.induce (↑S : Set V)) B := by
      intro a ha b hb
      exact stable _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
    rw [← im, Finset.card_image_of_injective B Subtype.val_injective]
    exact card_le_alpha (G.induce (↑S : Set V)) (Finset.filter_subset _ X) bi

/-- Lemma 4.1 for the current graph `G[S]`. -/
theorem safe_in (ehf : EvenHoleFree G) (S : Finset V) (x r : (↑S : Set V))
    (edge : G.Adj x.val r.val) :
    (alpha G (unionIn G S x.val r.val \ nbhd G r.val) = alpha G (unionIn G S x.val r.val) →
        alpha G (S.erase x.val) = alpha G S) ∧
      (alpha G (unionIn G S x.val r.val \ nbhd G r.val) < alpha G (unionIn G S x.val r.val) →
        alpha G (S.erase r.val) = alpha G S) := by
  have base := safe_whole (G.induce (↑S : Set V)) (evenHoleFree_induce G ehf (↑S : Set V))
    x r edge
  have hu : (Finset.univ : Finset (↑S : Set V)).image Subtype.val = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
      exact z.property
    · intro ha
      exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
  have i1 := touched_image G x r
  have i2 : (touched (G.induce (↑S : Set V)) x r \
      nbhd (G.induce (↑S : Set V)) r).image Subtype.val =
      unionIn G S x.val r.val \ nbhd G r.val := by
    ext u
    rw [Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨zt, zn⟩ := Finset.mem_sdiff.mp hz
      refine ⟨unionIn_of_hit G x r ((mem_touched _).mp zt), ?_⟩
      intro h
      exact zn ((mem_nbhd _).mpr ((mem_nbhd G).mp h))
    · rintro ⟨hu', hn⟩
      obtain ⟨h, hit⟩ := hit_of_unionIn G x r hu'
      refine ⟨⟨u, h⟩, Finset.mem_sdiff.mpr ⟨(mem_touched _).mpr hit, ?_⟩, rfl⟩
      intro hz
      exact hn ((mem_nbhd G).mpr
        (show G.Adj r.val u from (mem_nbhd (G.induce (↑S : Set V))).mp hz))
  simp only [alpha_image_aux G S] at base
  rw [i2, i1, Finset.image_erase Subtype.val_injective,
    Finset.image_erase Subtype.val_injective, hu] at base
  exact base

theorem reach_image {S : Finset V} {X : Finset (↑S : Set V)} {a b : (↑S : Set V)}
    (h : Reach (G.induce (↑S : Set V)) (fun z => z ∈ X) a b) :
    Reach G (fun z => z ∈ X.image Subtype.val) a.val b.val := by
  obtain ⟨L, g, g0, gL, inside, edges⟩ := h
  exact ⟨L, fun k => (g k).val, congrArg Subtype.val g0, congrArg Subtype.val gL,
    fun k hk => Finset.mem_image.mpr ⟨g k, inside k hk, rfl⟩, fun k hk => edges k hk⟩

theorem exterior_image {S : Finset V} (J : Finset (↑S : Set V)) (y : (↑S : Set V)) :
    (J ∩ exterior (G.induce (↑S : Set V)) y).image Subtype.val =
      J.image Subtype.val ∩ exterior G y.val := by
  ext u
  simp only [Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨z, ⟨zJ, zE⟩, rfl⟩
    obtain ⟨ne, out⟩ := (mem_exterior _).mp zE
    exact ⟨⟨z, zJ, rfl⟩, (mem_exterior G).mpr ⟨fun e => ne (Subtype.ext e), out⟩⟩
  · rintro ⟨⟨z, zJ, rfl⟩, uE⟩
    obtain ⟨ne, out⟩ := (mem_exterior G).mp uE
    exact ⟨z, ⟨zJ, (mem_exterior _).mpr ⟨fun e => ne (congrArg Subtype.val e), out⟩⟩, rfl⟩

/-- A vertex covered in a subgraph of `G[S]` is covered in the same subgraph of `G`. -/
theorem covered_image {S : Finset V} {J : Finset (↑S : Set V)} {y : (↑S : Set V)}
    (cov : Covered (G.induce (↑S : Set V)) J y) : Covered G (J.image Subtype.val) y.val := by
  obtain ⟨yJ, ⟨t, ht⟩, conn, sees⟩ := cov
  unfold Covered
  rw [← exterior_image G J y]
  refine ⟨Finset.mem_image.mpr ⟨y, yJ, rfl⟩,
    ⟨t.val, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact reach_image G (conn a ha b hb)
  · intro w hw yw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨s, hs, as⟩ := sees a ha yw
    exact ⟨s.val, Finset.mem_image.mpr ⟨s, hs, rfl⟩, as⟩

end Induced

/-! ## The main loop -/

section Loop

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A round that answers yes keeps the independence number. -/
theorem delete_first {S : Finset V} {x r : V} {ord : List V} (ehf : EvenHoleFree G)
    (pair : IsChosenPair G S x r) (order : ProcedureOrder G (unionIn G S x r) ord)
    (yes : tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r)) :
    alpha G (S.erase x) = alpha G S := by
  obtain ⟨xS, rS, edge, _⟩ := pair
  obtain ⟨nd, ordU⟩ := procedure_ordering G order
  have ans := (tables_answer G nd ordU (unionIn G S x r ∩ nbhd G r)).mp yes
  rw [sdiff_inter_aux] at ans
  exact (safe_in G ehf S ⟨x, xS⟩ ⟨r, rS⟩ edge).1 ans

/-- A round that answers no keeps the independence number. -/
theorem delete_second {S : Finset V} {x r : V} {ord : List V} (ehf : EvenHoleFree G)
    (pair : IsChosenPair G S x r) (order : ProcedureOrder G (unionIn G S x r) ord)
    (no : ¬ tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r)) :
    alpha G (S.erase r) = alpha G S := by
  obtain ⟨xS, rS, edge, _⟩ := pair
  obtain ⟨nd, ordU⟩ := procedure_ordering G order
  have nans : ¬ alpha G (unionIn G S x r \ (unionIn G S x r ∩ nbhd G r)) =
      alpha G (unionIn G S x r) :=
    fun h => no ((tables_answer G nd ordU (unionIn G S x r ∩ nbhd G r)).mpr h)
  rw [sdiff_inter_aux] at nans
  have lt : alpha G (unionIn G S x r \ nbhd G r) < alpha G (unionIn G S x r) :=
    lt_of_le_of_ne (EHFExchange.alpha_mono G Finset.sdiff_subset) nans
  exact (safe_in G ehf S ⟨x, xS⟩ ⟨r, rS⟩ edge).2 lt

/-- paper.tex 1699-1701. -/
theorem step_preserves (ehf : EvenHoleFree G) {S S' : Finset V} (step : Step G S S') :
    alpha G S' = alpha G S := by
  cases step with
  | deleteFirst pair order yes => exact delete_first G ehf pair order yes
  | deleteSecond pair order no => exact delete_second G ehf pair order no

/-- paper.tex 1704-1705 and Proposition 4.13 (b). -/
theorem loop_spec (ehf : EvenHoleFree G) {k : ℕ} {S I : Finset V} (run : MainLoop G k S I) :
    Relation.ReflTransGen (Step G) S I ∧ I ⊆ S ∧ Independent G I ∧ I.card = alpha G S ∧
      k ≤ S.card - 1 := by
  induction run with
  | stop S noEdge =>
    refine ⟨Relation.ReflTransGen.refl, Finset.Subset.refl S, noEdge, ?_, Nat.zero_le _⟩
    exact Nat.le_antisymm (card_le_alpha G (Finset.Subset.refl S) noEdge)
      (alpha_le G (fun _ sub _ => Finset.card_le_card sub))
  | @deleteFirst k S I x r ord pair order yes rest ih =>
    obtain ⟨chain, sub, stable, opt, count⟩ := ih
    have keep := delete_first G ehf pair order yes
    have two : 1 < S.card :=
      Finset.one_lt_card.mpr ⟨x, pair.1, r, pair.2.1, G.ne_of_adj pair.2.2.1⟩
    have cnt := Finset.card_erase_add_one pair.1
    exact ⟨Relation.ReflTransGen.head (Step.deleteFirst pair order yes) chain,
      sub.trans (Finset.erase_subset _ _), stable, opt.trans keep, by omega⟩
  | @deleteSecond k S I x r ord pair order no rest ih =>
    obtain ⟨chain, sub, stable, opt, count⟩ := ih
    have keep := delete_second G ehf pair order no
    have two : 1 < S.card :=
      Finset.one_lt_card.mpr ⟨x, pair.1, r, pair.2.1, G.ne_of_adj pair.2.2.1⟩
    have cnt := Finset.card_erase_add_one pair.2.1
    exact ⟨Relation.ReflTransGen.head (Step.deleteSecond pair order no) chain,
      sub.trans (Finset.erase_subset _ _), stable, opt.trans keep, by omega⟩

/-- paper.tex 838-840: if `G[S]` has an edge, the chosen pair exists. -/
theorem exists_chosen {S : Finset V} (edge : ∃ x ∈ S, ∃ r ∈ S, G.Adj x r) :
    ∃ x r, IsChosenPair G S x r := by
  obtain ⟨x0, hx0, r0, hr0, adj0⟩ := edge
  have ne : ((S ×ˢ S).filter (fun q : V × V => G.Adj q.1 q.2)).Nonempty :=
    ⟨(x0, r0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx0, hr0⟩, adj0⟩⟩
  obtain ⟨q, hq, least⟩ := Finset.exists_min_image _
    (fun q : V × V => toLex ((unionIn G S q.1 q.2).card, toLex (q.1, q.2))) ne
  obtain ⟨hqS, hqA⟩ := Finset.mem_filter.mp hq
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqS
  refine ⟨q.1, q.2, h1, h2, hqA, ?_⟩
  intro a ha b hb ab
  have hle := least (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ab⟩)
  rcases Prod.Lex.toLex_le_toLex.mp hle with h | ⟨h, rest⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, Prod.Lex.toLex_le_toLex.mp rest⟩

/-- paper.tex 838-840: the chosen pair is unique. -/
theorem chosen_unique {S : Finset V} {x r x' r' : V} (p : IsChosenPair G S x r)
    (p' : IsChosenPair G S x' r') : x = x' ∧ r = r' := by
  obtain ⟨xS, rS, edge, least⟩ := p
  obtain ⟨xS', rS', edge', least'⟩ := p'
  have h1 := least x' xS' r' rS' edge'
  have h2 := least' x xS r rS edge
  rcases h1 with a | ⟨a, b⟩
  · rcases h2 with c | ⟨c, _⟩ <;> omega
  · rcases h2 with c | ⟨c, d⟩
    · omega
    · rcases b with b | ⟨b1, b2⟩
      · rcases d with d | ⟨d1, _⟩
        · exact absurd d (not_lt_of_gt b)
        · exact absurd d1.symm (ne_of_lt b)
      · rcases d with d | ⟨_, d2⟩
        · exact absurd b1.symm (ne_of_lt d)
        · exact ⟨b1, le_antisymm b2 d2⟩

end Loop

/-! ## Existence of a run (uses the hub-free chain as hypotheses) -/

section Existence

/-- Lemmas 4.2 and 4.5 for the current graph: the chosen set induces a hub-free graph. -/
theorem chosen_hubFree_aux (hNoHub : Statement.noHubSubset) {V : Type} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (ehf : EvenHoleFree G)
    {S : Finset V} (x r : (↑S : Set V)) (pair : IsChosenPair G S x.val r.val) :
    HubFree G (unionIn G S x.val r.val) := by
  obtain ⟨_, _, edge, least⟩ := pair
  have ehf' := evenHoleFree_induce G ehf (↑S : Set V)
  have cx : (touched (G.induce (↑S : Set V)) x r).card = (unionIn G S x.val r.val).card := by
    rw [← touched_image G x r, Finset.card_image_of_injective _ Subtype.val_injective]
  have minimal : ¬ Smaller (G.induce (↑S : Set V)) (touched (G.induce (↑S : Set V)) x r) := by
    rintro ⟨a, b, ab, strict⟩
    have lt := Finset.card_lt_card strict
    have ca : (touched (G.induce (↑S : Set V)) a b).card =
        (unionIn G S a.val b.val).card := by
      rw [← touched_image G a b, Finset.card_image_of_injective _ Subtype.val_injective]
    rcases least a.val a.property b.val b.property ab with h | ⟨h, _⟩ <;> omega
  have cover := minimal_cover (G.induce (↑S : Set V)) ehf' edge minimal
  apply hNoHub G ehf
    ((host (G.induce (↑S : Set V)) x (touched (G.induce (↑S : Set V)) x r)).image Subtype.val)
    (unionIn G S x.val r.val)
  · intro u hu
    obtain ⟨h, hit⟩ := hit_of_unionIn G x r hu
    exact Finset.mem_image.mpr ⟨⟨u, h⟩,
      Finset.mem_insert_of_mem (Finset.mem_union_left _ ((mem_touched _).mpr hit)), rfl⟩
  · intro u hu
    obtain ⟨h, hit⟩ := hit_of_unionIn G x r hu
    have c := covered_image G (S := S) (y := ⟨u, h⟩)
      (J := host (G.induce (↑S : Set V)) x (touched (G.induce (↑S : Set V)) x r))
      (by convert cover ⟨u, h⟩ ((mem_touched _).mpr hit))
    exact (covered_equiv G _ u).mpr (by convert c)

theorem chosen_hubFree (hNoHub : Statement.noHubSubset) {V : Type} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (ehf : EvenHoleFree G)
    {S : Finset V} {x r : V} (pair : IsChosenPair G S x r) :
    HubFree G (unionIn G S x r) :=
  chosen_hubFree_aux hNoHub G ehf ⟨x, pair.1⟩ ⟨r, pair.2.1⟩ pair

/-- In a graph with an edge a round of the main loop is possible. -/
theorem step_exists (hNoHub : Statement.noHubSubset) (hOrder : Statement.order) {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ehf : EvenHoleFree G) {S : Finset V} (edge : ∃ x ∈ S, ∃ r ∈ S, G.Adj x r) :
    ∃ x r ord, IsChosenPair G S x r ∧ ProcedureOrder G (unionIn G S x r) ord := by
  obtain ⟨x, r, pair⟩ := exists_chosen G edge
  have hub := chosen_hubFree hNoHub G ehf pair
  obtain ⟨ord, order⟩ := (hOrder G ehf (unionIn G S x r) hub).1
  exact ⟨x, r, ord, pair, order⟩

/-- The main loop has a run from every vertex set. -/
theorem loop_exists (hNoHub : Statement.noHubSubset) (hOrder : Statement.order) {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ehf : EvenHoleFree G) (S : Finset V) : ∃ k I, MainLoop G k S I := by
  refine Finset.strongInductionOn (p := fun T => ∃ k I, MainLoop G k T I) S ?_
  intro T ih
  by_cases edge : ∃ x ∈ T, ∃ r ∈ T, G.Adj x r
  · obtain ⟨x, r, ord, pair, order⟩ := step_exists hNoHub hOrder G ehf edge
    by_cases ans : tableAnswer G (unionIn G T x r) ord (unionIn G T x r ∩ nbhd G r)
    · obtain ⟨k, I, rest⟩ := ih _ (Finset.erase_ssubset pair.1)
      exact ⟨k + 1, I, MainLoop.deleteFirst pair order ans rest⟩
    · obtain ⟨k, I, rest⟩ := ih _ (Finset.erase_ssubset pair.2.1)
      exact ⟨k + 1, I, MainLoop.deleteSecond pair order ans rest⟩
  · refine ⟨0, T, MainLoop.stop T ?_⟩
    intro x hx r hr adj
    exact edge ⟨x, hx, r, hr, adj⟩

end Existence

end Alg

/-! ## The statements -/

/-- Lemma 4.1, paper.tex 1110-1116. -/
theorem safe_holds : Statement.safe := by
  intro V _ _ G _ ehf x r edge
  exact Alg.safe_whole G ehf x r edge

/-- Eq. (6), paper.tex 1131-1137. -/
theorem cancel_holds : Statement.cancel := by
  intro V _ _ G _ x r edge
  obtain ⟨h0, h1⟩ := Alg.cancel_parts G edge
  exact ⟨h0, h1, cancellation G edge (touched_domain G x r)⟩

/-- Eq. (7), paper.tex 1150-1154. -/
theorem exchange_holds : Statement.exchange := by
  intro V _ _ G _ ehf x r T sub stable hr
  have feas : Feasible G x (insert r (T.erase r)) := by
    rw [Finset.insert_erase hr]
    exact ⟨sub, stable⟩
  have h := completion_increment_le G x (noEvenHoleThrough_of_evenHoleFree G ehf x)
    (Finset.empty_subset (T.erase r)) (Finset.notMem_erase r T) feas
  rw [Finset.insert_erase hr, show insert r (∅ : Finset V) = {r} from rfl] at h
  omega

/-- paper.tex 1103. -/
theorem replaceEndpoint_holds : Statement.replaceEndpoint := by
  intro V _ _ G _ x r edge sub I stable hx
  exact Alg.replace_endpoint G x r edge sub I stable hx

/-- Remark 3.2, paper.tex 1044. -/
theorem avoidIff_holds : Statement.avoidIff := by
  intro V _ _ G _ U A
  exact Alg.avoid_iff G U A

/-- paper.tex 853. -/
theorem emptyUnion_holds : Statement.emptyUnion := by
  intro V _ _ G _ A
  rw [Alg.avoid_iff G, Finset.empty_sdiff]

/-- paper.tex 1224-1225. -/
theorem coveredEquiv_holds : Statement.coveredEquiv := by
  intro V _ _ G _ J v
  exact Alg.covered_equiv G J v

/-- Lemma 4.2, paper.tex 1235-1237. -/
theorem host_holds : Statement.host := by
  intro V _ _ G _ ehf x r edge minimal y hy
  exact (Alg.covered_equiv G _ y).mpr (minimal_cover G ehf edge minimal.2 y hy)

/-- paper.tex 1082-1084. -/
theorem leafTable_holds : Statement.leafTable := by
  intro V _ _ G _ U ord ordering v hv leaf
  have hv' : v ∈ ord := List.mem_toFinset.mp (by rw [ordering.2]; exact hv)
  have single : subtreeSet G ord v = {v} := by
    have cov := Alg.children_cover G ordering.1 v
    rw [leaf, Finset.biUnion_empty] at cov
    ext z
    rw [Finset.mem_singleton]
    constructor
    · intro hz
      by_contra ne
      have hmem : z ∈ (subtreeSet G ord v).erase v := Finset.mem_erase.mpr ⟨ne, hz⟩
      rw [cov] at hmem
      exact Finset.notMem_empty z hmem
    · intro e
      rw [e]
      exact Alg.self_mem_subtree G hv'
  have one := Alg.alpha_singleton G v
  have maxI : ∀ I, IsMaximumIndependent G {v} I ↔ I = {v} := by
    intro I
    constructor
    · rintro ⟨sub, _, hc⟩
      rcases Finset.subset_singleton_iff.mp sub with e | e
      · rw [e, Finset.card_empty, one] at hc
        exact absurd hc (by decide)
      · exact e
    · intro e
      rw [e]
      exact ⟨Finset.Subset.refl _, fun a ha b hb ab => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at ab
        exact G.loopless.irrefl v ab, by rw [Finset.card_singleton, one]⟩
  refine ⟨single, fun P A => ⟨?_, ?_⟩⟩
  · intro vP
    have emp : subtreeSet G ord v \ P = ∅ := by
      rw [single]
      exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr vP)
    unfold tableValue
    rw [emp]
    exact ⟨Alg.alpha_empty_aux G, ∅,
      ⟨Finset.Subset.refl _, independent_empty G,
        by rw [Finset.card_empty, Alg.alpha_empty_aux G]⟩,
      Finset.disjoint_empty_left _⟩
  · intro vP
    have full : subtreeSet G ord v \ P = {v} := by
      rw [single]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · intro e
        exact ⟨e, by rw [e]; exact vP⟩
    unfold tableValue
    rw [full]
    refine ⟨one, maxI, ?_⟩
    constructor
    · rintro ⟨I, hI, dis⟩
      rw [(maxI I).mp hI] at dis
      exact Finset.disjoint_singleton_left.mp dis
    · intro vA
      exact ⟨{v}, (maxI {v}).mpr rfl, Finset.disjoint_singleton_left.mpr vA⟩

/-- Lemma 4.11, paper.tex 1599-1601. -/
theorem projectionLemma_holds : Statement.projectionLemma := by
  intro V _ _ G _ U ord ordering v hv P
  have hv' : v ∈ ord := List.mem_toFinset.mp (by rw [ordering.2]; exact hv)
  exact ⟨fun h => (Alg.obtained_sound G ordering.1 ordering.2 h).2,
    fun h => Alg.obtained_complete G ordering.1 ordering.2 hv' h⟩

/-- Lemma 4.12, paper.tex 1624-1634. -/
theorem score_holds : Statement.score := by
  intro V _ _ G _ U ord A ordering v hv P hP
  have hv' : v ∈ ord := List.mem_toFinset.mp (by rw [ordering.2]; exact hv)
  exact ⟨Alg.score_value G ordering.1 ordering.2 hv' P,
    Alg.score_flag G ordering.1 ordering.2 hv' hP A⟩

/-- paper.tex 1653. -/
theorem rootFamily_holds : Statement.rootFamily := by
  intro V _ _ G _ U ord ordering v hv
  constructor
  · rw [Alg.root_subtree G ordering.2 hv]
    exact region_piece G ((Alg.mem_roots G).mp hv).1
  · ext P
    rw [Finset.mem_singleton]
    exact Alg.root_forbidden G ordering.2 hv P

/-- Eq. (9), paper.tex 1659-1665. -/
theorem result_holds : Statement.result := by
  intro V _ _ G _ U ord A ordering
  exact Alg.result_core G ordering.1 ordering.2 A

/-- paper.tex 1696. -/
theorem tablesCorrect_holds : Statement.tablesCorrect := by
  intro V _ _ G _ U ord A ordering
  have nd := ordering.1
  have ordU := ordering.2
  refine ⟨?_, Alg.tables_answer G nd ordU A⟩
  intro v hv P
  have hv' : v ∈ ord := List.mem_toFinset.mp (by rw [ordU]; exact hv)
  have stored : ∀ e, storedEntry G U ord A v P = some e →
      Obtained G U ord v P ∧ e = computedTables G U ord A v P := by
    intro e he
    unfold storedEntry at he
    split at he
    · rename_i h
      exact ⟨h, (Option.some.inj he).symm⟩
    · cases he
  constructor
  · constructor
    · intro hs
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
      exact (Alg.obtained_sound G nd ordU (stored e he).1).2
    · intro hP
      have ob := Alg.obtained_complete G nd ordU hv' hP
      unfold storedEntry
      rw [if_pos ob]
      rfl
  · intro e he
    obtain ⟨ob, eq⟩ := stored e he
    rw [eq]
    exact Alg.computed_spec G nd ordU A hv' (Alg.obtained_sound G nd ordU ob).2

/-- paper.tex 1699-1701. -/
theorem stepPreserves_holds : Statement.stepPreserves := by
  intro V _ _ G _ ehf S S' step
  exact Alg.step_preserves G ehf step

/-- paper.tex 1685. -/
theorem loopInvariant_holds : Statement.loopInvariant := by
  intro V _ _ G _ ehf S reach
  induction reach with
  | refl => rfl
  | tail _ step ih => exact (Alg.step_preserves G ehf step).trans ih

/-- paper.tex 1704-1705. -/
theorem loopPostcondition_holds : Statement.loopPostcondition := by
  intro V _ _ G _ ehf S I k run
  obtain ⟨chain, sub, stable, opt, _⟩ := Alg.loop_spec G ehf run
  exact ⟨chain, stable, sub, opt⟩

/-- paper.tex 451 and 838-840. -/
theorem chosenPairExists_holds : Statement.chosenPairExists := by
  intro V _ _ G _ S edge
  exact ⟨Alg.exists_chosen G edge, fun x r x' r' p p' => Alg.chosen_unique G p p'⟩

/-- paper.tex 344-346 and 1704, from Lemma 4.5 and Theorem 4.10. -/
theorem stepProgress_of (hNoHub : Statement.noHubSubset) (hOrder : Statement.order) :
    Statement.stepProgress := by
  intro V _ _ G _ ehf S
  constructor
  · intro edge
    obtain ⟨x, r, ord, pair, order⟩ := Alg.step_exists hNoHub hOrder G ehf edge
    by_cases ans : tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r)
    · exact ⟨_, Step.deleteFirst pair order ans⟩
    · exact ⟨_, Step.deleteSecond pair order ans⟩
  · intro S' step
    cases step with
    | @deleteFirst x r ord pair order yes =>
      exact ⟨x, pair.1, rfl, r, pair.2.1, pair.2.2.1⟩
    | @deleteSecond x r ord pair order no =>
      exact ⟨r, pair.2.1, rfl, x, pair.1, pair.2.2.1.symm⟩

/-- Proposition 4.13, paper.tex 1674-1680, from Lemma 4.5 and Theorem 4.10. -/
theorem correct_of (hNoHub : Statement.noHubSubset) (hOrder : Statement.order) :
    Statement.correct := by
  intro V _ _ G _ ehf
  constructor
  · exact Alg.loop_exists hNoHub hOrder G ehf Finset.univ
  · intro k I run
    obtain ⟨_, sub, stable, opt, count⟩ := Alg.loop_spec G ehf run
    refine ⟨⟨sub, stable, opt⟩, fun _ => ?_⟩
    rw [Finset.card_univ] at count
    exact count

/-- Theorem 1.1, paper.tex 277-280, functional part, from Lemma 4.5 and Theorem 4.10. -/
theorem mainTheorem_of (hNoHub : Statement.noHubSubset) (hOrder : Statement.order) :
    Statement.mainTheorem := by
  intro V _ _ G _ ehf
  obtain ⟨ex, all⟩ := correct_of hNoHub hOrder G ehf
  exact ⟨ex, fun k I run => (all k I run).1⟩

/-- paper.tex 853 and 1665: the round with an empty union. -/
theorem emptyUnionStep_holds : Statement.emptyUnionStep := by
  intro V _ _ G _
  have ans : ∀ (U : Finset V) (ord : List V) (A : Finset V), U = ∅ →
      tableAnswer G U ord A := by
    intro U ord A hU v hv
    have hmem := ((Alg.mem_roots G).mp hv).1
    rw [hU] at hmem
    exact absurd hmem (Finset.notMem_empty v)
  have run0 : ProcedureOrder G ∅ [] := by
    unfold ProcedureOrder
    rw [EHFStack.scanPieces_empty G]
    exact OrderRun.done
  refine ⟨?_, Alg.alpha_empty_aux G, run0, ?_, ?_⟩
  · intro I
    constructor
    · rintro ⟨sub, _, _⟩
      exact Finset.subset_empty.mp sub
    · intro e
      rw [e]
      exact ⟨Finset.Subset.refl _, independent_empty G,
        by rw [Finset.card_empty, Alg.alpha_empty_aux G]⟩
  · intro ord A run
    obtain ⟨_, ordU⟩ := Alg.procedure_ordering G run
    refine ⟨(List.toFinset_eq_empty_iff ord).mp ordU, ?_, ans ∅ ord A rfl⟩
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    exact Finset.notMem_empty v ((Alg.mem_roots G).mp hv).1
  · intro S x r pair hU
    have order : ProcedureOrder G (unionIn G S x r) [] := by
      rw [hU]
      exact run0
    refine ⟨Step.deleteFirst pair order (ans _ _ _ hU), ?_⟩
    intro S' step
    cases step with
    | @deleteFirst x' r' ord' pair' order' yes' =>
      rw [(Alg.chosen_unique G pair pair').1]
    | @deleteSecond x' r' ord' pair' order' no' =>
      obtain ⟨ex, er⟩ := Alg.chosen_unique G pair pair'
      exact absurd (ans _ _ _ (by rw [← ex, ← er]; exact hU)) no'

end EHFPaper
