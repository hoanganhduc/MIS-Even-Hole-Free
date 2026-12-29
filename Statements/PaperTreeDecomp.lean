import Statements.PaperDefs

/-!
# Tree-decomposition facts cited by the paper

Lemma 2.1 (a), (b), (c) of `paper.tex` (788-801) and the facts of Section 6.3.3 (3407-3441):
pasting along a clique cutset, the tree decomposition into atoms with clique adhesions, the
clique formed by the neighbors in a bag of a component outside it, and the tree decomposition
of a chordal graph into cliques. All of them are proved here.

A tree decomposition is `EHFPaper.TreeDecomposition G J ι` (finite tree on `ι`, graph `G[J]`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## Walks and the two sides of a tree edge -/

section Trees

variable {ι : Type*}

/-- A property closed under adjacency passes along a walk. -/
theorem walk_closed {α : Type*} {H : SimpleGraph α} {P : α → Prop}
    (step : ∀ x y, P x → H.Adj x y → P y) {a b : α} (w : H.Walk a b) : P a → P b := by
  induction w with
  | nil => exact id
  | cons edge _ ih => exact fun start => ih (step _ _ start edge)

/-- A property closed under adjacency passes to every reachable vertex. -/
theorem reachable_closed {α : Type*} {H : SimpleGraph α} {P : α → Prop} {a b : α}
    (h : H.Reachable a b) (start : P a) (step : ∀ x y, P x → H.Adj x y → P y) : P b :=
  h.elim fun w => walk_closed step w start

/-- In an acyclic graph the ends of an edge are separated by deleting it. -/
theorem tree_bridge {T : SimpleGraph ι} (acyclic : T.IsAcyclic) {a b : ι} (adj : T.Adj a b) :
    ¬ (T.deleteEdges {s(a, b)}).Reachable a b :=
  SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp acyclic adj)

/-- `Side T s t a`: the node `a` lies in the part of `T - st` that contains `t`. -/
def Side (T : SimpleGraph ι) (s t a : ι) : Prop :=
  (T.deleteEdges {s(s, t)}).Reachable t a

theorem side_self (T : SimpleGraph ι) (s t : ι) : Side T s t t :=
  SimpleGraph.Reachable.refl t

theorem side_step {T : SimpleGraph ι} {s t a b : ι} (ha : Side T s t a) (adj : T.Adj a b)
    (ne : s(a, b) ≠ s(s, t)) : Side T s t b := by
  unfold Side at ha ⊢
  have edge : (T.deleteEdges {s(s, t)}).Adj a b :=
    SimpleGraph.deleteEdges_adj.mpr ⟨adj, fun h => ne (Set.mem_singleton_iff.mp h)⟩
  exact SimpleGraph.Reachable.trans ha (SimpleGraph.Adj.reachable edge)

/-- A tree edge leaves a side only through the deleted edge. -/
theorem side_cases {T : SimpleGraph ι} {s t a b : ι} (ha : Side T s t a) (adj : T.Adj a b) :
    Side T s t b ∨ (a = s ∧ b = t) ∨ (a = t ∧ b = s) := by
  by_cases e : s(a, b) = s(s, t)
  · exact Or.inr (Sym2.eq_iff.mp e)
  · exact Or.inl (side_step ha adj e)

theorem side_not_base {T : SimpleGraph ι} (acyclic : T.IsAcyclic) {s t : ι} (adj : T.Adj s t) :
    ¬ Side T s t s := by
  intro h
  unfold Side at h
  exact tree_bridge acyclic adj (SimpleGraph.Reachable.symm h)

/-- The two sides of a tree edge are disjoint. -/
theorem side_opposite {T : SimpleGraph ι} (acyclic : T.IsAcyclic) {s t c : ι} (adj : T.Adj s t)
    (h₁ : Side T s t c) (h₂ : Side T t s c) : False := by
  have e : (s(t, s) : Sym2 ι) = s(s, t) := Sym2.eq_swap
  unfold Side at h₁ h₂
  rw [e] at h₂
  exact tree_bridge acyclic adj
    (SimpleGraph.Reachable.trans h₂ (SimpleGraph.Reachable.symm h₁))

/-- In a preconnected graph, every node other than `s` lies beyond some neighbor of `s`. In a
tree this neighbor is unique; only its existence is proved here. -/
theorem star_cover {T : SimpleGraph ι} (conn : T.Preconnected) (s c : ι) :
    c = s ∨ ∃ t, T.Adj s t ∧ Side T s t c := by
  have walk : T.Reachable s c := conn s c
  refine reachable_closed (P := fun c => c = s ∨ ∃ t, T.Adj s t ∧ Side T s t c) walk
    (Or.inl rfl) ?_
  intro x y px adj
  have px' : x = s ∨ ∃ t, T.Adj s t ∧ Side T s t x := px
  show y = s ∨ ∃ t, T.Adj s t ∧ Side T s t y
  rcases px' with xs | ⟨t, st, side⟩
  · rw [xs] at adj
    exact Or.inr ⟨y, adj, side_self T s y⟩
  · rcases side_cases side adj with next | ⟨_, yt⟩ | ⟨_, ys⟩
    · exact Or.inr ⟨t, st, next⟩
    · refine Or.inr ⟨t, st, ?_⟩
      rw [yt]
      exact side_self T s t
    · exact Or.inl ys

/-- Moving one step away from `s`, the side beyond the next edge is contained in the side
beyond the previous one. -/
theorem side_shrink {T : SimpleGraph ι} (acyclic : T.IsAcyclic) {s t u : ι} (st : T.Adj s t)
    (tu : T.Adj t u) (ne : u ≠ s) {a : ι} (h : Side T t u a) : Side T s t a := by
  have start : Side T s t u := by
    refine side_step (side_self T s t) tu ?_
    intro e
    rcases Sym2.eq_iff.mp e with ⟨ts, _⟩ | ⟨_, us⟩
    · exact st.ne ts.symm
    · exact ne us
  have walk : (T.deleteEdges {s(t, u)}).Reachable u a := h
  have both : Side T s t a ∧ Side T t u a := by
    refine reachable_closed (P := fun c => Side T s t c ∧ Side T t u c) walk
      ⟨start, side_self T t u⟩ ?_
    intro x y px adj
    have p₁ : Side T s t x := px.1
    have p₂ : Side T t u x := px.2
    show Side T s t y ∧ Side T t u y
    have adjT : T.Adj x y := (SimpleGraph.deleteEdges_adj.mp adj).1
    have second : Side T t u y := by
      unfold Side at p₂ ⊢
      exact SimpleGraph.Reachable.trans p₂ (SimpleGraph.Adj.reachable adj)
    rcases side_cases p₁ adjT with next | ⟨xs, _⟩ | ⟨xt, _⟩
    · exact ⟨next, second⟩
    · rw [xs] at p₁
      exact absurd p₁ (side_not_base acyclic st)
    · rw [xt] at p₂
      exact absurd p₂ (side_not_base acyclic tu)
  exact both.1

/-- The nodes beyond the edge `s t`, as a finite set. -/
def sideSet [Fintype ι] (T : SimpleGraph ι) (s t : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun a => Side T s t a

theorem mem_sideSet [Fintype ι] {T : SimpleGraph ι} {s t a : ι} :
    a ∈ sideSet T s t ↔ Side T s t a := by
  classical
  simp [sideSet]

/-- A set of nodes with a root from which all its nodes are reachable inside it is connected. -/
theorem induce_connected_of {α : Type*} (T : SimpleGraph α) (S : Set α) (r : α) (hr : r ∈ S)
    (h : ∀ c (hc : c ∈ S), (T.induce S).Reachable ⟨r, hr⟩ ⟨c, hc⟩) :
    (T.induce S).Connected := by
  haveI : Nonempty S := ⟨⟨r, hr⟩⟩
  exact ⟨fun x y =>
    SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (h x.1 x.2)) (h y.1 y.2)⟩

theorem induce_reachable_of_adj {α : Type*} (T : SimpleGraph α) (S : Set α) (a b : α)
    (ha : a ∈ S) (hb : b ∈ S) (adj : T.Adj a b) : (T.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  SimpleGraph.Adj.reachable (show (T.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ from adj)

/-- Reachability inside a node set is preserved by a map of graphs that respects the sets. -/
theorem reachable_induce_map {α β : Type*} {T : SimpleGraph α} {S : Set α} {a b : α}
    {ha : a ∈ S} {hb : b ∈ S} (h : (T.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (T' : SimpleGraph β) (S' : Set β) (f : α → β)
    (hom : ∀ x y, T.Adj x y → T'.Adj (f x) (f y)) (sub : ∀ x, x ∈ S → f x ∈ S') :
    (T'.induce S').Reachable ⟨f a, sub a ha⟩ ⟨f b, sub b hb⟩ := by
  refine reachable_closed
    (P := fun x : ↥S => (T'.induce S').Reachable ⟨f a, sub a ha⟩ ⟨f x.1, sub x.1 x.2⟩) h
    (SimpleGraph.Reachable.refl _) ?_
  intro x y px adj
  have px' : (T'.induce S').Reachable ⟨f a, sub a ha⟩ ⟨f x.1, sub x.1 x.2⟩ := px
  have adjT : T.Adj x.1 y.1 := adj
  exact SimpleGraph.Reachable.trans px'
    (induce_reachable_of_adj T' S' (f x.1) (f y.1) (sub x.1 x.2) (sub y.1 y.2)
      (hom x.1 y.1 adjT))

end Trees

/-! ## Lemma 2.1 -/

section Facts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J : Finset V} {ι : Type*}

/-- A vertex in a bag beyond the edge `s t` and in a bag not beyond it lies in both end bags. -/
theorem bag_cross (D : TreeDecomposition G J ι) {s t a b : ι} {v : V} (hv : v ∈ J)
    (va : v ∈ D.bag a) (vb : v ∈ D.bag b) (ha : Side D.tree s t a)
    (hb : ¬ Side D.tree s t b) : v ∈ D.bag s ∧ v ∈ D.bag t := by
  by_contra none
  apply hb
  have walk : (D.tree.induce {c | v ∈ D.bag c}).Reachable ⟨a, va⟩ ⟨b, vb⟩ :=
    (D.vertex v hv).preconnected ⟨a, va⟩ ⟨b, vb⟩
  refine reachable_closed
    (P := fun c : ↥({c | v ∈ D.bag c} : Set ι) => Side D.tree s t c.1) walk ha ?_
  intro x y px adj
  have px' : Side D.tree s t x.1 := px
  have adjT : D.tree.Adj x.1 y.1 := adj
  have hx : v ∈ D.bag x.1 := x.2
  have hy : v ∈ D.bag y.1 := y.2
  show Side D.tree s t y.1
  rcases side_cases px' adjT with next | ⟨xs, yt⟩ | ⟨xt, ys⟩
  · exact next
  · rw [xs] at hx
    rw [yt] at hy
    exact absurd ⟨hx, hy⟩ none
  · rw [xt] at hx
    rw [ys] at hy
    exact absurd ⟨hy, hx⟩ none

/-- The vertices that lie in a bag beyond the edge `s t`. -/
def sideUnion (D : TreeDecomposition G J ι) (s t : ι) : Finset V := by
  classical
  exact Finset.univ.filter fun z => ∃ c, Side D.tree s t c ∧ z ∈ D.bag c

theorem mem_sideUnion {D : TreeDecomposition G J ι} {s t : ι} {z : V} :
    z ∈ sideUnion D s t ↔ ∃ c, Side D.tree s t c ∧ z ∈ D.bag c := by
  classical
  simp [sideUnion]

/-- Separation, Diestel Lemma 12.3.1: a connected set meeting a bag beyond the edge `s t` and a
bag not beyond it meets both end bags in a common vertex. -/
theorem side_separates (D : TreeDecomposition G J ι) {s t a b : ι} (ha : Side D.tree s t a)
    (hb : ¬ Side D.tree s t b) {X : Finset V} (sub : X ⊆ J) (conn : Joined G X)
    (xa : ∃ x ∈ X, x ∈ D.bag a) (xb : ∃ y ∈ X, y ∈ D.bag b) :
    ∃ z ∈ X, z ∈ D.bag s ∧ z ∈ D.bag t := by
  obtain ⟨x, hx, xInA⟩ := xa
  obtain ⟨y, hy, yInB⟩ := xb
  by_cases yu : y ∈ sideUnion D s t
  · obtain ⟨c, sc, yc⟩ := (mem_sideUnion (D := D)).mp yu
    exact ⟨y, hy, bag_cross D (sub hy) yc yInB sc hb⟩
  · have xu : x ∈ sideUnion D s t := (mem_sideUnion (D := D)).mpr ⟨a, ha, xInA⟩
    obtain ⟨u, hu, uU, w, hw, wU, adj⟩ :=
      joined_exit G (D := sideUnion D s t) conn ⟨x, hx, xu⟩ ⟨y, hy, yu⟩
    obtain ⟨c, sc, uc⟩ := (mem_sideUnion (D := D)).mp uU
    obtain ⟨d, ud, wd⟩ := D.edge u (sub hu) w (sub hw) adj
    have nd : ¬ Side D.tree s t d :=
      fun sd => wU ((mem_sideUnion (D := D)).mpr ⟨d, sd, wd⟩)
    exact ⟨u, hu, bag_cross D (sub hu) uc ud sc nd⟩

/-- Lemma 2.1(a) in the form of the paper. -/
theorem td_separation (D : TreeDecomposition G J ι) {s t a b : ι} (adj : D.tree.Adj s t)
    (ha : (D.tree.deleteEdges {s(s, t)}).Reachable s a)
    (hb : (D.tree.deleteEdges {s(s, t)}).Reachable t b)
    {X : Finset V} (sub : X ⊆ J) (conn : Joined G X)
    (xa : ∃ x ∈ X, x ∈ D.bag a) (xb : ∃ y ∈ X, y ∈ D.bag b) :
    ∃ z ∈ X, z ∈ TreeDecomposition.adhesion G D s t := by
  have na : ¬ Side D.tree s t a := by
    intro h
    unfold Side at h
    exact tree_bridge D.isTree.isAcyclic adj
      (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm h))
  have sb : Side D.tree s t b := hb
  obtain ⟨z, hz, zs, zt⟩ := side_separates D sb na sub conn xb xa
  refine ⟨z, hz, ?_⟩
  show z ∈ D.bag s ∩ D.bag t
  exact Finset.mem_inter.mpr ⟨zs, zt⟩

/-- Two members of a bramble meet a common bag. -/
theorem touch_node (D : TreeDecomposition G J ι) {F : Finset V → Prop} (br : Bramble G J F)
    {X Y : Finset V} (fx : F X) (fy : F Y) :
    ∃ c, (∃ z ∈ X, z ∈ D.bag c) ∧ (∃ z ∈ Y, z ∈ D.bag c) := by
  by_cases dis : Disjoint X Y
  · have touch : ¬ Anticomplete G X Y := br.2 X fx Y fy dis
    have edge : ∃ a ∈ X, ∃ b ∈ Y, G.Adj a b := by
      by_contra none
      exact touch fun a ha b hb adj => none ⟨a, ha, b, hb, adj⟩
    obtain ⟨a, ha, b, hb, adj⟩ := edge
    obtain ⟨c, ac, bc⟩ := D.edge a ((br.1 X fx).1 ha) b ((br.1 Y fy).1 hb) adj
    exact ⟨c, ⟨a, ha, ac⟩, ⟨b, hb, bc⟩⟩
  · obtain ⟨v, vx, vy⟩ := Finset.not_disjoint_iff.mp dis
    obtain ⟨⟨c, vc⟩⟩ := (D.vertex v ((br.1 X fx).1 vx)).nonempty
    have vc' : v ∈ D.bag c := vc
    exact ⟨c, ⟨v, vx, vc'⟩, ⟨v, vy, vc'⟩⟩

/-- A connected set that misses the bag of `s` meets only bags beyond one edge at `s`. -/
theorem member_side (D : TreeDecomposition G J ι) {X : Finset V} (sub : X ⊆ J)
    (conn : Joined G X) {s : ι} (miss : ∀ z ∈ X, z ∉ D.bag s) :
    ∃ t, D.tree.Adj s t ∧ ∀ c, (∃ z ∈ X, z ∈ D.bag c) → Side D.tree s t c := by
  obtain ⟨x, hx⟩ := conn.1
  obtain ⟨⟨c₀, xc⟩⟩ := (D.vertex x (sub hx)).nonempty
  have xc' : x ∈ D.bag c₀ := xc
  rcases star_cover D.isTree.connected.preconnected s c₀ with eq | ⟨t, st, side⟩
  · rw [eq] at xc'
    exact absurd xc' (miss x hx)
  · refine ⟨t, st, fun c meets => ?_⟩
    by_contra off
    obtain ⟨z, hz, zs, _⟩ := side_separates D side off sub conn ⟨x, hx, xc'⟩ meets
    exact miss z hz zs

/-- The descent of the bramble argument: a member confined beyond the edge `s t` forces a
hitting bag, by induction on the number of nodes beyond that edge. -/
theorem bramble_descend [Fintype ι] (D : TreeDecomposition G J ι) {F : Finset V → Prop}
    (br : Bramble G J F) :
    ∀ n : ℕ, ∀ s t : ι, D.tree.Adj s t → (sideSet D.tree s t).card ≤ n →
      (∃ X, F X ∧ ∀ c, (∃ z ∈ X, z ∈ D.bag c) → Side D.tree s t c) →
      ∃ r, Hits F (D.bag r) := by
  intro n
  induction n with
  | zero =>
    intro s t _ small _
    have pos : 0 < (sideSet D.tree s t).card :=
      Finset.card_pos.mpr ⟨t, mem_sideSet.mpr (side_self D.tree s t)⟩
    omega
  | succ n ih =>
    rintro s t st small ⟨X, fx, sideX⟩
    by_cases hit : Hits F (D.bag t)
    · exact ⟨t, hit⟩
    obtain ⟨Y, fy, missY⟩ : ∃ Y, F Y ∧ ∀ z ∈ Y, z ∉ D.bag t := by
      by_contra none
      apply hit
      intro Y fy
      by_contra miss
      exact none ⟨Y, fy, fun z hz zb => miss ⟨z, hz, zb⟩⟩
    obtain ⟨u, tu, sideY⟩ := member_side D (br.1 Y fy).1 (br.1 Y fy).2 missY
    by_cases us : u = s
    · rw [us] at sideY
      obtain ⟨c, cx, cy⟩ := touch_node D br fx fy
      exact (side_opposite D.isTree.isAcyclic st (sideX c cx) (sideY c cy)).elim
    · refine ih t u tu ?_ ⟨Y, fy, sideY⟩
      have lt : (sideSet D.tree t u).card < (sideSet D.tree s t).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
          ⟨t, mem_sideSet.mpr (side_self D.tree s t), ?_⟩)
        · intro a ha
          exact mem_sideSet.mpr
            (side_shrink D.isTree.isAcyclic st tu us (mem_sideSet.mp ha))
        · intro ht
          exact side_not_base D.isTree.isAcyclic tu (mem_sideSet.mp ht)
      omega

/-- Lemma 2.1(c): some bag hits a given bramble. -/
theorem bramble_hit (D : TreeDecomposition G J ι) {F : Finset V → Prop}
    (br : Bramble G J F) : ∃ r, Hits F (D.bag r) := by
  haveI : Finite ι := D.finite
  letI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨s⟩ := D.isTree.connected.nonempty
  by_cases hit : Hits F (D.bag s)
  · exact ⟨s, hit⟩
  obtain ⟨X, fx, missX⟩ : ∃ X, F X ∧ ∀ z ∈ X, z ∉ D.bag s := by
    by_contra none
    apply hit
    intro X fx
    by_contra miss
    exact none ⟨X, fx, fun z hz zb => miss ⟨z, hz, zb⟩⟩
  obtain ⟨t, st, sideX⟩ := member_side D (br.1 X fx).1 (br.1 X fx).2 missX
  exact bramble_descend D br (sideSet D.tree s t).card s t st le_rfl ⟨X, fx, sideX⟩

/-- Lemma 2.1(b): some bag contains a given clique. -/
theorem clique_in_bag (D : TreeDecomposition G J ι) {K : Finset V} (sub : K ⊆ J)
    (clique : IsComplete G K) : ∃ r, K ⊆ D.bag r := by
  have br : Bramble G J (fun X => ∃ v ∈ K, X = {v}) := by
    refine ⟨?_, ?_⟩
    · rintro X ⟨v, hv, rfl⟩
      exact ⟨Finset.singleton_subset_iff.mpr (sub hv), joined_singleton G v⟩
    · rintro X ⟨v, hv, rfl⟩ Y ⟨w, hw, rfl⟩ dis anti
      have ne : v ≠ w := Finset.disjoint_singleton.mp dis
      exact anti v (Finset.mem_singleton_self v) w (Finset.mem_singleton_self w)
        (clique v hv w hw ne)
  obtain ⟨r, hit⟩ := bramble_hit D br
  refine ⟨r, fun v hv => ?_⟩
  obtain ⟨z, hz, zb⟩ := hit {v} ⟨v, hv, rfl⟩
  rw [Finset.mem_singleton.mp hz] at zb
  exact zb

/-- Section 6.3.3 (3429-3434): for a node `s` and a component `C` outside its bag there is a
tree neighbor `t` of `s` such that every bag meeting `C` lies beyond the edge `s t`, and every
neighbor of `C` in the bag of `s` lies in the adhesion of `s t`. -/
theorem bag_neighbors_adhesion (D : TreeDecomposition G J ι) (s : ι) {C : Finset V}
    (comp : Piece G (J \ D.bag s) C) :
    ∃ t, D.tree.Adj s t ∧ (∀ c, (∃ z ∈ C, z ∈ D.bag c) → Side D.tree s t c) ∧
      rim G (D.bag s) C ⊆ D.bag s ∩ D.bag t := by
  have subJ : C ⊆ J := fun z hz => (Finset.mem_sdiff.mp (comp.1 hz)).1
  have miss : ∀ z ∈ C, z ∉ D.bag s := fun z hz => (Finset.mem_sdiff.mp (comp.1 hz)).2
  obtain ⟨t, st, side⟩ := member_side D subJ comp.2.1 miss
  refine ⟨t, st, side, ?_⟩
  intro w hw
  have hw' : w ∈ D.bag s ∩ setNbhd G C := hw
  obtain ⟨ws, hn⟩ := Finset.mem_inter.mp hw'
  obtain ⟨_, z, zc, adj⟩ := (mem_setNbhd G).mp hn
  obtain ⟨d, zd, wd⟩ := D.edge z (subJ zc) w (D.bag_sub s ws) adj
  exact Finset.mem_inter.mpr (bag_cross D (D.bag_sub s ws) wd ws (side d ⟨z, zc, zd⟩)
    (side_not_base D.isTree.isAcyclic st))

/-- Section 6.3.3 (3427-3434): with clique adhesions, the neighbors in a bag of a component
outside the bag form a clique. -/
theorem bag_neighbors_clique (D : TreeDecomposition G J ι)
    (adh : ∀ s t, D.tree.Adj s t → IsComplete G (TreeDecomposition.adhesion G D s t))
    (s : ι) {C : Finset V} (comp : Piece G (J \ D.bag s) C) :
    IsComplete G (rim G (D.bag s) C) := by
  obtain ⟨t, st, _, inAdh⟩ := bag_neighbors_adhesion D s comp
  have clique : IsComplete G (D.bag s ∩ D.bag t) := adh s t st
  intro u hu v hv ne
  exact clique u (inAdh hu) v (inAdh hv) ne

end Facts

/-! ## Gluing two trees by one edge -/

section Glue

variable {ι₁ ι₂ : Type*}

/-- The disjoint union of two graphs plus the edge `c₁ c₂`. -/
def glueTree (T₁ : SimpleGraph ι₁) (T₂ : SimpleGraph ι₂) (c₁ : ι₁) (c₂ : ι₂) :
    SimpleGraph (ι₁ ⊕ ι₂) where
  Adj
    | Sum.inl a, Sum.inl b => T₁.Adj a b
    | Sum.inr a, Sum.inr b => T₂.Adj a b
    | Sum.inl a, Sum.inr b => a = c₁ ∧ b = c₂
    | Sum.inr a, Sum.inl b => b = c₁ ∧ a = c₂
  symm.symm
    | Sum.inl _, Sum.inl _ => T₁.adj_symm
    | Sum.inr _, Sum.inr _ => T₂.adj_symm
    | Sum.inl _, Sum.inr _ => id
    | Sum.inr _, Sum.inl _ => id
  loopless := ⟨by
    rintro (a | a) h
    · exact T₁.irrefl h
    · exact T₂.irrefl h⟩

theorem glue_connected {T₁ : SimpleGraph ι₁} {T₂ : SimpleGraph ι₂} (h₁ : T₁.Connected)
    (h₂ : T₂.Connected) (c₁ : ι₁) (c₂ : ι₂) : (glueTree T₁ T₂ c₁ c₂).Connected := by
  have left : ∀ a, (glueTree T₁ T₂ c₁ c₂).Reachable (Sum.inl c₁) (Sum.inl a) := by
    intro a
    have walk : T₁.Reachable c₁ a := h₁.preconnected c₁ a
    refine reachable_closed
      (P := fun x => (glueTree T₁ T₂ c₁ c₂).Reachable (Sum.inl c₁) (Sum.inl x)) walk
      (SimpleGraph.Reachable.refl _) ?_
    intro x y px adj
    have px' : (glueTree T₁ T₂ c₁ c₂).Reachable (Sum.inl c₁) (Sum.inl x) := px
    have e : (glueTree T₁ T₂ c₁ c₂).Adj (Sum.inl x) (Sum.inl y) := adj
    exact SimpleGraph.Reachable.trans px' (SimpleGraph.Adj.reachable e)
  have cross : (glueTree T₁ T₂ c₁ c₂).Adj (Sum.inl c₁) (Sum.inr c₂) :=
    show c₁ = c₁ ∧ c₂ = c₂ from ⟨rfl, rfl⟩
  have right : ∀ b, (glueTree T₁ T₂ c₁ c₂).Reachable (Sum.inl c₁) (Sum.inr b) := by
    intro b
    have walk : T₂.Reachable c₂ b := h₂.preconnected c₂ b
    refine reachable_closed
      (P := fun x => (glueTree T₁ T₂ c₁ c₂).Reachable (Sum.inl c₁) (Sum.inr x)) walk
      (SimpleGraph.Adj.reachable cross) ?_
    intro x y px adj
    have px' : (glueTree T₁ T₂ c₁ c₂).Reachable (Sum.inl c₁) (Sum.inr x) := px
    have e : (glueTree T₁ T₂ c₁ c₂).Adj (Sum.inr x) (Sum.inr y) := adj
    exact SimpleGraph.Reachable.trans px' (SimpleGraph.Adj.reachable e)
  have all : ∀ x, (glueTree T₁ T₂ c₁ c₂).Reachable (Sum.inl c₁) x := by
    rintro (a | b)
    · exact left a
    · exact right b
  haveI : Nonempty (ι₁ ⊕ ι₂) := ⟨Sum.inl c₁⟩
  exact ⟨fun x y =>
    SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (all x)) (all y)⟩

/-- The new edge is a bridge of the glued graph. -/
theorem glue_cross_bridge (T₁ : SimpleGraph ι₁) (T₂ : SimpleGraph ι₂) (c₁ : ι₁) (c₂ : ι₂) :
    ¬ ((glueTree T₁ T₂ c₁ c₂).deleteEdges {s(Sum.inl c₁, Sum.inr c₂)}).Reachable
      (Sum.inl c₁) (Sum.inr c₂) := by
  intro h
  have key : ∃ a, (Sum.inr c₂ : ι₁ ⊕ ι₂) = Sum.inl a := by
    refine reachable_closed (P := fun x : ι₁ ⊕ ι₂ => ∃ a, x = Sum.inl a) h ⟨c₁, rfl⟩ ?_
    rintro (x | x) (y | y) px adj
    · exact ⟨y, rfl⟩
    · obtain ⟨adjT, notin⟩ := SimpleGraph.deleteEdges_adj.mp adj
      have e : x = c₁ ∧ y = c₂ := adjT
      exact (notin (Set.mem_singleton_iff.mpr (by rw [e.1, e.2]))).elim
    · obtain ⟨a, ha⟩ := px
      cases ha
    · obtain ⟨a, ha⟩ := px
      cases ha
  obtain ⟨a, ha⟩ := key
  cases ha

/-- An edge of the first graph that is a bridge there is a bridge of the glued graph. -/
theorem glue_left_bridge {T₁ : SimpleGraph ι₁} (T₂ : SimpleGraph ι₂) (c₁ : ι₁) (c₂ : ι₂)
    {a b : ι₁} (bridge : ¬ (T₁.deleteEdges {s(a, b)}).Reachable a b) :
    ¬ ((glueTree T₁ T₂ c₁ c₂).deleteEdges {s(Sum.inl a, Sum.inl b)}).Reachable
      (Sum.inl a) (Sum.inl b) := by
  intro h
  apply bridge
  have key : Sum.elim (fun x => (T₁.deleteEdges {s(a, b)}).Reachable a x)
      (fun _ => (T₁.deleteEdges {s(a, b)}).Reachable a c₁) (Sum.inl b : ι₁ ⊕ ι₂) := by
    refine reachable_closed
      (P := fun x : ι₁ ⊕ ι₂ => Sum.elim (fun x => (T₁.deleteEdges {s(a, b)}).Reachable a x)
        (fun _ => (T₁.deleteEdges {s(a, b)}).Reachable a c₁) x) h
      (SimpleGraph.Reachable.refl a) ?_
    rintro (x | x) (y | y) px adj
    · obtain ⟨adjT, notin⟩ := SimpleGraph.deleteEdges_adj.mp adj
      have px' : (T₁.deleteEdges {s(a, b)}).Reachable a x := px
      have xy : T₁.Adj x y := adjT
      show (T₁.deleteEdges {s(a, b)}).Reachable a y
      have edge : (T₁.deleteEdges {s(a, b)}).Adj x y := by
        refine SimpleGraph.deleteEdges_adj.mpr ⟨xy, ?_⟩
        intro mem
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp mem) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact notin (Set.mem_singleton_iff.mpr (by rw [e₁, e₂]))
        · exact notin (Set.mem_singleton_iff.mpr (by rw [e₁, e₂]; exact Sym2.eq_swap))
      exact SimpleGraph.Reachable.trans px' (SimpleGraph.Adj.reachable edge)
    · obtain ⟨adjT, _⟩ := SimpleGraph.deleteEdges_adj.mp adj
      have px' : (T₁.deleteEdges {s(a, b)}).Reachable a x := px
      have e : x = c₁ ∧ y = c₂ := adjT
      show (T₁.deleteEdges {s(a, b)}).Reachable a c₁
      rw [e.1] at px'
      exact px'
    · obtain ⟨adjT, _⟩ := SimpleGraph.deleteEdges_adj.mp adj
      have px' : (T₁.deleteEdges {s(a, b)}).Reachable a c₁ := px
      have e : y = c₁ ∧ x = c₂ := adjT
      show (T₁.deleteEdges {s(a, b)}).Reachable a y
      rw [e.1]
      exact px'
    · exact px
  exact key

/-- An edge of the second graph that is a bridge there is a bridge of the glued graph. -/
theorem glue_right_bridge (T₁ : SimpleGraph ι₁) {T₂ : SimpleGraph ι₂} (c₁ : ι₁) (c₂ : ι₂)
    {a b : ι₂} (bridge : ¬ (T₂.deleteEdges {s(a, b)}).Reachable a b) :
    ¬ ((glueTree T₁ T₂ c₁ c₂).deleteEdges {s(Sum.inr a, Sum.inr b)}).Reachable
      (Sum.inr a) (Sum.inr b) := by
  intro h
  apply bridge
  have key : Sum.elim (fun _ => (T₂.deleteEdges {s(a, b)}).Reachable a c₂)
      (fun x => (T₂.deleteEdges {s(a, b)}).Reachable a x) (Sum.inr b : ι₁ ⊕ ι₂) := by
    refine reachable_closed
      (P := fun x : ι₁ ⊕ ι₂ => Sum.elim (fun _ => (T₂.deleteEdges {s(a, b)}).Reachable a c₂)
        (fun x => (T₂.deleteEdges {s(a, b)}).Reachable a x) x) h
      (SimpleGraph.Reachable.refl a) ?_
    rintro (x | x) (y | y) px adj
    · exact px
    · obtain ⟨adjT, _⟩ := SimpleGraph.deleteEdges_adj.mp adj
      have px' : (T₂.deleteEdges {s(a, b)}).Reachable a c₂ := px
      have e : x = c₁ ∧ y = c₂ := adjT
      show (T₂.deleteEdges {s(a, b)}).Reachable a y
      rw [e.2]
      exact px'
    · obtain ⟨adjT, _⟩ := SimpleGraph.deleteEdges_adj.mp adj
      have px' : (T₂.deleteEdges {s(a, b)}).Reachable a x := px
      have e : y = c₁ ∧ x = c₂ := adjT
      show (T₂.deleteEdges {s(a, b)}).Reachable a c₂
      rw [e.2] at px'
      exact px'
    · obtain ⟨adjT, notin⟩ := SimpleGraph.deleteEdges_adj.mp adj
      have px' : (T₂.deleteEdges {s(a, b)}).Reachable a x := px
      have xy : T₂.Adj x y := adjT
      show (T₂.deleteEdges {s(a, b)}).Reachable a y
      have edge : (T₂.deleteEdges {s(a, b)}).Adj x y := by
        refine SimpleGraph.deleteEdges_adj.mpr ⟨xy, ?_⟩
        intro mem
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp mem) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact notin (Set.mem_singleton_iff.mpr (by rw [e₁, e₂]))
        · exact notin (Set.mem_singleton_iff.mpr (by rw [e₁, e₂]; exact Sym2.eq_swap))
      exact SimpleGraph.Reachable.trans px' (SimpleGraph.Adj.reachable edge)
  exact key

theorem glue_acyclic {T₁ : SimpleGraph ι₁} {T₂ : SimpleGraph ι₂} (h₁ : T₁.IsAcyclic)
    (h₂ : T₂.IsAcyclic) (c₁ : ι₁) (c₂ : ι₂) : (glueTree T₁ T₂ c₁ c₂).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro (a | a) (b | b) adj
  · have ab : T₁.Adj a b := adj
    exact SimpleGraph.isBridge_iff.mpr (glue_left_bridge T₂ c₁ c₂ (tree_bridge h₁ ab))
  · have e : a = c₁ ∧ b = c₂ := adj
    rw [e.1, e.2]
    exact SimpleGraph.isBridge_iff.mpr (glue_cross_bridge T₁ T₂ c₁ c₂)
  · have e : b = c₁ ∧ a = c₂ := adj
    rw [e.1, e.2]
    have swap : (s(Sum.inr c₂, Sum.inl c₁) : Sym2 (ι₁ ⊕ ι₂)) = s(Sum.inl c₁, Sum.inr c₂) :=
      Sym2.eq_swap
    rw [swap]
    exact SimpleGraph.isBridge_iff.mpr (glue_cross_bridge T₁ T₂ c₁ c₂)
  · have ab : T₂.Adj a b := adj
    exact SimpleGraph.isBridge_iff.mpr (glue_right_bridge T₁ c₁ c₂ (tree_bridge h₂ ab))

theorem glue_isTree {T₁ : SimpleGraph ι₁} {T₂ : SimpleGraph ι₂} (h₁ : T₁.IsTree)
    (h₂ : T₂.IsTree) (c₁ : ι₁) (c₂ : ι₂) : (glueTree T₁ T₂ c₁ c₂).IsTree :=
  ⟨glue_connected h₁.connected h₂.connected c₁ c₂, glue_acyclic h₁.isAcyclic h₂.isAcyclic c₁ c₂⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J J₁ J₂ : Finset V}

theorem glue_reach_inl (D₁ : TreeDecomposition G J₁ ι₁) (D₂ : TreeDecomposition G J₂ ι₂)
    (c₁ : ι₁) (c₂ : ι₂) (v : V) (a b : ι₁) (ha : v ∈ D₁.bag a) (hb : v ∈ D₁.bag b)
    (h : (D₁.tree.induce {t | v ∈ D₁.bag t}).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ((glueTree D₁.tree D₂.tree c₁ c₂).induce
      {t | v ∈ Sum.elim D₁.bag D₂.bag t}).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl b, hb⟩ :=
  reachable_induce_map h (glueTree D₁.tree D₂.tree c₁ c₂)
    {t | v ∈ Sum.elim D₁.bag D₂.bag t} Sum.inl (fun _ _ e => e) (fun _ m => m)

theorem glue_reach_inr (D₁ : TreeDecomposition G J₁ ι₁) (D₂ : TreeDecomposition G J₂ ι₂)
    (c₁ : ι₁) (c₂ : ι₂) (v : V) (a b : ι₂) (ha : v ∈ D₂.bag a) (hb : v ∈ D₂.bag b)
    (h : (D₂.tree.induce {t | v ∈ D₂.bag t}).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ((glueTree D₁.tree D₂.tree c₁ c₂).induce
      {t | v ∈ Sum.elim D₁.bag D₂.bag t}).Reachable ⟨Sum.inr a, ha⟩ ⟨Sum.inr b, hb⟩ :=
  reachable_induce_map h (glueTree D₁.tree D₂.tree c₁ c₂)
    {t | v ∈ Sum.elim D₁.bag D₂.bag t} Sum.inr (fun _ _ e => e) (fun _ m => m)

/-- The subtree condition for two decompositions glued at bags containing the common part. -/
theorem glue_vertex (D₁ : TreeDecomposition G J₁ ι₁) (D₂ : TreeDecomposition G J₂ ι₂)
    (c₁ : ι₁) (c₂ : ι₂) (cover : J ⊆ J₁ ∪ J₂)
    (meet : ∀ v, v ∈ J₁ → v ∈ J₂ → v ∈ D₁.bag c₁ ∧ v ∈ D₂.bag c₂) :
    ∀ v ∈ J, ((glueTree D₁.tree D₂.tree c₁ c₂).induce
      {t | v ∈ Sum.elim D₁.bag D₂.bag t}).Connected := by
  intro v hv
  by_cases h1 : v ∈ J₁
  · by_cases h2 : v ∈ J₂
    · obtain ⟨m1, m2⟩ := meet v h1 h2
      have cross : (glueTree D₁.tree D₂.tree c₁ c₂).Adj (Sum.inl c₁) (Sum.inr c₂) :=
        show c₁ = c₁ ∧ c₂ = c₂ from ⟨rfl, rfl⟩
      refine induce_connected_of (glueTree D₁.tree D₂.tree c₁ c₂)
        {t | v ∈ Sum.elim D₁.bag D₂.bag t} (Sum.inl c₁) m1 ?_
      rintro (c | c) hc
      · exact glue_reach_inl D₁ D₂ c₁ c₂ v c₁ c m1 hc
          ((D₁.vertex v h1).preconnected ⟨c₁, m1⟩ ⟨c, hc⟩)
      · exact SimpleGraph.Reachable.trans
          (induce_reachable_of_adj (glueTree D₁.tree D₂.tree c₁ c₂)
            {t | v ∈ Sum.elim D₁.bag D₂.bag t} (Sum.inl c₁) (Sum.inr c₂) m1 m2 cross)
          (glue_reach_inr D₁ D₂ c₁ c₂ v c₂ c m2 hc
            ((D₂.vertex v h2).preconnected ⟨c₂, m2⟩ ⟨c, hc⟩))
    · obtain ⟨⟨r, hr⟩⟩ := (D₁.vertex v h1).nonempty
      have hr' : v ∈ D₁.bag r := hr
      refine induce_connected_of (glueTree D₁.tree D₂.tree c₁ c₂)
        {t | v ∈ Sum.elim D₁.bag D₂.bag t} (Sum.inl r) hr' ?_
      rintro (c | c) hc
      · exact glue_reach_inl D₁ D₂ c₁ c₂ v r c hr' hc
          ((D₁.vertex v h1).preconnected ⟨r, hr'⟩ ⟨c, hc⟩)
      · have hc' : v ∈ D₂.bag c := hc
        exact absurd (D₂.bag_sub c hc') h2
  · have h2 : v ∈ J₂ := by
      rcases Finset.mem_union.mp (cover hv) with h | h
      · exact absurd h h1
      · exact h
    obtain ⟨⟨r, hr⟩⟩ := (D₂.vertex v h2).nonempty
    have hr' : v ∈ D₂.bag r := hr
    refine induce_connected_of (glueTree D₁.tree D₂.tree c₁ c₂)
      {t | v ∈ Sum.elim D₁.bag D₂.bag t} (Sum.inr r) hr' ?_
    rintro (c | c) hc
    · have hc' : v ∈ D₁.bag c := hc
      exact absurd (D₁.bag_sub c hc') h1
    · exact glue_reach_inr D₁ D₂ c₁ c₂ v r c hr' hc
        ((D₂.vertex v h2).preconnected ⟨r, hr'⟩ ⟨c, hc⟩)

/-- Pasting two tree decompositions: the trees are joined by the edge `c₁ c₂`, whose end bags
contain the common part of the two graphs. -/
def glueTD (D₁ : TreeDecomposition G J₁ ι₁) (D₂ : TreeDecomposition G J₂ ι₂)
    (c₁ : ι₁) (c₂ : ι₂) (sub₁ : J₁ ⊆ J) (sub₂ : J₂ ⊆ J) (cover : J ⊆ J₁ ∪ J₂)
    (meet : ∀ v, v ∈ J₁ → v ∈ J₂ → v ∈ D₁.bag c₁ ∧ v ∈ D₂.bag c₂)
    (edges : ∀ u ∈ J, ∀ v ∈ J, G.Adj u v → (u ∈ J₁ ∧ v ∈ J₁) ∨ (u ∈ J₂ ∧ v ∈ J₂)) :
    TreeDecomposition G J (ι₁ ⊕ ι₂) where
  tree := glueTree D₁.tree D₂.tree c₁ c₂
  bag := Sum.elim D₁.bag D₂.bag
  isTree := glue_isTree D₁.isTree D₂.isTree c₁ c₂
  bag_sub := by
    rintro (t | t) x hx
    · have hx' : x ∈ D₁.bag t := hx
      exact sub₁ (D₁.bag_sub t hx')
    · have hx' : x ∈ D₂.bag t := hx
      exact sub₂ (D₂.bag_sub t hx')
  vertex := glue_vertex D₁ D₂ c₁ c₂ cover meet
  edge := by
    intro u hu v hv adj
    rcases edges u hu v hv adj with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨t, tu, tv⟩ := D₁.edge u a v b adj
      exact ⟨Sum.inl t, tu, tv⟩
    · obtain ⟨t, tu, tv⟩ := D₂.edge u a v b adj
      exact ⟨Sum.inr t, tu, tv⟩
  finite := by
    haveI : Finite ι₁ := D₁.finite
    haveI : Finite ι₂ := D₂.finite
    letI : Fintype ι₁ := Fintype.ofFinite ι₁
    letI : Fintype ι₂ := Fintype.ofFinite ι₂
    exact Finite.of_fintype (ι₁ ⊕ ι₂)

/-- The tree decomposition with one node whose bag is everything. -/
def singleTD (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :
    TreeDecomposition G J Unit where
  tree := ⊥
  bag := fun _ => J
  isTree := SimpleGraph.IsTree.of_subsingleton
  bag_sub := fun _ => Finset.Subset.refl J
  vertex := by
    intro v hv
    refine induce_connected_of (⊥ : SimpleGraph Unit) {t : Unit | v ∈ J} () hv ?_
    intro c hc
    exact SimpleGraph.Reachable.refl _
  edge := fun u hu v hv _ => ⟨(), hu, hv⟩
  finite := inferInstance

end Glue

/-! ## Section 6.3.3: atoms, clique cutsets, chordal graphs -/

section Atoms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The paper's atom is an atom in the sense of `EHFAvoidance.Atom`. -/
theorem isAtom_atom {A : Finset V} (atom : IsAtom G A) : Atom G A := by
  have key : ∀ C ⊆ A, IsComplete G C → (A \ C).Nonempty → Joined G (A \ C) := by
    rintro C CA clique ⟨x, hx⟩
    have part : Piece G (A \ C) (region G (A \ C) x) := region_piece G hx
    by_cases all : A \ C ⊆ region G (A \ C) x
    · have eq : region G (A \ C) x = A \ C :=
        Finset.Subset.antisymm (region_sub G (A \ C) x) all
      have joined : Joined G (region G (A \ C) x) := part.2.1
      rw [eq] at joined
      exact joined
    · obtain ⟨y, hy, out⟩ := Finset.not_subset.mp all
      have other : Piece G (A \ C) (region G (A \ C) y) := region_piece G hy
      refine (atom.2 C ⟨CA, clique, region G (A \ C) x, region G (A \ C) y, part, other,
        ?_⟩).elim
      intro same
      apply out
      rw [same]
      exact region_self G hy
  refine ⟨?_, key⟩
  have empty : IsComplete G (∅ : Finset V) := by
    intro u hu
    simp at hu
  have whole := key ∅ (Finset.empty_subset A) empty (by rw [Finset.sdiff_empty]; exact atom.1)
  rw [Finset.sdiff_empty] at whole
  exact whole

/-- An atom of a chordal graph is a clique. -/
theorem atom_chordal_complete {A : Finset V} (atom : IsAtom G A) (chordal : ChordalOn G A) :
    IsComplete G A := by
  by_contra miss
  obtain ⟨x, xa, y, ya, ne, gap, C, CA, D, DA, lc, ld, far⟩ :=
    atom_links (isAtom_atom atom) miss
  obtain ⟨P⟩ := path_of_link G lc ne gap
  obtain ⟨Q⟩ := path_of_link G ld ne gap
  obtain ⟨p, hole, _, _⟩ := glue_rim xa ya CA DA far P Q
  exact chordal p _ hole

/-- The two parts obtained from a clique cutset `S` of `G[J]` and a component `C` of
`G[J] - S`: `C ∪ S` and `J \ C`. -/
theorem cutset_split {J S C : Finset V} (cut : IsCliqueCutset G J S)
    (comp : Piece G (J \ S) C) :
    C ∪ S ⊆ J ∧ (∀ z, z ∈ C ∪ S → z ∈ J \ C → z ∈ S) ∧ S ⊆ J \ C ∧
      (∀ a ∈ C, ∀ b ∈ J, G.Adj a b → b ∈ C ∪ S) ∧
      (C ∪ S).card < J.card ∧ (J \ C).card < J.card := by
  obtain ⟨SJ, clique, E₁, E₂, p₁, p₂, neq⟩ := cut
  have memC : ∀ z ∈ C, z ∈ J ∧ z ∉ S := fun z hz => Finset.mem_sdiff.mp (comp.1 hz)
  have other : ∃ y, y ∈ J \ S ∧ y ∉ C := by
    have apart : ∀ E : Finset V, Piece G (J \ S) E → E ≠ C → ∃ y, y ∈ J \ S ∧ y ∉ C := by
      intro E pE ne
      obtain ⟨y, yE⟩ := pE.2.1.1
      refine ⟨y, pE.1 yE, ?_⟩
      intro yC
      apply ne
      exact Finset.Subset.antisymm
        (piece_absorbs comp pE.1 pE.2.1 ⟨y, yE, yC⟩)
        (piece_absorbs pE comp.1 comp.2.1 ⟨y, yC, yE⟩)
    by_cases e : E₁ = C
    · refine apart E₂ p₂ ?_
      intro e₂
      exact neq (e.trans e₂.symm)
    · exact apart E₁ p₁ e
  obtain ⟨y, yJS, yC⟩ := other
  obtain ⟨yJ, yS⟩ := Finset.mem_sdiff.mp yJS
  obtain ⟨x, xC⟩ := comp.2.1.1
  have sub₁ : C ∪ S ⊆ J := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (memC z h).1
    · exact SJ h
  refine ⟨sub₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro z h₁ h₂
    rcases Finset.mem_union.mp h₁ with h | h
    · exact absurd h (Finset.mem_sdiff.mp h₂).2
    · exact h
  · intro z hz
    exact Finset.mem_sdiff.mpr ⟨SJ hz, fun zc => (memC z zc).2 hz⟩
  · intro a ha b hb ab
    by_cases bs : b ∈ S
    · exact Finset.mem_union_right C bs
    · exact Finset.mem_union_left S (comp.2.2 a ha b (Finset.mem_sdiff.mpr ⟨hb, bs⟩) ab)
  · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub₁).mpr ⟨y, yJ, ?_⟩)
    intro hy
    rcases Finset.mem_union.mp hy with h | h
    · exact yC h
    · exact yS h
  · have sub₂ : J \ C ⊆ J := fun z hz => (Finset.mem_sdiff.mp hz).1
    refine Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset sub₂).mpr ⟨x, (memC x xC).1, ?_⟩)
    intro hx
    exact (Finset.mem_sdiff.mp hx).2 xC

/-- Existence of the decomposition into atoms, by induction on the number of vertices. -/
theorem atom_decomposition_aux (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ J : Finset V, J.card ≤ n → J.Nonempty →
      ∃ (ι : Type) (D : TreeDecomposition G J ι),
        (∀ t, IsAtom G (D.bag t)) ∧
          ∀ s t, D.tree.Adj s t → IsComplete G (TreeDecomposition.adhesion G D s t) := by
  intro n
  induction n with
  | zero =>
    intro J small ne
    have pos : 0 < J.card := Finset.card_pos.mpr ne
    omega
  | succ n ih =>
    intro J small ne
    by_cases atom : IsAtom G J
    · refine ⟨Unit, singleTD G J, fun _ => atom, ?_⟩
      intro s t adj
      have none : (⊥ : SimpleGraph Unit).Adj s t := adj
      exact False.elim ((SimpleGraph.bot_adj s t).mp none)
    · obtain ⟨S, cut⟩ : ∃ S, IsCliqueCutset G J S := by
        by_contra none
        exact atom ⟨ne, fun S hS => none ⟨S, hS⟩⟩
      have clique : IsComplete G S := cut.2.1
      obtain ⟨C, _, comp, _⟩ := cut.2.2
      obtain ⟨sub₁, inS, subS, close, lt₁, lt₂⟩ := cutset_split cut comp
      obtain ⟨x, xC⟩ := comp.2.1.1
      have ne₁ : (C ∪ S).Nonempty := ⟨x, Finset.mem_union_left S xC⟩
      have ne₂ : (J \ C).Nonempty := by
        by_contra empty
        rw [Finset.not_nonempty_iff_eq_empty] at empty
        rw [empty, Finset.card_empty] at lt₂
        have pos : 0 < (C ∪ S).card := Finset.card_pos.mpr ne₁
        have le : (C ∪ S).card ≤ J.card := Finset.card_le_card sub₁
        have all : J ⊆ C := by
          intro z hz
          by_contra zc
          have mem : z ∈ J \ C := Finset.mem_sdiff.mpr ⟨hz, zc⟩
          rw [empty] at mem
          simp at mem
        have Sempty : ∀ z, z ∉ S := by
          intro z hz
          have mem : z ∈ J \ C := subS hz
          rw [empty] at mem
          simp at mem
        have union : C ∪ S ⊆ C := by
          intro z hz
          rcases Finset.mem_union.mp hz with h | h
          · exact h
          · exact absurd h (Sempty z)
        have cj : C ⊆ J := fun z hz => sub₁ (Finset.mem_union_left S hz)
        have le₁ : J.card ≤ C.card := Finset.card_le_card all
        have le₂ : C.card ≤ (C ∪ S).card :=
          Finset.card_le_card (fun z hz => Finset.mem_union_left S hz)
        omega
      obtain ⟨ι₁, D₁, atoms₁, adh₁⟩ := ih (C ∪ S) (by omega) ne₁
      obtain ⟨ι₂, D₂, atoms₂, adh₂⟩ := ih (J \ C) (by omega) ne₂
      obtain ⟨c₁, hc₁⟩ :=
        clique_in_bag D₁ (K := S) (fun z hz => Finset.mem_union_right C hz) clique
      obtain ⟨c₂, hc₂⟩ := clique_in_bag D₂ (K := S) subS clique
      have sub₂ : J \ C ⊆ J := fun z hz => (Finset.mem_sdiff.mp hz).1
      have cover : J ⊆ (C ∪ S) ∪ (J \ C) := by
        intro z hz
        by_cases zc : z ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_union_left S zc)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, zc⟩)
      have meet : ∀ z, z ∈ C ∪ S → z ∈ J \ C → z ∈ D₁.bag c₁ ∧ z ∈ D₂.bag c₂ :=
        fun z h₁ h₂ => ⟨hc₁ (inS z h₁ h₂), hc₂ (inS z h₁ h₂)⟩
      have edges : ∀ u ∈ J, ∀ w ∈ J, G.Adj u w →
          (u ∈ C ∪ S ∧ w ∈ C ∪ S) ∨ (u ∈ J \ C ∧ w ∈ J \ C) := by
        intro u hu w hw adj
        by_cases uc : u ∈ C
        · exact Or.inl ⟨Finset.mem_union_left S uc, close u uc w hw adj⟩
        · by_cases wc : w ∈ C
          · exact Or.inl ⟨close w wc u hu adj.symm, Finset.mem_union_left S wc⟩
          · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hu, uc⟩, Finset.mem_sdiff.mpr ⟨hw, wc⟩⟩
      refine ⟨ι₁ ⊕ ι₂, glueTD D₁ D₂ c₁ c₂ sub₁ sub₂ cover meet edges, ?_, ?_⟩
      · rintro (t | t)
        · exact atoms₁ t
        · exact atoms₂ t
      · rintro (s | s) (t | t) adj
        · exact adh₁ s t adj
        · intro u hu w hw neq
          have hu' : u ∈ D₁.bag s ∧ u ∈ D₂.bag t := Finset.mem_inter.mp hu
          have hw' : w ∈ D₁.bag s ∧ w ∈ D₂.bag t := Finset.mem_inter.mp hw
          exact clique u (inS u (D₁.bag_sub s hu'.1) (D₂.bag_sub t hu'.2))
            w (inS w (D₁.bag_sub s hw'.1) (D₂.bag_sub t hw'.2)) neq
        · intro u hu w hw neq
          have hu' : u ∈ D₂.bag s ∧ u ∈ D₁.bag t := Finset.mem_inter.mp hu
          have hw' : w ∈ D₂.bag s ∧ w ∈ D₁.bag t := Finset.mem_inter.mp hw
          exact clique u (inS u (D₁.bag_sub t hu'.2) (D₂.bag_sub s hu'.1))
            w (inS w (D₁.bag_sub t hw'.2) (D₂.bag_sub s hw'.1)) neq
        · exact adh₂ s t adj

end Atoms

/-- Sec. 6.3.3, paper.tex 3416-3420. The subgraph induced by a vertex set is built from atoms by
pasting along cliques: it induces an atom, or it is the union of two sets built in this way
whose intersection is a clique and whose private parts are joined by no edge (pasting in the
sense of Diestel). -/
inductive PastedFromAtoms {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V → Prop
  | atom {A : Finset V} (isAtom : IsAtom G A) : PastedFromAtoms G A
  | paste {J₁ J₂ : Finset V} (left : PastedFromAtoms G J₁) (right : PastedFromAtoms G J₂)
      (clique : IsComplete G (J₁ ∩ J₂))
      (noEdge : ∀ u ∈ J₁ \ J₂, ∀ v ∈ J₂ \ J₁, ¬ G.Adj u v) : PastedFromAtoms G (J₁ ∪ J₂)

section Pasting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every nonempty induced subgraph is built from atoms by pasting along cliques, by induction
on the number of vertices. -/
theorem pasted_aux (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ J : Finset V, J.card ≤ n → J.Nonempty → PastedFromAtoms G J := by
  intro n
  induction n with
  | zero =>
    intro J small ne
    have pos : 0 < J.card := Finset.card_pos.mpr ne
    omega
  | succ n ih =>
    intro J small ne
    by_cases atom : IsAtom G J
    · exact PastedFromAtoms.atom atom
    · obtain ⟨S, cut⟩ : ∃ S, IsCliqueCutset G J S := by
        by_contra none
        exact atom ⟨ne, fun S hS => none ⟨S, hS⟩⟩
      have clique : IsComplete G S := cut.2.1
      obtain ⟨C, _, comp, _⟩ := cut.2.2
      obtain ⟨sub₁, inS, subS, close, lt₁, lt₂⟩ := cutset_split cut comp
      obtain ⟨x, xC⟩ := comp.2.1.1
      have ne₁ : (C ∪ S).Nonempty := ⟨x, Finset.mem_union_left S xC⟩
      have ne₂ : (J \ C).Nonempty := by
        by_contra empty
        have all : J ⊆ C ∪ S := by
          intro z hz
          by_contra out
          apply empty
          refine ⟨z, Finset.mem_sdiff.mpr ⟨hz, ?_⟩⟩
          intro zc
          exact out (Finset.mem_union_left S zc)
        have le := Finset.card_le_card all
        omega
      have left := ih (C ∪ S) (by omega) ne₁
      have right := ih (J \ C) (by omega) ne₂
      have union : (C ∪ S) ∪ (J \ C) = J := by
        apply Finset.Subset.antisymm
        · intro z hz
          rcases Finset.mem_union.mp hz with h | h
          · exact sub₁ h
          · exact (Finset.mem_sdiff.mp h).1
        · intro z hz
          by_cases zc : z ∈ C
          · exact Finset.mem_union_left _ (Finset.mem_union_left S zc)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, zc⟩)
      have meet : IsComplete G ((C ∪ S) ∩ (J \ C)) := by
        intro u hu v hv neq
        exact clique u (inS u (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2)
          v (inS v (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2) neq
      have apart : ∀ u ∈ (C ∪ S) \ (J \ C), ∀ v ∈ (J \ C) \ (C ∪ S), ¬ G.Adj u v := by
        intro u hu v hv adj
        obtain ⟨u₁, u₂⟩ := Finset.mem_sdiff.mp hu
        obtain ⟨v₁, v₂⟩ := Finset.mem_sdiff.mp hv
        have uC : u ∈ C := by
          by_contra notC
          exact u₂ (Finset.mem_sdiff.mpr ⟨sub₁ u₁, notC⟩)
        exact v₂ (close u uC v (Finset.mem_sdiff.mp v₁).1 adj)
      have built := PastedFromAtoms.paste left right meet apart
      rw [union] at built
      exact built

end Pasting

/-! ## The statements of the paper -/

namespace Statement

/-- Lemma 2.1(a), paper.tex 792. For a tree edge `s t`, a connected vertex set that meets a bag
at a node of the part of `T - st` containing `s` and a bag at a node of the part containing
`t` meets the adhesion of `s t`. -/
def tdFactsA : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) {ι : Type} (D : TreeDecomposition G J ι) (s t a b : ι) (X : Finset V),
    D.tree.Adj s t →
    (D.tree.deleteEdges {s(s, t)}).Reachable s a →
    (D.tree.deleteEdges {s(s, t)}).Reachable t b →
    X ⊆ J → IsConnectedSet G X →
    (∃ x ∈ X, x ∈ D.bag a) → (∃ y ∈ X, y ∈ D.bag b) →
    ∃ z ∈ X, z ∈ TreeDecomposition.adhesion G D s t

/-- Lemma 2.1(b), paper.tex 795. Every clique of the decomposed graph lies in some bag. -/
def tdFactsB : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) {ι : Type} (D : TreeDecomposition G J ι) (K : Finset V),
    K ⊆ J → IsClique G K → ∃ t, K ⊆ D.bag t

/-- Lemma 2.1(c), paper.tex 798. Every bramble of the decomposed graph is hit by some bag. -/
def tdFactsC : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) {ι : Type} (D : TreeDecomposition G J ι) (F : Finset V → Prop),
    IsBramble G J F → ∃ t, HitsBramble F (D.bag t)

/-- Lemma 2.1, paper.tex 788-801: the three facts on tree decompositions. -/
def tdFacts : Prop := tdFactsA ∧ tdFactsB ∧ tdFactsC

/-- Sec. 6.3.3, paper.tex 3427-3434. In a tree decomposition whose adhesions are cliques, the
neighbors in a bag of each component of the graph minus the bag form a clique. -/
def atomBagNeighbors : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) {ι : Type} (D : TreeDecomposition G J ι),
    (∀ s t, D.tree.Adj s t → IsClique G (TreeDecomposition.adhesion G D s t)) →
    ∀ (s : ι) (C : Finset V), IsComponent G (J \ D.bag s) C →
      IsClique G (setNbhdIn G (D.bag s) C)

/-- Sec. 6.3.3, paper.tex 3429-3434. For a node `s` of a tree decomposition and a component `C`
of the graph minus the bag of `s`, some tree neighbor `t` of `s` has every bag that meets `C`
at a node of the part of `T - st` containing `t`, and every neighbor of `C` in the bag of `s`
lies in the adhesion of `s t`. Stated for every tree decomposition. -/
def atomBagAdhesion : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) {ι : Type} (D : TreeDecomposition G J ι) (s : ι) (C : Finset V),
    IsComponent G (J \ D.bag s) C →
      ∃ t, D.tree.Adj s t ∧
        (∀ c, (∃ z ∈ C, z ∈ D.bag c) → (D.tree.deleteEdges {s(s, t)}).Reachable t c) ∧
        setNbhdIn G (D.bag s) C ⊆ TreeDecomposition.adhesion G D s t

end Statement

namespace Cited

/-- Sec. 6.3.3, paper.tex 3416-3417. For a clique cutset `S` of `G[J]` and a component `C` of
`G[J] - S`, the graph is pasted from `G[C ∪ S]` and `G[J] - C` along `S`: the two vertex sets
cover `J`, meet exactly in `S`, no edge joins their private parts, and both are smaller. -/
def cliquePasting : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J S C : Finset V), IsCliqueCutset G J S → IsComponent G (J \ S) C →
    (C ∪ S) ∪ (J \ C) = J ∧ (C ∪ S) ∩ (J \ C) = S ∧
      (∀ u ∈ C, ∀ w ∈ J \ (C ∪ S), ¬ G.Adj u w) ∧
      (C ∪ S).card < J.card ∧ (J \ C).card < J.card

/-- Sec. 6.3.3, paper.tex 3414-3422. Every nonempty graph has a tree decomposition in which
each bag induces an atom and each adhesion is a clique. -/
def atomDecomposition : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), J.Nonempty →
    ∃ (ι : Type) (D : TreeDecomposition G J ι),
      (∀ t, IsAtom G (D.bag t)) ∧
        ∀ s t, D.tree.Adj s t → IsClique G (TreeDecomposition.adhesion G D s t)

/-- Sec. 6.3.3, paper.tex 3420. Repeating the pasting step, every nonempty graph is constructed
recursively from atoms by pasting along cliques. -/
def pastedFromAtoms : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), J.Nonempty → PastedFromAtoms G J

/-- Sec. 6.3.3, paper.tex 3440-3441. Every chordal graph has a tree decomposition whose bags
are cliques. -/
def chordalCliqueTree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), ChordalOn G J →
    ∃ (ι : Type) (D : TreeDecomposition G J ι), ∀ t, IsClique G (D.bag t)

end Cited

/-! ## Proofs of the statements -/

theorem tdFactsA_holds : Statement.tdFactsA := by
  intro V _ _ G _ J ι D s t a b X adj ha hb sub conn xa xb
  exact td_separation D adj ha hb sub conn xa xb

theorem tdFactsB_holds : Statement.tdFactsB := by
  intro V _ _ G _ J ι D K sub clique
  exact clique_in_bag D sub clique

theorem tdFactsC_holds : Statement.tdFactsC := by
  intro V _ _ G _ J ι D F br
  exact bramble_hit D br

theorem tdFacts_holds : Statement.tdFacts :=
  ⟨tdFactsA_holds, tdFactsB_holds, tdFactsC_holds⟩

theorem atomBagNeighbors_holds : Statement.atomBagNeighbors := by
  intro V _ _ G _ J ι D adh s C comp
  exact bag_neighbors_clique D adh s comp

theorem atomBagAdhesion_holds : Statement.atomBagAdhesion := by
  intro V _ _ G _ J ι D s C comp
  obtain ⟨t, st, side, inAdh⟩ := bag_neighbors_adhesion D s comp
  exact ⟨t, st, side, inAdh⟩

theorem cliquePasting_holds : Cited.cliquePasting := by
  intro V _ _ G _ J S C cut comp
  obtain ⟨sub₁, inS, subS, close, lt₁, lt₂⟩ := cutset_split cut comp
  refine ⟨?_, ?_, ?_, lt₁, lt₂⟩
  · apply Finset.Subset.antisymm
    · intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact sub₁ h
      · exact (Finset.mem_sdiff.mp h).1
    · intro z hz
      by_cases zc : z ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_union_left S zc)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, zc⟩)
  · apply Finset.Subset.antisymm
    · intro z hz
      exact inS z (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
    · intro z hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right C hz, subS hz⟩
  · intro u hu w hw adj
    obtain ⟨wJ, wOut⟩ := Finset.mem_sdiff.mp hw
    exact wOut (close u hu w wJ adj)

theorem pastedFromAtoms_holds : Cited.pastedFromAtoms := by
  intro V _ _ G _ J ne
  exact pasted_aux G J.card J le_rfl ne

theorem atomDecomposition_holds : Cited.atomDecomposition := by
  intro V _ _ G _ J ne
  exact atom_decomposition_aux G J.card J le_rfl ne

theorem chordalCliqueTree_holds : Cited.chordalCliqueTree := by
  intro V _ _ G _ J chordal
  by_cases ne : J.Nonempty
  swap
  · refine ⟨Unit, singleTD G J, fun _ => ?_⟩
    intro u hu
    have uJ : u ∈ J := hu
    exact absurd ⟨u, uJ⟩ ne
  obtain ⟨ι, D, atoms, _⟩ := atom_decomposition_aux G J.card J le_rfl ne
  refine ⟨ι, D, fun t => atom_chordal_complete (atoms t) ?_⟩
  intro p n hole
  exact chordal p n (hole_mono G (D.bag_sub t) hole)

end

end EHFPaper
