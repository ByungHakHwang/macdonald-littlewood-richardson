import QtSelection.ContentRule.Strands

/-!
# Coordinates at the roots of the forest of strands

The strands of a component have the same value for every labelling in the support cone.
At a split edge, the value of the undivided strand is the sum of the values of the two
strands at the other end. So the values at the components without an undivided strand,
the roots, are coordinates of the support cone, and all nonnegative values occur. Since a
tree has one more vertex than edges, sums over the roots are differences of sums over the
strands and over the unit edges. Finally, we show that the crossings of the labellings
with only one nonzero coordinate, which is one, do not form a cycle.
-/

noncomputable section

namespace QtSelection.ContentRule

open QtSelection.LR QtSelection.LR.Hive QtSelection.LR.Hive.Measure QtSelection.LR.Hive.Fulton
  QtSelection.LR.Hive.Fulton.UnitHexagon QtSelection.LR.Hive.Saturation Relation

variable {n : ℕ}

/-- The coordinates of the labellings in the support cone of `f` at the roots. -/
structure RootCoordinates (f : Vertex n → ℝ) where
  Root : Type
  [fintype : Fintype Root]
  value : Root → (Vertex n → ℝ) → ℝ
  value_pos : ∀ r, 0 < value r f
  value_nonneg : ∀ g ∈ supportCone f, ∀ r, 0 ≤ value r g
  value_add : ∀ g ∈ supportCone f, ∀ g' ∈ supportCone f, ∀ r,
    value r (g + g') = value r g + value r g'
  value_smul : ∀ (c : ℝ), 0 ≤ c → ∀ g ∈ supportCone f, ∀ r, value r (c • g) = c * value r g
  integral : ∀ g : Vertex n → ℤ, (fun p ↦ (g p : ℝ)) ∈ supportCone f →
    ∀ r, ∃ k : ℤ, value r (fun p ↦ (g p : ℝ)) = k
  injective : ∀ g ∈ supportCone f, ∀ g' ∈ supportCone f, (∀ r, value r g = value r g') → g = g'
  realize : ∀ c : Root → ℝ, (∀ r, 0 ≤ c r) → ∃ g ∈ supportCone f, ∀ r, value r g = c r
  support : ∀ g ∈ supportCone f, ∀ g' ∈ supportCone g, ∀ r, value r g = 0 → value r g' = 0
  sum_value : ∀ g ∈ supportCone f,
    ∑ r, value r g = ∑ p, (flux g p - max (-flux g p) 0)
  sum_mul : ∀ g ∈ supportCone f, ∀ g' ∈ supportCone f, ∑ r, value r g * value r g' =
    ∑ p, (flux g p * flux g' p + ∑ d, (through g p d * through g' p d -
      weight g p (false, d) * weight g' p (false, d)))

attribute [instance] RootCoordinates.fintype

/-- The value of `g` is one at one root and zero at all others. -/
def RootCoordinates.IsUnit {f : Vertex n → ℝ} (R : RootCoordinates f) (g : Vertex n → ℝ) : Prop :=
  g ∈ supportCone f ∧ ∃ r, R.value r g = 1 ∧ ∀ r', r' ≠ r → R.value r' g = 0

namespace Strands

section Forest

variable {V E : Type*} [Fintype V] [Fintype E] {G : SimpleGraph V} [Fintype G.ConnectedComponent]

open Classical in
/-- In a forest, a sum over the vertices is a sum over the edges plus a sum over the components,
if the summand depends only on the component. -/
private theorem sum_forest (hG : G.IsAcyclic) (u v : E → V) (hAdj : ∀ e, G.Adj (u e) (v e))
    (hInj : ∀ e e', s(u e, v e) = s(u e', v e') → e = e')
    (hSurj : ∀ x y, G.Adj x y → ∃ e, s(u e, v e) = s(x, y)) (F : G.ConnectedComponent → ℝ) :
    ∑ x, F (G.connectedComponentMk x) =
      ∑ e, F (G.connectedComponentMk (u e)) + ∑ C, F C := by
  rw [← Finset.sum_fiberwise Finset.univ G.connectedComponentMk,
    ← Finset.sum_fiberwise Finset.univ fun e ↦ G.connectedComponentMk (u e),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ congrArg F (Finset.mem_filter.mp hx).2,
    Finset.sum_congr rfl fun e he ↦ congrArg F (Finset.mem_filter.mp he).2,
    Finset.sum_const, Finset.sum_const, ← succ_nsmul]
  congr 1
  have hv {e : E} (he : G.connectedComponentMk (u e) = C) : G.connectedComponentMk (v e) = C :=
    (SimpleGraph.ConnectedComponent.sound (hAdj e).symm.reachable).trans he
  have hV : (Finset.univ.filter fun x ↦ G.connectedComponentMk x = C).card = Fintype.card C :=
    (Fintype.card_subtype _).symm
  rw [hV, ← (hG.isTree_connectedComponent C).card_edgeFinset]
  congr 1
  symm
  refine Finset.card_bij (fun e he ↦ s(⟨u e, (Finset.mem_filter.mp he).2⟩,
    ⟨v e, hv (Finset.mem_filter.mp he).2⟩)) (fun e he ↦ ?_) (fun e he e' he' h ↦ ?_) fun e he ↦ ?_
  · exact SimpleGraph.mem_edgeFinset.mpr (hAdj e)
  · exact hInj e e' (by simpa using congrArg (Sym2.map Subtype.val) h)
  · induction e using Sym2.ind with
    | h x y =>
      obtain ⟨e, he'⟩ := hSurj x y (SimpleGraph.mem_edgeFinset.mp he)
      have hu : G.connectedComponentMk (u e) = C := by
        rcases Sym2.eq_iff.mp he' with h | h
        exacts [h.1 ▸ x.2, h.1 ▸ y.2]
      refine ⟨e, by simp [hu], ?_⟩
      rcases Sym2.eq_iff.mp he' with h | h
      · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
      · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩)

end Forest

variable {f g g' : Vertex n → ℝ} {x y z : Strand f} {a b c : Fin 6}

section Values

private theorem supportCone_trans (hg : g ∈ supportCone f) (hg' : g' ∈ supportCone g) :
    g' ∈ supportCone f := ⟨hg'.1, fun p e h ↦ hg'.2 p e (hg.2 p e h)⟩

/-- A strand that vanishes for `g` vanishes for all labellings in the cone of `g`. -/
private theorem strandValue_eq_zero (hf : IsRigid f) (hg : g ∈ supportCone f)
    (hg' : g' ∈ supportCone g) {p : Vertex n} {k : Option EdgeOrientation}
    (h : strandValue g p k = 0) : strandValue g' p k = 0 := by
  have hg'' := supportCone_trans hg hg'
  cases k with
  | some d =>
    rw [strandValue_eq hf.mem hf.missing hg] at h
    rw [strandValue_eq hf.mem hf.missing hg'']
    exact hg'.2 _ _ h
  | none =>
    obtain ⟨⟨b, d⟩, hz⟩ := hf.missing p
    have hb := hg.2 _ _ hz
    have hw (b') := weight_eq_edgeValue hf.mem hf.missing hg p (b', d)
    have hw' (b') := weight_eq_edgeValue hf.mem hf.missing hg'' p (b', d)
    simp only [edgeValue, h, ite_self, add_zero] at hw
    have h₀ (b') : weight g' p (b', d) = 0 := hg'.2 _ _ ((hw b').trans ((hw b).symm.trans hb))
    have h₁ := (hw' (fluxSign f p)).symm.trans (h₀ _)
    have h₂ := (hw' (!fluxSign f p)).symm.trans (h₀ _)
    simp only [edgeValue, ite_true, Bool.not_eq_self, ite_false, add_zero] at h₁ h₂
    rwa [h₂, zero_add] at h₁

private theorem value_nonneg (hg : g ∈ supportCone f) (x : Strand f) : 0 ≤ x.value g :=
  strandValue_nonneg hg _ _

/-- A half-edge that belongs to only one strand has the value of this strand. -/
private theorem edgeValue_of_single {u : Vertex n → Option EdgeOrientation → ℝ}
    (hu : ∀ p k, ¬ 0 < strandValue f p k → u p k = 0) (h : x.Uses a) (hs : Single x a) :
    edgeValue f u x.point (radialHalfEdge a) = u x.val.1 x.val.2 := by
  obtain ⟨⟨p, k⟩, hx⟩ := x
  unfold edgeValue
  cases k with
  | none =>
    rw [ite_eq_left (show _ = _ from h), hu, zero_add]
    exact fun hpos ↦ absurd (hs ⟨(p, some (radialHalfEdge a).2), hpos⟩ rfl rfl) (by simp)
  | some d =>
    obtain rfl : (radialHalfEdge a).2 = d := h
    split_ifs with hb
    · rw [hu p none fun hpos ↦ absurd (hs ⟨(p, none), hpos⟩ rfl hb) (by simp), add_zero]
    · exact add_zero _

private theorem edgeValue_of_ne (u : Vertex n → Option EdgeOrientation → ℝ) (hx : x.Uses a)
    (hy : y.Uses a) (h : x.point = y.point) (hne : x ≠ y) :
    edgeValue f u x.point (radialHalfEdge a) = u x.val.1 x.val.2 + u y.val.1 y.val.2 := by
  wlog hk : x.val.2 = none ∧ y.val.2 = some (radialHalfEdge a).2 generalizing x y
  · rw [h, add_comm]
    exact this hy hx h.symm hne.symm
      (((eq_or_none_or_none hx hy h).resolve_left hne).resolve_left hk)
  obtain ⟨⟨p, k⟩, _⟩ := x
  obtain ⟨⟨q, l⟩, _⟩ := y
  obtain rfl : p = q := h
  obtain ⟨rfl, rfl⟩ := hk
  rw [edgeValue, ite_eq_left (show _ = _ from hx), add_comm]

private theorem strandValue_eq_zero_of_not_pos (hf : IsRigid f) (hg : g ∈ supportCone f)
    (p : Vertex n) (k : Option EdgeOrientation) (h : ¬ 0 < strandValue f p k) :
    strandValue g p k = 0 :=
  have h0 := self_mem_supportCone hf.mem
  strandValue_eq_zero hf h0 hg (le_antisymm (not_lt.mp h) (strandValue_nonneg h0 _ _))

private theorem weight_of_single (hf : IsRigid f) (hg : g ∈ supportCone f) (h : x.Uses a)
    (hs : Single x a) : weight g x.point (radialHalfEdge a) = x.value g := by
  rw [weight_eq_edgeValue hf.mem hf.missing hg,
    edgeValue_of_single (strandValue_eq_zero_of_not_pos hf hg) h hs]

private theorem Joined.weight_eq (h : Joined x a y) (g : Vertex n → ℝ) :
    weight g x.point (radialHalfEdge a) = weight g y.point (radialHalfEdge (a + 3)) := by
  rw [weight_step h.step, radialHalfEdge_opposite]

private theorem Linked.value_eq (hf : IsRigid f) (h : Linked x a y) (hg : g ∈ supportCone f) :
    x.value g = y.value g := by
  rw [← weight_of_single hf hg h.left h.single_left, h.weight_eq,
    weight_of_single hf hg h.right h.single_right]

private theorem Splits.value_eq (hf : IsRigid f) (h : Splits x a y z) (hg : g ∈ supportCone f) :
    x.value g = y.value g + z.value g := by
  rw [← weight_of_single hf hg h.left.left (h.single hf), h.left.weight_eq,
    weight_eq_edgeValue hf.mem hf.missing hg,
    edgeValue_of_ne _ h.left.right h.right.right h.point_eq h.ne]

private theorem exists_uses (hf : IsRigid f) {p : Vertex n}
    (h : 0 < weight f p (radialHalfEdge a)) : ∃ x : Strand f, x.point = p ∧ x.Uses a := by
  rw [weight_eq_edgeValue hf.mem hf.missing (self_mem_supportCone hf.mem), edgeValue] at h
  by_cases h₁ : 0 < strandValue f p (some (radialHalfEdge a).2)
  · exact ⟨⟨(p, _), h₁⟩, rfl, rfl⟩
  · split_ifs at h with h₂
    · exact ⟨⟨(p, none), by linarith⟩, rfl, h₂⟩
    · exact (h₁ (by linarith)).elim

private theorem exists_joined (hf : IsRigid f) (h : x.Uses a) {q : Vertex n}
    (hq : UnitHalfEdgeStep x.point q (radialHalfEdge a)) : ∃ y, y.point = q ∧ Joined x a y := by
  have hw := weight_pos hf h
  rw [weight_step hq, ← radialHalfEdge_opposite] at hw
  obtain ⟨y, rfl, hy⟩ := exists_uses hf hw
  exact ⟨y, rfl, h, hy, hq⟩

private theorem exists_ne_of_not_single (h : ¬ Single x a) :
    ∃ y, y.point = x.point ∧ y.Uses a ∧ x ≠ y := by
  simp only [Single, not_forall] at h
  obtain ⟨y, h₁, h₂, h₃⟩ := h
  exact ⟨y, h₁, h₂, Ne.symm h₃⟩

/-- A unit edge in the support is an edge of the graph, or it splits at one of its ends. -/
private theorem Joined.cases (h : Joined x a y) :
    Linked x a y ∨ (∃ z, Splits x a y z) ∨ ∃ z, Splits y (a + 3) x z := by
  by_cases hy : Single y (a + 3)
  · by_cases hx : Single x a
    · exact .inl ⟨h, hx, hy⟩
    · obtain ⟨z, hz, hz', hne⟩ := exists_ne_of_not_single hx
      exact .inr (.inr ⟨z, h.symm, ⟨h.right, (add_three_add_three a).symm ▸ hz',
        hz ▸ h.symm.step⟩, hne⟩)
  · obtain ⟨z, hz, hz', hne⟩ := exists_ne_of_not_single hy
    exact .inr (.inl ⟨z, h, ⟨h.left, hz', hz ▸ h.step⟩, hne⟩)

end Values

section Components

/-- The component of a strand in the graph. -/
private abbrev comp (x : Strand f) : (graph f).ConnectedComponent :=
  (graph f).connectedComponentMk x

/-- The common value of the strands of a component. -/
private def compValue (g : Vertex n → ℝ) (C : (graph f).ConnectedComponent) : ℝ := C.out.value g

private theorem value_eq_of_reachable (hf : IsRigid f) (hg : g ∈ supportCone f)
    (h : (graph f).Reachable x y) : x.value g = y.value g := by
  obtain ⟨P⟩ := h
  induction P with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨a, ha⟩ := graph_adj.mp h
    exact (ha.value_eq hf hg).trans ih

private theorem compValue_comp (hf : IsRigid f) (hg : g ∈ supportCone f) (x : Strand f) :
    compValue g (comp x) = x.value g :=
  value_eq_of_reachable hf hg (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (comp x)))

/-- A component is a root if no edge splits a strand of this component. -/
private def IsRoot (C : (graph f).ConnectedComponent) : Prop :=
  ∀ x a y z, Splits x a y z → comp x ≠ C

private theorem exists_splits {C : (graph f).ConnectedComponent} (h : ¬ IsRoot C) :
    ∃ x a y z, Splits x a y z ∧ comp x = C := by
  simpa only [IsRoot, not_forall, not_not, exists_prop] using h

private theorem wellFounded_compValue (f : Vertex n → ℝ) :
    WellFounded fun C D : (graph f).ConnectedComponent ↦ compValue f C < compValue f D :=
  let _ : IsTrans (graph f).ConnectedComponent fun C D ↦ compValue f C < compValue f D :=
    ⟨fun _ _ _ ↦ lt_trans⟩
  let _ : Std.Irrefl fun C D : (graph f).ConnectedComponent ↦ compValue f C < compValue f D :=
    ⟨fun _ ↦ lt_irrefl _⟩
  Finite.wellFounded_of_trans_of_irrefl _

private theorem Splits.compValue_lt (hf : IsRigid f) (h : Splits x a y z) {w : Strand f}
    (hw : (graph f).Reachable w x) : compValue f (comp y) < compValue f (comp w) := by
  have h0 := self_mem_supportCone hf.mem
  rw [compValue_comp hf h0, compValue_comp hf h0, value_eq_of_reachable hf h0 hw,
    h.value_eq hf h0]
  exact lt_add_of_pos_right _ z.property

/-- A positive value in a component that is not a root is passed on at the split edge. -/
private theorem exists_splits_pos (hf : IsRigid f) (hg : g ∈ supportCone f) (hx : 0 < x.value g)
    (h : ¬ IsRoot (comp x)) :
    ∃ w a y z, Splits w a y z ∧ (graph f).Reachable x w ∧ 0 < y.value g := by
  obtain ⟨w, a, y, z, hS, hw⟩ := exists_splits h
  have hR := SimpleGraph.ConnectedComponent.exact hw.symm
  rw [value_eq_of_reachable hf hg hR, hS.value_eq hf hg] at hx
  by_cases hy : 0 < y.value g
  · exact ⟨w, a, y, z, hS, hR, hy⟩
  · exact ⟨w, a, z, y, hS.symm, hR, by linarith⟩

/-- From a positive strand a walk leads down to the positive root. -/
private theorem exists_leads_root (hf : IsRigid f) (hg : g ∈ supportCone f)
    {R : (graph f).ConnectedComponent} (hR : ∀ C, IsRoot C → 0 < compValue g C → C = R)
    (x : Strand f) (a : Fin 6) (hx : 0 < x.value g) (ha : Enters x a) (hE : IsEnd x a)
    (hS : ¬ (x.Uses a ∧ Single x a)) : ∃ y b, comp y = R ∧ Leads x a y b ∧ IsEnd y b := by
  generalize hC : comp x = C
  induction C using (wellFounded_compValue f).induction generalizing x a with
  | h C ih =>
    subst hC
    by_cases h : IsRoot (comp x)
    · exact ⟨x, a, hR _ h (by rwa [compValue_comp hf hg]), .inl ⟨rfl, rfl⟩, hE⟩
    obtain ⟨w, c, y, z, hw, hxw, hy⟩ := exists_splits_pos hf hg hx h
    obtain ⟨b, hb, hb'⟩ := leads_of_reachable hf hxw ha hE
    have hcb : c ≠ b := by
      rintro rfl
      rcases hb' with ⟨rfl, rfl⟩ | hb'
      · exact hS ⟨hw.left.left, hw.single hf⟩
      · exact hb' hw.isEnd
    obtain ⟨u, e, hu, hL, hu'⟩ := ih _ (hw.compValue_lt hf hxw) y (c + 3) hy
      (enters_of_uses hf hw.left.right) hw.isEnd_right (fun h' ↦ hw.not_single_right h'.2) rfl
    exact ⟨u, e, hu,
      (hb.trans (hw.left.leads hf (hb.enters hf ha c hw.left.left hcb))).trans hL, hu'⟩

/-- From the positive root a walk leads up to every positive strand. -/
private theorem exists_leads_of_root (hf : IsRigid f) (hg : g ∈ supportCone f)
    {R : (graph f).ConnectedComponent} (hR : ∀ C, IsRoot C → 0 < compValue g C → C = R)
    {u : Strand f} {e : Fin 6} (hu : comp u = R) (he : Enters u e) (hE : IsEnd u e)
    (y : Strand f) (hy : 0 < y.value g) : ∃ b, Leads u e y b := by
  generalize hC : comp y = C
  induction C using (wellFounded_compValue f).induction generalizing y with
  | h C ih =>
    subst hC
    by_cases h : IsRoot (comp y)
    · have hy' := hR _ h (by rwa [compValue_comp hf hg])
      obtain ⟨b, hb, _⟩ := leads_of_reachable hf
        (SimpleGraph.ConnectedComponent.exact (hu.trans hy'.symm)) he hE
      exact ⟨b, hb⟩
    obtain ⟨w, c, x, z, hw, hyw, hx⟩ := exists_splits_pos hf hg hy h
    obtain ⟨b, hb⟩ := ih _ (hw.compValue_lt hf hyw) x hx rfl
    have hbc : AdmissibleTurn f x.point b (c + 3) := by
      by_cases hbc : c + 3 = b
      · exact hbc ▸ admissible_self hf hw.left.right hw.right.right hw.point_eq hw.ne
      · exact hb.enters hf he _ hw.left.right hbc
    have hc := hw.left.symm.leads hf hbc
    rw [add_three_add_three] at hc
    obtain ⟨b', hb', _⟩ :=
      leads_of_reachable hf hyw.symm (enters_of_uses hf hw.left.left) hw.isEnd
    exact ⟨b', (hb.trans hc).trans hb'⟩

/-- If a labelling has only one positive root, then any two different positive strands are joined by
a walk. -/
private theorem exists_transGen (hf : IsRigid f) (hg : g ∈ supportCone f)
    {R : (graph f).ConnectedComponent} (hR : ∀ C, IsRoot C → 0 < compValue g C → C = R)
    (hx : 0 < x.value g) (hy : 0 < y.value g) (hne : x ≠ y) (ha : Enters x a)
    (hxa : ¬ x.Uses a) : ∃ b, TransGen (WalkStep f) (x.point, a) (y.point, b) ∧ y.Uses b := by
  obtain ⟨u, e, hu, hL, hE⟩ := exists_leads_root hf hg hR x a hx ha
    (fun _ h ↦ hxa h.left) (fun h ↦ hxa h.1)
  obtain ⟨b, hb⟩ := exists_leads_of_root hf hg hR hu (hL.enters hf ha) hE y hy
  exact ⟨b, (hL.trans hb).resolve_left fun h ↦ hne h.1⟩

end Components

section Edges

/-- A unit edge in the support, given by its incoming half-edge. -/
private abbrev Edge (f : Vertex n → ℝ) := {e : Vertex n × Fin 6 //
  (radialHalfEdge e.2).1 = false ∧ 0 < weight f e.1 (radialHalfEdge e.2)}

/-- The unit edge `e` is the edge at the half-edge `a` of `x` that ends at `y`. -/
private def Edge.On (e : Edge f) (x : Strand f) (a : Fin 6) (y : Strand f) : Prop :=
  e.val = (x.point, a) ∨ e.val = (y.point, a + 3)

private theorem Edge.On.symm {e : Edge f} (h : e.On x a y) : e.On y (a + 3) x := by
  unfold Edge.On at *
  rw [add_three_add_three]
  exact h.symm

private theorem Edge.On.eq {e e' : Edge f} {y' : Strand f} (h : e.On x a y) (h' : e'.On x a y')
    (hy : Joined x a y) (hy' : Joined x a y') : e = e' := by
  have hp := step_unique hy.step hy'.step
  have hs := e.property.1
  have hs' := e'.property.1
  refine Subtype.ext ?_
  rcases h with h | h <;> rcases h' with h' | h'
  · rw [h, h']
  · simp only [h, h', radialHalfEdge_opposite] at hs hs'
    simp [hs] at hs'
  · simp only [h, h', radialHalfEdge_opposite] at hs hs'
    simp [hs'] at hs
  · rw [h, h', hp]

private theorem Joined.exists_on (hf : IsRigid f) (h : Joined x a y) :
    ∃ e : Edge f, e.On x a y := by
  cases hs : (radialHalfEdge a).1 with
  | false => exact ⟨⟨(x.point, a), hs, weight_pos hf h.left⟩, .inl rfl⟩
  | true =>
    refine ⟨⟨(y.point, a + 3), ?_, weight_pos hf h.right⟩, .inr rfl⟩
    rw [radialHalfEdge_opposite, hs]
    rfl

private theorem Edge.exists_on (hf : IsRigid f) (e : Edge f) :
    ∃ x a y, Joined x a y ∧ Single x a ∧ e.On x a y := by
  obtain ⟨⟨p, a⟩, hs, hw⟩ := e
  obtain ⟨x, rfl, hx⟩ := exists_uses hf hw
  dsimp only at hs hw
  obtain ⟨q, hq⟩ := exists_step (g := f) (p := x.point) (d := (radialHalfEdge a).2)
    (by rw [← hs]; exact hw.ne')
  obtain ⟨y, rfl, hy⟩ := exists_joined hf hx (by rw [← hs] at hq; exact hq)
  rcases hy.cases with h | ⟨z, h⟩ | ⟨z, h⟩
  · exact ⟨x, a, y, hy, h.single_left, .inl rfl⟩
  · exact ⟨x, a, y, hy, h.single hf, .inl rfl⟩
  · exact ⟨y, a + 3, x, hy.symm, h.single hf, Edge.On.symm (.inl rfl)⟩

private theorem Edge.On.cases {e : Edge f} {x' y' : Strand f} {a' : Fin 6} (h : e.On x a y)
    (h' : e.On x' a' y') (hy : Joined x a y) (hy' : Joined x' a' y') :
    (x.point = x'.point ∧ a = a') ∨ (x.point = y'.point ∧ a = a' + 3) := by
  rcases h with h | h <;> rcases h' with h' | h' <;>
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (h.symm.trans h') <;> dsimp only at h₁ h₂
  · exact .inl ⟨h₁, h₂⟩
  · exact .inr ⟨h₁, h₂⟩
  · exact .inr ⟨step_unique (h₁ ▸ hy.symm.step) (h₂ ▸ hy'.step),
      by rw [← h₂, add_three_add_three]⟩
  · obtain rfl := add_right_cancel h₂
    exact .inl ⟨step_unique (h₁ ▸ hy.symm.step) hy'.symm.step, rfl⟩

open Classical in
/-- The sum over the strands is the sum over the unit edges plus the sum over the roots, if the
summand depends only on the component. At an edge we use the strand that is alone at its end. -/
private theorem sum_strands (hf : IsRigid f) [Fintype (Strand f)] [Fintype (Edge f)]
    [Fintype {C : (graph f).ConnectedComponent // IsRoot C}] :
    ∃ t : Edge f → (graph f).ConnectedComponent,
      (∀ g ∈ supportCone f, ∀ e, weight g e.val.1 (radialHalfEdge e.val.2) = compValue g (t e)) ∧
      ∀ F : (graph f).ConnectedComponent → ℝ, ∑ x : Strand f, F (comp x) =
        ∑ e, F (t e) + ∑ C : {C : (graph f).ConnectedComponent // IsRoot C}, F C := by
  choose x a y hJ hS hO using Edge.exists_on hf
  refine ⟨fun e ↦ comp (x e), fun g hg e ↦ ?_, fun F ↦ ?_⟩
  · rw [compValue_comp hf hg, ← weight_of_single hf hg (hJ e).left (hS e)]
    rcases hO e with h | h
    · rw [h]
    · rw [h, (hJ e).weight_eq]
  let _ := Fintype.ofFinite (graph f).ConnectedComponent
  let L (e : Edge f) : Prop := Single (y e) (a e + 3)
  have hL (e) (he : L e) : Linked (x e) (a e) (y e) := ⟨hJ e, hS e, he⟩
  have hN (e) (he : ¬ L e) : ∃ z, Splits (x e) (a e) (y e) z := by
    obtain ⟨z, hz, hz', hne⟩ := exists_ne_of_not_single he
    exact ⟨z, hJ e, ⟨(hJ e).left, hz', hz ▸ (hJ e).step⟩, hne⟩
  have hForest := sum_forest (isAcyclic_graph hf) (fun e : {e // L e} ↦ x e) (fun e ↦ y e)
    (fun e ↦ ⟨_, hL e e.2⟩) (fun e e' h ↦ Subtype.ext ?_) (fun w v h ↦ ?_) F
  · have hNodes : ∑ e : {e // ¬ L e}, F (comp (x e)) =
        ∑ C : {C : (graph f).ConnectedComponent // ¬ IsRoot C}, F C := by
      have hR (e : {e // ¬ L e}) : ¬ IsRoot (comp (x e)) := by
        obtain ⟨z, hz⟩ := hN e e.2
        exact fun h ↦ h _ _ _ _ hz rfl
      refine Fintype.sum_bijective (fun e : {e // ¬ L e} ↦ (⟨comp (x e), hR e⟩ :
        {C : (graph f).ConnectedComponent // ¬ IsRoot C})) ⟨fun e e' h ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
        _ _ fun _ ↦ rfl
      · obtain ⟨z, hz⟩ := hN e e.2
        obtain ⟨z', hz'⟩ := hN e' e'.2
        obtain ⟨h₁, h₂⟩ := hz.unique hf hz'
          (SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val h))
        have he' := hO e'
        rw [← h₁, ← h₂] at he'
        exact Subtype.ext ((hO e).eq he' (hJ e) (h₁ ▸ h₂ ▸ hJ e'))
      · obtain ⟨w, c, v, z, hw, rfl⟩ := exists_splits hC
        obtain ⟨e, he⟩ := hw.left.exists_on hf
        rcases he.cases (hO e) hw.left (hJ e) with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
        · have hx : x e = w := hw.single hf _ h₁.symm (hJ e).left
          refine ⟨⟨e, fun he' ↦ hw.isEnd (y e) (hx ▸ hL e he')⟩, Subtype.ext (congrArg comp hx)⟩
        · have hy : y e = w := hw.single hf _ h₁.symm (hJ e).right
          exact (hw.isEnd (x e) (hy ▸ (hL e (by simpa only [L, hy] using hw.single hf)).symm)).elim
    rw [hForest, ← Fintype.sum_subtype_add_sum_subtype L, ← Fintype.sum_subtype_add_sum_subtype
      (fun C : (graph f).ConnectedComponent ↦ IsRoot C) F, hNodes, add_assoc]
    refine congrArg₂ _ rfl ((add_comm _ _).trans ?_)
    congr!
  · have hO' := hO e'
    have hJ' := hJ e'
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂] at hO' hJ'
      have ha : a e = a e' := (hL e e.2).eq (h₁ ▸ h₂ ▸ hL e' e'.2)
      exact (hO e).eq (ha ▸ hO') (hJ e) (ha ▸ hJ')
    · have hO'' := hO'.symm
      have hJ'' := hJ'.symm
      rw [← h₁, ← h₂] at hO'' hJ''
      have ha : a e = a e' + 3 := (hL e e.2).eq (h₁ ▸ h₂ ▸ (hL e' e'.2).symm)
      exact (hO e).eq (ha ▸ hO'') (hJ e) (ha ▸ hJ'')
  · obtain ⟨c, hc⟩ := graph_adj.mp h
    obtain ⟨e, he⟩ := hc.exists_on hf
    rcases he.cases (hO e) hc.toJoined (hJ e) with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
    · have hx : x e = w := hc.single_left _ h₁.symm (hJ e).left
      have hy : y e = v := hc.unique (hx ▸ hJ e)
      exact ⟨⟨e, by simpa only [L, hy] using hc.single_right⟩, by simp [hx, hy]⟩
    · have hy : y e = w := hc.single_left _ h₁.symm (hJ e).right
      have hx : x e = v := hc.unique (hy ▸ (hJ e).symm)
      exact ⟨⟨e, by simpa only [L, hy] using hc.single_left⟩, by simp [hx, hy, Sym2.eq_swap]⟩

end Edges

section Cone

private theorem supportCone_of_weight (h₀ : g (Vertex.origin n) = 0) (h : ∀ p e, 0 ≤ weight g p e)
    (hs : ∀ p e, weight f p e = 0 → weight g p e = 0) : g ∈ supportCone f := by
  refine ⟨(mem_positiveHiveLabels_iff_density_nonnegative h₀).mpr fun i ↦ ?_, hs⟩
  rw [← weight_eq_density (index_firstHalfEdge i)]
  exact h _ _

private theorem add_mem (hg : g ∈ supportCone f) (hg' : g' ∈ supportCone f) :
    g + g' ∈ supportCone f := by
  refine supportCone_of_weight ?_ (fun p e ↦ ?_) fun p e h ↦ ?_
  · rw [Pi.add_apply, (Cone.mem_positiveHiveLabels_iff.mp hg.1).1,
      (Cone.mem_positiveHiveLabels_iff.mp hg'.1).1, add_zero]
  · rw [weight_add]
    exact add_nonneg (weight_nonneg hg.1 p e) (weight_nonneg hg'.1 p e)
  · rw [weight_add, hg.2 p e h, hg'.2 p e h, add_zero]

private theorem smul_mem {c : ℝ} (hc : 0 ≤ c) (hg : g ∈ supportCone f) : c • g ∈ supportCone f := by
  refine supportCone_of_weight ?_ (fun p e ↦ ?_) fun p e h ↦ ?_
  · rw [Pi.smul_apply, (Cone.mem_positiveHiveLabels_iff.mp hg.1).1, smul_zero]
  · rw [weight_smul]
    exact mul_nonneg hc (weight_nonneg hg.1 p e)
  · rw [weight_smul, hg.2 p e h, mul_zero]

private theorem strandValue_add (hf : IsRigid f) (hg : g ∈ supportCone f) (hg' : g' ∈ supportCone f)
    (p : Vertex n) (k : Option EdgeOrientation) :
    strandValue (g + g') p k = strandValue g p k + strandValue g' p k := by
  simp only [strandValue_eq hf.mem hf.missing hg, strandValue_eq hf.mem hf.missing hg',
    strandValue_eq hf.mem hf.missing (add_mem hg hg'), weight_add]
  cases k
  · ring
  · rfl

private theorem strandValue_smul (hf : IsRigid f) {c : ℝ} (hc : 0 ≤ c) (hg : g ∈ supportCone f)
    (p : Vertex n) (k : Option EdgeOrientation) :
    strandValue (c • g) p k = c * strandValue g p k := by
  simp only [strandValue_eq hf.mem hf.missing hg,
    strandValue_eq hf.mem hf.missing (smul_mem hc hg), weight_smul]
  cases k
  · ring
  · rfl

private theorem exists_int_strandValue (hf : IsRigid f) {g : Vertex n → ℤ}
    (hg : (fun p ↦ (g p : ℝ)) ∈ supportCone f) (p : Vertex n) (k : Option EdgeOrientation) :
    ∃ m : ℤ, strandValue (fun p ↦ (g p : ℝ)) p k = m := by
  rw [strandValue_eq hf.mem hf.missing hg]
  cases k with
  | some d => exact exists_int_weight g _ _
  | none =>
    obtain ⟨i, hi⟩ := exists_int_weight g p (fluxSign f p, .vertical)
    obtain ⟨j, hj⟩ := exists_int_weight g p (!fluxSign f p, .vertical)
    exact ⟨i - j, by simp only [hi, hj, Int.cast_sub]⟩

end Cone

section Roots

/-- The values at the roots determine the labelling. -/
private theorem eq_of_compValue (hf : IsRigid f) (hg : g ∈ supportCone f) (hg' : g' ∈ supportCone f)
    (h : ∀ C : (graph f).ConnectedComponent, IsRoot C → compValue g C = compValue g' C) :
    g = g' := by
  have hC (C : (graph f).ConnectedComponent) : compValue g C = compValue g' C := by
    induction C using (wellFounded_compValue f).induction with
    | h C ih =>
      by_cases hC : IsRoot C
      · exact h C hC
      obtain ⟨x, a, y, z, hS, rfl⟩ := exists_splits hC
      have hy := ih _ (hS.compValue_lt hf .rfl)
      have hz := ih _ (hS.symm.compValue_lt hf .rfl)
      rw [compValue_comp hf hg, compValue_comp hf hg'] at hy hz ⊢
      rw [hS.value_eq hf hg, hS.value_eq hf hg', hy, hz]
  have hV (p k) : strandValue g p k = strandValue g' p k := by
    by_cases hp : 0 < strandValue f p k
    · have := hC (comp ⟨(p, k), hp⟩)
      rwa [compValue_comp hf hg, compValue_comp hf hg'] at this
    · rw [strandValue_eq_zero_of_not_pos hf hg p k hp, strandValue_eq_zero_of_not_pos hf hg' p k hp]
  refine eq_of_weight hg hg' fun p e ↦ ?_
  rw [weight_eq_edgeValue hf.mem hf.missing hg, weight_eq_edgeValue hf.mem hf.missing hg',
    edgeValue, edgeValue, hV, hV]

/-- Values at the roots extend to all components, additively at every split edge. -/
private theorem exists_extension (hf : IsRigid f)
    (c : {C : (graph f).ConnectedComponent // IsRoot C} → ℝ) (hc : ∀ r, 0 ≤ c r) :
    ∃ V : (graph f).ConnectedComponent → ℝ, (∀ C, 0 ≤ V C) ∧
      (∀ C, V C.val = c C) ∧
      ∀ x a y z, Splits x a y z → V (comp x) = V (comp y) + V (comp z) := by
  classical
  have hS (C : (graph f).ConnectedComponent) (h : ¬ IsRoot C) : ∃ D E,
      compValue f D < compValue f C ∧ compValue f E < compValue f C ∧
      ∀ x a y z, Splits x a y z → comp x = C → ∀ V : (graph f).ConnectedComponent → ℝ,
        V D + V E = V (comp y) + V (comp z) := by
    obtain ⟨x, a, y, z, hS, rfl⟩ := exists_splits h
    refine ⟨comp y, comp z, hS.compValue_lt hf .rfl, hS.symm.compValue_lt hf .rfl,
      fun x' a' y' z' hS' hx' V ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := hS'.unique hf hS (SimpleGraph.ConnectedComponent.exact hx')
    rcases hS.eq_or_eq hS'.left with rfl | rfl <;> rcases hS.eq_or_eq hS'.right with rfl | rfl
    · exact (hS'.ne rfl).elim
    · rfl
    · exact add_comm _ _
    · exact (hS'.ne rfl).elim
  choose D E hD hE hDE using hS
  let V := (wellFounded_compValue f).fix fun C V ↦
    if h : IsRoot C then c ⟨C, h⟩ else V (D C h) (hD C h) + V (E C h) (hE C h)
  have hV (C) : V C = if h : IsRoot C then c ⟨C, h⟩ else V (D C h) + V (E C h) :=
    (wellFounded_compValue f).fix_eq _ C
  refine ⟨V, fun C ↦ ?_, fun C ↦ by rw [hV, dite_eq_left C.property], fun x a y z h ↦ ?_⟩
  · induction C using (wellFounded_compValue f).induction with
    | h C ih =>
      rw [hV]
      split_ifs with h
      exacts [hc _, add_nonneg (ih _ (hD C h)) (ih _ (hE C h))]
  · have hx : ¬ IsRoot (comp x) := fun hx ↦ hx _ _ _ _ h rfl
    rw [hV, dite_eq_right hx, hDE _ hx _ _ _ _ h rfl]

/-- All nonnegative values at the roots occur. -/
private theorem exists_compValue (hf : IsRigid f)
    (c : {C : (graph f).ConnectedComponent // IsRoot C} → ℝ)
    (hc : ∀ r, 0 ≤ c r) : ∃ g ∈ supportCone f, ∀ r, compValue g r.val = c r := by
  classical
  obtain ⟨V, hPos, hRoot, hAdd⟩ := exists_extension hf c hc
  let u (p : Vertex n) (k : Option EdgeOrientation) : ℝ :=
    if h : 0 < strandValue f p k then V (comp ⟨(p, k), h⟩) else 0
  have hu (p k) (h : ¬ 0 < strandValue f p k) : u p k = 0 := dite_eq_right h
  have hx (x : Strand f) : u x.val.1 x.val.2 = V (comp x) := dite_eq_left x.property
  have hu0 (p k) : 0 ≤ u p k := by
    unfold u
    split_ifs
    exacts [hPos _, le_rfl]
  have hZero (p e) (h : weight f p e = 0) : edgeValue f u p e = 0 := by
    have h0 := self_mem_supportCone hf.mem
    rw [weight_eq_edgeValue hf.mem hf.missing h0, edgeValue] at h
    have h₁ := strandValue_nonneg h0 p (some e.2)
    have h₂ := strandValue_nonneg h0 p none
    unfold edgeValue
    split_ifs at h ⊢ with hs
    · rw [hu _ _ (by linarith), hu _ _ (by linarith), add_zero]
    · rw [hu _ _ (by linarith), add_zero]
  have hLinked {x y : Strand f} {a} (h : Linked x a y) : edgeValue f u x.point (radialHalfEdge a) =
      edgeValue f u y.point (radialHalfEdge (a + 3)) := by
    rw [edgeValue_of_single hu h.left h.single_left, edgeValue_of_single hu h.right h.single_right,
      hx, hx, show comp x = comp y from
        SimpleGraph.ConnectedComponent.sound (graph_adj.mpr ⟨a, h⟩).reachable]
  have hSplits {x y z : Strand f} {a} (h : Splits x a y z) :
      edgeValue f u x.point (radialHalfEdge a) =
        edgeValue f u y.point (radialHalfEdge (a + 3)) := by
    rw [edgeValue_of_single hu h.left.left (h.single hf),
      edgeValue_of_ne u h.left.right h.right.right h.point_eq h.ne, hx, hx, hx, hAdd _ _ _ _ h]
  have hNonneg (p e) : 0 ≤ edgeValue f u p e := by
    unfold edgeValue
    split_ifs
    exacts [add_nonneg (hu0 _ _) (hu0 _ _), add_nonneg (hu0 _ _) le_rfl]
  have hBalanced (p) : VertexHalfEdge.Balanced (edgeValue f u p) := fun d d' ↦ by
    simp only [edgeValue, add_sub_add_left_eq_sub]
  have hStep (p q e) (h : UnitHalfEdgeStep p q e) :
      edgeValue f u p e = edgeValue f u q (!e.1, e.2) := by
    obtain ⟨a, rfl⟩ := radialHalfEdge_bijective.2 e
    by_cases hw : weight f p (radialHalfEdge a) = 0
    · rw [hZero _ _ hw, hZero _ _ ((weight_step h f).symm.trans hw)]
    obtain ⟨x, rfl, hxa⟩ := exists_uses hf (lt_of_le_of_ne (weight_nonneg hf.mem _ _) (Ne.symm hw))
    obtain ⟨y, rfl, hy⟩ := exists_joined hf hxa h
    rw [← radialHalfEdge_opposite]
    rcases hy.cases with h | ⟨z, h⟩ | ⟨z, h⟩
    · exact hLinked h
    · exact hSplits h
    · have := hSplits h
      rwa [add_three_add_three, eq_comm] at this
  obtain ⟨g, hg, hW⟩ := exists_labels hNonneg hBalanced hZero hStep
  refine ⟨g, hg, fun r ↦ ?_⟩
  have hr : comp r.val.out = r.val := Quot.out_eq r.val
  rw [compValue, ← hRoot, ← hr, ← hx, hr, Strand.value, strandValue_eq hf.mem hf.missing hg]
  simp only [hW, edgeValue]
  split <;> simp_all

end Roots

section Sums

private theorem sum_subtype_of_zero {ι : Type*} [Fintype ι] {P : ι → Prop} [Fintype {i // P i}]
    (φ : ι → ℝ) (h : ∀ i, ¬ P i → φ i = 0) : ∑ i : {i // P i}, φ i = ∑ i, φ i := by
  classical
  have h0 : ∑ i : {i // ¬ P i}, φ i = 0 := Finset.sum_eq_zero fun i _ ↦ h _ i.property
  rw [← Fintype.sum_subtype_add_sum_subtype P φ, h0, add_zero]
  congr!

private theorem sum_strand [Fintype (Strand f)] (φ : Vertex n → Option EdgeOrientation → ℝ)
    (h : ∀ p k, ¬ 0 < strandValue f p k → φ p k = 0) :
    ∑ x : Strand f, φ x.val.1 x.val.2 = ∑ p, (φ p none + ∑ d, φ p (some d)) := by
  rw [sum_subtype_of_zero (fun z : Vertex n × Option EdgeOrientation ↦ φ z.1 z.2) fun z ↦ h _ _,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_option]

private theorem sum_edge (hf : IsRigid f) [Fintype (Edge f)]
    (φ : Vertex n → VertexHalfEdge EdgeOrientation → ℝ)
    (h : ∀ p e, weight f p e = 0 → φ p e = 0) :
    ∑ e : Edge f, φ e.val.1 (radialHalfEdge e.val.2) = ∑ p, ∑ d, φ p (false, d) := by
  let ψ (z : Vertex n × Fin 6) : ℝ :=
    if (radialHalfEdge z.2).1 = false then φ z.1 (radialHalfEdge z.2) else 0
  have hψ (e : Edge f) : φ e.val.1 (radialHalfEdge e.val.2) = ψ e :=
    (ite_eq_left e.property.1).symm
  simp only [hψ]
  rw [sum_subtype_of_zero ψ fun z hz ↦ ?_, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fin.sum_univ_six]
    change _ = ∑ d ∈ {.vertical, .horizontal, .diagonal}, φ p (false, d)
    simp [ψ, radialHalfEdge]
    ring
  · unfold ψ
    split_ifs with hs
    · exact h _ _ (le_antisymm (not_lt.mp fun hw ↦ hz ⟨hs, hw⟩) (weight_nonneg hf.mem _ _))
    · rfl

/-- Sums over the roots are sums over the strands minus sums over the unit edges. -/
private theorem sum_roots (hf : IsRigid f)
    [Fintype {C : (graph f).ConnectedComponent // IsRoot C}] :
    (∀ g ∈ supportCone f,
      ∑ r : {C : (graph f).ConnectedComponent // IsRoot C}, compValue g r.val =
        ∑ p, (|flux g p| + ∑ d, through g p d) - ∑ p, ∑ d, weight g p (false, d)) ∧
    ∀ g ∈ supportCone f, ∀ g' ∈ supportCone f,
      ∑ r : {C : (graph f).ConnectedComponent // IsRoot C}, compValue g r.val * compValue g' r.val =
        ∑ p, (|flux g p| * |flux g' p| + ∑ d, through g p d * through g' p d) -
          ∑ p, ∑ d, weight g p (false, d) * weight g' p (false, d) := by
  let _ := Fintype.ofFinite (Strand f)
  let _ := Fintype.ofFinite (Edge f)
  obtain ⟨t, ht, hSum⟩ := sum_strands hf
  refine ⟨fun g hg ↦ ?_, fun g hg g' hg' ↦ ?_⟩
  · have h := hSum (compValue g)
    simp only [compValue_comp hf hg, ← ht g hg] at h
    rw [sum_strand (strandValue g) (strandValue_eq_zero_of_not_pos hf hg),
      sum_edge hf (weight g) hg.2] at h
    exact (sub_eq_of_eq_add' h).symm
  · have h := hSum fun C ↦ compValue g C * compValue g' C
    simp only [compValue_comp hf hg, compValue_comp hf hg', ← ht g hg, ← ht g' hg'] at h
    rw [sum_strand (fun p k ↦ strandValue g p k * strandValue g' p k) fun p k hp ↦ by
        rw [strandValue_eq_zero_of_not_pos hf hg p k hp, zero_mul],
      sum_edge hf (fun p e ↦ weight g p e * weight g' p e) fun p e hp ↦ by
        rw [hg.2 p e hp, zero_mul]] at h
    exact (sub_eq_of_eq_add' h).symm

private theorem sum_compValue (hf : IsRigid f)
    [Fintype {C : (graph f).ConnectedComponent // IsRoot C}] (hg : g ∈ supportCone f) :
    ∑ r : {C : (graph f).ConnectedComponent // IsRoot C}, compValue g r.val =
      ∑ p, (flux g p - max (-flux g p) 0) := by
  rw [(sum_roots hf).1 g hg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [weight_false_eq, Finset.sum_add_distrib, Finset.sum_const]
  rw [show (Finset.univ : Finset EdgeOrientation).card = 3 from rfl]
  rcases le_total (flux g p) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]
    simp

private theorem sum_compValue_mul (hf : IsRigid f)
    [Fintype {C : (graph f).ConnectedComponent // IsRoot C}] (hg : g ∈ supportCone f)
    (hg' : g' ∈ supportCone f) :
    ∑ r : {C : (graph f).ConnectedComponent // IsRoot C}, compValue g r.val * compValue g' r.val =
      ∑ p, (flux g p * flux g' p + ∑ d, (through g p d * through g' p d -
        weight g p (false, d) * weight g' p (false, d))) := by
  rw [(sum_roots hf).2 g hg g' hg', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h : |flux g p| * |flux g' p| = flux g p * flux g' p := by
    rw [flux_sign hf.mem hf.missing hg p, flux_sign hf.mem hf.missing hg' p]
    split_ifs <;> simp
  rw [h, Finset.sum_sub_distrib, add_sub_assoc]

end Sums

/-- The coordinates given by the components of the graph of strands. -/
private def rootCoordinates (hf : IsRigid f) : RootCoordinates f where
  Root := {C : (graph f).ConnectedComponent // IsRoot C}
  fintype := Fintype.ofFinite _
  value r g := compValue g r.val
  value_pos r := r.val.out.property
  value_nonneg _ hg _ := value_nonneg hg _
  value_add _ hg _ hg' _ := strandValue_add hf hg hg' _ _
  value_smul _ hc _ hg _ := strandValue_smul hf hc hg _ _
  integral _ hg _ := exists_int_strandValue hf hg _ _
  injective _ hg _ hg' h := eq_of_compValue hf hg hg' fun C hC ↦ h ⟨C, hC⟩
  realize := exists_compValue hf
  support _ hg _ hg' _ := strandValue_eq_zero hf hg hg'
  sum_value _ hg :=
    let _ := Fintype.ofFinite {C : (graph f).ConnectedComponent // IsRoot C}
    sum_compValue hf hg
  sum_mul _ hg _ hg' :=
    let _ := Fintype.ofFinite {C : (graph f).ConnectedComponent // IsRoot C}
    sum_compValue_mul hf hg hg'

section Crossings

/-- A state of a walk at a crossing of `g` and `g'` on the strand of `g'`. -/
private def AtCrossing (g g' : Vertex n → ℝ) (s : Vertex n × Fin 6) : Prop :=
  ∃ d, 0 < through g s.1 d ∧ 0 < through g' s.1 d.ccw ∧ (radialHalfEdge s.2).2 = d.ccw

private theorem through_pos (hf : IsRigid f) (hg : g ∈ supportCone f) {p : Vertex n}
    {d : EdgeOrientation} (h : 0 < through g p d) : 0 < through f p d := by
  by_contra h'
  exact h.ne' (strandValue_eq_zero_of_not_pos hf hg p (some d) h')

/-- From a crossing of `g₂` and `g₃` a walk leads to a crossing of `g₁` and `g₂`. -/
private theorem AtCrossing.exists_transGen (hf : IsRigid f) {g₁ g₂ g₃ : Vertex n → ℝ}
    (h₁ : (rootCoordinates hf).IsUnit g₁) (h₂ : (rootCoordinates hf).IsUnit g₂)
    (h₃ : (rootCoordinates hf).IsUnit g₃) (h : Crosses g₁ g₂) {s : Vertex n × Fin 6}
    (hs : AtCrossing g₂ g₃ s) : ∃ t, AtCrossing g₁ g₂ t ∧ TransGen (WalkStep f) s t := by
  obtain ⟨p, d, h₁d, h₂d⟩ := h
  obtain ⟨q, a⟩ := s
  obtain ⟨d', h₂d', h₃d', ha⟩ := hs
  dsimp only at h₂d' h₃d' ha
  obtain ⟨hg₂, R, -, hR⟩ := h₂
  have hR' (C : (graph f).ConnectedComponent) (hC : IsRoot C) (hpos : 0 < compValue g₂ C) :
      C = R.val := by
    by_contra hne
    exact hpos.ne' (hR ⟨C, hC⟩ fun h ↦ hne (congrArg Subtype.val h))
  let x : Strand f := ⟨(q, some d'), through_pos hf hg₂ h₂d'⟩
  let y : Strand f := ⟨(p, some d.ccw), through_pos hf hg₂ h₂d⟩
  have hne : x ≠ y := by
    intro hxy
    obtain ⟨rfl, hd⟩ := Prod.ext_iff.mp (congrArg Subtype.val hxy)
    obtain rfl : d' = d.ccw := Option.some.inj hd
    obtain ⟨⟨b, e⟩, he⟩ := hf.missing q
    have h (d) (hd : 0 < through f q d) : 0 < weight f q (b, d) := by
      cases b
      exacts [hd.trans_le (min_le_right _ _), hd.trans_le (min_le_left _ _)]
    refine (?_ : 0 < weight f q (b, e)).ne' he
    have h₁ := h _ (through_pos hf h₁.1 h₁d)
    have h₂ := h _ (through_pos hf hg₂ h₂d)
    have h₃ := h _ (through_pos hf h₃.1 h₃d')
    cases d <;> cases e <;> first | exact h₁ | exact h₂ | exact h₃
  obtain ⟨b, hb, hyb⟩ := Strands.exists_transGen (x := x) (y := y) (a := a) hf hg₂ hR' h₂d' h₂d hne
    (fun c hc _ ↦ admissible_cross hf x.property (through_pos hf h₃.1 h₃d') ha hc)
    (fun h ↦ by
      have : d' = d'.ccw := Eq.trans (Eq.symm h) ha
      cases d' <;> cases this)
  exact ⟨(p, b), ⟨d, h₁d, h₂d, hyb⟩, hb⟩

/-- The crossings of the labellings with one nonzero coordinate do not form a cycle. -/
private theorem not_transGen_crosses (hf : IsRigid f) (g : Vertex n → ℝ) :
    ¬ TransGen (fun g g' ↦ (rootCoordinates hf).IsUnit g ∧ (rootCoordinates hf).IsUnit g' ∧
      Crosses g g') g g := by
  set r := fun g g' ↦ (rootCoordinates hf).IsUnit g ∧ (rootCoordinates hf).IsUnit g' ∧
    Crosses g g'
  let _ : IsTrans (Vertex n × Fin 6) fun t s ↦ TransGen (WalkStep f) s t :=
    ⟨fun _ _ _ h h' ↦ h'.trans h⟩
  let _ : Std.Irrefl fun t s : Vertex n × Fin 6 ↦ TransGen (WalkStep f) s t := ⟨hf.not_closed⟩
  have hWF := Finite.wellFounded_of_trans_of_irrefl
    fun t s : Vertex n × Fin 6 ↦ TransGen (WalkStep f) s t
  have key (s : Vertex n × Fin 6) :
      ∀ g₁ g₂, r g₁ g₂ → ReflTransGen r g₂ g₁ → ¬ AtCrossing g₁ g₂ s := by
    induction s using hWF.induction with
    | h s ih =>
      intro g₁ g₂ h h' hs
      obtain ⟨g₀, h₀, h₀'⟩ : ∃ g₀, r g₀ g₁ ∧ ReflTransGen r g₁ g₀ := by
        rcases h'.cases_tail with rfl | ⟨g₀, h₀, h₁⟩
        exacts [⟨_, h, .refl⟩, ⟨g₀, h₁, .head h h₀⟩]
      obtain ⟨t, ht, hst⟩ := hs.exists_transGen hf h₀.1 h.1 h.2.1 h₀.2.2
      exact ih t hst g₀ g₁ h₀ h₀' ht
  intro h
  obtain ⟨g', h₁, h₂⟩ := TransGen.tail'_iff.mp h
  obtain ⟨p, d, hd, hd'⟩ := h₂.2.2
  obtain ⟨a, ha⟩ := radialHalfEdge_bijective.2 (true, d.ccw)
  exact key (p, a) g' g h₂ h₁ ⟨d, hd, hd', congrArg Prod.snd ha⟩

end Crossings

end Strands

/-- Let `f` be a labelling with nonnegative densities whose support contains no closed walk with
admissible turns, and let one of the six half-edges at every lattice point have density zero. Then
the support cone of `f` has coordinates at the roots, and the crossings of the labellings with only
one nonzero coordinate, which is one, do not form a cycle. -/
theorem exists_rootCoordinates {f : Vertex n → ℝ} (hf : f ∈ Cone.positiveHiveLabels n)
    (hWalk : ∀ s, ¬ Relation.TransGen (WalkStep f) s s) (hMissing : ∀ p, ∃ e, weight f p e = 0) :
    ∃ R : RootCoordinates f, ∀ g,
      ¬ Relation.TransGen (fun g g' ↦ R.IsUnit g ∧ R.IsUnit g' ∧ Crosses g g') g g :=
  ⟨Strands.rootCoordinates ⟨hf, hMissing, hWalk⟩, Strands.not_transGen_crosses _⟩

end QtSelection.ContentRule
