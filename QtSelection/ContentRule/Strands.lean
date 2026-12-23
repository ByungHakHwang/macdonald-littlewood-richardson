import QtSelection.ContentRule.Walks
import QtSelection.LR.Hive.Measure.FiniteCoordinates
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Strands of a hive measure

If one of the six half-edges at a lattice point has density zero, then the densities at
this point are sums of the values of at most four strands. Three of them are straight,
and the fourth one contains three half-edges of the same sign. We join two strands if
they share a unit edge that belongs to no other strand. If the support contains no
closed walk with admissible turns, then the resulting graph is a forest, and each
component contains the undivided strand of at most one split edge.
-/

noncomputable section

namespace QtSelection.ContentRule.Strands

open QtSelection.LR QtSelection.LR.Hive QtSelection.LR.Hive.Measure QtSelection.LR.Hive.Fulton
  QtSelection.LR.Hive.Fulton.UnitHexagon QtSelection.LR.Hive.Saturation Relation

variable {n : ℕ} {f g : Vertex n → ℝ} {p q : Vertex n}

section Weights

theorem weight_eq_density {e : VertexHalfEdge EdgeOrientation} {i : DensityIndex n}
    (h : vertexHalfEdgeIndex p e = some i) (g : Vertex n → ℝ) : weight g p e = density g i := by
  rw [weight, LatticeDensities.vertexHalfEdgeWeight, h, Option.elim_some,
    LatticeDensities.fromLabels_atIndex]

private theorem weight_eq_zero_of_none {e : VertexHalfEdge EdgeOrientation}
    (h : vertexHalfEdgeIndex p e = none) (g : Vertex n → ℝ) : weight g p e = 0 := by
  rw [weight, LatticeDensities.vertexHalfEdgeWeight, h, Option.elim_none]

theorem weight_add (g g' : Vertex n → ℝ) (p : Vertex n) (e : VertexHalfEdge EdgeOrientation) :
    weight (g + g') p e = weight g p e + weight g' p e := by
  cases h : vertexHalfEdgeIndex p e with
  | none => simp only [weight_eq_zero_of_none h, add_zero]
  | some i =>
    simp only [weight_eq_density h]
    exact congrFun ((densityLinear n).map_add g g') i

theorem weight_smul (c : ℝ) (g : Vertex n → ℝ) (p : Vertex n)
    (e : VertexHalfEdge EdgeOrientation) : weight (c • g) p e = c * weight g p e := by
  cases h : vertexHalfEdgeIndex p e with
  | none => simp only [weight_eq_zero_of_none h, mul_zero]
  | some i =>
    simp only [weight_eq_density h]
    exact congrFun ((densityLinear n).map_smul c g) i

theorem weight_nonneg (hg : g ∈ Cone.positiveHiveLabels n) (p : Vertex n)
    (e : VertexHalfEdge EdgeOrientation) : 0 ≤ weight g p e := by
  cases h : vertexHalfEdgeIndex p e with
  | none => exact (weight_eq_zero_of_none h g).ge
  | some i => exact weight_eq_density h g ▸ density_nonnegative hg i

private theorem flux_eq (g : Vertex n → ℝ) (p : Vertex n) (d : EdgeOrientation) :
    flux g p = weight g p (true, d) - weight g p (false, d) :=
  LatticeDensities.vertexHalfEdgeWeight_balanced (LatticeDensities.supported_fromLabels g)
    (LatticeDensities.balanced_fromLabels g) p .vertical d

theorem exists_int_weight (g : Vertex n → ℤ) (p : Vertex n) (e : VertexHalfEdge EdgeOrientation) :
    ∃ k : ℤ, weight (fun p ↦ (g p : ℝ)) p e = k := by
  cases h : vertexHalfEdgeIndex p e with
  | none => exact ⟨0, by rw [weight_eq_zero_of_none h, Int.cast_zero]⟩
  | some i =>
    refine ⟨density g i, (weight_eq_density h _).trans ?_⟩
    have hv (j i : ℕ) : valueAt (fun p ↦ (g p : ℝ)) j i = ((valueAt g j i : ℤ) : ℝ) := by
      unfold valueAt
      split <;> simp
    cases i <;> simp only [density, verticalDensity, horizontalDensity, diagonalDensity,
      verticalSlack, horizontalSlack, diagonalSlack, leftRay, rightRay, diagonalRay,
      leftPart, rightPart, outputPart, hv] <;> split_ifs <;> push_cast <;> ring

private theorem step_true {d : EdgeOrientation} (h : UnitHalfEdgeStep p q (true, d)) :
    vertexHalfEdgeIndex p (true, d) = vertexHalfEdgeIndex q (false, d) := by
  obtain ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, hji⟩ := p
  obtain ⟨⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩, hji'⟩ := q
  change j ≤ i at hji
  change j' ≤ i' at hji'
  cases d <;> obtain ⟨h₁, h₂⟩ := h <;> dsimp only at h₁ h₂ <;> subst h₁ h₂ <;>
    simp only [vertexHalfEdgeIndex]
  all_goals rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  all_goals simp

private theorem step_index {e : VertexHalfEdge EdgeOrientation} (h : UnitHalfEdgeStep p q e) :
    vertexHalfEdgeIndex p e = vertexHalfEdgeIndex q (!e.1, e.2) := by
  obtain ⟨b, d⟩ := e
  cases b
  · exact (step_true h.symm).symm
  · exact step_true h

/-- The two half-edges of a unit edge have the same density. -/
theorem weight_step {e : VertexHalfEdge EdgeOrientation} (h : UnitHalfEdgeStep p q e)
    (g : Vertex n → ℝ) : weight g p e = weight g q (!e.1, e.2) := by
  rw [weight, weight, LatticeDensities.vertexHalfEdgeWeight, step_index h,
    LatticeDensities.vertexHalfEdgeWeight]

/-- An incoming half-edge in the support belongs to a unit edge. -/
theorem exists_step {d : EdgeOrientation} (h : weight g p (false, d) ≠ 0) :
    ∃ q, UnitHalfEdgeStep p q (false, d) := by
  obtain ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, hji⟩ := p
  change j ≤ i at hji
  have hne : vertexHalfEdgeIndex (n := n) ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, hji⟩ (false, d) ≠ none :=
    fun h' ↦ h (weight_eq_zero_of_none h' g)
  cases d <;> simp only [vertexHalfEdgeIndex] at hne <;> split_ifs at hne with h' <;>
    try exact (hne rfl).elim
  · exact ⟨Vertex.chart n j (i - 1) (by omega) (by omega), rfl, show i = i - 1 + 1 by omega⟩
  · exact ⟨Vertex.chart n (j - 1) i (by omega) (by omega), show j = j - 1 + 1 by omega, rfl⟩
  · exact ⟨Vertex.chart n (j + 1) (i + 1) (by omega) (by omega), rfl, rfl⟩

private theorem vertex_ext {p q : Vertex n} (h₁ : p.val.1.val = q.val.1.val)
    (h₂ : p.val.2.val = q.val.2.val) : p = q :=
  Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

theorem step_unique {q' : Vertex n} {e : VertexHalfEdge EdgeOrientation}
    (h : UnitHalfEdgeStep p q e) (h' : UnitHalfEdgeStep p q' e) : q = q' := by
  obtain ⟨b, d⟩ := e
  cases b <;> cases d <;> obtain ⟨h₁, h₂⟩ := h <;> obtain ⟨h₃, h₄⟩ := h' <;>
    exact vertex_ext (by omega) (by omega)

private theorem step_direction {e e' : VertexHalfEdge EdgeOrientation}
    (h : UnitHalfEdgeStep p q e) (h' : UnitHalfEdgeStep p q e') : e = e' := by
  obtain ⟨b, d⟩ := e
  obtain ⟨b', d'⟩ := e'
  cases b <;> cases d <;> obtain ⟨h₁, h₂⟩ := h <;> cases b' <;> cases d' <;>
    obtain ⟨h₃, h₄⟩ := h' <;> first | rfl | omega

private theorem step_ne {e : VertexHalfEdge EdgeOrientation} (h : UnitHalfEdgeStep p q e) :
    p ≠ q := by
  rintro rfl
  obtain ⟨b, d⟩ := e
  cases b <;> cases d <;> obtain ⟨h₁, h₂⟩ := h <;> omega

/-- Nonnegative balanced densities on the half-edges in the support of `f` that agree on the two
half-edges of every unit edge come from a labelling. -/
theorem exists_labels {W : Vertex n → VertexHalfEdge EdgeOrientation → ℝ}
    (hPos : ∀ p e, 0 ≤ W p e) (hBal : ∀ p, VertexHalfEdge.Balanced (W p))
    (hZero : ∀ p e, weight f p e = 0 → W p e = 0)
    (hStep : ∀ p q e, UnitHalfEdgeStep p q e → W p e = W q (!e.1, e.2)) :
    ∃ g ∈ supportCone f, ∀ p e, weight g p e = W p e := by
  let v (i : DensityIndex n) : ℝ := W i.firstHalfEdge.1 i.firstHalfEdge.2
  let d : LatticeDensities ℝ := {
    vertical := fun j i ↦ if h : j ≤ i ∧ i < n then v (.vertical j i h.1 h.2) else 0
    horizontal := fun j i ↦ if h : j < i ∧ i ≤ n then v (.horizontal j i h.1 h.2) else 0
    diagonal := fun j i ↦ if h : j ≤ i ∧ i < n then v (.diagonal j i h.1 h.2) else 0
    leftExit := fun i ↦ if h : i ≤ n then v (.rayLeft i h) else 0
    rightExit := fun i ↦ if h : i ≤ n then v (.rayRight i h) else 0
    diagonalExit := fun i ↦ if h : i ≤ n then v (.rayDiagonal i h) else 0 }
  have hv : d.atIndex = v := funext fun i ↦ by cases i <;> simp_all [LatticeDensities.atIndex, d]
  have hSupported : d.Supported n := by
    have h0 : v (.rayDiagonal 0 (Nat.zero_le n)) = 0 := by
      refine hZero _ _ ?_
      rw [weight_eq_density (i := .rayDiagonal 0 (Nat.zero_le n)) (by
        simp [DensityIndex.firstHalfEdge, vertexHalfEdgeIndex, Vertex.chart])]
      simp [density, diagonalRay]
    exact ⟨fun _ _ h ↦ dite_eq_right h, fun _ _ h ↦ dite_eq_right h, fun _ _ h ↦ dite_eq_right h,
      fun _ h ↦ dite_eq_right h.not_ge, fun _ h ↦ dite_eq_right h.not_ge,
      fun _ h ↦ dite_eq_right h.not_ge,
      (congrFun hv (.rayDiagonal 0 (Nat.zero_le n))).trans h0⟩
  have hW (p : Vertex n) (e) : d.vertexHalfEdgeWeight p e = W p e := by
    cases h : vertexHalfEdgeIndex p e with
    | none =>
      rw [LatticeDensities.vertexHalfEdgeWeight, h, Option.elim_none,
        hZero p e (weight_eq_zero_of_none h f)]
    | some i =>
      rw [LatticeDensities.vertexHalfEdgeWeight, h, Option.elim_some, hv]
      rcases vertexHalfEdgeIndex_eq_some_endpoints h with h' | h'
      · exact congrArg (fun x ↦ W x.1 x.2) h'.symm
      · cases i <;> simp only [DensityIndex.secondHalfEdge, reduceCtorEq] at h' <;>
          cases Option.some.inj h' <;> exact hStep _ _ _ ⟨rfl, rfl⟩
  have hBalanced : d.Balanced n := by
    intro j i hji hi
    have h (a b) := hBal (Vertex.chart n j i hji hi) a b
    simp only [← hW, LatticeDensities.vertexHalfEdgeWeight_flux hSupported] at h
    exact ⟨h .vertical .horizontal, h .horizontal .diagonal⟩
  have hd := LatticeDensities.fromLabels_reconstruct d hSupported hBalanced
  have hg (p e) : weight (d.reconstruct n) p e = W p e := by rw [weight, hd, hW]
  refine ⟨d.reconstruct n, ⟨(mem_positiveHiveLabels_iff_density_nonnegative
    (LatticeDensities.reconstruct_origin d)).mpr fun i ↦ ?_, fun p e h ↦ ?_⟩, hg⟩
  · rw [← LatticeDensities.fromLabels_atIndex, hd, hv]
    exact hPos _ _
  · rw [hg, hZero p e h]

theorem index_firstHalfEdge (i : DensityIndex n) :
    vertexHalfEdgeIndex i.firstHalfEdge.1 i.firstHalfEdge.2 = some i := by
  cases i <;> simp_all [DensityIndex.firstHalfEdge, vertexHalfEdgeIndex, Vertex.chart]

/-- A labelling in the cone is determined by its densities on the half-edges. -/
theorem eq_of_weight {g' : Vertex n → ℝ} (hg : g ∈ supportCone f) (hg' : g' ∈ supportCone f)
    (h : ∀ p e, weight g p e = weight g' p e) : g = g' := by
  refine density_inj_of_normalized (Cone.mem_positiveHiveLabels_iff.mp hg.1).1
    (Cone.mem_positiveHiveLabels_iff.mp hg'.1).1 (funext fun i ↦ ?_)
  rw [← weight_eq_density (index_firstHalfEdge i), ← weight_eq_density (index_firstHalfEdge i), h]

end Weights

section Local

/-- The sign of the flux of `f` at a lattice point. -/
def fluxSign (f : Vertex n → ℝ) (p : Vertex n) : Bool := decide (0 < flux f p)

/-- The densities of the four possible strands at a lattice point. -/
def strandValue (g : Vertex n → ℝ) (p : Vertex n) : Option EdgeOrientation → ℝ
  | none => |flux g p|
  | some d => through g p d

private theorem weight_true_eq (g : Vertex n → ℝ) (p : Vertex n) (d : EdgeOrientation) :
    weight g p (true, d) = through g p d + max (flux g p) 0 := by
  rw [through, flux_eq g p d]
  rcases le_total (weight g p (true, d)) (weight g p (false, d)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

theorem weight_false_eq (g : Vertex n → ℝ) (p : Vertex n) (d : EdgeOrientation) :
    weight g p (false, d) = through g p d + max (-flux g p) 0 := by
  rw [through, flux_eq g p d]
  rcases le_total (weight g p (true, d)) (weight g p (false, d)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

theorem self_mem_supportCone (hf : f ∈ Cone.positiveHiveLabels n) : f ∈ supportCone f :=
  ⟨hf, fun _ _ ↦ id⟩

theorem strandValue_nonneg (hg : g ∈ supportCone f) (p : Vertex n) (k : Option EdgeOrientation) :
    0 ≤ strandValue g p k := by
  cases k with
  | none => exact abs_nonneg _
  | some d => exact le_min (weight_nonneg hg.1 _ _) (weight_nonneg hg.1 _ _)

/-- The flux of a labelling in the cone of `f` has the sign of the flux of `f`. -/
theorem flux_sign (hf : f ∈ Cone.positiveHiveLabels n) (hMissing : ∀ p, ∃ e, weight f p e = 0)
    (hg : g ∈ supportCone f) (p : Vertex n) :
    flux g p = if fluxSign f p then |flux g p| else -|flux g p| := by
  obtain ⟨⟨b, d⟩, hz⟩ := hMissing p
  have hg0 := hg.2 _ _ hz
  have hF := flux_eq f p d
  have hG := flux_eq g p d
  have h₁ := weight_nonneg hf p (true, d)
  have h₂ := weight_nonneg hf p (false, d)
  have h₃ := weight_nonneg hg.1 p (true, d)
  have h₄ := weight_nonneg hg.1 p (false, d)
  by_cases h : 0 < flux f p
  · simp only [fluxSign, h, decide_true, ite_true]
    refine (abs_of_nonneg ?_).symm
    cases b <;> linarith
  · simp only [fluxSign, h, decide_false, Bool.false_eq_true, ite_false]
    refine (neg_eq_iff_eq_neg.mpr (abs_of_nonpos ?_)).symm
    cases b
    · have := hg.2 p (true, d) (by linarith)
      linarith
    · linarith

/-- The sum of the values of the strands that contain a half-edge. -/
def edgeValue (f : Vertex n → ℝ) (u : Vertex n → Option EdgeOrientation → ℝ) (p : Vertex n)
    (e : VertexHalfEdge EdgeOrientation) : ℝ :=
  u p (some e.2) + if e.1 = fluxSign f p then u p none else 0

/-- The density of a half-edge is the sum of the values of the strands that contain it. -/
theorem weight_eq_edgeValue (hf : f ∈ Cone.positiveHiveLabels n)
    (hMissing : ∀ p, ∃ e, weight f p e = 0) (hg : g ∈ supportCone f) (p : Vertex n)
    (e : VertexHalfEdge EdgeOrientation) : weight g p e = edgeValue f (strandValue g) p e := by
  unfold edgeValue
  have h := flux_sign hf hMissing hg p
  obtain ⟨b, d⟩ := e
  have := abs_nonneg (flux g p)
  cases b <;> cases hs : fluxSign f p <;>
    simp only [hs, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq] at h ⊢ <;>
    simp only [weight_true_eq, weight_false_eq, strandValue, add_right_inj]
  · rw [max_eq_left] <;> linarith
  · rw [max_eq_right]; linarith
  · rw [max_eq_right]; linarith
  · rw [max_eq_left] <;> linarith

/-- The values of the strands are the densities of single half-edges and their differences. -/
theorem strandValue_eq (hf : f ∈ Cone.positiveHiveLabels n)
    (hMissing : ∀ p, ∃ e, weight f p e = 0) (hg : g ∈ supportCone f) (p : Vertex n)
    (k : Option EdgeOrientation) : strandValue g p k = match k with
      | some d => weight g p (!fluxSign f p, d)
      | none => weight g p (fluxSign f p, .vertical) - weight g p (!fluxSign f p, .vertical) := by
  cases k <;> simp only [weight_eq_edgeValue hf hMissing hg, edgeValue] <;>
    cases fluxSign f p <;> simp

end Local

section Graph

/-- A labelling with a missing half-edge at every point and without closed admissible walks. -/
structure IsRigid (f : Vertex n → ℝ) : Prop where
  mem : f ∈ Cone.positiveHiveLabels n
  missing : ∀ p, ∃ e, weight f p e = 0
  not_closed : ∀ s, ¬ Relation.TransGen (WalkStep f) s s

/-- A strand of `f` is a lattice point and one of the four kinds with a positive value. -/
abbrev Strand (f : Vertex n → ℝ) :=
  {z : Vertex n × Option EdgeOrientation // 0 < strandValue f z.1 z.2}

/-- The lattice point of a strand. -/
abbrev Strand.point (x : Strand f) : Vertex n := x.val.1

/-- The value of a labelling at a strand. -/
abbrev Strand.value (x : Strand f) (g : Vertex n → ℝ) : ℝ := strandValue g x.val.1 x.val.2

/-- The strand contains the half-edge `a`. A straight strand contains two opposite half-edges,
and the fourth strand contains three half-edges of the same sign. -/
def Strand.Uses (x : Strand f) (a : Fin 6) : Prop :=
  match x.val.2 with
  | none => (radialHalfEdge a).1 = fluxSign f x.point
  | some d => (radialHalfEdge a).2 = d

variable {x y z : Strand f} {a b c : Fin 6}

theorem add_three_add_three (a : Fin 6) : a + 3 + 3 = a := by omega

theorem weight_pos (hf : IsRigid f) (h : x.Uses a) : 0 < weight f x.point (radialHalfEdge a) := by
  obtain ⟨⟨p, k⟩, hx⟩ := x
  have h0 := self_mem_supportCone hf.mem
  rw [weight_eq_edgeValue hf.mem hf.missing h0, edgeValue]
  cases k with
  | none =>
    rw [ite_eq_left (show (radialHalfEdge a).1 = fluxSign f p from h)]
    exact add_pos_of_nonneg_of_pos (strandValue_nonneg h0 _ _) hx
  | some d =>
    rw [show (radialHalfEdge a).2 = d from h]
    refine add_pos_of_pos_of_nonneg hx ?_
    split_ifs
    exacts [strandValue_nonneg h0 _ _, le_rfl]

/-- A walk may turn from one half-edge of a strand to another one. -/
private theorem admissible_of_ne (hf : IsRigid f) (ha : x.Uses a) (hc : x.Uses c) (h : c ≠ a) :
    AdmissibleTurn f x.point a c := by
  obtain ⟨⟨p, k⟩, hx⟩ := x
  cases k with
  | none =>
    have key : ∀ a c : Fin 6, (radialHalfEdge a).1 = (radialHalfEdge c).1 → c ≠ a →
      c = a + 2 ∨ c = a + 4 ∧ (radialHalfEdge (a + 2)).1 = (radialHalfEdge a).1 := by decide
    rcases key a c (ha.trans hc.symm) h with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr (.inr (.inl ⟨h, weight_pos (x := ⟨(p, none), hx⟩) hf (h'.trans ha)⟩))
  | some d =>
    have key : ∀ a c : Fin 6, (radialHalfEdge a).2 = (radialHalfEdge c).2 → c ≠ a →
      c = a + 3 := by decide
    exact .inr (.inl (key a c (ha.trans hc.symm) h))

/-- Two strands that share a half-edge are the fourth strand and a straight one. -/
theorem eq_or_none_or_none (hx : x.Uses a) (hy : y.Uses a) (h : x.point = y.point) :
    x = y ∨ (x.val.2 = none ∧ y.val.2 = some (radialHalfEdge a).2) ∨
      (y.val.2 = none ∧ x.val.2 = some (radialHalfEdge a).2) := by
  obtain ⟨⟨p, k⟩, _⟩ := x
  obtain ⟨⟨q, l⟩, _⟩ := y
  obtain rfl : p = q := h
  cases k <;> cases l
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl, congrArg some (show _ = _ from hy).symm⟩)
  · exact .inr (.inr ⟨rfl, congrArg some (show _ = _ from hx).symm⟩)
  · obtain rfl := (show _ = _ from hx).symm.trans hy
    exact .inl rfl

/-- A walk may turn back on a half-edge that belongs to two strands. -/
theorem admissible_self (hf : IsRigid f) (hx : x.Uses a) (hy : y.Uses a) (h : x.point = y.point)
    (hne : x ≠ y) : AdmissibleTurn f x.point a a := by
  wlog hk : x.val.2 = none ∧ y.val.2 = some (radialHalfEdge a).2 generalizing x y
  · exact h ▸ this hy hx h.symm hne.symm
      (((eq_or_none_or_none hx hy h).resolve_left hne).resolve_left hk)
  obtain ⟨⟨p, k⟩, _⟩ := x
  obtain ⟨⟨q, l⟩, _⟩ := y
  obtain rfl : p = q := h
  obtain ⟨rfl, rfl⟩ := hk
  have key : ∀ a : Fin 6, (radialHalfEdge (a + 2)).1 = (radialHalfEdge a).1 ∧
    (radialHalfEdge (a + 3)).2 = (radialHalfEdge a).2 ∧
    (radialHalfEdge (a + 4)).1 = (radialHalfEdge a).1 := by decide
  obtain ⟨h₂, h₃, h₄⟩ := key a
  exact .inr (.inr (.inr (.inr ⟨rfl, weight_pos hf (h₂.trans hx),
    weight_pos hf (x := ⟨(p, some _), ‹_›⟩) h₃, weight_pos hf (h₄.trans hx)⟩)))

/-- A walk may turn from a straight strand to the straight strand of the previous direction. -/
theorem admissible_cross (hf : IsRigid f) {p : Vertex n} {d : EdgeOrientation}
    (h : 0 < through f p d) (h' : 0 < through f p d.ccw) (ha : (radialHalfEdge a).2 = d.ccw)
    (hc : (radialHalfEdge c).2 = d) : AdmissibleTurn f p a c := by
  have key : ∀ a c : Fin 6, (radialHalfEdge a).2 = (radialHalfEdge c).2.ccw →
    c = a + 2 ∨ c = a + 5 ∧ (radialHalfEdge (a + 2)).2 = (radialHalfEdge c).2 ∧
      (radialHalfEdge (a + 3)).2 = (radialHalfEdge a).2 := by decide
  rcases key a c (hc ▸ ha) with hc' | ⟨hc', h₂, h₃⟩
  · exact .inl hc'
  · exact .inr (.inr (.inr (.inl ⟨hc', weight_pos hf (x := ⟨(p, some d), h⟩) (h₂.trans hc),
      weight_pos hf (x := ⟨(p, some d.ccw), h'⟩) (h₃.trans ha)⟩)))

/-- The unit edge at the half-edge `a` of `x` ends at a half-edge of `y`. -/
structure Joined (x : Strand f) (a : Fin 6) (y : Strand f) : Prop where
  left : x.Uses a
  right : y.Uses (a + 3)
  step : UnitHalfEdgeStep x.point y.point (radialHalfEdge a)

theorem Joined.symm (h : Joined x a y) : Joined y (a + 3) x :=
  ⟨h.right, (add_three_add_three a).symm ▸ h.left, radialHalfEdge_opposite a ▸ h.step.symm⟩

private theorem Joined.walkStep (hf : IsRigid f) (h : Joined x a y)
    (hb : AdmissibleTurn f x.point b a) : WalkStep f (x.point, b) (y.point, a + 3) :=
  ⟨a, hb, weight_pos hf h.left, h.step, rfl⟩

/-- The strand `x` is the only one that contains the half-edge `a` at its point. -/
def Single (x : Strand f) (a : Fin 6) : Prop := ∀ y : Strand f, y.point = x.point → y.Uses a → y = x

/-- Two strands are joined by a unit edge that belongs to one strand at each end. -/
structure Linked (x : Strand f) (a : Fin 6) (y : Strand f) : Prop extends Joined x a y where
  single_left : Single x a
  single_right : Single y (a + 3)

theorem Linked.symm (h : Linked x a y) : Linked y (a + 3) x :=
  ⟨h.toJoined.symm, h.single_right, (add_three_add_three a).symm ▸ h.single_left⟩

theorem Linked.unique (h : Linked x a y) (h' : Joined x a z) : z = y :=
  h.single_right z (step_unique h'.step h.step) h'.right

theorem Linked.eq (h : Linked x a y) (h' : Linked x b y) : a = b :=
  radialHalfEdge_bijective.1 (step_direction h.step h'.step)

/-- The graph on the strands whose edges are the unit edges with one strand at each end. -/
def graph (f : Vertex n → ℝ) : SimpleGraph (Strand f) where
  Adj x y := ∃ a, Linked x a y
  symm := ⟨fun _ _ ⟨a, h⟩ ↦ ⟨a + 3, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ step_ne h.step rfl⟩

theorem graph_adj : (graph f).Adj x y ↔ ∃ a, Linked x a y := Iff.rfl

/-- A walk that has arrived at the point of `x` on the half-edge `a` may leave on all other
half-edges of `x`. -/
def Enters (x : Strand f) (a : Fin 6) : Prop :=
  ∀ c, x.Uses c → c ≠ a → AdmissibleTurn f x.point a c

theorem enters_of_uses (hf : IsRigid f) (h : x.Uses a) : Enters x a :=
  fun _ hc hne ↦ admissible_of_ne hf h hc hne

/-- Either nothing has happened, or a walk leads from `(x,a)` to a half-edge `b` of `y`. -/
def Leads (x : Strand f) (a : Fin 6) (y : Strand f) (b : Fin 6) : Prop :=
  (x = y ∧ a = b) ∨ (TransGen (WalkStep f) (x.point, a) (y.point, b) ∧ y.Uses b)

theorem Leads.trans (h : Leads x a y b) (h' : Leads y b z c) : Leads x a z c := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h, hb⟩
  · exact h'
  · rcases h' with ⟨rfl, rfl⟩ | ⟨h', hc⟩
    · exact .inr ⟨h, hb⟩
    · exact .inr ⟨h.trans h', hc⟩

theorem Leads.enters (hf : IsRigid f) (h : Leads x a y b) (ha : Enters x a) : Enters y b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, hb⟩
  exacts [ha, enters_of_uses hf hb]

theorem Joined.leads (hf : IsRigid f) (h : Joined x a y) (hb : AdmissibleTurn f x.point b a) :
    Leads x b y (a + 3) :=
  .inr ⟨.single (h.walkStep hf hb), h.right⟩

private theorem Leads.not_closed (hf : IsRigid f) (h : Leads x a y b) (hy : Joined y c x)
    (hb : AdmissibleTurn f y.point b c) (ha : a = c + 3) : False := by
  subst ha
  rcases h with ⟨rfl, rfl⟩ | ⟨h, _⟩
  · exact step_ne hy.step rfl
  · exact hf.not_closed _ (h.tail (hy.walkStep hf hb))

/-- A trail in the graph gives a walk that turns only inside strands. -/
private theorem leads_of_trail (hf : IsRigid f) : ∀ {x y : Strand f} (P : (graph f).Walk x y),
    P.IsTrail → ∀ a, Enters x a → (∀ z, Linked x a z → s(x, z) ∉ P.edges) →
      ∃ b, Leads x a y b ∧ ((x = y ∧ b = a) ∨ ∃ z, Linked y b z ∧ s(y, z) ∈ P.edges)
  | x, _, .nil, _, a, ha, _ => ⟨a, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  | x, y, .cons (v := z) hz P, hP, a, ha, hE => by
    obtain ⟨c, hc⟩ := graph_adj.mp hz
    rw [SimpleGraph.Walk.isTrail_cons] at hP
    have hca : c ≠ a := by
      rintro rfl
      exact hE z hc (by simp)
    obtain ⟨b, hb, h⟩ := leads_of_trail hf P hP.1 (c + 3) (enters_of_uses hf hc.right)
      fun w hw ↦ by rw [hc.symm.unique hw.toJoined, Sym2.eq_swap]; exact hP.2
    refine ⟨b, (hc.toJoined.leads hf (ha c hc.left hca)).trans hb, .inr ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨w, hw, h⟩
    · exact ⟨x, hc.symm, by simp [Sym2.eq_swap]⟩
    · exact ⟨w, hw, by simp [h]⟩

theorem isAcyclic_graph (hf : IsRigid f) : (graph f).IsAcyclic := by
  rintro x (_ | ⟨hx, P⟩) hP
  · exact hP.ne_nil rfl
  · obtain ⟨a, ha⟩ := graph_adj.mp hx
    have hT := hP.isTrail
    rw [SimpleGraph.Walk.isTrail_cons] at hT
    obtain ⟨b, hb, h⟩ := leads_of_trail hf P hT.1 (a + 3) (enters_of_uses hf ha.right)
      fun w hw ↦ by rw [ha.symm.unique hw.toJoined, Sym2.eq_swap]; exact hT.2
    refine hb.not_closed hf ha.toJoined (hb.enters hf (enters_of_uses hf ha.right) a ha.left ?_) rfl
    rcases h with ⟨h, _⟩ | ⟨w, hw, h⟩
    · exact (step_ne ha.step (congrArg Strand.point h.symm)).elim
    · rintro rfl
      exact hT.2 (ha.unique hw.toJoined ▸ h)

/-- The half-edge `a` of `x` does not lie on an edge of the graph. -/
def IsEnd (x : Strand f) (a : Fin 6) : Prop := ∀ z, ¬ Linked x a z

/-- Two strands of a component are connected by a walk that turns only inside strands. -/
theorem leads_of_reachable (hf : IsRigid f) (h : (graph f).Reachable x y) (ha : Enters x a)
    (hx : IsEnd x a) : ∃ b, Leads x a y b ∧ ((x = y ∧ b = a) ∨ ¬ IsEnd y b) := by
  obtain ⟨P, hP⟩ := h.exists_isPath
  obtain ⟨b, h, h'⟩ := leads_of_trail hf P hP.isTrail a ha fun z hz ↦ (hx z hz).elim
  exact ⟨b, h, h'.imp_right fun ⟨z, hz, _⟩ hEnd ↦ hEnd z hz⟩

/-- The unit edge at the half-edge `a` of `x` belongs to the two strands `y` and `z` at its other
end. -/
structure Splits (x : Strand f) (a : Fin 6) (y z : Strand f) : Prop where
  left : Joined x a y
  right : Joined x a z
  ne : y ≠ z

theorem Splits.symm (h : Splits x a y z) : Splits x a z y := ⟨h.right, h.left, h.ne.symm⟩

theorem Splits.point_eq (h : Splits x a y z) : y.point = z.point :=
  step_unique h.left.step h.right.step

/-- No edge belongs to two strands at both ends. -/
theorem Splits.single (hf : IsRigid f) (h : Splits x a y z) : Single x a := by
  intro w hw hwa
  by_contra hne
  refine hf.not_closed (x.point, a) (.tail (.single (h.left.walkStep hf
    (admissible_self hf h.left.left hwa hw.symm (Ne.symm hne)))) ?_)
  have := h.left.symm.walkStep hf
    (admissible_self hf h.left.right h.right.right h.point_eq h.ne)
  rwa [add_three_add_three] at this

theorem Splits.isEnd (h : Splits x a y z) : IsEnd x a :=
  fun _ hw ↦ h.ne ((hw.unique h.left).trans (hw.unique h.right).symm)

theorem Splits.isEnd_right (h : Splits x a y z) : IsEnd y (a + 3) :=
  fun _ hw ↦ h.ne (hw.single_left z h.point_eq.symm h.right.right).symm

theorem Splits.not_single_right (h : Splits x a y z) : ¬ Single y (a + 3) :=
  fun hw ↦ h.ne (hw z h.point_eq.symm h.right.right).symm

theorem Splits.eq_or_eq (h : Splits x a y z) {w : Strand f} (hw : Joined x a w) :
    w = y ∨ w = z := by
  have hy := step_unique hw.step h.left.step
  have hz := step_unique hw.step h.right.step
  rcases eq_or_none_or_none hw.right h.left.right hy with h₁ | h₁ | h₁
  · exact .inl h₁
  all_goals rcases eq_or_none_or_none hw.right h.right.right hz with h₂ | h₂ | h₂
  all_goals first
    | exact .inr h₂
    | exact (h.ne (Subtype.ext (Prod.ext h.point_eq (h₁.1.trans h₂.1.symm)))).elim
    | exact (h.ne (Subtype.ext (Prod.ext h.point_eq (h₁.2.trans h₂.2.symm)))).elim
    | exact absurd (h₁.1.symm.trans h₂.2) (by simp)
    | exact absurd (h₂.1.symm.trans h₁.2) (by simp)

/-- A walk may turn back at the end of the edge `a` of `x`. -/
private theorem Splits.leads (hf : IsRigid f) (h : Splits x a y z)
    (hb : AdmissibleTurn f x.point b a) : Leads x b x a := by
  refine (h.left.leads hf hb).trans ?_
  have := h.left.symm.leads hf (admissible_self hf h.left.right h.right.right h.point_eq h.ne)
  rwa [add_three_add_three] at this

/-- Each component of the graph contains the undivided strand of at most one split edge. -/
theorem Splits.unique (hf : IsRigid f) (h : Splits x a y z) {x' y' z' : Strand f} {a' : Fin 6}
    (h' : Splits x' a' y' z') (hR : (graph f).Reachable x x') : x = x' ∧ a = a' := by
  by_contra hne
  have ha := enters_of_uses hf h.left.left
  obtain ⟨b, hb, hb'⟩ := leads_of_reachable hf hR ha h.isEnd
  have hba : a' ≠ b := by
    rintro rfl
    exact hb'.elim (fun hb' ↦ hne ⟨hb'.1, hb'.2.symm⟩) (· h'.isEnd)
  have h₁ := hb.trans (h'.leads hf (hb.enters hf ha a' h'.left.left hba))
  obtain ⟨c, hc, hc'⟩ :=
    leads_of_reachable hf hR.symm (enters_of_uses hf h'.left.left) h'.isEnd
  have hca : a ≠ c := by
    rintro rfl
    exact hc'.elim (fun hc' ↦ hne ⟨hc'.1.symm, hc'.2⟩) (· h.isEnd)
  have h₂ := h₁.trans hc
  refine (h₂.trans (h.left.leads hf (h₂.enters hf ha a h.left.left hca))).not_closed hf
    h.left.symm ?_ (add_three_add_three a).symm
  exact admissible_self hf h.left.right h.right.right h.point_eq h.ne

end Graph

end QtSelection.ContentRule.Strands
