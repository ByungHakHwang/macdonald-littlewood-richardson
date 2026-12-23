import QtSelection.LR.Hive.Saturation.FixedFace

/-!
# A finite closed linear description of the hive maximizer

For a given set of tight rhombi, optimality is determined by the signs of the
objective on the feasible directions at those rhombi. This criterion does not
depend on the boundary. Combined with linear recovery, it gives a finite
closed cover on which the unique maximizer is a continuous linear formula.
-/

namespace QtSelection.LR.Hive.Saturation

open Cone

variable {n : ℕ}

/-- The objective is nonincreasing in every boundary-preserving direction
whose slacks on the specified rhombi are nonnegative. -/
def DirectionOptimal (w : Vertex n → ℝ) (S : Finset (RhombusIndex n)) : Prop :=
  ∀ v : Vertex n → ℝ, v (Vertex.origin n) = 0 → boundaryLinearMap n v = 0 →
    (∀ r ∈ S, 0 ≤ rhombusSlack r v) → vertexFunctional w v ≤ 0

/-- Maximization on a fibre implies the sign condition on directions for its
full set of tight rhombi. -/
theorem directionOptimal_tightRhombi_of_max {b : HiveBoundary n ℝ} (h : Fibre b)
    (w : Vertex n → ℝ) (hMax : ∀ g : Fibre b, vertexFunctional w g.val.val ≤
      vertexFunctional w h.val.val) : DirectionOptimal w (tightRhombi h.val.val) := by
  intro v hO hB hSlack
  obtain ⟨ε, hε, g, hg⟩ := (exists_positiveStep_iff h.val v hO hB).mpr fun r hr ↦
    hSlack r ((mem_tightRhombi _ _).mpr hr)
  have hLe := hMax ⟨g.val, g.property.trans h.property⟩
  change vertexFunctional w g.val.val ≤ vertexFunctional w h.val.val at hLe
  rw [hg, map_add, map_smul, smul_eq_mul] at hLe
  have hNonpos : ε * vertexFunctional w v ≤ 0 := by linarith only [hLe]
  exact nonpos_of_mul_nonpos_right hNonpos hε

/-- Conversely, the directional sign condition for any subset of tight
rhombi suffices for a hive to maximize the objective on its fibre. -/
theorem max_of_directionOptimal_of_tight {b : HiveBoundary n ℝ} (h : Fibre b)
    {w : Vertex n → ℝ} {S : Finset (RhombusIndex n)} (hOpt : DirectionOptimal w S)
    (hTight : ∀ r ∈ S, rhombusSlack r h.val.val = 0) :
    ∀ g : Fibre b, vertexFunctional w g.val.val ≤ vertexFunctional w h.val.val := by
  intro g
  have hOrd := hOpt (g.val.val - h.val.val) (by simp) (by
    rw [map_sub]; exact sub_eq_zero.mpr (g.property.trans h.property.symm)) fun r hr ↦ by
      rw [map_sub, hTight r hr, sub_zero]
      exact (rhombusConcave_iff_nonneg_rhombusSlack _).mp g.val.rhombusConcave r
  rwa [map_sub, sub_nonpos] at hOrd

/-- Choices of tight rhombi with unique recovery and the directional sign
condition for the given objective. -/
abbrev OptimalSelection (w : Vertex n → ℝ) :=
  {S : Finset (RhombusIndex n) // fixedDirectionSpace S = ⊥ ∧ DirectionOptimal w S}

/-- The boundaries where the recovered labels form a hive and the chosen
rhombi have zero slack. -/
def recoveryDomain (S : Finset (RhombusIndex n)) : Set (HiveBoundary n ℝ) :=
  {b | recoverHiveLabels S b ∈ fibreLabels b ∧ ∀ r ∈ S,
    rhombusSlack r (recoverHiveLabels S b) = 0}

/-- The recovery domain is a homogeneous convex polyhedron. -/
theorem isConvexPolyhedron_recoveryDomain (S : Finset (RhombusIndex n)) :
    TauCeti.IsConvexPolyhedron (recoveryDomain S) := by
  let L := recoverHiveLabels S
  let eqs : Unit ⊕ (Fin 3 × Fin n) ⊕ ↥S → (HiveBoundary n ℝ →ₗ[ℝ] ℝ) :=
    fun j ↦ match j with
    | .inl () => (LinearMap.proj (Vertex.origin n)).comp L
    | .inr (.inl (i, k)) =>
      let B := (boundaryLinearMap n).comp L - LinearMap.id
      let F := LinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))
      let G := LinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))
      Fin.cases ((LinearMap.proj k).comp (F.comp B)) (fun j ↦ Fin.cases
        ((LinearMap.proj k).comp ((LinearMap.fst ℝ _ _).comp (G.comp B))) (fun _ ↦
          ((LinearMap.proj k).comp ((LinearMap.snd ℝ _ _).comp (G.comp B)))) j) i
    | .inr (.inr r) => (rhombusSlack r.val).comp L
  let uneq (r : RhombusIndex n) : HiveBoundary n ℝ →ₗ[ℝ] ℝ := -(rhombusSlack r).comp L
  have hEqBoundary (b : HiveBoundary n ℝ) :
      (∀ i : Fin 3, ∀ k, eqs (.inr (.inl (i, k))) b = 0) ↔
        boundaryLinearMap n (L b) = b := by
    refine ⟨fun h ↦ ?_, fun h i k ↦ ?_⟩
    · exact Prod.ext (funext fun k ↦ sub_eq_zero.mp (h 0 k))
        (Prod.ext (funext fun k ↦ sub_eq_zero.mp (h 1 k))
          (funext fun k ↦ sub_eq_zero.mp (h 2 k)))
    · fin_cases i
      · exact sub_eq_zero.mpr (congrArg (fun x : HiveBoundary n ℝ ↦ x.1 k) h)
      · exact sub_eq_zero.mpr (congrArg (fun x : HiveBoundary n ℝ ↦ x.2.1 k) h)
      · exact sub_eq_zero.mpr (congrArg (fun x : HiveBoundary n ℝ ↦ x.2.2 k) h)
  let inequalities :
      (Bool × (Unit ⊕ (Fin 3 × Fin n) ⊕ ↥S)) ⊕ RhombusIndex n →
        (HiveBoundary n ℝ →ᴬ[ℝ] ℝ) := fun j ↦
    let f : HiveBoundary n ℝ →ₗ[ℝ] ℝ := match j with
      | .inl (true, i) => eqs i
      | .inl (false, i) => -eqs i
      | .inr r => uneq r
    f.toContinuousLinearMap.toContinuousAffineMap
  suffices hEq : {b | ∀ j, inequalities j b ≤ 0} = recoveryDomain S from
    hEq ▸ TauCeti.isConvexPolyhedron_setOf_forall inequalities
  ext b
  change (∀ j, inequalities j b ≤ 0) ↔ _
  constructor
  · intro h
    have hE (i : Unit ⊕ (Fin 3 × Fin n) ⊕ ↥S) : eqs i b = 0 :=
      le_antisymm (h (.inl (true, i))) (neg_nonpos.mp (h (.inl (false, i))))
    have hConc := (rhombusConcave_iff_nonneg_rhombusSlack _).mpr fun r ↦
      neg_nonpos.mp (h (.inr r))
    exact ⟨⟨hE (.inl ()), hConc, (hEqBoundary b).mp (fun i k ↦ hE (.inr (.inl (i, k))))⟩,
      fun r hr ↦ hE (.inr (.inr ⟨r, hr⟩))⟩
  · rintro ⟨⟨hO, hC, hB⟩, hS⟩
    have hE : ∀ i : Unit ⊕ (Fin 3 × Fin n) ⊕ ↥S, eqs i b = 0 := by
      rintro (⟨⟩ | (⟨i, k⟩ | r))
      · exact hO
      · exact (hEqBoundary b).mpr hB i k
      · exact hS r.val r.property
    rintro (⟨c, i⟩ | r)
    · cases c
      · change -eqs i b ≤ 0
        rw [hE, neg_zero]
      · exact le_of_eq (hE i)
    · exact neg_nonpos.mpr ((rhombusConcave_iff_nonneg_rhombusSlack _).mp hC r)

theorem isClosed_recoveryDomain (S : Finset (RhombusIndex n)) : IsClosed (recoveryDomain S) :=
  (isConvexPolyhedron_recoveryDomain S).isClosed

theorem smul_mem_recoveryDomain (S : Finset (RhombusIndex n)) {b : HiveBoundary n ℝ}
    (hb : b ∈ recoveryDomain S) (t : ℝ) (ht : 0 ≤ t) : t • b ∈ recoveryDomain S := by
  obtain ⟨⟨hO, hC, hB⟩, hS⟩ := hb
  have hC' := (rhombusConcave_iff_nonneg_rhombusSlack _).mp hC
  refine ⟨⟨?_, (rhombusConcave_iff_nonneg_rhombusSlack _).mpr ?_, ?_⟩, ?_⟩
  · rw [map_smul]
    show t * recoverHiveLabels S b (Vertex.origin n) = 0
    rw [hO, mul_zero]
  · intro r
    rw [map_smul, map_smul, smul_eq_mul]
    exact mul_nonneg ht (hC' r)
  · change boundaryLinearMap n (recoverHiveLabels S (t • b)) = t • b
    rw [map_smul, map_smul]
    exact congrArg (t • ·) hB
  · intro r hr
    rw [map_smul, map_smul, hS r hr, smul_zero]

/-- A recovered hive on an optimal piece maximizes the objective. -/
theorem max_of_mem_recoveryDomain {w : Vertex n → ℝ} (S : OptimalSelection w)
    {b : HiveBoundary n ℝ} (hb : b ∈ recoveryDomain S.val) :
    ∃ h : Fibre b, recoverHiveLabels S.val b = h.val.val ∧
      ∀ g : Fibre b, vertexFunctional w g.val.val ≤ vertexFunctional w h.val.val := by
  obtain ⟨hf, hRh⟩ := hb
  obtain ⟨h, hh⟩ := mem_fibreLabels_iff_exists.mp hf
  refine ⟨h, hh.symm, max_of_directionOptimal_of_tight h S.property.2 ?_⟩
  intro r hr
  rw [hh]
  exact hRh r hr

/-- The tight rhombi of a unique maximizer give a recovery piece containing
its boundary. -/
theorem exists_optimalSelection_of_unique_max {b : HiveBoundary n ℝ} (h : Fibre b)
    (w : Vertex n → ℝ) (hMax : ∀ g : Fibre b, vertexFunctional w g.val.val ≤
      vertexFunctional w h.val.val) (hUnique : ∀ g : Fibre b,
      vertexFunctional w g.val.val = vertexFunctional w h.val.val → g = h) :
    ∃ S : OptimalSelection w, b ∈ recoveryDomain S.val ∧ recoverHiveLabels S.val b = h.val.val := by
  let S : OptimalSelection w := ⟨tightRhombi h.val.val,
    fixedDirectionSpace_tightRhombi_eq_bot_of_unique_max h w hMax hUnique,
    directionOptimal_tightRhombi_of_max h w hMax⟩
  have hTight (r : RhombusIndex n) (hr : r ∈ S.val) : rhombusSlack r h.val.val = 0 :=
    (mem_tightRhombi _ _).mp hr
  have hLabel : recoverHiveLabels S.val b = h.val.val :=
    (congrArg (recoverHiveLabels S.val) h.property.symm).trans
      (recoverHiveLabels_apply S.property.1 h.val hTight)
  refine ⟨S, ⟨?_, ?_⟩, hLabel⟩
  · rw [hLabel]
    exact mem_fibreLabels_iff_exists.mpr ⟨h, rfl⟩
  · intro r hr
    rw [hLabel]
    exact hTight r hr

/-- The common property of the generic weightings, stated on all nonempty fibres. -/
def HasUniqueMaximizers (w : Vertex n → ℝ) : Prop :=
  ∀ b : HiveBoundary n ℝ, Nonempty (Fibre b) → ∃! h : Fibre b, ∀ g : Fibre b,
    vertexFunctional w g.val.val ≤ vertexFunctional w h.val.val

/-- Boundary slopes for which a real normalized hive exists. -/
abbrev RealizableBoundary (n : ℕ) := {b : HiveBoundary n ℝ // Nonempty (Fibre b)}

/-- The labels of the unique maximizing hive at each realizable boundary. -/
noncomputable def maximizingLabels {w : Vertex n → ℝ} (h : HasUniqueMaximizers w)
    (b : RealizableBoundary n) : Vertex n → ℝ :=
  (Classical.choose (h b.val b.property)).val.val

theorem maximizingLabels_eq_recovery {w : Vertex n → ℝ} (h : HasUniqueMaximizers w)
    (S : OptimalSelection w) {b : RealizableBoundary n} (hb : b.val ∈ recoveryDomain S.val) :
    maximizingLabels h b = recoverHiveLabels S.val b.val := by
  obtain ⟨f, hf, hMax⟩ := max_of_mem_recoveryDomain S hb
  have hUnique := (Classical.choose_spec (h b.val b.property)).2 f hMax
  rw [hf, hUnique]
  rfl

/-- The finitely many optimal-recovery pieces cover the boundary domain. -/
theorem exists_mem_recoveryDomain {w : Vertex n → ℝ} (h : HasUniqueMaximizers w)
    (b : RealizableBoundary n) : ∃ S : OptimalSelection w, b.val ∈ recoveryDomain S.val := by
  obtain ⟨f, hMax, hUnique⟩ := h b.val b.property
  obtain ⟨S, hb, _⟩ := exists_optimalSelection_of_unique_max f w hMax fun g hg ↦
    hUnique g (fun q ↦ (hMax q).trans_eq hg.symm)
  exact ⟨S, hb⟩

end QtSelection.LR.Hive.Saturation
