import QtSelection.Geometry.AffineFamily.ResidualSublineAffineChart

/-!
# Normalized invariant residual vectors
-/

noncomputable section


open MvPolynomial

namespace QtSelection.Geometry.AffineFamily

variable {R σ : Type*} [CommRing R] {n : ℕ} (G : AffineFamily σ R (n + 1))

/-- A smaller embedded family contained in the specified larger family. -/
abbrev ContainedSubfamily := {F : AffineFamily σ R n // G.ideal ≤ F.ideal}
private abbrev coordinateClass (s : σ) : (MvPolynomial σ R ⧸ G.ideal) := Ideal.Quotient.mk G.ideal (X s)

/-- Any adjacent containment has an intrinsic support point, computed by
the scalar action of the variables on its residual line. -/
def subfamilySupportedLine (F : (ContainedSubfamily G)) :
    ResidualSubline G (fun s ↦ residualPoint G F.property (X s)) :=
  ResidualSubline.ofSubfamily ⟨F.val, F.property, rfl⟩

@[simp]
theorem subfamilySupportedLine_line (F : (ContainedSubfamily G)) :
    (subfamilySupportedLine G F).line = containmentKernel F.val G F.property := rfl

@[simp]
theorem subfamilySupportedLine_smallerFamily (F : (ContainedSubfamily G)) :
    (subfamilySupportedLine G F).smallerFamily = F.val := by
  exact congrArg Subtype.val ((residualSubfamilyEquivSubline G
    (fun s ↦ residualPoint G F.property (X s))).symm_apply_apply ⟨F.val, F.property, rfl⟩)

/-- Equality of the intrinsic residual submodules forces equality of the
contained smaller families over an arbitrary coefficient ring. -/
theorem subfamily_eq_of_containmentKernel_eq (F H : (ContainedSubfamily G))
    (h : containmentKernel F.val G F.property = containmentKernel H.val G H.property) : F = H := by
  apply Subtype.ext
  apply AffineFamily.ext
  ext p
  have hp := SetLike.ext_iff.mp h (Ideal.Quotient.mk G.ideal p)
  simpa only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, containmentQuotient_mk,
    Ideal.Quotient.eq_zero_iff_mem] using hp

/-- A residual vector normalized by a coordinate is stable under the
multiplication operators, with their eigenvalues obtained by that coordinate. -/
abbrev NormalizedInvariantResidualVector (ℓ : (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] R) : Type _ :=
  {v : (MvPolynomial σ R ⧸ G.ideal) // ℓ v = 1 ∧ ∀ s : σ,
    coordinateClass G s * v = ℓ (coordinateClass G s * v) • v}

variable (ℓ : (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] R)

/-- The normalized invariant generator of a smaller family on the chart
where the chosen coordinate is a trivialization. -/
def subfamilyInvariantResidualVector (F : (ContainedSubfamily G))
    (_hℓ : Function.Bijective (ℓ.comp (containmentKernel F.val G F.property).subtype)) :
    NormalizedInvariantResidualVector G ℓ := by
  let e := LinearEquiv.ofBijective (ℓ.comp (containmentKernel F.val G F.property).subtype) _hℓ
  let v := e.symm 1
  have hNorm : ℓ v.val = 1 := e.apply_symm_apply 1
  refine ⟨v.val, hNorm, fun s ↦ ?_⟩
  have hAction := residualPoint_action G F.property (X s) v
  change coordinateClass G s * v.val = _ at hAction
  rw [hAction, map_smul, hNorm, smul_eq_mul, mul_one]

/-- The normalized vector spans the precise kernel of the smaller quotient. -/
theorem span_subfamilyInvariantResidualVector (F : (ContainedSubfamily G))
    (hℓ : Function.Bijective (ℓ.comp (containmentKernel F.val G F.property).subtype)) :
    Submodule.span R {(subfamilyInvariantResidualVector G ℓ F hℓ).val} =
      containmentKernel F.val G F.property := by
  let L := containmentKernel F.val G F.property
  let e := LinearEquiv.ofBijective (ℓ.comp L.subtype) hℓ
  let v := e.symm 1
  change Submodule.span R {v.val} = L
  refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property)) ?_
  intro z hz
  apply Submodule.mem_span_singleton.mpr
  refine ⟨ℓ z, ?_⟩
  have he : ℓ z • v = (⟨z, hz⟩ : L) := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    rfl
  exact congrArg Subtype.val he

/-- A normalized invariant vector determines an actual contained smaller
family. The support coordinates are recovered from the multiplication action. -/
def invariantResidualVectorSubfamily (_v : NormalizedInvariantResidualVector G ℓ) : (ContainedSubfamily G) := by
  let c (s : σ) : R := ℓ (coordinateClass G s * _v.val)
  let z : ResidualNormalizedVector G c ℓ := ⟨_v.val, _v.property.1, fun s ↦ by
    rw [map_sub, sub_mul, sub_eq_zero, _v.property.2 s]
    exact (Algebra.smul_def (c s) _v.val).trans rfl⟩
  let L := ((residualSublineNormalizedEquiv G c ℓ).symm z).val
  exact ⟨L.smallerFamily, L.le_smallerIdeal⟩

/-- The quotient defining the inverse family has exactly the input line. -/
theorem invariantResidualVectorSubfamily_containmentKernel (v : NormalizedInvariantResidualVector G ℓ) :
    containmentKernel (invariantResidualVectorSubfamily G ℓ v).val G
      (invariantResidualVectorSubfamily G ℓ v).property = Submodule.span R {v.val} := by
  ext z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, containmentQuotient_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  apply ResidualSubline.mem_smallerIdeal

private theorem invariantResidualVectorSubfamily_trivialization (v : NormalizedInvariantResidualVector G ℓ) :
    Function.Bijective (ℓ.comp (containmentKernel (invariantResidualVectorSubfamily G ℓ v).val G
      (invariantResidualVectorSubfamily G ℓ v).property).subtype) := by
  rw [invariantResidualVectorSubfamily_containmentKernel]
  constructor
  · intro a b hab
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp a.property
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp b.property
    have ha : x = ℓ a.val := by
      simpa only [map_smul, v.property.1, smul_eq_mul, mul_one] using congrArg ℓ hx
    have hb : y = ℓ b.val := by
      simpa only [map_smul, v.property.1, smul_eq_mul, mul_one] using congrArg ℓ hy
    have hxy := ha.trans (hab.trans hb.symm)
    exact Subtype.ext (hx.symm.trans (hxy ▸ hy))
  · intro x
    refine ⟨⟨x • v.val, Submodule.mem_span_singleton.mpr ⟨x, rfl⟩⟩, ?_⟩
    change ℓ (x • v.val) = x
    rw [map_smul, v.property.1, smul_eq_mul, mul_one]

private theorem invariantResidualVector_eq_of_span_eq (v w : NormalizedInvariantResidualVector G ℓ)
    (h : Submodule.span R {v.val} = Submodule.span R {w.val}) : v = w := by
  apply Subtype.ext
  have hMem : w.val ∈ Submodule.span R {v.val} := h.symm ▸ Submodule.mem_span_singleton_self w.val
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hMem
  have hOne : a = 1 := by
    simpa only [map_smul, v.property.1, w.property.1, smul_eq_mul, mul_one] using congrArg ℓ ha
  rwa [hOne, one_smul] at ha

/-- A chosen coordinate chart of the actual containment functor is
represented by normalized invariant residual vectors. -/
def invariantResidualVectorEquiv :
    {F : ContainedSubfamily G // Function.Bijective (ℓ.comp (containmentKernel F.val G F.property).subtype)} ≃
      NormalizedInvariantResidualVector G ℓ where
  toFun F := subfamilyInvariantResidualVector G ℓ F.val F.property
  invFun v := ⟨invariantResidualVectorSubfamily G ℓ v, invariantResidualVectorSubfamily_trivialization G ℓ v⟩
  left_inv F := by
    apply Subtype.ext
    apply subfamily_eq_of_containmentKernel_eq G
    rw [invariantResidualVectorSubfamily_containmentKernel, span_subfamilyInvariantResidualVector]
  right_inv v := by
    apply invariantResidualVector_eq_of_span_eq G ℓ
    rw [span_subfamilyInvariantResidualVector, invariantResidualVectorSubfamily_containmentKernel]

end QtSelection.Geometry.AffineFamily
