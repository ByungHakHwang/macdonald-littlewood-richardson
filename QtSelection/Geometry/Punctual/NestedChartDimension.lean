import QtSelection.Geometry.Punctual.NestedFramedDimension
import QtSelection.Geometry.Punctual.NestedAdaptedFieldDescent
import QtSelection.Geometry.Punctual.FramedFractionField
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartPointEquiv

/-!
# Dimension of a compatible nested Ferrers domain with nilpotent operators
-/

noncomputable section

namespace QtSelection.Geometry.Punctual

open Matrix MvPolynomial MonomialChart MonomialChart.Atlas MonomialChart.Representable NestedCommutator

universe u

/-- The interval incidence chart algebra is finite type over its coefficient ring. -/
theorem nestedChartRing_finiteType_over_base (K : Type u) [CommRing K] {n m : ℕ}
    (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) : Algebra.FiniteType K (nestedChartRing K D E) :=
  @Algebra.FiniteType.of_finitePresentation K (nestedChartRing K D E) _ _ _
    (nestedChartRing_finitePresentation K D E)

/-- For a compatible nested Ferrers chart, a domain quotient on which both
larger coordinate operators are nilpotent has dimension at most the smaller
length. The generic frame contributes the square of the larger length. -/
theorem ringKrullDim_le_of_nested_nilpotent_domain_quotient
    {K Q : Type u} [Field K] [Infinite K] [CommRing Q] [IsDomain Q] [Algebra K Q]
    {n : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
    (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
    (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
    (hn : 0 < n)
    (f : nestedChartRing K D E →ₐ[K] Q) (hf : Function.Surjective f)
    (hx : IsNilpotent ((adaptedNestedChartPointEquiv K D E ix hs hn (Nat.succ_pos n)) f).largerPoint.x)
    (hy : IsNilpotent ((adaptedNestedChartPointEquiv K D E ix hs hn (Nat.succ_pos n)) f).largerPoint.y) :
    ringKrullDim Q ≤ (n : ℕ) := by
  let ι := Option (ULift.{u} (Fin n))
  let L := FramedFractionRing Q ι
  let R := MvPolynomial (ι × ι) Q
  let a : Q →ₐ[K] L := IsScalarTower.toAlgHom K Q L
  let eQ := adaptedNestedChartPointEquiv K D E ix hs hn (Nat.succ_pos n) (R := Q)
  let A := (eQ f).map a.toRingHom
  let P := A.largerPoint
  let U := adaptedResidualGenerator A
  have hPX : IsNilpotent P.x := by
    change IsNilpotent (A.largerPoint.x)
    unfold A
    rw [AdaptedNestedPoint.map_largerPoint]
    exact hx.map a.toRingHom.mapMatrix
  have hPY : IsNilpotent P.y := by
    change IsNilpotent (A.largerPoint.y)
    unfold A
    rw [AdaptedNestedPoint.map_largerPoint]
    exact hy.map a.toRingHom.mapMatrix
  have hPU : P.x *ᵥ U = 0 := adaptedResidualGenerator_killed_x A hPX
  have hU0 : U ≠ 0 := by
    intro h
    exact one_ne_zero ((adaptedResidualGenerator_none A).symm.trans (congrFun h none))
  let B₀ := Matrix.mvPolynomialX ι ι Q
  let B := B₀.map (algebraMap R L)
  have hDet : B.det ≠ 0 := by
    change ((algebraMap R L).mapMatrix B₀).det ≠ 0
    rw [← RingHom.map_det]
    intro h
    exact Matrix.det_mvPolynomialX_ne_zero ι Q
      (IsFractionRing.injective R L (h.trans (map_zero (algebraMap R L)).symm))
  let g := Matrix.nonsingInvUnit B (isUnit_iff_ne_zero.mpr hDet)
  let C : Matrix ι ι L := ↑g⁻¹
  have hBC : B * C = 1 := g.mul_inv
  have hCB : C * B = 1 := g.inv_mul
  let X := frameConjugation g⁻¹ P.x
  let Y := frameConjugation g⁻¹ P.y
  let v := B *ᵥ P.vector
  let u := B *ᵥ U
  have hX : IsNilpotent X := by
    obtain ⟨d, hd⟩ := hPX
    refine ⟨d, ?_⟩
    change (frameConjugation g⁻¹ P.x) ^ d = 0
    rw [← map_pow, hd, frameConjugation_apply, mul_zero, zero_mul]
  have hY : IsNilpotent Y := by
    obtain ⟨d, hd⟩ := hPY
    refine ⟨d, ?_⟩
    change (frameConjugation g⁻¹ P.y) ^ d = 0
    rw [← map_pow, hd, frameConjugation_apply, mul_zero, zero_mul]
  have hXY : Commute X Y := P.commute.map (frameConjugation g⁻¹)
  have hXframe : X * B = B * P.x := by
    change (B * P.x * C) * B = B * P.x
    rw [mul_assoc (B * P.x), hCB, mul_one]
  have hYframe : Y * B = B * P.y := by
    change (B * P.y * C) * B = B * P.y
    rw [mul_assoc (B * P.y), hCB, mul_one]
  have hXu : X *ᵥ u = 0 := by
    change X *ᵥ (B *ᵥ U) = 0
    rw [Matrix.mulVec_mulVec, hXframe, ← Matrix.mulVec_mulVec, hPU, Matrix.mulVec_zero]
  have hu : u ≠ 0 := by
    intro h
    apply hU0
    have hrecover : C *ᵥ u = U := by
      change C *ᵥ (B *ᵥ U) = U
      rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_zero] at hrecover
    exact hrecover.symm
  obtain ⟨F, k, hk, hXF, hYF, hvF, huF, hTrdeg⟩ :=
    exists_framedNilpotentPairWithLine_field_trdeg_le (K := K) X Y v u hX hY hXY hXu hu
  obtain ⟨hBmem, hCmem, hxmem, hymem, hvmem⟩ := frame_and_chart_entries_mem_of_cyclic_entries_mem
    P F.toSubfield (Equiv.refl ι) X Y v B C hBC hCB hXframe hYframe rfl hXF hYF hvF
  have hScale : C *ᵥ (k • u) = k • U := by
    change C *ᵥ (k • (B *ᵥ U)) = k • U
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
  have hScaleMem (i : ι) : (k • U) i ∈ F := by
    rw [← hScale, Matrix.mulVec, dotProduct]
    exact F.toSubfield.sum_mem fun j _ ↦ F.mul_mem (hCmem i j) (huF j)
  have hkF : k ∈ F := by
    have h := hScaleMem none
    change k * adaptedResidualGenerator A none ∈ F at h
    rwa [adaptedResidualGenerator_none, mul_one] at h
  have hUF (i : ι) : U i ∈ F := by
    have h := F.mul_mem (F.inv_mem hkF) (hScaleMem i)
    change k⁻¹ * (k * U i) ∈ F at h
    rwa [← mul_assoc, inv_mul_cancel₀ hk, one_mul] at h
  obtain ⟨A', hA'⟩ := exists_adaptedPointLift_of_larger_and_residual_entries_mem F A hxmem hymem hvmem hUF
  let eF := adaptedNestedChartPointEquiv K D E ix hs hn (Nat.succ_pos n) (R := F)
  let eL := adaptedNestedChartPointEquiv K D E ix hs hn (Nat.succ_pos n) (R := L)
  let ψ := eF.symm A'
  have hψ : F.val.comp ψ = a.comp f := by
    apply eL.injective
    rw [adaptedNestedChartPointEquiv_comp, adaptedNestedChartPointEquiv_comp]
    change (eF ψ).map F.val.toRingHom = A
    rw [eF.apply_symm_apply, hA']
  have hTop : F = ⊤ := by
    apply IntermediateField.toSubfield_injective
    change F.toSubfield = ⊤
    apply subfield_eq_top_of_fractionRing_mvPolynomial (σ := ι × ι) (R := Q) F.toSubfield
    · intro q
      change algebraMap R L (MvPolynomial.C q) ∈ F
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Q R L]
      obtain ⟨q', rfl⟩ := hf q
      have hm := DFunLike.congr_fun hψ q'
      change (ψ q' : L) = algebraMap Q L (f q') at hm
      exact hm ▸ (ψ q').property
    · intro j
      exact hBmem j.1 j.2
  let _ : Algebra.FiniteType K (nestedChartRing K D E) := nestedChartRing_finiteType_over_base K D E
  let _ : Algebra.FiniteType K Q := Algebra.FiniteType.of_surjective f hf
  apply ringKrullDim_le_of_trdeg_framedFractionRing_le (K := K) (ι := ι) n
  rw [hTop, IntermediateField.topEquiv.trdeg_eq] at hTrdeg
  have hcard : Fintype.card ι = n + 1 := by
    change Fintype.card (Option (ULift.{u} (Fin n))) = _
    simp
  exact hTrdeg.trans (by
    exact_mod_cast (show Fintype.card ι * Fintype.card ι + Fintype.card ι - 1 ≤
      n + Fintype.card ι * Fintype.card ι by rw [hcard]; omega))

end QtSelection.Geometry.Punctual
