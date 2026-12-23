import QtSelection.Geometry.Character.FerrersChartCoefficientExtension
import QtSelection.Geometry.Character.ReducedOrderedChartCoefficientExtension
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FlatCharts

/-!
# Descent of ordered-chart flatness along a field extension
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

section FlatDescent

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable (C A : Type u) [CommRing C] [CommRing A] [Algebra k C] [Algebra k A] [Algebra C A]
  [IsScalarTower k C A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem flat_of_scalarExtension_flat
    (h : (Algebra.TensorProduct.lTensor (S := K) K (IsScalarTower.toAlgHom k C A)).Flat) :
    Module.Flat C A := by
  let S := K ⊗[k] C
  let B := K ⊗[k] A
  let f := Algebra.TensorProduct.lTensor (S := K) K (IsScalarTower.toAlgHom k C A)
  let : Algebra S B := f.toRingHom.toAlgebra
  let : Module.Flat S B := h
  let e : B ≃ₐ[S] S ⊗[C] A :=
    { __ := (Algebra.IsPushout.cancelBaseChangeAlg k K C S A).symm
      commutes' x := DFunLike.congr_fun (Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor k C A K) x }
  let : Module.Flat S (S ⊗[C] A) := Module.Flat.of_linearEquiv e.toLinearEquiv.symm
  let c : C ⊗[k] K ≃ₐ[C] S :=
    { __ := (Algebra.TensorProduct.comm k C K).toRingEquiv
      commutes' _ := rfl }
  let : Module.FaithfullyFlat C S :=
    Module.FaithfullyFlat.of_linearEquiv C (C ⊗[k] K) c.symm.toLinearEquiv
  exact Module.Flat.of_flat_tensorProduct C A S

end FlatDescent

private theorem flat_comp_algEquiv {S A B C : Type u}
    [CommRing S] [CommRing A] [CommRing B] [CommRing C] [Algebra S A] [Algebra S B] [Algebra S C]
    (e : A ≃ₐ[S] B) (f : B →ₐ[S] C) (hf : f.toRingHom.Flat) : (f.comp e.toAlgHom).toRingHom.Flat :=
  (RingHom.Flat.comp_iff_of_bijective_right (f := f.toRingHom) (g := e.toAlgHom.toRingHom)
    e.bijective).mpr hf

section Chart

variable (k : Type u) [Field k] [CharZero k] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "C₀" => CoordinateRing k (ferrersWords D)
local notation "A₀" => reducedOrderedChartRing k D

local instance : Algebra k A₀ := reducedOrderedChartConstantAlgebra k D

omit [CharZero k] in
private theorem chartAlgebraMap_constants (c : k) :
    algebraMap k A₀ c = algebraMap C₀ A₀ (algebraMap k C₀ c) := by
  rw [reducedOrderedChart_algebraMap_eq_orderedConstant]
  change Ideal.Quotient.mk _ (orderedChartPointHom k D (MvPolynomial.C c)) =
    Ideal.Quotient.mk _ (orderedChartInputHom k D (algebraMap k C₀ c))
  have h₁ : orderedCycleCoefficientHom k n (MvPolynomial.C c) = (MvPolynomial.C c) :=
    (orderedCycleCoefficientHom k n).commutes c
  have h₂ : cycleCoefficientHom k n (ferrersWords D) (MvPolynomial.C c) = algebraMap k C₀ c :=
    (cycleCoefficientHom k n (ferrersWords D)).commutes c
  rw [← h₁, ← h₂]
  exact congrArg (Ideal.Quotient.mk (nilradical (orderedChartRing k D)))
    (orderedChartCoefficient_relation k D (MvPolynomial.C c)).symm

local instance : IsScalarTower k C₀ A₀ := IsScalarTower.of_algebraMap_eq (chartAlgebraMap_constants k D)

variable (K : Type u) [Field K] [CharZero K] [Algebra k K]

local notation "C₁" => CoordinateRing K (ferrersWords D)
local notation "A₁" => reducedOrderedChartRing K D
local notation "baseExtension" => Algebra.TensorProduct.lTensor (S := K) K (IsScalarTower.toAlgHom k C₀ A₀)

private theorem reducedOrderedChartCoefficientEquiv_square (hn : 0 < n) :
    (reducedOrderedChartCoefficientEquiv k D K hn).toAlgHom.comp baseExtension =
      (IsScalarTower.toAlgHom K C₁ A₁).comp (chartCoefficientEquiv k K (ferrersWords D)).toAlgHom := by
  let : Algebra k A₁ := ((algebraMap K A₁).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K A₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    exact ((reducedOrderedChartCoefficientEquiv k D K hn).toAlgHom.comp baseExtension).commutes a |>.trans
      (((IsScalarTower.toAlgHom K C₁ A₁).comp
        (chartCoefficientEquiv k K (ferrersWords D)).toAlgHom).commutes a).symm
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro v
    have h := reducedOrderedChartCoefficientEquiv_tmul_generator k D K hn 1 v
    change (reducedOrderedChartCoefficientEquiv k D K hn)
        (1 ⊗ₜ[k] algebraMap C₀ A₀ (Ideal.Quotient.mk (equationIdeal k (ferrersWords D)) (X v))) =
      algebraMap C₁ A₁
        (chartCoefficientEquiv k K (ferrersWords D) (1 ⊗ₜ[k]
          Ideal.Quotient.mk (equationIdeal k (ferrersWords D)) (X v)))
    rw [chartCoefficientEquiv_tmul_mk, one_smul, MvPolynomial.map_X]
    exact h.trans (one_smul K _)

/-- Flatness of the actual reduced ordered chart descends from a field extension. -/
theorem reducedOrderedChartRing_flat_of_coefficientExtension (hn : 0 < n)
    [Module.Flat C₁ A₁] : Module.Flat C₀ A₀ := by
  apply flat_of_scalarExtension_flat k K C₀ A₀
  apply (RingHom.Flat.comp_iff_of_bijective_left
    (g := (reducedOrderedChartCoefficientEquiv k D K hn).toAlgHom.toRingHom)
    (reducedOrderedChartCoefficientEquiv k D K hn).bijective).mp
  change ((reducedOrderedChartCoefficientEquiv k D K hn).toAlgHom.comp baseExtension).toRingHom.Flat
  rw [reducedOrderedChartCoefficientEquiv_square k D K hn]
  apply flat_comp_algEquiv
  exact (RingHom.flat_algebraMap_iff (R := C₁) (S := A₁)).mpr inferInstance

end Chart

variable (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] {n : ℕ}

/-- Flatness of the actual isospectral projection descends along a
characteristic-zero field extension. -/
theorem isospectralToHilbert_flat_of_coefficientExtension (hn : 0 < n)
    [Flat (isospectralToHilbert K hn)] : Flat (isospectralToHilbert k hn) := by
  let cover := (glueData k ferrersWords (ferrersWords_hasOne hn)).openCover
  let _ : IsZariskiLocalAtTarget (@AlgebraicGeometry.Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Flat)
  refine IsZariskiLocalAtTarget.of_openCover (P := @AlgebraicGeometry.Flat.{u})
    (f := isospectralToHilbert k hn) cover ?_
  intro D
  change FerrersIndex.{u} n at D
  change Flat (pullback.snd (isospectralToHilbert k hn) (ferrersChartInclusion k hn D))
  let h := isospectralChartInclusion_isPullback k hn D
  let e := h.isoPullback
  have he : e.inv ≫ reducedOrderedChartToChart k D =
      pullback.snd (isospectralToHilbert k hn) (ferrersChartInclusion k hn D) :=
    (congrArg (e.inv ≫ ·) h.isoPullback_hom_snd.symm).trans (Iso.inv_hom_id_assoc e _)
  rw [← he]
  let : Flat (reducedOrderedChartToChart k D) := by
    rw [reducedOrderedChartToChart_eq, Flat.SpecMap_iff]
    apply RingHom.flat_algebraMap_iff.mpr
    let : Module.Flat (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) :=
      reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K hn D
    exact reducedOrderedChartRing_flat_of_coefficientExtension k D K hn
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
