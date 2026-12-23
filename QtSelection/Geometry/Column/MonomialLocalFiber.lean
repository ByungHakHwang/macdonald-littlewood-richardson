import QtSelection.Algebra.TensorProductSemiconj
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.MonomialFiberAction

/-!
# The local ordered algebra at a monomial Hilbert point

The Hilbert local ring is the localization at the kernel of the monomial
point. Its ordered algebra is the base change of the reduced ordered chart,
and its special fibre is the actual monomial ordered algebra.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u


private def residueEquivOfSurjective {R L : Type u} [CommRing R] [IsLocalRing R] [Field L]
    (f : R →+* L) (hf : Function.Surjective f) :
    let _ : Algebra R L := f.toAlgebra
    IsLocalRing.ResidueField R ≃ₐ[R] L := by
  let _ : Algebra R L := f.toAlgebra
  have h : RingHom.ker f = IsLocalRing.maximalIdeal R := IsLocalRing.ker_eq_maximalIdeal f hf
  exact (Ideal.quotientEquivAlgOfEq R h.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R L) hf)

private abbrev localResidueAlgebra (R : Type u) [CommRing R] [IsLocalRing R] :
    Algebra R (IsLocalRing.ResidueField R) := inferInstance

private theorem coordinateRing_isNoetherianRing {ι : Type u} [Fintype ι] [DecidableEq ι]
    (K : Type u) [Field K] (w : ι → ℕ × ℕ) : IsNoetherianRing (CoordinateRing K w) := by
  let _ : Finite (Variable ι) := inferInstance
  let _ : IsNoetherianRing (Polynomials K ι) := MvPolynomial.isNoetherianRing
  exact isNoetherianRing_of_surjective (Polynomials K ι) (CoordinateRing K w)
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

variable (K : Type u) [Field K] (μ : YoungDiagram)

private abbrev diagramIndex (_ : Type u) (ν : YoungDiagram) : FerrersIndex.{u} ν.card :=
  diagramFerrersIndex ν

local notation "D" => diagramIndex K μ
local notation "C'" => CoordinateRing K (ferrersWords D)
local notation "T" => reducedOrderedChartRing K D
local notation "F" => monomialIsospectralFiberRing K μ

/-- The maximal ideal of the monomial chart point. -/
abbrev monomialChartMaximalIdeal : Ideal C' := RingHom.ker (monomialChartPoint (K := K) K μ).toRingHom

instance monomialChartMaximalIdeal_isMaximal : (monomialChartMaximalIdeal K μ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (monomialChartPoint_surjective K μ)

/-- The local ring of the Hilbert chart at the monomial point. -/
abbrev monomialChartLocalRing := Localization.AtPrime (monomialChartMaximalIdeal K μ)

local notation "A" => monomialChartLocalRing K μ

private theorem chartPoint_unit_on_complement (s : (monomialChartMaximalIdeal K μ).primeCompl) :
    IsUnit (monomialChartPoint (K := K) K μ s.val) :=
  isUnit_iff_ne_zero.mpr fun he ↦ s.property (RingHom.mem_ker.mpr he)

/-- The monomial point after localization on the Hilbert chart. -/
def monomialChartLocalPoint : A →+* K :=
  IsLocalization.lift (S := A) (chartPoint_unit_on_complement K μ)

@[simp]
theorem monomialChartLocalPoint_algebraMap (c : C') :
    monomialChartLocalPoint K μ (algebraMap C' A c) = monomialChartPoint (K := K) K μ c :=
  IsLocalization.lift_eq (chartPoint_unit_on_complement K μ) c

private theorem monomialChartLocalPoint_surjective : Function.Surjective (monomialChartLocalPoint K μ) := by
  intro k
  obtain ⟨c, hc⟩ := monomialChartPoint_surjective K μ k
  exact ⟨algebraMap C' A c, (monomialChartLocalPoint_algebraMap K μ c).trans hc⟩

/-- The coefficient-algebra structure of the rational local point. -/
abbrev monomialChartLocalPointAlgebra : Algebra A K :=
  (monomialChartLocalPoint K μ).toAlgebra

local instance : Algebra A K := monomialChartLocalPointAlgebra K μ

local instance : Algebra A (IsLocalRing.ResidueField A) :=
  localResidueAlgebra A

/-- The residue field of the local chart is its given coefficient field. -/
def monomialChartLocalResidueEquiv : IsLocalRing.ResidueField A ≃ₐ[A] K :=
  @residueEquivOfSurjective A K _ _ _ (monomialChartLocalPoint K μ) (monomialChartLocalPoint_surjective K μ)

/-- The ordered algebra above the Hilbert local ring. -/
abbrev monomialOrderedLocalRing := orderedChartFiberRing K D A

local notation "B" => monomialOrderedLocalRing K μ

/-- Ordered label coordinates on the localized ordered algebra. -/
abbrev monomialOrderedLocalCoordinate (i : OrderedLabel.{u} μ.card × Bool) : B :=
  orderedChartFiberCoordinate K D A i

/-- The natural relabelling over the localized Hilbert chart. -/
abbrev monomialOrderedLocalRelabel (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) : B →ₐ[A] B :=
  orderedChartFiberRelabel K D A σ

theorem monomialOrderedLocalRing_projective_of_chartFlat (hμ : 0 < μ.card) [Module.Flat C' T] :
    Module.Projective A B := by
  have hC : IsNoetherianRing C' := coordinateRing_isNoetherianRing K (ferrersWords D)
  let _ : IsNoetherianRing A := IsLocalization.isNoetherianRing
    (monomialChartMaximalIdeal K μ).primeCompl A hC
  let _ : Module.Finite A B := orderedChartFiberRing_finite K D A hμ
  let _ : Module.Flat A B := Module.Flat.baseChange C' A T
  let _ : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  exact Module.Flat.projective_of_finitePresentation (R := A) (M := B)

local instance : Algebra C' K := monomialChartPointAlgebra K μ

local instance : IsScalarTower C' A K :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (monomialChartLocalPoint_algebraMap K μ c).symm

/-- Base change along the local point gives the original actual monomial fibre. -/
def monomialOrderedLocalFiberEquiv : K ⊗[A] B ≃ₐ[K] F :=
  Algebra.TensorProduct.cancelBaseChange C' A K K T

@[simp]
theorem monomialOrderedLocalFiberEquiv_coordinate (i : OrderedLabel.{u} μ.card × Bool) :
    monomialOrderedLocalFiberEquiv K μ ((1 : K) ⊗ₜ[A] monomialOrderedLocalCoordinate K μ i) =
      monomialIsospectralFiberCoordinate K μ i := by
  let a : T := Ideal.Quotient.mk _ (orderedChartPointHom K D (MvPolynomial.X i))
  change Algebra.TensorProduct.cancelBaseChange C' A K K T
    ((1 : K) ⊗ₜ[A] ((1 : A) ⊗ₜ[C'] a)) = (1 : K) ⊗ₜ[C'] a
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

/-- Specializing the ordered algebra at the local point intertwines the actual
permutation of labels. -/
theorem monomialOrderedLocalFiberEquiv_relabel
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (z : K ⊗[A] B) :
    monomialOrderedLocalFiberEquiv K μ
        (Algebra.TensorProduct.map (S := K) (AlgHom.id K K)
          (monomialOrderedLocalRelabel K μ σ) z) =
      orderedChartFiberRelabel K D K σ (monomialOrderedLocalFiberEquiv K μ z) := by
  refine Algebra.semiconj_of_tmul (monomialOrderedLocalFiberEquiv K μ)
    (Algebra.TensorProduct.map (S := K) (AlgHom.id K K) (monomialOrderedLocalRelabel K μ σ))
    (orderedChartFiberRelabel K D K σ) (fun k b ↦ ?_) z
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  refine Algebra.tmul_semiconj_of_tmul_tmul (monomialOrderedLocalFiberEquiv K μ) (monomialOrderedLocalRelabel K μ σ)
    (orderedChartFiberRelabel K D K σ) k (fun a t ↦ ?_) b
  simp only [monomialOrderedLocalFiberEquiv, monomialOrderedLocalRelabel, orderedChartFiberRelabel,
    reducedOrderedChartRelabelBaseChange, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.cancelBaseChange_tmul]

end QtSelection.Geometry.MonomialChart.Atlas
