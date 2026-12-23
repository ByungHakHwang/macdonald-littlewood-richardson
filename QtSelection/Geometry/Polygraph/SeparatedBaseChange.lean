import QtSelection.Geometry.Polygraph.Finite
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# The split polygraph over distinct vertical coordinates
-/

open scoped TensorProduct

noncomputable section

namespace QtSelection.Geometry.Polygraph

open MvPolynomial

set_option quotPrecheck false
set_option hygiene false
local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ
local notation "Assignments" => (κ → ι)
set_option hygiene true

variable (R : Type*) [CommRing R] (ι κ : Type*) [Finite ι] [Finite κ]

local instance assignmentFintype : Fintype (κ → ι) := Fintype.ofFinite _
local instance assignmentDecidableEq : DecidableEq (κ → ι) := Classical.decEq _

private def toSectionsOverOrdered : A →ₐ[B] (Assignments → B) :=
  AlgHom.pi (restrictOverOrdered R ι κ)

variable (T : Type*) [CommRing T] [Algebra (OrderedRing R ι) T]

local instance baseChangedCommRing : CommRing (T ⊗[OrderedRing R ι] CoordinateRing R ι κ) :=
  Algebra.TensorProduct.instCommRing

/-- Simultaneous evaluation on all sections after extending the algebra of
original coordinates. -/
def baseChangeToSections : T ⊗[B] A →ₐ[T] (Assignments → T) :=
  (Algebra.TensorProduct.piScalarRight B T T Assignments).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id T T) (toSectionsOverOrdered R ι κ))

@[simp]
theorem baseChangeToSections_tmul (t : T) (a : A) (f : Assignments) :
    baseChangeToSections R ι κ T (t ⊗ₜ[B] a) f = restrict R ι κ f a • t := by
  change Algebra.TensorProduct.piScalarRight B T T Assignments
    (Algebra.TensorProduct.map (AlgHom.id T T) (toSectionsOverOrdered R ι κ) (t ⊗ₜ[B] a)) f = _
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.piScalarRight_tmul_apply]
  rfl

/-- Flat scalar extension preserves joint detection by the sections. -/
theorem baseChangeToSections_injective [Module.Flat B T] :
    Function.Injective (baseChangeToSections R ι κ T) := by
  apply (Algebra.TensorProduct.piScalarRight B T T Assignments).injective.comp
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (toSectionsOverOrdered R ι κ).toLinearMap (toSections_injective R ι κ)

/-- The section restriction after extension of the original coordinates. -/
def evaluateSection (f : Assignments) : T ⊗[B] A →ₐ[T] T :=
  (Pi.evalAlgHom T (fun _ : Assignments ↦ T) f).comp (baseChangeToSections R ι κ T)

private theorem evaluateSection_one_tmul_additional (f : Assignments) (j : κ) :
    evaluateSection R ι κ T f ((1 : T) ⊗ₜ[B] additionalCoordinate R ι κ (j, true)) =
      algebraMap B T (X (f j, true)) := by
  change baseChangeToSections R ι κ T ((1 : T) ⊗ₜ[B] additionalCoordinate R ι κ (j, true)) f = _
  rw [baseChangeToSections_tmul, restrict_additionalCoordinate, Algebra.smul_def, mul_one]

/-- The difference of even one labelled vertical coordinate being a unit
separates the two assignment sections. -/
theorem isCoprime_sectionKernels_of_verticalDifference_unit
    (f g : Assignments) (j : κ)
    (hUnit : IsUnit (algebraMap B T (X (f j, true) - X (g j, true)))) : IsCoprime
      (RingHom.ker (evaluateSection R ι κ T f).toRingHom)
      (RingHom.ker (evaluateSection R ι κ T g).toRingHom) := by
  let x : T ⊗[B] A := (1 : T) ⊗ₜ[B] additionalCoordinate R ι κ (j, true)
  let z (i : ι) : T ⊗[B] A := algebraMap T _ (algebraMap B T (X (i, true)))
  let I (h : Assignments) := RingHom.ker (evaluateSection R ι κ T h).toRingHom
  have hx (h : Assignments) : x - z (h j) ∈ I h := by
    change evaluateSection R ι κ T h (x - z (h j)) = 0
    rw [map_sub, evaluateSection_one_tmul_additional, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  have hf : x - z (f j) ∈ I f ⊔ I g := (le_sup_left : I f ≤ I f ⊔ I g) (hx f)
  have hg : x - z (g j) ∈ I f ⊔ I g := (le_sup_right : I g ≤ I f ⊔ I g) (hx g)
  have hU : IsUnit (z (f j) - z (g j)) := by
    simpa only [map_sub, z] using hUnit.map (algebraMap T (T ⊗[B] A))
  apply Ideal.isCoprime_iff_sup_eq.mpr
  exact (I f ⊔ I g).eq_top_of_isUnit_mem
    (by simpa only [sub_sub_sub_cancel_left] using (I f ⊔ I g).sub_mem hg hf) hU

end QtSelection.Geometry.Polygraph
