import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Detecting maps on geometric points of a reduced scheme

For a reduced ring, evaluation in algebraic closures of residue fields
detects equality. For schemes, geometric agreement gives a dominant
equalizer, which suffices when the target is separated over the base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry

section Ring

variable {R A : Type*} [CommRing R] [CommRing A]

/-- The map from a ring to an algebraic closure of one of its residue fields. -/
def geometricResidueMap (p : PrimeSpectrum R) : R →+* AlgebraicClosure p.asIdeal.ResidueField :=
  (algebraMap p.asIdeal.ResidueField _).comp (algebraMap R p.asIdeal.ResidueField)

/-- Two homomorphisms into a reduced ring agree if all geometric residue maps agree. -/
theorem ringHom_ext_of_geometricResidueMap [IsReduced R] {f g : A →+* R}
    (h : ∀ p : PrimeSpectrum R, (geometricResidueMap p).comp f = (geometricResidueMap p).comp g) :
    f = g := by
  apply RingHom.ext
  intro a
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply mem_nilradical.mp
  rw [nilradical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro P hP
  let : P.IsPrime := hP
  let p : PrimeSpectrum R := ⟨P, hP⟩
  have hEval : geometricResidueMap p (f a) = geometricResidueMap p (g a) :=
    DFunLike.congr_fun (h p) a
  rw [← Ideal.ker_algebraMap_residueField (R := R) P, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField)).injective hEval

end Ring

universe u

section Scheme

variable {X Y Z : Scheme.{u}}

/-- A geometric point above `x`, using an algebraic closure of its residue field. -/
def geometricResiduePoint (X : Scheme.{u}) (x : X) :
    Spec (CommRingCat.of (AlgebraicClosure (X.residueField x))) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
    (AlgebraicClosure (X.residueField x)))) ≫ X.fromSpecResidueField x

@[simp]
theorem geometricResiduePoint_apply (X : Scheme.{u}) (x : X)
    (q : Spec (CommRingCat.of (AlgebraicClosure (X.residueField x)))) :
    geometricResiduePoint X x q = x := by
  rw [geometricResiduePoint, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

/-- Over a separated target, two maps from a reduced source agree once they
agree after restriction to the geometric residue points of the source. -/
theorem hom_ext_of_geometricResiduePoint [IsReduced X] {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (hBase : f ≫ s = g ≫ s)
    (h : ∀ x, geometricResiduePoint X x ≫ f = geometricResiduePoint X x ≫ g) : f = g := by
  have hDominant : IsDominant (equalizer.ι f g) := by
    constructor
    apply Function.Surjective.denseRange
    intro x
    let q : Spec (CommRingCat.of (AlgebraicClosure (X.residueField x))) := ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨equalizer.lift (geometricResiduePoint X x) (h x) q, ?_⟩
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, geometricResiduePoint_apply]
  exact ext_of_isDominant_of_isSeparated s hBase (equalizer.ι f g) (equalizer.condition _ _)

/-- Maps between spectra with reduced source can be compared on its geometric
residue fields using the affine coordinate-ring maps. -/
theorem specHom_ext_of_geometricResidueMap {R A : Type u} [CommRing R] [CommRing A] [IsReduced R]
    {f g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A)}
    (h : ∀ p : PrimeSpectrum R, Spec.map (CommRingCat.ofHom (geometricResidueMap p)) ≫ f =
      Spec.map (CommRingCat.ofHom (geometricResidueMap p)) ≫ g) : f = g := by
  have hh : (Spec.preimage f).hom = (Spec.preimage g).hom := by
    apply ringHom_ext_of_geometricResidueMap
    intro p
    have hp := h p
    rw [← Spec.map_preimage f, ← Spec.map_preimage g, ← Spec.map_comp, ← Spec.map_comp] at hp
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hp)
  rw [← Spec.map_preimage f, ← Spec.map_preimage g, CommRingCat.hom_ext hh]

end Scheme

end QtSelection.Geometry
