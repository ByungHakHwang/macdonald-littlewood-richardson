import QtSelection.Geometry.Character.PointTorFlatBaseChange

/-!
# Point Tor of a quotient after changing the base ring
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

universe u


variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
variable (f : R →+* S)

private theorem map_ideal_tensorRid (I : Ideal R) :
    let : Algebra R S := f.toAlgebra
    I.map f = (I.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).map
      (Algebra.TensorProduct.rid R S S).toRingHom := by
  let : Algebra R S := f.toAlgebra
  dsimp only
  let e := (Algebra.TensorProduct.rid R S S).toRingHom
  let j := (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R)).toRingHom
  have h : f = e.comp j := by
    ext r
    change f r = (Algebra.TensorProduct.rid R S S) ((1 : S) ⊗ₜ[R] r)
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
    rfl
  exact (congrArg (I.map) h).trans (Ideal.map_map j e).symm

/-- Extending a quotient module carries its defining ideal to the extended
ideal in the new coefficient ring. -/
def extendScalarsQuotientIso (I : Ideal R) :
    (ModuleCat.extendScalars.{u, u, u} f).obj (ModuleCat.of R (R ⧸ I)) ≅
      ModuleCat.of S (S ⧸ I.map f) := by
  let : Algebra R S := f.toAlgebra
  exact ((Algebra.TensorProduct.tensorQuotientEquiv (R := R) S R S I).trans
    (Ideal.quotientEquivAlg _ _ (Algebra.TensorProduct.rid R S S) (map_ideal_tensorRid f I))).toLinearEquiv.toModuleIso

/-- Extending a quotient module sends the scalar generator to the scalar
generator of the extended quotient. -/
theorem extendScalarsQuotientIso_hom_app_tmul_mk (I : Ideal R) (s : S) (r : R) :
    let : Algebra R S := f.toAlgebra
    (extendScalarsQuotientIso f I).hom (s ⊗ₜ[R] Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk (I.map f) (f r * s) := by
  let : Algebra R S := f.toAlgebra
  dsimp only
  change Ideal.Quotient.mk (I.map f) (r • s) = _
  rw [Algebra.smul_def]
  rfl

/-- The point Tor of the graph quotient may be computed after flat extension,
using the quotient by the extended ideal. -/
def pointTorOver_quotientFlatBaseChange (g : S →+* A) (hf : f.Flat) (I : Ideal R) (d : ℕ) :
    (pointTorOver (g.comp f) d).obj (ModuleCat.of R (R ⧸ I)) ≅
      (pointTorOver g d).obj (ModuleCat.of S (S ⧸ I.map f)) :=
  (pointTorOver_flatBaseChange f g hf d).app _ ≪≫ (pointTorOver g d).mapIso (extendScalarsQuotientIso f I)

end QtSelection.Geometry.Koszul
