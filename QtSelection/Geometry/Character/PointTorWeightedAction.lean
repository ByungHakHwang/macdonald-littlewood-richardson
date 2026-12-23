import QtSelection.Geometry.Character.TorPointTwist
import QtSelection.Geometry.Character.LeftDerivedLinear

/-!
# Scalar weights and equivariance of point Tor

An identification of pointed modules transports their native semilinear
actions to Tor. A scalar twist of the module action multiplies the induced
Tor operator by the same scalar.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace QtSelection.Geometry.Koszul

variable {R : Type u} [CommRing R]
variable (A : Type u) [CommRing A] [Algebra R A]

local notation "point" => ModuleCat.of R A
private abbrev PointModuleCategory (R : Type u) [CommRing R] := ModuleCat.{u} R
local notation "C" => PointModuleCategory R
local notation "U(" d ")" => Functor.obj (Tor C d) point

/-- Scalar multiplication on a module gives scalar multiplication on its
native Tor with the point. -/
theorem pointTor_map_smul_id (M : C) (r : R) (d : ℕ) :
    (U(d)).map (r • 𝟙 M) = r • 𝟙 ((U(d)).obj M) := by
  let : (U(d)).Linear R := Character.leftDerived_linear R (tensorLeft point) d
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

variable (σ : R ≃+* R) (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)

local notation "twist" => ModuleCat.restrictScalars σ.toRingHom

/-- A semilinear module action for a point-preserving ring automorphism
induces an endomorphism of its actual Tor with the point. -/
def pointTorSemilinearAction {M : C} (g : M ⟶ (twist).obj M) (d : ℕ) :
    (U(d)).obj M ⟶ (U(d)).obj M :=
  (U(d)).map g ≫ (torPointTwistNatIso A σ hσ d).hom.app M

/-- The native Tor operators transport across equivariant maps of modules. -/
theorem pointTorSemilinearAction_naturality {M N : C}
    (g : M ⟶ (twist).obj M) (k : N ⟶ (twist).obj N) (f : M ⟶ N)
    (h : f ≫ k = g ≫ (twist).map f) (d : ℕ) :
    (U(d)).map f ≫ pointTorSemilinearAction A σ hσ k d =
      pointTorSemilinearAction A σ hσ g d ≫ (U(d)).map f := by
  have hN := (torPointTwistNatIso A σ hσ d).hom.naturality f
  simp only [Functor.comp_map] at hN
  simp only [pointTorSemilinearAction]
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    hN, Category.assoc]

/-- A scalar multiple of the semilinear action on the source module gives
the same scalar multiple of the native Tor action, with no change of
resolution. -/
theorem pointTorSemilinearAction_smul {M : C}
    (g : M ⟶ (twist).obj M) (r : R) (d : ℕ) :
    pointTorSemilinearAction A σ hσ ((r • 𝟙 M) ≫ g) d =
      r • pointTorSemilinearAction A σ hσ g d := by
  rw [pointTorSemilinearAction, Functor.map_comp, pointTor_map_smul_id,
    Linear.smul_comp, Category.id_comp, pointTorSemilinearAction, Linear.smul_comp]

end QtSelection.Geometry.Koszul
