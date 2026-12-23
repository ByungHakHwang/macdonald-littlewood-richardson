import QtSelection.Geometry.Canonical.TildeAffinePullback

/-!
# The actual pullback unit on an associated module over an affine scheme
-/

noncomputable section

set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory Opposite
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R A : CommRingCat.{u}} (f : R ⟶ A) (M : ModuleCat.{u} R)

local notation "g" => Spec.map f
local notation "P" => Scheme.Modules.pushforward (g)
local notation "G" => moduleSpecΓFunctor (R := R)
local notation "E" => (ModuleCat.extendScalars f.hom).obj M
local notation "B" => Scheme.Modules.pullbackPushforwardAdjunction (g)

/-- On the affine top opens, the adjunction unit sends a coefficient
generator to the corresponding generator of the scalar extension. -/
theorem tildePullbackAffineIso_hom_top_unit (m : M) :
    (tildePullbackAffineIso f M).hom.app ⊤
      (((B).unit.app (tilde M)).app ⊤ (tilde.toOpen M ⊤ m)) =
    tilde.toOpen (E) ⊤ ((1 : A) ⊗ₜ[R,f.hom] m) := by
  let adj := (tilde.adjunction (R := R)).comp (B)
  let φ := (tildePullbackAffineIso f M).hom
  let k : M ⟶ ((P) ⋙ (G)).obj (tilde (E)) := adj.unit.app M ≫ ((P) ⋙ (G)).map φ
  have hk : k m = tilde.toOpen (E) ⊤ ((1 : A) ⊗ₜ[R,f.hom] m) := by
    change (adj.unit.app M ≫ ((P) ⋙ (G)).map (tildePullbackAffineIso f M).hom) m = _
    rw [tildePullbackAffineIso]
    change (adj.unit.app M ≫ ((P) ⋙ (G)).map ((adj.leftAdjointUniq _).hom.app M)) m = _
    erw [Adjunction.unit_leftAdjointUniq_hom_app]
    rfl
  exact hk

end QtSelection.Geometry.Canonical
