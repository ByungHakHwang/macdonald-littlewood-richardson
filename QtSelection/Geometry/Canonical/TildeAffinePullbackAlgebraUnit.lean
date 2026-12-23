import QtSelection.Geometry.Canonical.TildeAffinePullbackUnit
import QtSelection.Geometry.Canonical.TildeAffinePushforwardNaturality

/-!
# The affine pullback unit in algebra tensor coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

/-- Morphisms from a pulled-back associated module are determined by
the pullback units of its original module generators. -/
theorem tildePullbackAffineHom_ext_of_top_generators {R A : CommRingCat.{u}}
    (f : Spec A ⟶ Spec R)
    (M : ModuleCat.{u} R) {N : (Spec A).Modules}
    {a b : (Scheme.Modules.pullback f).obj (tilde M) ⟶ N}
    (h : ∀ m : M,
      a.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).app ⊤
        (tilde.toOpen (R := R) M ⊤ m)) =
      b.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).app ⊤
        (tilde.toOpen (R := R) M ⊤ m))) : a = b := by
  let T := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (T.homEquiv (tilde M) N).injective
  apply tildeHom_ext_of_top_generators
  intro m
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h m

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (M : ModuleCat.{u} R) (N : ModuleCat.{u} A)

local notation "f" => CommRingCat.ofHom (algebraMap R A)
local notation "g" => Spec.map (f)

/-- Apply a linear isomorphism from the scalar-extended module to the
pullback unit of an affine section. -/
theorem tildePullbackAffineIso_hom_top_algebraUnit
    (e : ModuleCat.of A (A ⊗[R] M) ≅ N) (m : M) :
    (tildePullbackAffineIso (f) M ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (extendScalarsAlongAlgebraMapIso R A M ≪≫ e)).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (g)).unit.app (tilde M)).app ⊤
        (tilde.toOpen (R := CommRingCat.of R) M ⊤ m)) =
    tilde.toOpen (R := CommRingCat.of A) N ⊤ (e.hom ((1 : A) ⊗ₜ[R] m)) := by
  rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    tildePullbackAffineIso_hom_top_unit, Functor.mapIso_hom]
  exact (tilde_map_app_toOpen (R := CommRingCat.of A)
    (extendScalarsAlongAlgebraMapIso R A M ≪≫ e).hom ⊤ _).trans (by rfl)

end QtSelection.Geometry.Canonical
