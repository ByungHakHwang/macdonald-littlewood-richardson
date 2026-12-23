import QtSelection.Geometry.Canonical.CochainLinearDualShift

/-!
# Naturality of the reflected cochain dual
-/

noncomputable section

open CategoryTheory CochainComplex HomologicalComplex

namespace QtSelection.Geometry.Canonical

universe u

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{u} R) ℤ}

/-- A cochain map induces the map of reflected duals given by precomposition. -/
def cochainLinearDualMap (f : K ⟶ L) : cochainLinearDual L ⟶ cochainLinearDual K where
  f i := ModuleCat.ofHom (f.f (-i)).hom.dualMap
  comm' i j hij := by
    have hj : i + 1 = j := hij
    subst j
    rw [cochainLinearDual_d, cochainLinearDual_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    change Module.Dual R (L.X (-i)) at g
    apply LinearMap.ext
    intro x
    change g (f.f (-i) (K.d (-(i + 1)) (-i) x)) =
      g (L.d (-(i + 1)) (-i) (f.f (-(i + 1)) x))
    exact congrArg g (congrArg (fun h : K.X (-(i + 1)) ⟶ L.X (-i) => h x)
      (f.comm (-(i + 1)) (-i)).symm)

@[simp] theorem cochainLinearDualMap_f (f : K ⟶ L) (i : ℤ) :
    (cochainLinearDualMap f).f i = ModuleCat.ofHom (f.f (-i)).hom.dualMap :=
  rfl

/-- The transpose-and-shift comparison commutes with precomposition by cochain maps. -/
theorem cochainLinearDualShiftIso_naturality (f : K ⟶ L) (a : ℤ) :
    cochainLinearDualMap (f⟦a⟧') ≫ (cochainLinearDualShiftIso K a).hom =
      (cochainLinearDualShiftIso L a).hom ≫ (cochainLinearDualMap f)⟦-a⟧' := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  change Module.Dual R (L.X (-i + a)) at g
  apply LinearMap.ext
  intro x
  let h : -(i + -a) = -i + a := by omega
  change g (f.f (-i + a) ((K.XIsoOfEq h).hom x)) =
    g ((L.XIsoOfEq h).hom (f.f (-(i + -a)) x))
  exact congrArg g
    (congrArg (fun v : K.X (-(i + -a)) ⟶ L.X (-i + a) => v x)
      (XIsoOfEq_hom_naturality f h).symm)

/-- An adjoint term pairing intertwines compatible morphisms of the complexes. -/
theorem cochainLinearDualIso_of_adjoint_naturality
    {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) (g : P ⟶ Q)
    (p : ∀ i : ℤ, P.X i ≃ₗ[R] Module.Dual R (L.X (-i)))
    (q : ∀ i : ℤ, Q.X i ≃ₗ[R] Module.Dual R (K.X (-i)))
    (hp : ∀ (i : ℤ) (x : P.X i), p (i + 1) (P.d i (i + 1) x) =
      (L.d (-(i + 1)) (-i)).hom.dualMap (p i x))
    (hq : ∀ (i : ℤ) (x : Q.X i), q (i + 1) (Q.d i (i + 1) x) =
      (K.d (-(i + 1)) (-i)).hom.dualMap (q i x))
    (h : ∀ (i : ℤ) (x : P.X i), q i (g.f i x) = (f.f (-i)).hom.dualMap (p i x)) :
    g ≫ (cochainLinearDualIso_of_adjoint K Q q hq).hom =
      (cochainLinearDualIso_of_adjoint L P p hp).hom ≫ cochainLinearDualMap f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact h i x

end QtSelection.Geometry.Canonical
