import QtSelection.Geometry.Canonical.AffineCoinductionExtDegreeZero
import QtSelection.Geometry.Character.HaimanNestedDualInduction

/-!
# Comparing the Haiman affine dual with the localized ordered algebra
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable

universe u

section TensorAlgebra

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (p : Ideal R) [p.IsPrime]

local notation "S" => Localization.AtPrime p

/-- An affine algebra after coefficient localization, as a module over
the localized coefficient ring. -/
abbrev primeTensorAlgebraModule : ModuleCat.{u} S :=
  let T := Localization.AtPrime p
  ModuleCat.of T (T ⊗[R] A)

/-- Coefficient localization identifies the localized module of an affine
algebra with the underlying module of its tensor algebra. -/
def localizedAlgebraTensorModuleIso :
    ModuleCat.of S (LocalizedModule p.primeCompl A) ≅ primeTensorAlgebraModule R A p :=
  (LocalizedModule.equivTensorProduct p.primeCompl A).toModuleIso

/-- The Ext modules used before and after replacing localization by
the tensor algebra are canonically identified. -/
theorem localizedAlgebraExt_subsingleton_of_tensor (i : ℕ)
    (h : Subsingleton (Ext (primeTensorAlgebraModule R A p) (ModuleCat.of S S) i)) :
    Subsingleton (Ext (ModuleCat.of S (LocalizedModule p.primeCompl A)) (ModuleCat.of S S) i) := by
  let F := (extFunctor (C := ModuleCat.{u} S) i).flip.obj (ModuleCat.of S S)
  let e := F.mapIso (localizedAlgebraTensorModuleIso R A p).op
  let : Subsingleton (F.obj (Opposite.op (primeTensorAlgebraModule R A p))) := h
  exact (ConcreteCategory.bijective_of_isIso e.inv).injective.subsingleton

/-- The degree-zero Ext computation intertwines multiplication on the tensor
algebra with precomposition by multiplication on Ext. -/
def HasEquivariantTensorExtZero : Prop :=
  let T := Localization.AtPrime p
  let C := T ⊗[R] A
  let E := Ext (primeTensorAlgebraModule R A p) (ModuleCat.of T T) 0
  ∃ e : E ≃ₗ[T] C, ∀ (a : C) (x : E),
    e ((Ext.mk₀ (ModuleCat.ofHom (LinearMap.mul T C a))).comp x (by omega)) = a * e x

/-- An equivariant degree-zero Ext computation trivializes the localized
relative dual line. -/
theorem hasLocalizedAffineDualLine_of_equivariantExtZero (h : HasEquivariantTensorExtZero R A p) :
    HasLocalizedAffineDualLine R A p := by
  obtain ⟨e, he⟩ := h
  exact ⟨(affineCoinducedEquivOfExtZero e he).symm⟩

end TensorAlgebra

variable (K : Type u) [Field K] {n : ℕ}

/-- The induction's local dual criterion follows from computations of
positive Ext and equivariant degree-zero duality on the tensor algebra. -/
theorem isospectralLocalDualLineAtLength_of_tensorDual
    (hPositive : ∀ (D : FerrersIndex.{u} n) (p : Ideal (CoordinateRing K (ferrersWords D)))
      [p.IsMaximal] (i : ℕ),
      Subsingleton (Ext (primeTensorAlgebraModule
        (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) p)
        (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) (i + 1)))
    (hDual : ∀ (D : FerrersIndex.{u} n) (p : Ideal (CoordinateRing K (ferrersWords D)))
      [p.IsMaximal], HasEquivariantTensorExtZero
        (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) p) :
    IsospectralLocalDualLineAtLength K n := by
  refine ⟨fun D p _ i ↦ localizedAlgebraExt_subsingleton_of_tensor _ _ p (i + 1) (hPositive D p i), ?_⟩
  intro D p _
  exact hasLocalizedAffineDualLine_of_equivariantExtZero _ _ p (hDual D p)

end QtSelection.Geometry.Character
