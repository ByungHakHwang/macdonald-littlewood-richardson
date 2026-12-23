import QtSelection.Geometry.Canonical.CochainLinearDual

/-!
# Shifts in the linear dual of a cochain complex

Reflection of the grading changes the sign of the shift. This allows
a projective cochain complex with cohomology in an arbitrary single
degree to compute Ext by the shifted homology of its transpose.
-/

noncomputable section

open CategoryTheory CochainComplex HomologicalComplex
open CategoryTheory.Abelian

namespace QtSelection.Geometry.Canonical

universe u

variable {R : Type u} [CommRing R]

private theorem linearDual_d_of_succ (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (i j : ℤ) (h : i + 1 = j) :
    (cochainLinearDual K).d i j =
      ModuleCat.ofHom (K.d (-j) (-i)).hom.dualMap := by
  subst j
  exact cochainLinearDual_d K i

private def shiftDualIndexIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ) :
    K.X (-(i + -a)) ≅ K.X (-i + a) :=
  K.XIsoOfEq (by omega)

/-- Shifting the input complex shifts its reflected linear dual in the opposite direction. -/
def cochainLinearDualShiftIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    cochainLinearDual (K⟦a⟧) ≅ (cochainLinearDual K)⟦-a⟧ := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i => (shiftDualIndexIso K a i).toLinearEquiv.dualMap.toModuleIso) ?_
  intro i j hij
  have h : i + 1 = j := hij
  rw [linearDual_d_of_succ _ _ _ h, shiftFunctor_obj_d', Int.negOnePow_neg,
    linearDual_d_of_succ _ _ _ (show (i + -a) + 1 = j + -a by omega),
    shiftFunctor_obj_d']
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change Module.Dual R (K.X (-i + a)) at f
  apply LinearMap.ext
  intro x
  change K.X (-(j + -a)) at x
  change a.negOnePow • f ((shiftDualIndexIso K a i).hom (K.d (-(j + -a)) (-(i + -a)) x)) =
    f ((a.negOnePow • K.d (-j + a) (-i + a)) ((shiftDualIndexIso K a j).hom x))
  have hcomm : K.d (-(j + -a)) (-(i + -a)) ≫ (shiftDualIndexIso K a i).hom =
      (shiftDualIndexIso K a j).hom ≫ K.d (-j + a) (-i + a) := by
    simp [shiftDualIndexIso]
  have hx := congrArg (fun g : K.X (-(j + -a)) ⟶ K.X (-i + a) => g x) hcomm
  change (shiftDualIndexIso K a i).hom (K.d (-(j + -a)) (-(i + -a)) x) =
    K.d (-j + a) (-i + a) ((shiftDualIndexIso K a j).hom x) at hx
  rw [hx]
  change (a.negOnePow : ℤ) • f _ = f ((a.negOnePow : ℤ) • _)
  exact (map_zsmul f _ _).symm

/-- A degree-`a` cohomology presentation by a bounded projective complex
computes Ext from the transpose in the complementary degree. -/
def extLinearEquivOfBoundedPairedShift
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (d a : ℤ)
    [K.IsStrictlyLE d] [∀ j : ℤ, Projective (K.X j)] [K.IsGE a] [K.IsLE a]
    (A : ModuleCat.{u} R) (n : ℕ) (h : K.homology a ≅ A)
    (e : L ≅ cochainLinearDual K) : Ext A (ModuleCat.of R R) n ≃ₗ[R] L.homology ((n : ℤ) - a) := by
  let : (K⟦a⟧).IsStrictlyLE (d - a) := K.isStrictlyLE_shift d a (d - a) (by omega)
  let : ∀ j : ℤ, Projective ((K⟦a⟧).X j) := fun j =>
    ‹∀ j : ℤ, Projective (K.X j)› (j + a)
  let : (K⟦a⟧).IsGE 0 := K.isGE_shift a a 0 (by omega)
  let : (K⟦a⟧).IsLE 0 := K.isLE_shift a a 0 (by omega)
  let hK := (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) a 0 a (by omega)).app K
  let eDual := cochainLinearDualIso (K⟦a⟧) ≪≫ cochainLinearDualShiftIso K a ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-a)).mapIso e.symm
  let hL := (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) (-a) n
    ((n : ℤ) - a) (by omega)).app L
  exact (extLinearEquivOfBoundedProjectiveConcentration R (K⟦a⟧) (d - a)
    A (ModuleCat.of R R) n (hK ≪≫ h)).trans
    ((homologyMapIso eDual n ≪≫ hL).toLinearEquiv)

end QtSelection.Geometry.Canonical
