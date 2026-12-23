import Mathlib.LinearAlgebra.Dual.Lemmas
import QtSelection.Geometry.Canonical.ExtOfBoundedProjectiveComplex
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-!
# The linear dual of a cochain complex

The Hom complex into the coefficient ring in degree zero identifies with
the complex of reflected linear duals and ordinary transposed
differentials. The degreewise conversion includes the signs from the
convention of the Hom differential.
-/

noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex
open CategoryTheory.Abelian

namespace QtSelection.Geometry.Canonical

universe u

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

private def reflectedDualD (n : ℤ) : Module.Dual R (K.X (-n)) →ₗ[R]
    Module.Dual R (K.X (-(n + 1))) :=
  (K.d (-(n + 1)) (-n)).hom.dualMap

/-- The cochain complex of reflected linear duals, with precomposition differentials. -/
def cochainLinearDual : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of R (Module.Dual R (K.X (-n))))
    (fun n => ModuleCat.ofHom (reflectedDualD K n)) <| by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro x
      have h := congrArg (fun g : K.X (-(n + 1 + 1)) ⟶ K.X (-n) => g x)
        (K.d_comp_d (-(n + 1 + 1)) (-(n + 1)) (-n))
      change f ((K.d (-(n + 1)) (-n)) ((K.d (-(n + 1 + 1)) (-(n + 1))) x)) = 0
      rw [show (K.d (-(n + 1)) (-n)) ((K.d (-(n + 1 + 1)) (-(n + 1))) x) = 0 from h,
        map_zero]

@[simp] theorem cochainLinearDual_d (n : ℤ) :
    (cochainLinearDual K).d n (n + 1) =
      ModuleCat.ofHom (reflectedDualD K n) := by
  simp only [cochainLinearDual, CochainComplex.of_d]

private def dualSign (n : ℤ) : ℤˣ := (n * (n + 1) / 2).negOnePow

private theorem dualSign_succ (n : ℤ) : dualSign (n + 1) * (n + 1).negOnePow = dualSign n := by
  unfold dualSign
  have h : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring]
    omega
  rw [h, Int.negOnePow_add, mul_assoc, Int.units_mul_self, mul_one]

local notation "B" => ModuleCat.of R R
private abbrev singleR (R : Type u) [CommRing R] := (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
local notation "H" => linearHomComplex R K (singleR R)

private def termDualEquiv (n : ℤ) : (H).X n ≃ₗ[R] Module.Dual R (K.X (-n)) :=
  (Cochain.toSingleLinearEquiv (R := R) (K := K) (X := B)
    (show -n + n = 0 by omega)).trans ModuleCat.homLinearEquiv

private def normalizedTermDualEquiv (n : ℤ) : (H).X n ≃ₗ[R] Module.Dual R (K.X (-n)) :=
  (termDualEquiv K n).trans (LinearEquiv.smulOfUnit
    (Units.map (Int.castRingHom R).toMonoidHom (dualSign n)))

private theorem normalizedTermDualEquiv_toSingleMk (n : ℤ) (g : K.X (-n) ⟶ B) :
    normalizedTermDualEquiv K n (Cochain.toSingleMk g (show -n + n = 0 by omega)) =
      dualSign n • g.hom := by
  change (Units.map (Int.castRingHom R).toMonoidHom (dualSign n) : Rˣ) •
    (Cochain.toSingleEquiv (show -n + n = 0 by omega)
      (Cochain.toSingleMk g (show -n + n = 0 by omega))).hom = _
  rw [Cochain.toSingleEquiv_toSingleMk]
  change (((dualSign n : ℤˣ) : ℤ) : R) • g.hom = ((dualSign n : ℤˣ) : ℤ) • g.hom
  exact Int.cast_smul_eq_zsmul R _ _

/-- The ordinary transpose complex represents the linear Hom complex into the base ring. -/
def cochainLinearDualIso : H ≅ cochainLinearDual K := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (normalizedTermDualEquiv K n).toModuleIso) ?_
  intro n m h
  have hm : n + 1 = m := h
  subst m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨g, hg⟩ := Cochain.toSingleMk_surjective x (-n) (show -n + n = 0 by omega)
  symm
  change normalizedTermDualEquiv K (n + 1) (δ n (n + 1) x) =
    ((cochainLinearDual K).d n (n + 1)).hom (normalizedTermDualEquiv K n x)
  rw [← hg, Cochain.δ_toSingleMk _ _ _ (-(n + 1)) (by omega),
    Units.smul_def, map_zsmul, normalizedTermDualEquiv_toSingleMk, normalizedTermDualEquiv_toSingleMk,
    cochainLinearDual_d]
  change (n + 1).negOnePow • (dualSign (n + 1) • ((K.d (-(n + 1)) (-n)) ≫ g).hom) =
    reflectedDualD K n (dualSign n • g.hom)
  have hmap : reflectedDualD K n (dualSign n • g.hom) =
      dualSign n • ((K.d (-(n + 1)) (-n)) ≫ g).hom := by
    change reflectedDualD K n (((dualSign n : ℤˣ) : ℤ) • g.hom) =
      ((dualSign n : ℤˣ) : ℤ) • ((K.d (-(n + 1)) (-n)) ≫ g).hom
    rw [map_zsmul]
    rfl
  rw [hmap, smul_smul, mul_comm (n + 1).negOnePow, dualSign_succ]

/-- Degreewise perfect pairings that make the differentials adjoint give
an isomorphism with the reflected dual cochain complex. -/
def cochainLinearDualIso_of_adjoint (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (p : ∀ i : ℤ, L.X i ≃ₗ[R] Module.Dual R (K.X (-i)))
    (hp : ∀ (i : ℤ) (x : L.X i), p (i + 1) (L.d i (i + 1) x) =
      (K.d (-(i + 1)) (-i)).hom.dualMap (p i x)) :
    L ≅ cochainLinearDual K := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i => (p i).toModuleIso) ?_
  intro i j hij
  have hj : i + 1 = j := hij
  subst j
  rw [cochainLinearDual_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (hp i x).symm

/-- A bounded projective complex can be used to calculate actual Ext
through its paired transpose complex. -/
def extLinearEquivOfBoundedPairedComplex (d : ℤ) [K.IsStrictlyLE d]
    [∀ j : ℤ, Projective (K.X j)] [K.IsGE 0] [K.IsLE 0]
    (A : ModuleCat.{u} R) (n : ℕ) (h : K.homology 0 ≅ A)
    (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (p : ∀ i : ℤ, L.X i ≃ₗ[R] Module.Dual R (K.X (-i)))
    (hp : ∀ (i : ℤ) (x : L.X i), p (i + 1) (L.d i (i + 1) x) =
      (K.d (-(i + 1)) (-i)).hom.dualMap (p i x)) :
    Ext A (ModuleCat.of R R) n ≃ₗ[R] L.homology n :=
  (extLinearEquivOfBoundedProjectiveConcentration R K d A (ModuleCat.of R R) n h).trans
    (HomologicalComplex.homologyMapIso
      (cochainLinearDualIso K ≪≫ (cochainLinearDualIso_of_adjoint K L p hp).symm) n).toLinearEquiv

end QtSelection.Geometry.Canonical
