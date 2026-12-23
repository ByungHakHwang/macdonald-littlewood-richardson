module

public import QtSelection.Jack.Deformation
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FinCases

/-!
# The Jack path as an embedding of rational function fields

The substitution with indeterminate α is injective. Translate both variables
by one, multiply the first variable by the second one, and then treat the first
variable as a coefficient in the rational function field of α.
-/

@[expose] public section

open scoped Polynomial

namespace QtSelection.Jack

open Polynomial (C X)

noncomputable section

/-- The field of rational functions in the Jack parameter α. -/
abbrev JackField := RatFunc ℚ

private def split : QTPolynomial ≃ₐ[ℚ] ℚ[X][X] :=
  (MvPolynomial.finSuccEquiv ℚ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)))

private theorem split_q : split qPolynomial = Polynomial.X := by
  rw [split, qPolynomial, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  simp

private theorem split_t : split tPolynomial = Polynomial.C Polynomial.X := by
  change split (MvPolynomial.X (Fin.succ (0 : Fin 1))) = _
  rw [split, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private theorem split_C (r : ℚ) : split (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  exact split.commutes r

private def translate (c : ℚ) : QTPolynomial →+* QTPolynomial :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C c)

private theorem translate_X (c : ℚ) (i : Fin 2) :
    translate c (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C c := by
  rw [translate, MvPolynomial.eval₂Hom_X']

private theorem translate_C (c r : ℚ) :
    translate c (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [translate, MvPolynomial.eval₂Hom_C]

private theorem translate_injective : Function.Injective (translate 1) := by
  have hcomp : (translate (-1)).comp (translate 1) = RingHom.id QTPolynomial := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change translate (-1) (translate 1 (MvPolynomial.C r)) = _
      rw [translate_C, translate_C, RingHom.id_apply]
    · intro i
      change translate (-1) (translate 1 (MvPolynomial.X i)) = MvPolynomial.X i
      rw [translate_X, map_add, translate_X, translate_C, add_assoc, ← map_add]
      simp
  exact (show Function.LeftInverse (translate (-1)) (translate 1) from
    fun p => RingHom.congr_fun hcomp p).injective

private def scaleVariable : QTPolynomial →+* QTPolynomial :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if i = 0 then qPolynomial * tPolynomial else tPolynomial)

private theorem scaleVariable_q : scaleVariable qPolynomial = qPolynomial * tPolynomial := by
  rw [scaleVariable, qPolynomial, MvPolynomial.eval₂Hom_X', ite_eq_left rfl]

private theorem scaleVariable_t : scaleVariable tPolynomial = tPolynomial := by
  rw [scaleVariable, tPolynomial, MvPolynomial.eval₂Hom_X',
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private def scalePolynomial : ℚ[X][X] :=
  Polynomial.C (Polynomial.X : ℚ[X]) * Polynomial.X

private theorem scalePolynomial_natDegree : scalePolynomial.natDegree = 1 := by
  rw [scalePolynomial, Polynomial.natDegree_C_mul Polynomial.X_ne_zero, Polynomial.natDegree_X]

private theorem split_comp_scaleVariable :
    split.toRingEquiv.toRingHom.comp scaleVariable =
      (Polynomial.compRingHom scalePolynomial).comp split.toRingEquiv.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change split (scaleVariable (MvPolynomial.C r)) =
      (split (MvPolynomial.C r)).comp scalePolynomial
    simp [scaleVariable, split_C]
  · intro i
    fin_cases i
    · change split (scaleVariable qPolynomial) = (split qPolynomial).comp scalePolynomial
      rw [scaleVariable_q, map_mul, split_q, split_t, Polynomial.X_comp, scalePolynomial, mul_comm]
    · change split (scaleVariable tPolynomial) = (split tPolynomial).comp scalePolynomial
      rw [scaleVariable_t, split_t, Polynomial.C_comp]

private theorem scalePolynomial_comp_injective :
    Function.Injective (Polynomial.compRingHom scalePolynomial) := by
  intro p p' hp
  have hz : (p - p').comp scalePolynomial = 0 := by
    change Polynomial.compRingHom scalePolynomial (p - p') = 0
    rw [map_sub, hp, sub_self]
  rcases Polynomial.comp_eq_zero_iff.mp hz with he | ⟨_, hc⟩
  · exact sub_eq_zero.mp he
  · have hd := congrArg Polynomial.natDegree hc
    simp [scalePolynomial_natDegree] at hd

private theorem scaleVariable_injective : Function.Injective scaleVariable := by
  have hinj : Function.Injective (split.toRingEquiv.toRingHom.comp scaleVariable) := by
    rw [split_comp_scaleVariable]
    exact scalePolynomial_comp_injective.comp split.injective
  exact fun p p' he => hinj (congrArg split he)

private def swapParameters : QTPolynomial ≃ₐ[ℚ] QTPolynomial :=
  MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

private def toJackPolynomial : QTPolynomial →+* JackField[X] :=
  (Polynomial.mapRingHom (algebraMap ℚ[X] JackField)).comp
    (split.toRingEquiv.toRingHom.comp swapParameters.toRingEquiv.toRingHom)

private theorem toJackPolynomial_injective : Function.Injective toJackPolynomial :=
  (Polynomial.map_injective _ (RatFunc.algebraMap_injective ℚ)).comp
    (split.injective.comp swapParameters.injective)

private theorem toJackPolynomial_q : toJackPolynomial qPolynomial = Polynomial.C RatFunc.X := by
  change Polynomial.map _ (split (swapParameters qPolynomial)) = _
  have hs : swapParameters qPolynomial = tPolynomial := by
    simp [swapParameters, qPolynomial, tPolynomial]
  rw [hs, split_t, Polynomial.map_C, RatFunc.algebraMap_X]

private theorem toJackPolynomial_t : toJackPolynomial tPolynomial = Polynomial.X := by
  change Polynomial.map _ (split (swapParameters tPolynomial)) = _
  have hs : swapParameters tPolynomial = qPolynomial := by
    simp [swapParameters, qPolynomial, tPolynomial]
  rw [hs, split_q, Polynomial.map_X]

private theorem toJackPolynomial_C (r : ℚ) : toJackPolynomial (MvPolynomial.C r) = C (r : JackField) := by
  change Polynomial.map _ (split (swapParameters (MvPolynomial.C r))) = _
  have hs : swapParameters (MvPolynomial.C r) = MvPolynomial.C r := swapParameters.commutes r
  rw [hs, split_C, Polynomial.map_C, RatFunc.algebraMap_C]
  simp

private theorem deformation_eq_comp :
    deformation (RatFunc.X : JackField) = (toJackPolynomial.comp scaleVariable).comp (translate 1) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [deformation, translate, scaleVariable, toJackPolynomial_C]
  · intro i
    fin_cases i
    · change deformation (RatFunc.X : JackField) qPolynomial =
        toJackPolynomial (scaleVariable (translate 1 qPolynomial))
      have htranslate : translate 1 qPolynomial = qPolynomial + 1 := by
        simpa only [qPolynomial, map_one] using translate_X 1 0
      rw [deformation_q, htranslate, map_add, map_one, scaleVariable_q, map_add, map_one,
        map_mul, toJackPolynomial_q, toJackPolynomial_t, add_comm]
    · change deformation (RatFunc.X : JackField) tPolynomial =
        toJackPolynomial (scaleVariable (translate 1 tPolynomial))
      have htranslate : translate 1 tPolynomial = tPolynomial + 1 := by
        simpa only [tPolynomial, map_one] using translate_X 1 1
      rw [deformation_t, htranslate, map_add, map_one, scaleVariable_t, map_add, map_one,
        toJackPolynomial_t, add_comm]

/-- The Jack deformation is injective when α itself is indeterminate. -/
theorem deformation_injective : Function.Injective (deformation (RatFunc.X : JackField)) := by
  rw [deformation_eq_comp]
  exact (toJackPolynomial_injective.comp scaleVariable_injective).comp translate_injective

/-- Substitute `q = 1 + αu` and `t = 1 + u` into the Macdonald coefficient field. -/
def jackFieldMap : QTField →+* RatFunc JackField :=
  IsFractionRing.lift
    (g := (algebraMap JackField[X] (RatFunc JackField)).comp (deformation (RatFunc.X : JackField)))
    ((RatFunc.algebraMap_injective JackField).comp deformation_injective)

@[simp] theorem jackFieldMap_algebraMap (p : QTPolynomial) :
    jackFieldMap (algebraMap QTPolynomial QTField p) =
      algebraMap JackField[X] (RatFunc JackField) (deformation (RatFunc.X : JackField) p) := by
  unfold jackFieldMap
  exact IsFractionRing.lift_algebraMap _ p

@[simp] theorem jackFieldMap_qParameter :
    jackFieldMap qParameter = 1 + RatFunc.C (RatFunc.X : JackField) * RatFunc.X := by
  simp [qParameter]

@[simp] theorem jackFieldMap_tParameter :
    jackFieldMap tParameter = 1 + RatFunc.X := by
  simp [tParameter]

end

end QtSelection.Jack
