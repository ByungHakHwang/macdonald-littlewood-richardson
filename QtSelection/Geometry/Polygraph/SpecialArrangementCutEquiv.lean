import QtSelection.Geometry.Polygraph.AssignmentFamilyCuts
import QtSelection.Geometry.Polygraph.AddedTypeRelabel
import QtSelection.Geometry.Polygraph.SpecialArrangementPresentation
import QtSelection.Geometry.Polygraph.CoordinateAxes

/-!
# The special-arrangement ring as an actual polygraph cut
-/

noncomputable section


open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]
variable (original : Finset ι) (added : Finset κ)

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι (Unit ⊕ κ)
local notation "D" => CoordinateRing K ι κ
local notation "B" => SpecialArrangementRing K ι κ original added
local notation "R₀" => relations K ι (Unit ⊕ κ)
local notation "F" => specialArrangementFamily ι κ original added
local notation "c" => Sum.inr (Sum.inl ())
local notation "G" => horizontalCoordinateIdeal K ι (Unit ⊕ κ) F c
local notation "J" => assignmentFamilyCutIdeal K ι (Unit ⊕ κ) F c
local notation "ins" => addedRelabelHom K ι (Sum.inr : κ → Unit ⊕ κ)

private theorem relations_le_specialArrangementCut : R₀ ≤ G := by
  intro p hp
  rw [horizontalCoordinateIdeal_eq_iInf_sectionErase]
  apply Ideal.mem_iInf.mpr
  intro f
  have hf : sectionEval K ι (Unit ⊕ κ) f.val p = 0 := Ideal.mem_iInf.mp hp f.val
  change eraseHorizontal K ι {sectionHorizontalLabel ι (Unit ⊕ κ) f.val c}
    (sectionEval K ι (Unit ⊕ κ) f.val p) = 0
  rw [hf, map_zero]

private theorem specialArrangementCut_map : (G).map (Ideal.Quotient.mkₐ K R₀) = J :=
  horizontalCoordinateIdeal_map K ι (Unit ⊕ κ) F c

/-- The monogenic special arrangement is the quotient of the actual enlarged
polygraph by the permitted assignment sections and their horizontal cut. -/
def specialArrangementCutEquiv : (A ⧸ J) ≃ₐ[K] B :=
  (Ideal.quotientEquivAlgOfEq K (specialArrangementCut_map K ι κ original added).symm).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ K R₀ G).trans
      ((Ideal.quotientEquivAlgOfEq K (sup_eq_right.mpr (relations_le_specialArrangementCut K ι κ original added))).trans
        (specialArrangementPresentationEquiv K ι κ original added)))

@[simp]
theorem specialArrangementCutEquiv_mk_ground (a : D) :
    specialArrangementCutEquiv K ι κ original added (Ideal.Quotient.mk J (ins a)) = algebraMap D B a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [addedRelabelHom_mk, specialArrangementCutEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  change (specialArrangementPresentationEquiv K ι κ original added)
    ((Ideal.quotientEquivAlgOfEq K (sup_eq_right.mpr (relations_le_specialArrangementCut K ι κ original added)))
      ((DoubleQuot.quotQuotEquivQuotSup R₀ G)
        (DoubleQuot.quotQuotMk R₀ G (rename (addedRelabelVariable ι (Sum.inr : κ → Unit ⊕ κ)) p)))) = _
  rw [DoubleQuot.quotQuotEquivQuotSup_quotQuotMk, Ideal.quotientEquivAlgOfEq_mk]
  have h : addedRelabelVariable ι (Sum.inr : κ → Unit ⊕ κ) = specialArrangementGroundVariable ι κ := by
    funext x
    rcases x with ⟨i, b⟩ | ⟨j, b⟩ <;> rfl
  rw [h]
  exact specialArrangementPresentationEquiv_mk_ground K ι κ original added p

local notation "y" => additionalCoordinate K ι (Unit ⊕ κ) (Sum.inl (), true)

@[simp]
theorem specialArrangementCutEquiv_mk_vertical :
    specialArrangementCutEquiv K ι κ original added (Ideal.Quotient.mk J y) =
      Ideal.Quotient.mk (specialArrangementIdeal K ι κ original added) Polynomial.X := by
  rw [specialArrangementCutEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  change (specialArrangementPresentationEquiv K ι κ original added)
    ((Ideal.quotientEquivAlgOfEq K (sup_eq_right.mpr (relations_le_specialArrangementCut K ι κ original added)))
      ((DoubleQuot.quotQuotEquivQuotSup R₀ G)
        (DoubleQuot.quotQuotMk R₀ G (X (.inr (.inl (), true)))))) = _
  rw [DoubleQuot.quotQuotEquivQuotSup_quotQuotMk, Ideal.quotientEquivAlgOfEq_mk]
  exact specialArrangementPresentationEquiv_mk_vertical K ι κ original added

omit [DecidableEq ι] in
private theorem addedInr_preserves_algebraMap_vertical (v : V) : ins (algebraMap V D v) = algebraMap V A v := by
  let p := rename (R := K) (fun i : ι ↦ (i, true)) v
  change ins (originalCoordinates K ι κ p) = originalCoordinates K ι (Unit ⊕ κ) p
  apply toSections_injective K ι (Unit ⊕ κ)
  funext f
  change restrict K ι (Unit ⊕ κ) f (ins (originalCoordinates K ι κ p)) =
    restrict K ι (Unit ⊕ κ) f (originalCoordinates K ι (Unit ⊕ κ) p)
  rw [restrict_addedRelabelHom]
  exact (DFunLike.congr_fun (restrict_originalCoordinates K ι κ (f ∘ Sum.inr)) p).trans
    (DFunLike.congr_fun (restrict_originalCoordinates K ι (Unit ⊕ κ) f) p).symm

/-- The same special-arrangement comparison over the vertical scalars. -/
def specialArrangementCutVerticalEquiv : (A ⧸ J) ≃ₐ[V] B :=
  AlgEquiv.ofRingEquiv (f := (specialArrangementCutEquiv K ι κ original added).toRingEquiv) fun v ↦ by
    change specialArrangementCutEquiv K ι κ original added (Ideal.Quotient.mk J (algebraMap V A v)) = _
    rw [← addedInr_preserves_algebraMap_vertical K ι κ v, specialArrangementCutEquiv_mk_ground]
    rfl

omit [DecidableEq ι] in
/-- Evaluate a polynomial in the distinguished vertical coordinate while
including all its ground coefficients among the enlarged coordinates. -/
def specialArrangementLift : Polynomial D →ₐ[K] A :=
  Polynomial.eval₂AlgHom ins y (fun _ ↦ Commute.all _ _)

/-- The polynomial lift is a right inverse on quotient representatives. -/
theorem specialArrangementCutEquiv_mk_lift (p : Polynomial D) :
    specialArrangementCutEquiv K ι κ original added (Ideal.Quotient.mk J (specialArrangementLift K ι κ p)) =
      Ideal.Quotient.mk (specialArrangementIdeal K ι κ original added) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    have he : specialArrangementLift K ι κ (Polynomial.monomial n a) = ins a * y ^ n :=
      Polynomial.eval₂_monomial _ _
    rw [he, map_mul, map_pow, map_mul, map_pow, specialArrangementCutEquiv_mk_ground,
      specialArrangementCutEquiv_mk_vertical, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

end QtSelection.Geometry.Polygraph
