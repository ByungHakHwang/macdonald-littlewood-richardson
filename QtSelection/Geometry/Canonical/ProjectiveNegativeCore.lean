import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechShiftedFractions

noncomputable section

open ProjSpaceCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

variable (R : Type u) [CommRing R] (n : ℕ)
variable (d : ℕ)

open GradedModule

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

local notation "D" => GradedModule.FD R n (-(d : ℤ))
local notation "F" => GradedModule.free R n

private def cancelNegativeShiftHom : GradedModule.Hom ((D).shift d) F where
  toLinearMap := LinearMap.id
  mem_grade k p hp := by
    change p ∈ (F).grade (k + (d : ℤ) + -(d : ℤ)) at hp
    rw [add_neg_cancel_right] at hp
    exact hp
  xMul_comm _ := rfl

private def cancelNegativeShiftInv : GradedModule.Hom F ((D).shift d) where
  toLinearMap := LinearMap.id
  mem_grade k p hp := by
    change p ∈ (F).grade (k + (d : ℤ) + -(d : ℤ))
    simpa only [add_neg_cancel_right] using hp
  xMul_comm _ := rfl

private def cancelNegativeShiftEquiv (I : Finset (Fin (n + 1))) :
    GradedModule.sec ((D).shift d) I ≃ₗ[R] GradedModule.sec F I :=
  LinearEquiv.ofLinearMap
    ((cancelNegativeShiftHom R n d).secMap I) ((cancelNegativeShiftInv R n d).secMap I)
    (LinearMap.ext fun x => by obtain ⟨x⟩ := x; rfl)
    (LinearMap.ext fun x => by obtain ⟨x⟩ := x; rfl)

/-- Multiplication of a degree `-d` fraction by the chosen `d`th power is
the coordinate frame for the degree shift. -/
def negativeShiftCoordinateEquiv {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I) :
    GradedModule.sec D I ≃ₗ[R] GradedModule.sec F I :=
  (GradedModule.coordinateShiftEquiv D d i hi).symm.trans
    (cancelNegativeShiftEquiv R n d I)

theorem negativeShiftCoordinateEquiv_apply {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (hi : i ∈ I) (z : GradedModule.sec D I) :
    negativeShiftCoordinateEquiv R n d i hi z =
      (cancelNegativeShiftHom R n d).secMap I
        ((GradedModule.coordinateRaiseHom D d i).secMap I z) := rfl

theorem negativeShiftCoordinateEquiv_restrict {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (i : Fin (n + 1)) (hi : i ∈ I) (z : GradedModule.sec D I) :
    negativeShiftCoordinateEquiv R n d i (hIJ hi) (GradedModule.secIncl D hIJ z) =
      GradedModule.secIncl F hIJ (negativeShiftCoordinateEquiv R n d i hi z) := by
  let p := GradedModule.coordinateRaiseHom D d i
  let c := cancelNegativeShiftHom R n d
  change c.secMap J (p.secMap J (GradedModule.secIncl D hIJ z)) =
    GradedModule.secIncl F hIJ (c.secMap I (p.secMap I z))
  calc
    _ = c.secMap J (GradedModule.secIncl ((D).shift d) hIJ (p.secMap I z)) :=
      congrArg (c.secMap J) (LinearMap.congr_fun (p.secMap_incl hIJ).symm z)
    _ = _ := LinearMap.congr_fun (c.secMap_incl hIJ).symm (p.secMap I z)

private theorem free_coordinate_pow_apply (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R) :
    ((F).xMul i ^ d) p = (MvPolynomial.X i)^d * p := by
  induction d with
  | zero => simp only [pow_zero]; exact (one_mul p).symm
  | succ d ih =>
    erw [pow_succ', pow_succ', Module.End.mul_apply, ih]
    exact (mul_assoc (MvPolynomial.X i) (MvPolynomial.X i ^ d) p).symm

/-- On a representative, the degree-zero fraction has the same
denominator and the numerator multiplied by the frame monomial. -/
def negativeShiftRaiseFrac {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (q : GradedModule.Frac D I) : GradedModule.Frac F I where
  denExp := q.denExp
  hden := q.hden
  num := (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)^d * (show MvPolynomial (Fin (n + 1)) R from q.num)
  hnum := by
    have hp := (GradedModule.coordinateRaiseHom D d i).mem_grade _ _ q.hnum
    have h := (cancelNegativeShiftHom R n d).mem_grade _ _ hp
    let p : MvPolynomial (Fin (n + 1)) R := q.num
    change ((F).xMul i ^ d) p ∈ (F).grade _ at h
    exact (free_coordinate_pow_apply R n d i p) ▸ h

theorem negativeShiftCoordinateEquiv_apply_mk {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (hi : i ∈ I) (q : GradedModule.Frac D I) :
    negativeShiftCoordinateEquiv R n d i hi (GradedModule.sec.mk D I q) =
      GradedModule.sec.mk F I (negativeShiftRaiseFrac R n d i q) := by
  rw [negativeShiftCoordinateEquiv_apply]
  have h : ((F).xMul i ^ d) q.num = (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ d * (show MvPolynomial (Fin (n + 1)) R from q.num) :=
    free_coordinate_pow_apply R n d i q.num
  apply (GradedModule.sec_mk_eq F I).mpr
  refine ⟨0, fun _ _ ↦ rfl, ?_⟩
  exact congrArg (GradedModule.monMul F (0 + q.denExp)) h

end QtSelection.Geometry.Canonical.ProjectiveSpace
