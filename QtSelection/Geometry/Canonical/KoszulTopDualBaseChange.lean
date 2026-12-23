import QtSelection.Geometry.Canonical.KoszulTopDualExt
import QtSelection.Geometry.Character.KoszulBaseChange

/-!
# Coefficient base change of top Koszul volume cocycles
-/

noncomputable section

open CategoryTheory Module RingTheory.Sequence TensorProduct

namespace QtSelection.Geometry.Koszul

universe u

variable {R S ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [LinearOrder ι] [Fintype ι]

omit [LinearOrder ι] in
private theorem gradeTopCoordinate_basis_eq_one (q : ℕ) (h : Fintype.card ι = q)
    (s : {s : Finset ι // s.card = q}) :
    gradeTopCoordinate (R := R) q h (gradeBasis R ι q s) = 1 := by
  let t : {s : Finset ι // s.card = q} := ⟨Finset.univ, Finset.card_univ.trans h⟩
  have ht : s = t := Subtype.ext (Finset.eq_univ_of_card s.val (s.property.trans h.symm))
  rw [ht]
  exact gradeTopCoordinate_basis (R := R) q h

omit [LinearOrder ι] in
/-- The coefficient change of a Koszul element preserves its top volume coordinate. -/
theorem gradeTopCoordinate_coefficientMap (q : ℕ) (h : Fintype.card ι = q) (z : grade R ι q) :
    gradeTopCoordinate (R := S) q h (gradeCoefficientMap S q z) =
      algebraMap R S (gradeTopCoordinate (R := R) q h z) := by
  let l := ((gradeTopCoordinate (R := S) q h).toLinearMap.restrictScalars R).comp
    (gradeCoefficientMap S q)
  let r := (Algebra.linearMap R S).comp (gradeTopCoordinate (R := R) q h).toLinearMap
  have he : l = r := by
    apply (gradeBasis R ι q).ext
    intro s
    change gradeTopCoordinate (R := S) q h (gradeCoefficientMap S q (gradeBasis R ι q s)) =
      algebraMap R S (gradeTopCoordinate (R := R) q h (gradeBasis R ι q s))
    rw [gradeCoefficientMap_basis, gradeTopCoordinate_basis_eq_one, gradeTopCoordinate_basis_eq_one, map_one]
  exact DFunLike.congr_fun he z

omit [LinearOrder ι] [Fintype ι] in
/-- Extend a functional on a homogeneous Koszul term through the coefficient ring. -/
def gradeDualCoefficientMap (p : ℕ) (φ : Module.Dual R (grade R ι p)) :
    Module.Dual S (grade S ι p) :=
  (AlgebraTensorModule.rid R S S).toLinearMap.comp
    ((φ.baseChange S).comp (gradeBaseChangeEquiv (R := R) (ι := ι) S p).symm.toLinearMap)

omit [LinearOrder ι] [Fintype ι] in
@[simp] theorem gradeDualCoefficientMap_apply (p : ℕ) (φ : Module.Dual R (grade R ι p))
    (z : grade R ι p) :
    gradeDualCoefficientMap (S := S) p φ (gradeCoefficientMap S p z) = algebraMap R S (φ z) := by
  rw [← gradeBaseChangeEquiv_tmul_one S p z]
  simp only [gradeDualCoefficientMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul,
    Algebra.smul_def, mul_one]

omit [LinearOrder ι] [Fintype ι] in
/-- The normalized top cocycle commutes with extension of the coefficients and its equation list. -/
theorem topKoszulCocycle_coefficientMap {n : ℕ} (a : Fin (n + 1) → R)
    (ha : IsWeaklyRegular R (List.ofFn a))
    (hS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))
    (r : R) (z : grade R (KoszulFin.{u} (n + 1)) (n + 1)) :
    topKoszulCocycle (algebraMap R S ∘ a) hS (algebraMap R S r)
        (gradeCoefficientMap S (n + 1) z) =
      algebraMap R S (topKoszulCocycle a ha r z) := by
  let h : Fintype.card (KoszulFin.{u} (n + 1)) = n + 1 := by simp
  change algebraMap R S r * gradeTopCoordinate (R := S) (n + 1) h
      (gradeCoefficientMap S (n + 1) z) =
    algebraMap R S (r * gradeTopCoordinate (R := R) (n + 1) h z)
  rw [gradeTopCoordinate_coefficientMap, map_mul]

end QtSelection.Geometry.Koszul
