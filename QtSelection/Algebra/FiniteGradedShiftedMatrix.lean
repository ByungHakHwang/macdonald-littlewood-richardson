import QtSelection.Algebra.FiniteGradedCokernel

/-!
# Homogeneous matrices between shifted free modules
-/

noncomputable section

open CategoryTheory DirectSum

namespace QtSelection.Algebra.FiniteGradedModule

universe u

variable {R : Type u} [CommRing R] {ringGrade : ℕ → AddSubmonoid R}
  [SetLike.GradedMonoid ringGrade] [Decomposition ringGrade]
  {lower r s : ℕ}

variable (a : Fin r → ℕ) (b : Fin s → ℕ)
  (ha : ∀ i, lower ≤ a i) (hb : ∀ j, lower ≤ b j)
  (C : Matrix (Fin r) (Fin s) R)
  (hab : ∀ i j, a i ≤ b j)
  (hC : ∀ i j, C i j ∈ ringGrade (b j - a i))

local notation "A" => shiftedFreeModule (ringGrade := ringGrade) a ha
local notation "B" => shiftedFreeModule (ringGrade := ringGrade) b hb

/-- Entries of degree given by the difference of the shifts yield a
degree-preserving finite matrix map. -/
def shiftedMatrixHom : Hom B A where
  toLinearMap := Matrix.toLin' C
  map_mem_grade d x hx := by
    let z : Fin s → R := x
    change z ∈ shiftedFreeGrade ringGrade b d at hx
    have hx' := (mem_shiftedFreeGrade ringGrade b).mp hx
    apply (mem_shiftedFreeGrade ringGrade a).mpr
    intro i
    change (∑ j, C i j * z j) ∈ _
    by_cases hi : a i ≤ d
    · rw [ite_eq_left hi]
      apply AddSubmonoid.sum_mem
      intro j _
      by_cases hj : b j ≤ d
      · have hxj := hx' j
        rw [ite_eq_left hj] at hxj
        have h := hab i j
        rw [show d - a i = (b j - a i) + (d - b j) by omega]
        exact SetLike.mul_mem_graded (hC i j) hxj
      · have hxj := hx' j
        rw [ite_eq_right hj, AddSubmonoid.mem_bot] at hxj
        rw [hxj, mul_zero]
        exact (ringGrade _).zero_mem
    · rw [ite_eq_right hi, AddSubmonoid.mem_bot]
      apply Finset.sum_eq_zero
      intro j _
      have hj : ¬ b j ≤ d := fun h => hi ((hab i j).trans h)
      have hxj := hx' j
      rw [ite_eq_right hj, AddSubmonoid.mem_bot] at hxj
      rw [hxj, mul_zero]

/-- Taking the matrix in the specified homogeneous coordinate bases
recovers its original polynomial entries. -/
theorem shiftedMatrixHom_toMatrix :
    LinearMap.toMatrix (shiftedFreeModuleBasis (ringGrade := ringGrade) b hb).basis
      (shiftedFreeModuleBasis (ringGrade := ringGrade) a ha).basis
      (shiftedMatrixHom a b ha hb C hab hC).toLinearMap = C := by
  change LinearMap.toMatrix (Pi.basisFun R (Fin s)) (Pi.basisFun R (Fin r))
    (Matrix.toLin' C) = C
  rw [← Matrix.toLin_eq_toLin']
  exact LinearEquiv.apply_symm_apply _ _

end QtSelection.Algebra.FiniteGradedModule
