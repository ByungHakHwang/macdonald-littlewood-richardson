import QtSelection.Geometry.Column.CurvilinearChart
import QtSelection.Geometry.Column.CurvilinearCycle
import QtSelection.Geometry.Column.Family

/-!
# The constant-horizontal families in the actual column chart
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Representable MonomialChart.Atlas
open QuadraticChart (PlaneVar)

universe u
variable {n : ℕ} (hn : 0 < n)
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra S R]

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n
private abbrev columnLabelsAt (_ : Type u) (n : ℕ) : Type u := OrderedLabel.{u} n

local notation "D" => columnIndexAt R n
local notation "E" => (curvilinearColumnOrdering n : columnLabelsAt R n ≃ Fin n)
local notation "B" => curvilinearBasis R E
local notation "V" => (columnLabelsAt R n → R)

/-- The operator point of the actual column chart with constant `x = z`. -/
def curvilinearColumnConstantOperators (z : R) (b : Fin n → R) :
    Operators (Pi.basisFun R (OrderedLabel.{u} n)) (ferrersWords D) where
  x := z • 1
  y := curvilinearCompanion R E b
  vector := B (curvilinearFirst hn)
  commute := by
    rw [Algebra.smul_def, mul_one]
    exact Algebra.commutes _ _
  word_eq i := by
    rw [ferrersWords_curvilinearColumn]
    simp only [curvilinearWords, pow_zero, one_mul]
    simpa only [curvilinearBasis_apply, Equiv.symm_apply_apply] using
      curvilinearCompanion_pow_first R E b hn (E i)

/-- The chart-ring map for the constant-horizontal companion family. -/
def curvilinearColumnConstantPoint (z : R) (b : Fin n → R) :
    CoordinateRing S (ferrersWords D) →ₐ[S] R :=
  homOfPoint (MatrixPoint.ofOperators (curvilinearColumnConstantOperators hn z b))

private theorem curvilinearColumnConstantPoint_matrix (z : R) (b : Fin n → R) :
    pointOfHom (curvilinearColumnConstantPoint (S := S) hn z b) =
      MatrixPoint.ofOperators (curvilinearColumnConstantOperators hn z b) :=
  pointOfHom_homOfPoint _

private theorem matrix_scalar_of_smul_one (z : R) :
    LinearMap.toMatrixAlgEquiv' (z • (1 : Module.End R V)) = Matrix.scalar _ z := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv'_apply, LinearMap.smul_apply, Module.End.one_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private theorem curvilinearCompanion_entry (b : Fin n → R) (i j : OrderedLabel.{u} n) :
    LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R E b) i j =
      if h : (E j).val + 1 < n then
        (if i = (E).symm ⟨(E j).val + 1, h⟩ then (1 : R) else 0) else -b (E i) := by
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  have hB : (B) (E j) = Pi.single j (1 : R) := by simp
  rw [← hB, curvilinearCompanion_basis]
  by_cases h : (E j).val + 1 < n
  · rw [dite_eq_left h, dite_eq_left h, curvilinearBasis_apply, Pi.basisFun_apply]
    by_cases hi : i = (E).symm ⟨(E j).val + 1, h⟩ <;> simp [hi]
  · rw [dite_eq_right h, dite_eq_right h, Pi.neg_apply]
    have hc := congrArg (fun f : Fin n → R ↦ f (E i))
      ((B).equivFun.apply_symm_apply b)
    simpa only [curvilinearBasis_coords, Equiv.symm_apply_apply] using congrArg Neg.neg hc

/-- Scalar-horizontal companion families are natural under a change of coefficients. -/
theorem curvilinearColumnConstantPoint_natural {T : Type u} [CommRing T] [Algebra S T]
    (g : R →ₐ[S] T) (z : R) (b : Fin n → R) :
    g.comp (curvilinearColumnConstantPoint (S := S) hn z b) =
      curvilinearColumnConstantPoint (S := S) hn (g z) (g ∘ b) := by
  apply homEquivMatrixPoint.injective
  change pointOfHom (g.comp _) = pointOfHom _
  rw [pointOfHom_comp, curvilinearColumnConstantPoint_matrix,
    curvilinearColumnConstantPoint_matrix]
  apply MatrixPoint.ext_data
  · change (LinearMap.toMatrixAlgEquiv' (z • (1 : Module.End R V))).map g.toRingHom =
      LinearMap.toMatrixAlgEquiv' (g z • (1 : Module.End T (OrderedLabel.{u} n → T)))
    rw [matrix_scalar_of_smul_one z, matrix_scalar_of_smul_one (g z)]
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.map_apply, h]
  · ext i j
    change g (LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R E b) i j) =
      LinearMap.toMatrixAlgEquiv' (curvilinearCompanion T E (g ∘ b)) i j
    rw [curvilinearCompanion_entry b, curvilinearCompanion_entry (g ∘ b)]
    by_cases h : (E j).val + 1 < n
    · rw [dite_eq_left h, dite_eq_left h]
      by_cases hij : i = (E).symm ⟨(E j).val + 1, h⟩ <;> simp [hij]
    · rw [dite_eq_right h, dite_eq_right h, map_neg]
      rfl
  · funext i
    change g ((B) (curvilinearFirst hn) i) =
      curvilinearBasis T E (curvilinearFirst hn) i
    by_cases hi : i = (E).symm (curvilinearFirst hn) <;>
      simp [Pi.basisFun_apply, hi]

/-- The cycle of the constant-horizontal point interpolates the given ordered roots. -/
theorem curvilinearColumnConstantPoint_cycleForm [IsDomain R] (z : R) (b : Fin n → R)
    (r : OrderedLabel.{u} n → R) (hInj : Function.Injective r)
    (h : ∀ i, (curvilinearMonicPolynomial R b).eval (r i) = 0) :
    (pointOfHom (curvilinearColumnConstantPoint (S := S) hn z b)).cycleForm =
      orderedPointForm (fun i ↦ (z, r i)) := by
  rw [curvilinearColumnConstantPoint_matrix, MatrixPoint.cycleForm, orderedPointForm_eq_diagonal]
  change CycleForm.form (LinearMap.toMatrixAlgEquiv' (z • (1 : Module.End R V)))
      (LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R E b)) =
    CycleForm.form (Matrix.diagonal fun _ ↦ z) (Matrix.diagonal r)
  rw [matrix_scalar_of_smul_one z]
  exact curvilinearCompanion_scalar_cycleForm R E z b r hInj h

section Field

variable (K : Type u) [Field K] [Algebra S K]

/-- At vertical relation `y^n = 0`, the companion chart point is the column
family with plane ideal `(x - z, y^n)`. -/
theorem curvilinearColumnConstantPoint_zero_ideal (z : K) :
    (homEquivChartIdeal (curvilinearColumnConstantPoint (S := S) hn z (0 : Fin n → K))).val =
      (columnFamily K n z).ideal := by
  let O := curvilinearColumnConstantOperators hn z (0 : Fin n → K)
  let F := columnFamily K n z
  have hChart : (homEquivChartIdeal (curvilinearColumnConstantPoint (S := S) hn z
      (0 : Fin n → K))).val = O.ideal := by
    change (pointOfHom (curvilinearColumnConstantPoint (S := S) hn z (0 : Fin n → K))).toOperators.ideal = _
    rw [curvilinearColumnConstantPoint_matrix]
    exact congrArg Operators.ideal ((MatrixPoint.equivOperators).apply_symm_apply O)
  rw [hChart]
  have hInc : F.ideal ≤ O.ideal := by
    change (columnFamily K n z).ideal ≤ O.ideal
    rw [columnFamily_ideal_eq_span K n z hn]
    apply Ideal.span_le.mpr
    intro p hp
    rcases hp with rfl | hp
    · change O.evaluate (MvPolynomial.X PlaneVar.x - MvPolynomial.C z) = 0
      rw [map_sub, Operators.evaluate_x, show O.evaluate (MvPolynomial.C z) = algebraMap K _ z from
        O.evaluate.commutes z]
      change z • (1 : Module.End K (OrderedLabel.{u} n → K)) - _ = 0
      rw [Algebra.smul_def, mul_one, sub_self]
    · obtain rfl := Set.mem_singleton_iff.mp hp
      apply (Operators.mem_ideal_iff_orbit_eq_zero O _).mpr
      rw [Operators.orbit_apply, map_pow, Operators.evaluate_y]
      change (curvilinearCompanion K (curvilinearColumnOrdering n : OrderedLabel.{u} n ≃ Fin n) (0 : Fin n → K) ^ n)
        (curvilinearBasis K (curvilinearColumnOrdering n : OrderedLabel.{u} n ≃ Fin n) (curvilinearFirst hn)) = 0
      rw [curvilinearCompanion_pow_n, map_zero, neg_zero]
  apply le_antisymm _ hInc
  intro p hp
  let p0 : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have hF := F.rankAtStalk_eq p0
  rw [Module.rankAtStalk_eq_finrank_of_free] at hF
  let _ : Module.Finite K (MvPolynomial PlaneVar K ⧸ O.ideal) := Module.Finite.of_basis O.quotientBasis
  have hO : Module.finrank K (MvPolynomial PlaneVar K ⧸ O.ideal) = n := by
    rw [Module.finrank_eq_card_basis O.quotientBasis, Fintype.card_ulift, Fintype.card_fin]
  let f := Ideal.Quotient.factorₐ K hInc
  have hInj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (hF.trans hO.symm)).mpr
      (Ideal.Quotient.factor_surjective hInc)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hInj
  rw [show f (Ideal.Quotient.mk F.ideal p) = Ideal.Quotient.mk O.ideal p from rfl, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

end Field

end QtSelection.Geometry.Column
