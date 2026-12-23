import QtSelection.Geometry.Column.CurvilinearColumnPoint
import QtSelection.Geometry.Column.IsospectralFiber
import QtSelection.Geometry.MonomialChart.Atlas.ChartPoint
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartRingEvaluation

/-!
# The exact coinvariant fibre over a column

The companion of the polynomial with universal ordered roots gives a map
from the reduced ordered chart to a polynomial ring. Setting the elementary
symmetric functions to zero specializes this map to the column fibre.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart.Representable MonomialChart.Atlas
open QuadraticChart (PlaneVar)

universe u

variable (K : Type u) [Field K] {n : ℕ} (hn : 0 < n) (z : K)

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n
local notation "D" => columnIndexAt K n
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "P" => MvPolynomial (Fin n) K
local notation "A" => Coinvariant K n
local notation "Reduced" => reducedOrderedChartRing K D

private def orderedRootsPolynomial : Polynomial P :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i))

private def orderedRootsCoefficients (i : Fin n) : P :=
  (orderedRootsPolynomial K (n := n)).coeff i.val

private theorem orderedRootsPolynomial_monic : (orderedRootsPolynomial K (n := n)).Monic := by
  unfold orderedRootsPolynomial
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C (MvPolynomial.X i))

private theorem orderedRootsPolynomial_natDegree :
    (orderedRootsPolynomial K (n := n)).natDegree = n := by
  unfold orderedRootsPolynomial
  rw [Polynomial.natDegree_prod_of_monic]
  · simp
  · exact fun i _ ↦ Polynomial.monic_X_sub_C (MvPolynomial.X i)

private theorem orderedRootsPolynomial_eq :
    curvilinearMonicPolynomial P (orderedRootsCoefficients K) = orderedRootsPolynomial K (n := n) := by
  symm
  rw [(orderedRootsPolynomial_monic K (n := n)).as_sum, orderedRootsPolynomial_natDegree,
    curvilinearMonicPolynomial, curvilinearPolynomial]
  exact congrArg ((Polynomial.X ^ n : Polynomial P) + ·)
    (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Polynomial.C ((orderedRootsPolynomial K (n := n)).coeff i) *
      Polynomial.X ^ i) n).symm

private def rootCoordinate (i : OrderedLabel.{u} n) : P := MvPolynomial.X i.down

private theorem orderedRootsPolynomial_eval (i : OrderedLabel.{u} n) :
    (curvilinearMonicPolynomial P (orderedRootsCoefficients K)).eval (rootCoordinate K i) = 0 := by
  rw [orderedRootsPolynomial_eq, orderedRootsPolynomial, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i.down)
  simp [rootCoordinate]

private def interpolatingChartPoint : Chart →ₐ[K] P :=
  curvilinearColumnConstantPoint (S := K) hn (MvPolynomial.C z) (orderedRootsCoefficients K)

private def interpolatingOrderedPoint : OrderedCoordinateRing K n →ₐ[K] P :=
  orderedPointEval K (fun i ↦ (MvPolynomial.C z, rootCoordinate K i))

private theorem interpolating_eval_compatible :
    (interpolatingChartPoint K hn z).toRingHom.comp (cycleCoefficientHom K n (ferrersWords D)).toRingHom =
      (interpolatingOrderedPoint K (n := n) z).toRingHom.comp (orderedCycleCoefficientHom K n).toRingHom := by
  have he : (interpolatingChartPoint K hn z).comp (cycleCoefficientHom K n (ferrersWords D)) =
      (interpolatingOrderedPoint K (n := n) z).comp (orderedCycleCoefficientHom K n) := by
    rw [interpolatingOrderedPoint, eval_cycleCoefficientHom, eval_orderedCycleCoefficientHom, interpolatingChartPoint,
      curvilinearColumnConstantPoint_cycleForm hn (S := K) _ _ (rootCoordinate K)
        ((MvPolynomial.X_injective).comp ULift.down_injective) (orderedRootsPolynomial_eval K)]
  exact congrArg AlgHom.toRingHom he

private def coinvariantQuotient : P →ₐ[K] A := Ideal.Quotient.mkₐ K (coinvariantIdeal K n)

private theorem orderedRootsCoefficients_specialize (i : Fin n) :
    coinvariantQuotient K (n := n) (orderedRootsCoefficients K i) = 0 := by
  have he : (orderedRootsPolynomial K (n := n)).map (coinvariantQuotient K).toRingHom =
      (Polynomial.X : Polynomial A) ^ n := by
    unfold orderedRootsPolynomial
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact prod_linear_coordinate K n
  have h := congrArg (fun p : Polynomial A ↦ p.coeff i.val) he
  change (coinvariantQuotient K).toRingHom (orderedRootsCoefficients K i) = 0
  simpa only [orderedRootsCoefficients, Polynomial.coeff_map, Polynomial.coeff_X_pow,
    Nat.ne_of_lt i.isLt, ite_false] using h

/-- The algebra map specifying the field-valued column point. -/
def curvilinearColumnSpecialization : Chart →ₐ[K] K :=
  curvilinearColumnConstantPoint (S := K) hn z (0 : Fin n → K)

private theorem interpolatingChart_specializes :
    (coinvariantQuotient K).comp (interpolatingChartPoint K hn z) =
      (Algebra.ofId K A).comp (curvilinearColumnSpecialization K hn z) := by
  unfold interpolatingChartPoint curvilinearColumnSpecialization
  rw [curvilinearColumnConstantPoint_natural, curvilinearColumnConstantPoint_natural]
  have hZero : (coinvariantQuotient K (n := n) ∘ orderedRootsCoefficients K) =
      (Algebra.ofId K A ∘ (0 : Fin n → K)) := by
    funext i
    simp only [Function.comp_apply, orderedRootsCoefficients_specialize, Pi.zero_apply, map_zero]
  rw [hZero]
  congr 1

/-- The coefficient algebra of the actual column point. -/
abbrev curvilinearColumnFiberAlgebra : Algebra Chart K :=
  (curvilinearColumnSpecialization K hn z).toRingHom.toAlgebra

/-- The coordinate ring of the isospectral fibre at the column point. -/
abbrev curvilinearColumnFiberRing :=
  @orderedChartFiberRing K _ n D K _ (curvilinearColumnFiberAlgebra K hn z)

private def reducedChart_interpolation : Reduced →+* P :=
  reducedOrderedChartRingLift K D (interpolatingChartPoint K hn z).toRingHom
    (interpolatingOrderedPoint K z).toRingHom (interpolating_eval_compatible K hn z)

private theorem reducedChart_interpolation_input (a : Chart) :
    reducedChart_interpolation K hn z (algebraMap Chart Reduced a) = interpolatingChartPoint K hn z a := by
  change reducedChart_interpolation K hn z (Ideal.Quotient.mk _ (orderedChartInputHom K D a)) = _
  rw [reducedChart_interpolation, reducedOrderedChartRingLift_mk]
  exact DFunLike.congr_fun (orderedChartRingLift_comp_input K D _ _ (interpolating_eval_compatible K hn z)) a

private theorem reducedChart_interpolation_y (i : OrderedLabel.{u} n) :
    reducedChart_interpolation K hn z (Ideal.Quotient.mk _ (orderedChartPointHom K D (MvPolynomial.X (i, true)))) =
      rootCoordinate K i := by
  rw [reducedChart_interpolation, reducedOrderedChartRingLift_mk]
  have h := DFunLike.congr_fun
    (orderedChartRingLift_comp_points K D _ _ (interpolating_eval_compatible K hn z))
    (MvPolynomial.X (i, true))
  change _ = (interpolatingOrderedPoint K z) (MvPolynomial.X (i, true)) at h
  simp only [RingHom.comp_apply] at h
  rw [h, interpolatingOrderedPoint, orderedPointEval, MvPolynomial.aeval_X, ite_eq_left rfl]

/-- Evaluation on the universal roots followed by the coinvariant quotient
restricts to the base-changed isospectral chart. -/
def curvilinearColumnFiberToCoinvariant : curvilinearColumnFiberRing K hn z →ₐ[K] A := by
  let _ : Algebra Chart K := curvilinearColumnFiberAlgebra K hn z
  let f : Reduced →ₐ[Chart] A :=
    { __ := (coinvariantQuotient K).toRingHom.comp (reducedChart_interpolation K hn z)
      commutes' c := by
        rw [IsScalarTower.algebraMap_eq Chart K A]
        change coinvariantQuotient K (reducedChart_interpolation K hn z (algebraMap Chart Reduced c)) =
          algebraMap K A (curvilinearColumnSpecialization K hn z c)
        rw [reducedChart_interpolation_input]
        exact DFunLike.congr_fun (interpolatingChart_specializes K hn z) c }
  exact AlgHom.liftEquiv Chart K Reduced A f

private theorem curvilinearColumnFiberToCoinvariant_y (i : OrderedLabel.{u} n) :
    let _ : Algebra Chart K := curvilinearColumnFiberAlgebra K hn z
    curvilinearColumnFiberToCoinvariant K hn z (orderedChartFiberCoordinate K D K (i, true)) =
      coordinate K n i.down := by
  let _ : Algebra Chart K := curvilinearColumnFiberAlgebra K hn z
  change curvilinearColumnFiberToCoinvariant K hn z
    (1 ⊗ₜ[Chart] Ideal.Quotient.mk _ (orderedChartPointHom K D (MvPolynomial.X (i, true)))) = _
  unfold curvilinearColumnFiberToCoinvariant
  rw [AlgHom.liftEquiv_tmul, one_smul]
  change coinvariantQuotient K (reducedChart_interpolation K hn z
    (Ideal.Quotient.mk _ (orderedChartPointHom K D (MvPolynomial.X (i, true))))) = _
  rw [reducedChart_interpolation_y]
  rfl

/-- The actual one-column isospectral fibre is the ordinary coinvariant
algebra, with no rank hypothesis on the isospectral projection. -/
def curvilinearColumnFiberCoinvariantEquiv : Coinvariant K n ≃ₐ[K] curvilinearColumnFiberRing K hn z := by
  let _ : Algebra Chart K := curvilinearColumnFiberAlgebra K hn z
  let _ : IsScalarTower K Chart K := IsScalarTower.of_algebraMap_eq fun c ↦
    ((curvilinearColumnSpecialization K hn z).commutes c).symm
  have hI : (homEquivChartIdeal (IsScalarTower.toAlgHom K Chart K)).val = (columnFamily K n z).ideal :=
    curvilinearColumnConstantPoint_zero_ideal (S := K) hn K z
  have hx : MvPolynomial.X PlaneVar.x - MvPolynomial.C z ∈
      (homEquivChartIdeal (IsScalarTower.toAlgHom K Chart K)).val :=
    hI.symm ▸ x_sub_c_mem_columnFamily K n z hn
  have hy : MvPolynomial.X PlaneVar.y ^ n ∈
      (homEquivChartIdeal (IsScalarTower.toAlgHom K Chart K)).val :=
    hI.symm ▸ y_pow_mem_columnFamily K n z
  let f := columnFiberCoinvariantMap K D K hy
  have hLeft : (curvilinearColumnFiberToCoinvariant K hn z).comp f = AlgHom.id K A := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change (curvilinearColumnFiberToCoinvariant K hn z) (f (coordinate K n i)) = coordinate K n i
    rw [show f (coordinate K n i) = orderedChartFiberCoordinate K D K (Equiv.ulift.symm i, true) by
      simp only [f, columnFiberCoinvariantMap, coinvariantLiftOfEquiv_coordinate]]
    exact curvilinearColumnFiberToCoinvariant_y K hn z (Equiv.ulift.symm i)
  refine AlgEquiv.ofBijective f ⟨?_, columnFiberCoinvariantMap_surjective K D K hn z hx hy⟩
  exact Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hLeft x)

/-- The coinvariant generators are exactly the ordered vertical coordinates. -/
theorem curvilinearColumnFiberCoinvariantEquiv_coordinate (i : Fin n) :
    let _ : Algebra Chart K := curvilinearColumnFiberAlgebra K hn z
    curvilinearColumnFiberCoinvariantEquiv K hn z (coordinate K n i) =
      orderedChartFiberCoordinate K D K (Equiv.ulift.symm i, true) := by
  let _ : Algebra Chart K := curvilinearColumnFiberAlgebra K hn z
  unfold curvilinearColumnFiberCoinvariantEquiv
  simp only [AlgEquiv.ofBijective_apply, columnFiberCoinvariantMap, coinvariantLiftOfEquiv_coordinate]

/-- The scheme-theoretic isospectral fibre over the specified column is the
spectrum of the ordinary coinvariant algebra. -/
def curvilinearColumnIsospectralFiberIso [Algebra ℚ K] :
    pullback (Spec.map (CommRingCat.ofHom (curvilinearColumnSpecialization K hn z).toRingHom) ≫
      ferrersChartInclusion K hn D) (isospectralToHilbert K hn) ≅ Spec (CommRingCat.of A) := by
  let _ : Algebra Chart K := curvilinearColumnFiberAlgebra K hn z
  let e := (curvilinearColumnFiberCoinvariantEquiv K hn z).toRingEquiv.toCommRingCatIso
  exact isospectralChartFiberIso K D K hn ≪≫ Scheme.Spec.mapIso e.op

/-- The specialization is the classifying morphism of the original column family. -/
theorem curvilinearColumnSpecialization_toFerrers :
    Spec.map (CommRingCat.ofHom (curvilinearColumnSpecialization K hn z).toRingHom) ≫
      ferrersChartInclusion K hn D = familyToFerrers (S := K) hn (columnFamily K n z) := by
  rw [← chartAffineFamily_toFerrers]
  apply congrArg (familyToFerrers (S := K) hn)
  apply AffineFamily.ext
  exact curvilinearColumnConstantPoint_zero_ideal (S := K) hn K z

/-- The actual isospectral Hilbert–Chow fibre of `(x - z, y^n)` is the
spectrum of the ordinary coinvariant algebra. -/
def columnFamilyIsospectralFiberIso [Algebra ℚ K] :
    pullback (familyToFerrers (S := K) hn (columnFamily K n z)) (isospectralToHilbert K hn) ≅
      Spec (CommRingCat.of A) := by
  rw [← curvilinearColumnSpecialization_toFerrers K hn z]
  exact curvilinearColumnIsospectralFiberIso K hn z

end QtSelection.Geometry.Column
