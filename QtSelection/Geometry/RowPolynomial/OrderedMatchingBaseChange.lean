import QtSelection.Geometry.Punctual.GraphMatchingSurjection
import QtSelection.Geometry.RowPolynomial.Shifted

/-!
# Base change of the ordered matching map

The map from the ordered output algebra to the input tensor product remains
compatible with the ordered labels after any extension of coefficients.
-/

noncomputable section

open AlgebraicGeometry MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u v w

section BaseChange

private theorem cancelBaseChange_coordinate (S : Type u) [CommRing S] {k : ℕ}
    (F : FerrersIndex.{u} k) (P R : Type u) [CommRing P] [CommRing R] [Algebra P R]
    [Algebra (CoordinateRing S (ferrersWords F)) P]
    [Algebra (CoordinateRing S (ferrersWords F)) R]
    [IsScalarTower (CoordinateRing S (ferrersWords F)) P R] (v : OrderedLabel.{u} k × Bool) :
    Algebra.TensorProduct.cancelBaseChange (CoordinateRing S (ferrersWords F))
      P R R (reducedOrderedChartRing S F)
      ((1 : R) ⊗ₜ[P] orderedChartFiberCoordinate S F P v) = orderedChartFiberCoordinate S F R v := by
  let C := CoordinateRing S (ferrersWords F)
  let B := reducedOrderedChartRing S F
  let b : B := Ideal.Quotient.mk _ (orderedChartPointHom S F (X v))
  change Algebra.TensorProduct.cancelBaseChange C P R R B ((1 : R) ⊗ₜ[P] ((1 : P) ⊗ₜ[C] b)) =
    (1 : R) ⊗ₜ[C] b
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
set_option quotPrecheck false
set_option hygiene false
local notation "CL" => CoordinateRing K (ferrersWords L)
local notation "A₀" => orderedChartFiberRing K D P
local notation "B₀" => orderedChartFiberRing K E P
local notation "C₀" => orderedChartFiberRing K L P
local notation "A₁" => orderedChartFiberRing K D R
local notation "B₁" => orderedChartFiberRing K E R
local notation "C₁" => orderedChartFiberRing K L R
set_option hygiene true

variable (P R : Type u) [CommRing P] [CommRing R] [Algebra P R]
variable [Algebra (CoordinateRing K (ferrersWords D)) P]
  [Algebra (CoordinateRing K (ferrersWords E)) P]
  [Algebra (CoordinateRing K (ferrersWords L)) P]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower (CoordinateRing K (ferrersWords D)) P R]
  [IsScalarTower (CoordinateRing K (ferrersWords E)) P R]
  [IsScalarTower (CoordinateRing K (ferrersWords L)) P R]

local instance : CommRing (A₀ ⊗[P] B₀) :=
  @Algebra.TensorProduct.instCommRing P A₀ B₀ inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance : Algebra P (A₀ ⊗[P] B₀) :=
  @Algebra.TensorProduct.instAlgebra P A₀ B₀ inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance : CommRing (A₁ ⊗[R] B₁) :=
  @Algebra.TensorProduct.instCommRing R A₁ B₁ inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance : CommRing (R ⊗[P] (A₀ ⊗[P] B₀)) :=
  @Algebra.TensorProduct.instCommRing P R (A₀ ⊗[P] B₀) inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance : Algebra R (R ⊗[P] (A₀ ⊗[P] B₀)) :=
  @Algebra.TensorProduct.leftAlgebra P R R (A₀ ⊗[P] B₀) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance

/-- A label-compatible ordered output map over one coefficient algebra
also exists after every compatible change of that algebra. -/
theorem exists_orderedChartMatching_baseChange (f : C₀ →ₐ[P] A₀ ⊗[P] B₀)
    (hf : f.comp (orderedChartFiberEval K L P) = orderedChartInputEval K D E P) :
    ∃ g : C₁ →ₐ[R] A₁ ⊗[R] B₁,
      g.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R := by
  let eC : R ⊗[P] C₀ ≃ₐ[R] C₁ :=
    Algebra.TensorProduct.cancelBaseChange CL P R R (reducedOrderedChartRing K L)
  let eAB : A₁ ⊗[R] B₁ ≃ₐ[R] R ⊗[P] (A₀ ⊗[P] B₀) :=
    orderedInputBaseChangeEquiv K D E P R
  let g : C₁ →ₐ[R] A₁ ⊗[R] B₁ :=
    eAB.symm.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id R R) f).comp eC.symm.toAlgHom)
  have hC (v : OrderedLabel.{u} (n + m) × Bool) :
      eC.symm (orderedChartFiberCoordinate K L R v) =
        (1 : R) ⊗ₜ[P] orderedChartFiberCoordinate K L P v := by
    apply eC.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (cancelBaseChange_coordinate K L P R v).symm
  refine ⟨g, ?_⟩
  apply algHom_ext
  rintro ⟨⟨j⟩, b⟩
  have hP (v : OrderedLabel.{u} (n + m) × Bool) :
      f (orderedChartFiberCoordinate K L P v) = orderedChartInputEval K D E P (X v) := by
    simpa only [AlgHom.comp_apply, orderedChartFiberEval, aeval_X] using
      DFunLike.congr_fun hf (X v)
  change g (orderedChartFiberEval K L R (X (⟨j⟩, b))) =
    orderedChartInputEval K D E R (X (⟨j⟩, b))
  rw [show orderedChartFiberEval K L R (X (⟨j⟩, b)) =
    orderedChartFiberCoordinate K L R (⟨j⟩, b) from aeval_X _ _]
  change eAB.symm (Algebra.TensorProduct.map (AlgHom.id R R) f
    (eC.symm (orderedChartFiberCoordinate K L R (⟨j⟩, b)))) = _
  rw [hC, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hP]
  apply eAB.injective
  rw [AlgEquiv.apply_symm_apply]
  unfold eAB
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · cases b <;>
      simp [orderedChartInputEval, orderedPointEval, orderedAppend,
        orderedChartFiberCoordinate, Algebra.TensorProduct.one_def]
  · cases b <;>
      simp [orderedChartInputEval, orderedPointEval, orderedAppend,
        orderedChartFiberCoordinate, Algebra.TensorProduct.one_def]

end BaseChange

end QtSelection.Geometry.MonomialChart.Atlas

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

/-- The equality of the Ferrers chart ideal and the named row ideal is
preserved by an arbitrary compatible extension of coefficients. -/
theorem chartIdeal_eq_namedIdeal_baseChange
    (K : Type u) [CommRing K] {n height : ℕ} (D : FerrersIndex.{u} n)
    (P R : Type u) [CommRing P] [CommRing R] [Algebra K P] [Algebra K R] [Algebra P R]
    [Algebra (CoordinateRing K (ferrersWords D)) P]
    [Algebra (CoordinateRing K (ferrersWords D)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords D)) P]
    [IsScalarTower K (CoordinateRing K (ferrersWords D)) R] [IsScalarTower K P R]
    [IsScalarTower (CoordinateRing K (ferrersWords D)) P R]
    (hn : 0 < n) (rows : RowPolynomials P height)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom K
      (CoordinateRing K (ferrersWords D)) P)).val = rows.namedIdeal) :
    (homEquivChartIdeal (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R)).val =
      (rows.map (algebraMap P R)).namedIdeal := by
  let C := CoordinateRing K (ferrersWords D)
  let f := IsScalarTower.toAlgHom K C P
  let g := IsScalarTower.toAlgHom K P R
  have hComp : g.comp f = IsScalarTower.toAlgHom K C R :=
    AlgHom.ext fun a ↦ (IsScalarTower.algebraMap_apply C P R a).symm
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  change (homEquivChartIdeal (IsScalarTower.toAlgHom K C R)).val = (rows.map g.toRingHom).namedIdeal
  rw [← hComp, homEquivChartIdeal_comp g f hi, hI, namedIdeal_map]

end QtSelection.Geometry.RowPolynomials
