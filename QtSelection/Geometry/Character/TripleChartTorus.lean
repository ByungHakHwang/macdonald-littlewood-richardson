import QtSelection.Geometry.Character.ActualPointConormal
import QtSelection.Geometry.Replication.GraphTangentTorus

/-!
# Torus scaling on the triple Hilbert chart

The product of the three chart automorphisms is the pullback on the affine
chart of simultaneous coordinate scaling. Its restriction at a named
monomial point fixes the chosen evaluation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication Algebra.TensorProduct
open QuadraticChart (Plane PlaneVar)
open MvPolynomial RowPolynomials MonomialTangent
open Column (monomialChartPointOfCard)

universe u

set_option maxSynthPendingDepth 4

section FerrersScale

variable {K R ι : Type u} [CommRing K] [CommRing R] [Algebra K R]
  [Fintype ι] [DecidableEq ι] {w : ι → ℕ × ℕ}

private theorem namedChartPlaneScale_inv_comp (a b : Rˣ) :
    (namedChartPlaneScale a b).comp (namedChartPlaneScale a⁻¹ b⁻¹) =
      AlgHom.id R (Plane (R := R)) := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;>
    simp only [AlgHom.comp_apply, namedChartPlaneScale, aeval_X, map_mul, aeval_C,
      MvPolynomial.algebraMap_eq, AlgHom.id_apply] <;>
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one, one_mul]

private theorem homEquivChartIdeal_comp_chartScale (g : CoordinateRing K w →ₐ[K] R) (a b : Kˣ) :
    (homEquivChartIdeal (g.comp (chartScale K w a b))).val =
      (homEquivChartIdeal g).val.comap
        (namedChartPlaneScale (Units.map (algebraMap K R) a)
          (Units.map (algebraMap K R) b)).toRingHom := by
  change (pointOfHom (g.comp (chartScale K w a b))).toOperators.ideal =
    (pointOfHom g).toOperators.ideal.comap _
  rw [pointOfHom_comp_chartScale]
  change ((MatrixPoint.equivOperators (MatrixPoint.equivOperators.symm
    (rescaleChartOperators (pointOfHom g).toOperators
      (Units.map (algebraMap K R) a) (Units.map (algebraMap K R) b))))).ideal = _
  rw [Equiv.apply_symm_apply, rescaleChartOperators_ideal]

private theorem comp_chartScale_inv (g : CoordinateRing K w →ₐ[K] R) (a b : Kˣ) :
    (g.comp (chartScale K w a b)).comp (chartScale K w a⁻¹ b⁻¹) = g := by
  apply homEquivChartIdeal.injective
  apply Subtype.ext
  rw [homEquivChartIdeal_comp_chartScale, homEquivChartIdeal_comp_chartScale, Ideal.comap_comap,
    map_inv, map_inv]
  have h := namedChartPlaneScale_inv_comp (Units.map (algebraMap K R).toMonoidHom a)
    (Units.map (algebraMap K R).toMonoidHom b)
  exact (congrArg (fun f : Plane (R := R) →ₐ[R] Plane (R := R) ↦
    (homEquivChartIdeal g).val.comap f.toRingHom) h).trans (Ideal.comap_id _)

private theorem chartScale_comp_inv (a b : Kˣ) :
    (chartScale K w a b).comp (chartScale K w a⁻¹ b⁻¹) = AlgHom.id K _ := by
  simpa only [AlgHom.id_comp] using
    (comp_chartScale_inv (AlgHom.id K (CoordinateRing K w)) a b)

/-- Rescaling on the coordinate ring of a monomial chart is invertible. -/
def chartScaleEquiv (a b : Kˣ) : CoordinateRing K w ≃ₐ[K] CoordinateRing K w :=
  AlgEquiv.ofAlgHom (chartScale K w a b) (chartScale K w a⁻¹ b⁻¹)
    (chartScale_comp_inv a b)
    (by simpa only [inv_inv] using (chartScale_comp_inv (w := w) a⁻¹ b⁻¹))

end FerrersScale

section TripleScale

variable (K : Type u) [CommRing K] {n m : ℕ}
  (L : FerrersIndex.{u} n) (M : FerrersIndex.{u} m) (N : FerrersIndex.{u} (n + m))
  (a b : Kˣ)

local notation "P" => TripleChartRing K L M N

/-- Simultaneous chart rescaling on the three tensor factors. -/
def tripleChartScale : P ≃ₐ[K] P :=
  Algebra.TensorProduct.congr
    (Algebra.TensorProduct.congr (chartScaleEquiv (w := ferrersWords L) a b)
      (chartScaleEquiv (w := ferrersWords M) a b))
    (chartScaleEquiv (w := ferrersWords N) a b)

private theorem tripleChartScale_left :
    (((tripleChartScale K L M N a b).toAlgHom.comp includeLeft).comp includeLeft :
      CoordinateRing K (ferrersWords L) →ₐ[K] P) =
      (includeLeft.comp includeLeft).comp (chartScale K (ferrersWords L) a b) := by
  change ((Algebra.TensorProduct.map (Algebra.TensorProduct.map _ _) _).comp includeLeft).comp
    includeLeft = _
  rw [map_comp_includeLeft, AlgHom.comp_assoc, map_comp_includeLeft, ← AlgHom.comp_assoc]
  rfl

private theorem tripleChartScale_right :
    (((tripleChartScale K L M N a b).toAlgHom.comp includeLeft).comp includeRight :
      CoordinateRing K (ferrersWords M) →ₐ[K] P) =
      (includeLeft.comp includeRight).comp (chartScale K (ferrersWords M) a b) := by
  change ((Algebra.TensorProduct.map (Algebra.TensorProduct.map _ _) _).comp includeLeft).comp
    includeRight = _
  rw [map_comp_includeLeft, AlgHom.comp_assoc, map_comp_includeRight, ← AlgHom.comp_assoc]
  rfl

private theorem tripleChartScale_output :
    ((tripleChartScale K L M N a b).toAlgHom.comp includeRight :
      CoordinateRing K (ferrersWords N) →ₐ[K] P) =
      includeRight.comp (chartScale K (ferrersWords N) a b) := by
  change (Algebra.TensorProduct.map _ _).comp includeRight = _
  rw [map_comp_includeRight]
  rfl

end TripleScale

section NamedPlaneScale

variable (K : Type u) [Field K] {R : Type u} [CommRing R] [Algebra K R]

private theorem namedScalePlaneEquiv_toAlgHom (a b : Kˣ) :
    (namedScalePlaneEquiv K a b).toAlgHom = namedChartPlaneScale a b := by
  have h₀ : scalePlaneEquiv K a b (X 0) = C (a : K) * X 0 := by
    change scalePlane K a b (X 0) = _
    simp [scalePlane]
  have h₁ : scalePlaneEquiv K a b (X 1) = C (b : K) * X 1 := by
    change scalePlane K a b (X 1) = _
    simp [scalePlane]
  apply MvPolynomial.algHom_ext
  intro i
  cases i
  · change namedScalePlaneEquiv K a b (X .x) = namedChartPlaneScale a b (X .x)
    rw [show (namedChartPlaneScale a b) (X .x) = C (a : K) * X .x from aeval_X _ _]
    rw [← namedPlaneEquiv_X_zero]
    change namedPlaneEquiv K (scalePlaneEquiv K a b ((namedPlaneEquiv K).symm
      (namedPlaneEquiv K (X 0)))) = _
    rw [AlgEquiv.symm_apply_apply, h₀, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  · change namedScalePlaneEquiv K a b (X .y) = namedChartPlaneScale a b (X .y)
    rw [show (namedChartPlaneScale a b) (X .y) = C (b : K) * X .y from aeval_X _ _]
    rw [← namedPlaneEquiv_X_one]
    change namedPlaneEquiv K (scalePlaneEquiv K a b ((namedPlaneEquiv K).symm
      (namedPlaneEquiv K (X 1)))) = _
    rw [AlgEquiv.symm_apply_apply, h₁, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl

private theorem extend_namedScalePlaneEquiv_toAlgHom (a b : Kˣ) :
    (PolynomialCoordinateChange.extend (algebraMap K R) (namedScalePlaneEquiv K a b)).toAlgHom =
      namedChartPlaneScale (Units.map (algebraMap K R) a) (Units.map (algebraMap K R) b) := by
  apply MvPolynomial.algHom_ext
  intro i
  change PolynomialCoordinateChange.extend _ _ (X i) = _
  rw [PolynomialCoordinateChange.extend_X]
  change MvPolynomial.map _ ((namedScalePlaneEquiv K a b).toAlgHom (X i)) = _
  rw [namedScalePlaneEquiv_toAlgHom]
  cases i <;> simp [namedChartPlaneScale]

/-- On an affine Ferrers family, pulling back coefficients along the chart
scale is the inverse coordinate change on its defining ideal. -/
theorem chartAffineFamily_comp_chartScale
    {ι : Type u} [Fintype ι] [DecidableEq ι] {w : ι → ℕ × ℕ}
    (g : CoordinateRing K w →ₐ[K] R) {r : ℕ} (hr : Fintype.card ι = r) (a b : Kˣ) :
    chartAffineFamily (g.comp (chartScale K w a b)) hr =
      (chartAffineFamily g hr).coordinateChange
        (PolynomialCoordinateChange.extend (algebraMap K R) (namedScalePlaneEquiv K a b).symm) := by
  apply AffineFamily.ext
  rw [AffineFamily.coordinateChange_ideal, ← PolynomialCoordinateChange.extend_symm]
  change (homEquivChartIdeal (g.comp (chartScale K w a b))).val =
    (homEquivChartIdeal g).val.map
      (PolynomialCoordinateChange.extend (algebraMap K R) (namedScalePlaneEquiv K a b)).toRingEquiv.symm
  rw [Ideal.map_symm, homEquivChartIdeal_comp_chartScale]
  exact congrArg ((homEquivChartIdeal g).val.comap ·)
    (congrArg AlgHom.toRingHom (extend_namedScalePlaneEquiv_toAlgHom (R := R) K a b)).symm

end NamedPlaneScale

section AmbientScale

variable (K : Type u) [Field K] {n m : ℕ}
  (L : FerrersIndex.{u} n) (M : FerrersIndex.{u} m) (N : FerrersIndex.{u} (n + m))
  (hn : 0 < n) (hm : 0 < m) (a b : Kˣ)

local notation "P" => TripleChartRing K L M N
local notation "hsum" => Nat.add_pos_left hn m
local notation "c" => chartTripleInclusion K L M N hn hm hsum

/-- The affine triple chart is equivariant for the actual ambient coordinate
change. Pullback on equations uses the inverse of the change on plane ideals. -/
theorem chartTripleInclusion_torus :
    Spec.map (CommRingCat.ofHom (tripleChartScale K L M N a b).toRingHom) ≫ c =
      c ≫ coordinateChangeUnionAmbient hn hm (namedScalePlaneEquiv K a b).symm := by
  have hChart := specMap_chartTripleInclusion K L M N hn hm hsum (AlgHom.id K P)
  have hId : Spec.map (CommRingCat.ofHom (AlgHom.id K P).toRingHom) = 𝟙 _ := by
    change Spec.map (𝟙 _) = _
    simp
  rw [hId, Category.id_comp] at hChart
  simp only [AlgHom.id_comp] at hChart
  change Spec.map (CommRingCat.ofHom (tripleChartScale K L M N a b).toAlgHom.toRingHom) ≫ c = _
  rw [specMap_chartTripleInclusion, tripleChartScale_left, tripleChartScale_right,
    tripleChartScale_output, hChart, familyTriplePoint_eq_familyTripleToFerrers,
    familyTriplePoint_eq_familyTripleToFerrers, coordinateChangeUnionAmbient_apply,
    chartAffineFamily_comp_chartScale, chartAffineFamily_comp_chartScale,
    chartAffineFamily_comp_chartScale]

end AmbientScale

section MonomialScale

variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
  (h : GraphDiagramSizes D n m) (a b : Kˣ)

local notation "L" => monomialFerrersIndexOfCard (D Role.left) (And.left h)
local notation "M" => monomialFerrersIndexOfCard (D Role.right) (And.left (And.right h))
local notation "N" => monomialFerrersIndexOfCard (D Role.output) (And.right (And.right h))

private theorem monomialChartPointOfCard_comp_chartScale
    (μ : YoungDiagram) {r : ℕ} (hr : μ.card = r) :
    (monomialChartPointOfCard K μ hr).comp
      (chartScale K (ferrersWords (monomialFerrersIndexOfCard μ hr)) a b) =
      monomialChartPointOfCard K μ hr := by
  subst r
  exact monomialChartPoint_comp_chartScale K μ a b

/-- Simultaneous scaling fixes the evaluation at the three standard
monomial ideals. -/
theorem monomialTripleChartPoint_comp_tripleChartScale :
    (monomialTripleChartPoint K D h).comp (tripleChartScale K L M N a b).toAlgHom =
      monomialTripleChartPoint K D h := by
  let g := monomialTripleChartPoint K D h
  let σ := (tripleChartScale K L M N a b).toAlgHom
  apply Algebra.TensorProduct.ext
  · apply Algebra.TensorProduct.ext
    · change (((g.comp σ).comp includeLeft).comp includeLeft) =
        (g.comp includeLeft).comp includeLeft
      rw [AlgHom.comp_assoc g σ, AlgHom.comp_assoc g, tripleChartScale_left,
        ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
      simp only [g, monomialTripleChartPoint, productMap_left, monomialChartPointOfCard_comp_chartScale]
    · change (((g.comp σ).comp includeLeft).comp includeRight) =
        (g.comp includeLeft).comp includeRight
      rw [AlgHom.comp_assoc g σ, AlgHom.comp_assoc g, tripleChartScale_right,
        ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
      simp only [g, monomialTripleChartPoint, productMap_left, productMap_right,
        monomialChartPointOfCard_comp_chartScale]
  · change ((g.comp σ).comp includeRight) = g.comp includeRight
    rw [AlgHom.comp_assoc g σ, tripleChartScale_output, ← AlgHom.comp_assoc]
    simp only [g, monomialTripleChartPoint, productMap_right, monomialChartPointOfCard_comp_chartScale]

end MonomialScale

end QtSelection.Geometry.Character
