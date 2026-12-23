import QtSelection.Geometry.AffineFamily.ResidualDeterminantDual
import QtSelection.Geometry.Character.OrderedChartDeterminantDualAt
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalSheafProjective

/-!
# The determinant line on an ordered nested Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable QuadraticChart

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1)) (hn : 0 < n)

local notation "BaseChart" => CoordinateRing K (ferrersWords D)
local notation "NestedChart" => nestedChartRing K D E
local notation "OrderedShort" => reducedOrderedChartRing K D
local notation "j" => nestedChartToGlobal K D E hn (Nat.succ_pos n)
private abbrev nestedChartIdentityPoint := Spec.map (CommRingCat.ofHom (AlgHom.id K NestedChart).toRingHom) ≫ (j)
local notation "jPoint" => nestedChartIdentityPoint K D E hn
local notation "Ambient" => nestedChartAmbientPoint K D E hn (Nat.succ_pos n) (AlgHom.id K NestedChart)
local notation "Small" => nestedHilbertFirstFamily K n (n + 1) (Ambient)
local notation "Large" => nestedHilbertSecondFamily K n (n + 1) (Ambient)
local notation "Contained" => nestedHilbert_affinePoint_containment K n (jPoint)
local notation "Residual" => AffineFamily.containmentKernel (Small) (Large) (Contained)
private def smallerUniversalFamily : AffineFamily PlaneVar BaseChart n :=
  chartAffineFamily (AlgHom.id K BaseChart) (by simp)
local notation "Universal" => smallerUniversalFamily K D

/-- The smaller Ferrers coefficient homomorphism of a nested chart. -/
def nestedChartSmallerCoeffHom : BaseChart →ₐ[K] NestedChart :=
  (nestedChartQuotient K D E).comp (Algebra.TensorProduct.includeLeft (R := K))

instance nestedChartSmallerCoeffAlgebra : Algebra BaseChart NestedChart :=
  (nestedChartSmallerCoeffHom K D E).toRingHom.toAlgebra

/-- Affine base change of the smaller ordered chart to the nested chart. -/
abbrev nestedOrderedChartTensorRing := orderedChartFiberRing K D NestedChart

local notation "Ordered" => nestedOrderedChartTensorRing K D E

omit [Algebra ℚ K] in
/-- The smaller member of the universal incidence is the coefficient
extension of its own Ferrers family. -/
theorem nestedChartFirstFamily_eq_baseChange :
    Small = (Universal).baseChange (algebraMap BaseChart NestedChart) := by
  have ha : Ambient = Spec.map (CommRingCat.ofHom (nestedChartQuotient K D E).toRingHom) ≫
      nestedChartAmbientInclusion K D E hn (Nat.succ_pos n) := by
    unfold nestedChartAmbientPoint
    rw [show (AlgHom.id K NestedChart).toRingHom = RingHom.id NestedChart from rfl]
    rw [show CommRingCat.ofHom (RingHom.id NestedChart) = 𝟙 (CommRingCat.of NestedChart) from rfl, Spec.map_id,
      Category.id_comp, nestedChartToGlobal_inclusion]
    rfl
  rw [ha, nestedHilbertFirstFamily_baseChange, nestedHilbertFirstFamily_chartPair]
  let f : BaseChart →ₐ[K] PairRing K D E := Algebra.TensorProduct.includeLeft (R := K)
  have hf : firstPairFamily K D E = chartAffineFamily f (by simp) := rfl
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  rw [hf, ← chartAffineFamily_comp _ _ _ hi]
  exact chartAffineFamily_eq_baseChange (nestedChartSmallerCoeffHom K D E) _ hi

variable [IsAlgClosed K] [Flat (isospectralToHilbert K hn)]

/-- On the nested Ferrers chart with the smaller ordering adjoined, the
larger determinant dual combines the canonical residual factor and the
relative dual supplied at the shorter length. -/
def nestedOrderedChartDeterminantDualEquiv_of_punctualSocle_le
    (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m) :
    (Ordered ⊗[NestedChart] Module.Dual NestedChart (⋀[NestedChart]^(n + 1) (Plane (R := NestedChart) ⧸ (Large).ideal))) ≃ₗ[Ordered]
      (Ordered ⊗[NestedChart] Module.Dual NestedChart (Residual)) ⊗[Ordered] Canonical.affineAlgebraDual NestedChart Ordered := by
  let : Module.Finite BaseChart OrderedShort := reducedOrderedChartRing_finite K D hn
  let : Module.Flat BaseChart OrderedShort := Character.reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  let : Algebra.FiniteType K BaseChart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing BaseChart := Algebra.FiniteType.isNoetherianRing K BaseChart
  let : Module.FinitePresentation BaseChart OrderedShort :=
    Module.finitePresentation_of_finite BaseChart OrderedShort
  let : Module.Projective BaseChart OrderedShort := Module.Flat.projective_of_finitePresentation
  exact AffineFamily.containmentDeterminantDualEquiv_of_smaller_chart (Small) (Large) (Contained)
    (Universal) (nestedChartFirstFamily_eq_baseChange K D E hn).symm
    (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle)

/-- The ordered nested determinant identity under the all-length socle condition. -/
def nestedOrderedChartDeterminantDualEquiv (hSocle : punctualOrderedFiberSocleOne K) :
    (Ordered ⊗[NestedChart] Module.Dual NestedChart (⋀[NestedChart]^(n + 1)
      (Plane (R := NestedChart) ⧸ (Large).ideal))) ≃ₗ[Ordered]
      (Ordered ⊗[NestedChart] Module.Dual NestedChart (Residual)) ⊗[Ordered]
        Canonical.affineAlgebraDual NestedChart Ordered :=
  nestedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D E hn
    (fun m _ D _ _ h c hCycle ↦ hSocle m D h c hCycle)

end QtSelection.Geometry.MonomialChart.Atlas
