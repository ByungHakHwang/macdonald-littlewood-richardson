import QtSelection.Geometry.MonomialChart.Representable.Scaling
import QtSelection.Geometry.MonomialTangent.Torus
import QtSelection.Geometry.Replication.NamedPlane

/-!
# Torus-fixed monomial chart points

The standard monomial quotient gives a point on its Ferrers chart. Scaling
the two variables preserves its embedded ideal and fixes the chart point.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial MonomialTangent Replication Representable RowPolynomials
open QuadraticChart (Plane PlaneVar)

universe u

variable {K : Type u} [CommRing K]

private theorem namedPlaneEquiv_scale (a b : Kˣ) :
    (namedChartPlaneScale a b).comp (namedPlaneEquiv K).toAlgHom =
      (namedPlaneEquiv K).toAlgHom.comp (scalePlane K a b) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [namedChartPlaneScale, scalePlane, ← MvPolynomial.algebraMap_eq]
    exact ((namedPlaneEquiv K).commutes (algebraMap K K (a : K))).symm
  · simp [namedChartPlaneScale, scalePlane, ← MvPolynomial.algebraMap_eq]
    exact ((namedPlaneEquiv K).commutes (algebraMap K K (b : K))).symm

private theorem scalePlane_inverse_comp (a b : Kˣ) :
    (scalePlane K a⁻¹ b⁻¹).comp (scalePlane K a b) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, scalePlane, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
  by_cases h : i = 0
  · simp only [ite_eq_left h, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  · simp only [ite_eq_right h, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]

/-- Rescaling the two named variables preserves the standard diagram ideal. -/
theorem namedDiagramAffineFamily_comap_namedChartPlaneScale (μ : YoungDiagram) (a b : Kˣ) :
    (namedDiagramAffineFamily K μ).ideal.comap (namedChartPlaneScale a b).toRingHom =
      (namedDiagramAffineFamily K μ).ideal := by
  let e := namedPlaneEquiv K
  let I := diagramIdeal K μ
  have hI : (I.map e.toRingHom).comap e.toRingHom = I :=
    I.comap_map_of_bijective e.toRingHom e.bijective
  have hMem (p : MvPolynomial (Fin 2) K) : e p ∈ I.map e.toRingHom ↔ p ∈ I :=
    show p ∈ (I.map e.toRingHom).comap e.toRingHom ↔ p ∈ I by rw [hI]
  ext p
  obtain ⟨p, rfl⟩ := e.surjective p
  change namedChartPlaneScale a b (e p) ∈ I.map e.toRingHom ↔ e p ∈ I.map e.toRingHom
  have he := DFunLike.congr_fun (namedPlaneEquiv_scale a b) p
  change namedChartPlaneScale a b (e p) = e (scalePlane K a b p) at he
  rw [he, hMem, hMem]
  constructor
  · intro hp
    have h := scalePlane_mem_diagramIdeal K μ a⁻¹ b⁻¹ hp
    change ((scalePlane K a⁻¹ b⁻¹).comp (scalePlane K a b)) p ∈ I at h
    rw [scalePlane_inverse_comp, AlgHom.id_apply] at h
    exact h
  · exact scalePlane_mem_diagramIdeal K μ a b

/-- The Ferrers chart labelled by a prescribed Young diagram. -/
def diagramFerrersIndex (μ : YoungDiagram) : FerrersIndex.{u} μ.card := ⟨⟨μ, rfl⟩⟩

/-- The named diagram quotient has the expected Ferrers monomial basis. -/
theorem namedDiagramAffineFamily_hasMonomialBasis (μ : YoungDiagram) :
    HasMonomialBasis (ferrersWords (diagramFerrersIndex.{u} μ)) (namedDiagramAffineFamily K μ).ideal := by
  apply hasMonomialBasis_ferrersWords (diagramFerrersIndex μ)
  let e := namedPlaneEquiv K
  let q := Ideal.quotientEquivAlg (diagramIdeal K μ) (namedDiagramAffineFamily K μ).ideal e rfl
  refine ⟨(standardMonomialBasis K μ).map q.toLinearEquiv, ?_⟩
  intro c
  change StandardCell μ at c
  change ((standardMonomialBasis K μ).map q.toLinearEquiv) c =
    Ideal.Quotient.mk (namedDiagramAffineFamily K μ).ideal (word c.val.swap)
  rw [Module.Basis.map_apply, standardMonomialBasis_apply]
  change Ideal.Quotient.mk (namedDiagramAffineFamily K μ).ideal (e (monomial (cellExponent c.val) 1)) =
    Ideal.Quotient.mk _ (word c.val.swap)
  congr 1
  have h : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ c.val.2 * X 1 ^ c.val.1 =
      monomial (cellExponent c.val) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rfl
  rw [← h]
  change namedPlaneEquiv K _ = _
  rw [map_mul, map_pow, map_pow, namedPlaneEquiv_X_zero, namedPlaneEquiv_X_one]
  rfl

variable (S : Type u) [CommRing S] [Algebra S K]

/-- The coordinate homomorphism of the monomial point on its Ferrers chart. -/
def monomialChartPoint (μ : YoungDiagram) :
    CoordinateRing S (ferrersWords (diagramFerrersIndex.{u} μ)) →ₐ[S] K :=
  basisChartPoint (namedDiagramAffineFamily K μ) (diagramFerrersIndex μ)
    (namedDiagramAffineFamily_hasMonomialBasis μ)

@[simp]
theorem monomialChartPoint_ideal (μ : YoungDiagram) :
    (homEquivChartIdeal (monomialChartPoint (K := K) S μ)).val = (namedDiagramAffineFamily K μ).ideal :=
  basisChartPoint_ideal _ _ _

variable (K) in
theorem monomialChartPoint_surjective (μ : YoungDiagram) :
    Function.Surjective (monomialChartPoint (K := K) K μ) :=
  fun k ↦ ⟨algebraMap K _ k, (monomialChartPoint (K := K) K μ).commutes k⟩

/-- The monomial chart point is fixed by simultaneous coordinate scaling. -/
theorem monomialChartPoint_comp_chartScale (μ : YoungDiagram) (a b : Sˣ) :
    (monomialChartPoint (K := K) S μ).comp (chartScale S (ferrersWords (diagramFerrersIndex μ)) a b) =
      monomialChartPoint S μ := by
  let f := monomialChartPoint (K := K) S μ
  apply homEquivChartIdeal.injective
  apply Subtype.ext
  change (pointOfHom (f.comp (chartScale S _ a b))).toOperators.ideal = (pointOfHom f).toOperators.ideal
  rw [pointOfHom_comp_chartScale]
  change (MatrixPoint.equivOperators (MatrixPoint.equivOperators.symm
      (rescaleChartOperators (pointOfHom f).toOperators (Units.map (algebraMap S K) a)
        (Units.map (algebraMap S K) b)))).ideal = _
  rw [Equiv.apply_symm_apply, rescaleChartOperators_ideal]
  change (homEquivChartIdeal f).val.comap (namedChartPlaneScale _ _).toRingHom = (homEquivChartIdeal f).val
  rw [monomialChartPoint_ideal, namedDiagramAffineFamily_comap_namedChartPlaneScale]

end QtSelection.Geometry.MonomialChart.Atlas
