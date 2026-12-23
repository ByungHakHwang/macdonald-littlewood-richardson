import QtSelection.Geometry.Canonical.AffineExteriorFrame
import QtSelection.Geometry.MonomialChart.Atlas.ChartPoint
import QtSelection.Geometry.MonomialChart.Atlas.TautologicalDeterminantPolynomialEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalChartAlternation
import QtSelection.Geometry.MonomialChart.Representable.OverlapDeterminantFrame

/-!
# The Ferrers frames of the tautological determinant

The global polynomial wedge restricts on an affine Ferrers chart to the
wedge of the polynomial classes in its universal family algebra.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Character

open Canonical MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1500000

variable (K : Type u) [CommRing K] (k : ℕ)

local notation "n" => k + 1
local notation "hn" => Nat.succ_pos k
local notation "X" => hilbertScheme K n
local notation "b" => hilbertToBase K n

/-- The top exterior power of the actual universal family algebra. -/
abbrev ferrersTautologicalDeterminant : (X).Modules :=
  schemeModuleExterior (hilbertTautologicalModule K (b) (𝟙 (X))) n

local notation "L" => ferrersTautologicalDeterminant K k

/-- A tuple of plane monomials gives a section of the tautological determinant. -/
abbrev ferrersDeterminantPolynomialWedge (w : OrderedLabel.{u} (k + 1) → ℕ × ℕ) : Γ(L, ⊤) :=
  hilbertTautologicalPolynomialWedge K (b) (𝟙 (X))
    (fun i ↦ MonomialChart.word (w (Equiv.ulift.symm i)))

variable (D : FerrersIndex.{u} (k + 1))

local notation "R" => CoordinateRing K (ferrersWords D)
local notation "j" => ferrersChartInclusion K hn D
local notation "O" => ((j) ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))

private theorem ferrersChart_over_base : j ≫ b = Spec.algebraMap K R :=
  chartInGlued_comp_gluedToBase K ferrersWords (ferrersWords_hasOne hn) D

local notation "F" => familyOfAffineHilbertPoint K n ((j) ≫ 𝟙 (X))
local notation "Q" => Plane («R» := R) ⧸ (F).ideal
local notation "Q₀" => Plane («R» := R) ⧸ orderedChartTautologicalIdeal K D
local notation "B" => (ModuleCat.of R Q).exteriorPower n
local notation "e" => hilbertTautologicalExteriorChartIso K (b) (𝟙 (X)) (j)
  (ferrersChart_over_base K k D)

private theorem ferrersClassifiedFamily_eq :
    F = chartAffineFamily (AlgHom.id K R) (by simp) := by
  apply familyOfAffineHilbertPoint_eq_of_classifying
  change familyToFerrers hn (chartAffineFamily (AlgHom.id K R) (by simp)) = (j) ≫ 𝟙 (X)
  rw [Category.comp_id, chartAffineFamily_toFerrers]
  rw [show CommRingCat.ofHom (AlgHom.id K R).toRingHom = 𝟙 (CommRingCat.of R) from rfl,
    Spec.map_id, Category.id_comp]

private theorem ferrersClassifiedFamily_ideal : (F).ideal = orderedChartTautologicalIdeal K D :=
  congrArg AffineFamily.ideal (ferrersClassifiedFamily_eq K k D)

private def ferrersClassifiedQuotientEquiv : Q₀ ≃ₐ[R] Q :=
  Ideal.quotientEquivAlgOfEq R (ferrersClassifiedFamily_ideal K k D).symm

private def ferrersClassifiedBasis : Module.Basis (Fin n) R Q :=
  ((orderedChartTautologicalBasis K D).reindex Equiv.ulift).map
    (ferrersClassifiedQuotientEquiv K k D).toLinearEquiv

private def ferrersPolynomialValues (w : OrderedLabel.{u} (k + 1) → ℕ × ℕ) : Fin n → Q :=
  fun i ↦ Ideal.Quotient.mk (F).ideal (MonomialChart.word (w (Equiv.ulift.symm i)))

private theorem ferrersPolynomialValues_basis :
    ferrersPolynomialValues K k D (ferrersWords D) = ferrersClassifiedBasis K k D := by
  funext i
  simp only [ferrersClassifiedBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    AlgEquiv.toLinearEquiv_apply, orderedChartTautologicalBasis, ChartIdeal.basis_apply,
    ferrersClassifiedQuotientEquiv, Ideal.quotientEquivAlgOfEq_mk, ferrersPolynomialValues]

private theorem ferrersPolynomialValues_det (w : OrderedLabel.{u} (k + 1) → ℕ × ℕ) :
    (ferrersClassifiedBasis K k D).det (ferrersPolynomialValues K k D w) =
      overlapDeterminant K (ferrersWords D) w := by
  let q := ferrersClassifiedQuotientEquiv K k D
  let v : OrderedLabel.{u} (k + 1) → Q₀ := fun i ↦ Ideal.Quotient.mk _ (MonomialChart.word (w i))
  have hv : ferrersPolynomialValues K k D w = q ∘ v ∘ Equiv.ulift.symm := by
    funext i
    simp only [ferrersPolynomialValues, q, v, ferrersClassifiedQuotientEquiv,
      Function.comp_apply, Ideal.quotientEquivAlgOfEq_mk]
  rw [hv, ferrersClassifiedBasis, Module.Basis.det_map, Module.Basis.det_reindex]
  have he : ((q.toLinearEquiv.symm ∘ q ∘ v ∘ Equiv.ulift.symm) ∘ Equiv.ulift) = v := by
    funext i
    change q.symm (q (v (Equiv.ulift.symm (Equiv.ulift i)))) = v i
    rw [Equiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  rw [he]
  exact chartIdeal_basis_det_monomials (ferrersWords D) w (AlgHom.id K R)

private theorem ferrersPolynomialWedge_chart_value (w : OrderedLabel.{u} (k + 1) → ℕ × ℕ) :
    (L).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ferrersDeterminantPolynomialWedge K k w) =
      (e).inv.app ⊤ (tilde.toOpen («R» := CommRingCat.of R) (B) ⊤
        (exteriorPower.ιMulti R n (ferrersPolynomialValues K k D w))) := by
  have he := hilbertTautologicalPolynomialWedge_restrict K (b) (𝟙 (X)) (j)
    (ferrersChart_over_base K k D) ⊤ (fun i ↦ MonomialChart.word (w (Equiv.ulift.symm i)))
  refine he.trans (congrArg ((e).inv.app ⊤) (congrArg (tilde.toOpen («R» := CommRingCat.of R) (B) ⊤) ?_))
  congr 1
  funext i
  simp only [ferrersPolynomialValues, MonomialChart.word, map_mul, map_pow, MvPolynomial.map_X]

/-- The wedge of the Ferrers monomials, on the open where they form a basis. -/
abbrev ferrersTautologicalDeterminantFrame : Γ(L, O) :=
  (L).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
    (ferrersDeterminantPolynomialWedge K k (ferrersWords D))

/-- The Ferrers wedge really is a frame of the exterior power on the chart. -/
theorem isFrameOn_ferrersTautologicalDeterminantFrame :
    IsFrameOn (ferrersTautologicalDeterminantFrame K k D) O := by
  let c := ferrersClassifiedBasis K k D
  let z : ⋀[R]^n Q := exteriorPower.ιMulti R n c
  have hb : Function.Bijective (fun r : R ↦ r • z) := by
    let q := topExteriorCoordinate c
    have hz : q z = 1 := (topExteriorCoordinate_ιMulti c c).trans (Module.Basis.det_self c)
    have he : (fun r : R ↦ r • z) = q.symm := by
      funext r
      apply q.injective
      rw [q.apply_symm_apply, q.map_smul, hz, smul_eq_mul, mul_one]
    rw [he]
    exact q.symm.bijective
  have hFrame := isFrameOn_tilde_toOpen_top (A := CommRingCat.of R) (N := B) z hb
  have hNative := isFrameOn_image_of_restrict (j) (hFrame.map_iso (e).symm)
  rw [ferrersTautologicalDeterminantFrame, ferrersPolynomialWedge_chart_value,
    ferrersPolynomialValues_basis]
  exact hNative

/-- The coefficient of the polynomial wedge in the Ferrers frame is the
transition determinant of the same monomial list. -/
theorem ferrersDeterminantPolynomialWedge_chart_smul (w : OrderedLabel.{u} (k + 1) → ℕ × ℕ) :
    (L).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ferrersDeterminantPolynomialWedge K k w) =
      ((j).appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).inv
        (overlapDeterminant K (ferrersWords D) w)) • ferrersTautologicalDeterminantFrame K k D := by
  let s := overlapDeterminant K (ferrersWords D) w
  let c := ferrersClassifiedBasis K k D
  let z : ⋀[R]^n Q := exteriorPower.ιMulti R n c
  have h : exteriorPower.ιMulti R n (ferrersPolynomialValues K k D w) = s • z := by
    apply (topExteriorCoordinate c).injective
    rw [topExteriorCoordinate_ιMulti, ferrersPolynomialValues_det, (topExteriorCoordinate c).map_smul]
    change s = s • topExteriorCoordinate c (exteriorPower.ιMulti R n c)
    rw [topExteriorCoordinate_ιMulti, Module.Basis.det_self, smul_eq_mul, mul_one]
  rw [ferrersPolynomialWedge_chart_value, h, ferrersTautologicalDeterminantFrame,
    ferrersPolynomialWedge_chart_value, ferrersPolynomialValues_basis]
  let E : (Spec (CommRingCat.of R)).Modules := tilde («R» := CommRingCat.of R) (B)
  let t := tilde.toOpen («R» := CommRingCat.of R) (B) ⊤
  have hSmul : (t (s • z) : Γ(E, ⊤)) =
      @SMul.smul Γ(Spec (CommRingCat.of R), ⊤) Γ(E, ⊤) inferInstance
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv s) (t z) :=
    t.hom.map_smul s z
  change (e).inv.app ⊤ (t (s • z)) = _
  rw [hSmul]
  exact Scheme.Modules.Hom.app_smul (U := (⊤ : (Spec (CommRingCat.of R)).Opens))
    (e).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).inv s) (t z)

end QtSelection.Geometry.Character
