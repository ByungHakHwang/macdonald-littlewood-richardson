import QtSelection.Geometry.DeterminantLaw.FieldEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalChartAlternation

/-!
# The distinct-points chart open

The Ferrers evaluation determinant detects distinct labels at every
field-valued point. Its principal open has dense image in the Hilbert chart
precisely when the determinant has zero scalar annihilator, for reduced base.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open DeterminantLaw MvPolynomial QuadraticChart Representable

section Density

variable {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]

/-- Over a reduced algebra and a reduced base, the principal open has dense image in the base
exactly when its defining element has zero scalar annihilator. -/
theorem dense_image_basicOpen_iff_smul_injective [IsReduced R] [IsReduced C] (d : C) :
    Dense (PrimeSpectrum.comap (algebraMap R C) '' (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum C))) ↔
      Function.Injective (fun r : R ↦ r • d) := by
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away d) d, ← Set.range_comp,
    ← PrimeSpectrum.comap_comp]
  refine ⟨smul_injective_of_dense_principal d, fun h ↦ ?_⟩
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    ((algebraMap C (Localization.Away d)).comp (algebraMap R C))).mpr
  intro r hr
  change algebraMap C (Localization.Away d) (algebraMap R C r) = 0 at hr
  obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers d) (Localization.Away d) _).mp hr
  have hz : r • d = 0 := by
    rw [Algebra.smul_def, ← isNilpotent_iff_eq_zero]
    refine ⟨m + 1, ?_⟩
    change d ^ m * algebraMap R C r = 0 at hm
    rw [mul_pow, pow_succ, pow_succ]
    calc
      _ = (algebraMap R C r ^ m * d) * (d ^ m * algebraMap R C r) := by ac_rfl
      _ = 0 := by rw [hm, mul_zero]
  have hr0 := h (hz.trans (zero_smul R d).symm)
  exact hr0.symm ▸ (nilradical R).zero_mem

end Density

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautIdeal" => orderedChartTautologicalIdeal S D
local notation "TautRing" => Plane (R := ChartRing) ⧸ TautIdeal
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "reduction" => Ideal.Quotient.mk (nilradical (orderedChartRing S D))

variable {K : Type*} [Field K] [Algebra (CoordinateRing S (ferrersWords D)) K]

/-- The two coordinates of one label at a field-valued point of the reduced chart. -/
def reducedOrderedChartFieldPoint (f : ReducedRing →ₐ[ChartRing] K) (i : OrderedLabel.{u} n) : K × K :=
  (f (reduction (orderedChartPointHom S D (X (i, false)))),
    f (reduction (orderedChartPointHom S D (X (i, true)))))

/-- The evaluation determinant is nonzero exactly at field-valued points with distinct labels. -/
theorem reducedOrderedChartVandermonde_ne_zero_iff (hn : 0 < n) (f : ReducedRing →ₐ[ChartRing] K) :
    f (reducedOrderedChartVandermonde S D hn) ≠ 0 ↔
      Function.Injective (reducedOrderedChartFieldPoint S D f) := by
  let q := orderedChartTautologicalQuotientAlgHom S D hn
  let g (i : OrderedLabel.{u} n) : TautRing →ₐ[ChartRing] K :=
    (f.comp q).comp (orderedChartLabelledInclusion S D i)
  let b := orderedChartTautologicalBasis S D
  have hdet : f (reducedOrderedChartVandermonde S D hn) =
      (Matrix.of (fun i j ↦ g i (b j))).det := by
    let qK : labelledPlaneRing TautIdeal (OrderedLabel.{u} n) →ₐ[ChartRing] K := f.comp q
    change qK ((labelledPlaneEvaluationMatrix TautIdeal b).det) = _
    exact (AlgHom.map_det qK _).trans (congrArg Matrix.det rfl)
  have hcoord (i : OrderedLabel.{u} n) (v : PlaneVar) :
      g i (Ideal.Quotient.mk TautIdeal (X v)) =
        f (reduction (orderedChartPointHom S D (X (i, match v with | .x => false | .y => true)))) := by
    cases v <;> change f (q (orderedChartLabelledInclusion S D i (Ideal.Quotient.mk TautIdeal (X _)))) = _
    all_goals
      rw [orderedChartLabelledInclusion_mk]
      simp only [orderedChartLabelRename, rename_X]
      change f (orderedChartTautologicalQuotient S D hn (Ideal.Quotient.mk _ (X _))) = _
      rw [orderedChartTautologicalQuotient_mk, orderedChartPolynomialEval, eval₂Hom_X']
  rw [hdet, det_fieldPointEvaluation_ne_zero_iff_baseChange]
  constructor
  · intro hg i j e
    apply hg
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro v
    change g i (Ideal.Quotient.mk TautIdeal (X v)) = g j (Ideal.Quotient.mk TautIdeal (X v))
    rw [hcoord, hcoord]
    cases v
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  · intro hp i j e
    apply hp
    apply Prod.ext
    · change f (reduction (orderedChartPointHom S D (X (i, false)))) =
        f (reduction (orderedChartPointHom S D (X (j, false))))
      rw [← hcoord i PlaneVar.x, ← hcoord j PlaneVar.x]
      exact DFunLike.congr_fun e (Ideal.Quotient.mk TautIdeal (X PlaneVar.x))
    · change f (reduction (orderedChartPointHom S D (X (i, true)))) =
        f (reduction (orderedChartPointHom S D (X (j, true))))
      rw [← hcoord i PlaneVar.y, ← hcoord j PlaneVar.y]
      exact DFunLike.congr_fun e (Ideal.Quotient.mk TautIdeal (X PlaneVar.y))

/-- The distinct-label open has dense image in the reduced Hilbert chart exactly when the
Ferrers evaluation determinant detects all base scalars. -/
theorem reducedOrderedChartVandermonde_faithful_iff_dense [IsReduced ChartRing] (hn : 0 < n) :
    Function.Injective (fun r : ChartRing ↦ r • reducedOrderedChartVandermonde S D hn) ↔
      Dense (PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
        (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing))) := by
  let : IsReduced ReducedRing :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  exact (dense_image_basicOpen_iff_smul_injective _).symm

end QtSelection.Geometry.MonomialChart.Atlas
