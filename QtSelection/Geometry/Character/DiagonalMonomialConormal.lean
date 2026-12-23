import QtSelection.Geometry.Character.ChartScaleOrientation
import QtSelection.Geometry.Character.DiagonalPointConormal
import QtSelection.Geometry.MonomialTangent.CellWeightBasis

/-!
# The torus weights of diagonal conormal at a monomial Hilbert point
-/

noncomputable section

open Algebra.TensorProduct
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication TraceBridge
open RowPolynomials (namedPlaneEquiv)

universe u

set_option quotPrecheck false

private theorem namedChartDerivation_scale {K ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ × ℕ} (D : YoungDiagram) (e : CoordinateRing K w →ₐ[K] K)
    (hIdeal : (pointOfHom e).toOperators.ideal = (diagramIdeal K D).map (namedPlaneEquiv K).toRingHom)
    (hCard : Fintype.card ι = D.card) (s t : Kˣ)
    (h : e.comp (chartScaleEquiv (w := w) s t).toAlgHom = e)
    (d : PointDerivation e) :
    namedDiagramChartDerivationEquiv D e hIdeal
      (pullbackPointDerivation (chartScaleEquiv (w := w) s t).toAlgHom h d) =
      scaleTangent K D s⁻¹ t⁻¹ (namedDiagramChartDerivationEquiv D e hIdeal d) := by
  let v := pullbackPointDerivation (chartScaleEquiv (w := w) s t).toAlgHom h d
  have hlift : dualPointOfDerivation e v = (dualPointOfDerivation e d).comp (chartScale K w s t) := by
    apply AlgHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · exact (AlgHom.congr_fun h x).symm
    · exact pullbackPointDerivation_apply (chartScale K w s t) h d x
  have hv := chartAffineFamily_dualPointOfDerivation_eq_namedTangent D e hIdeal v hCard rfl
  have hd := chartAffineFamily_dualPointOfDerivation_eq_namedTangent D e hIdeal d hCard rfl
  apply namedTangentAffineFamily_injective_at_diagram D
  rw [hlift, chartAffineFamily_comp_chartScale, hd, namedScalePlaneEquiv_symm,
    namedTangentAffineFamily_coordinateChange_scale] at hv
  exact hv.symm

variable (K : Type u) [Field K] (D : YoungDiagram)

local notation "A" => CoordinateRing K (ferrersWords (diagramFerrersIndex D))
local notation "p" => monomialChartPoint (K := K) K D
local notation "I" => diagramIdeal K D
local notation "J" => ↥D.cells ⊕ ↥D.cells
local notation "m" => (Algebra.TensorProduct.lmul' K : A ⊗[K] A →ₐ[K] A)

private theorem monomialPointNamedIdeal : (pointOfHom (p)).toOperators.ideal =
    (I).map (namedPlaneEquiv K).toRingHom := by
  change (homEquivChartIdeal (p)).val = _
  rw [monomialChartPoint_ideal, namedDiagramAffineFamily_ideal]

variable (s t : Kˣ)

local notation "σ" => chartScaleEquiv (w := ferrersWords (diagramFerrersIndex D)) s t

/-- The monomial point is fixed by chart scaling expressed as an equivalence. -/
theorem monomialChartScaleEquiv_fixesPoint : (p).comp (σ).toAlgHom = p :=
  monomialChartPoint_comp_chartScale K D s t

local notation "hσ" => monomialChartScaleEquiv_fixesPoint K D s t

/-- The common weight of the chart cotangent vector corresponding to a cell. -/
def diagonalMonomialConormalWeight (i : J) : K :=
  ↑(s ^ (-(cellTangentDegree D i).val.1) * t ^ (-(cellTangentDegree D i).val.2))

@[simp]
theorem diagonalMonomialConormalWeight_inl (c : ↥D.cells) :
    diagonalMonomialConormalWeight K D s t (.inl c) = (s : K) ^ (arm D c + 1) * (↑t⁻¹ : K) ^ leg D c := by
  simp only [diagonalMonomialConormalWeight, cellTangentDegree, cellLowerWeight, lowerWeight,
    neg_neg, ← inv_zpow', zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]

@[simp]
theorem diagonalMonomialConormalWeight_inr (c : ↥D.cells) :
    diagonalMonomialConormalWeight K D s t (.inr c) = (↑s⁻¹ : K) ^ arm D c * (t : K) ^ (leg D c + 1) := by
  simp only [diagonalMonomialConormalWeight, cellTangentDegree, cellUpperWeight, upperWeight,
    neg_neg, ← inv_zpow', zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]

/-- The eigenvalue binomials grouped by the cells of the surviving diagram. -/
theorem diagonalMonomialConormalWeight_eulerProduct :
    (∏ i : J, (1 - diagonalMonomialConormalWeight K D s t i)) =
      ∏ c ∈ D.cells, (1 - (s : K) ^ (arm D c + 1) * (↑t⁻¹ : K) ^ leg D c) *
        (1 - (↑s⁻¹ : K) ^ arm D c * (t : K) ^ (leg D c + 1)) := by
  rw [Fintype.prod_sum_type]
  simp only [diagonalMonomialConormalWeight_inl, diagonalMonomialConormalWeight_inr, Finset.prod_mul_distrib]
  rw [Finset.prod_coe_sort D.cells (fun c ↦ 1 - (s : K) ^ (arm D c + 1) * (↑t⁻¹ : K) ^ leg D c),
    Finset.prod_coe_sort D.cells (fun c ↦ 1 - (↑s⁻¹ : K) ^ arm D c * (t : K) ^ (leg D c + 1))]

private theorem exists_namedChartDerivationWeightBasis {L ι : Type u} [Field L] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ × ℕ} (D₀ : YoungDiagram) (e : CoordinateRing L w →ₐ[L] L)
    (hIdeal : (pointOfHom e).toOperators.ideal = (diagramIdeal L D₀).map (namedPlaneEquiv L).toRingHom)
    (hCard : Fintype.card ι = D₀.card) :
    ∃ β : Module.Basis (↥D₀.cells ⊕ ↥D₀.cells) L (PointDerivation e),
      ∀ (a b : Lˣ) (h : e.comp (chartScaleEquiv (w := w) a b).toAlgHom = e) i,
        pullbackPointDerivation (chartScaleEquiv (w := w) a b).toAlgHom h (β i) =
          diagonalMonomialConormalWeight L D₀ a b i • β i := by
  let f := namedDiagramChartDerivationEquiv D₀ e hIdeal
  let β := cellWeightTangentBasis L D₀
  refine ⟨β.map f.symm, fun a b h i ↦ f.injective ?_⟩
  have hDeriv := namedChartDerivation_scale D₀ e hIdeal hCard a b h (f.symm (β i))
  have hWeight := cellWeightTangentBasis_scale L D₀ a⁻¹ b⁻¹ i
  rw [Module.Basis.map_apply, map_smul]
  change f (pullbackPointDerivation (chartScaleEquiv (w := w) a b).toAlgHom h (f.symm (β i))) = _
  rw [hDeriv, f.apply_symm_apply]
  simpa only [diagonalMonomialConormalWeight, inv_zpow, zpow_neg] using hWeight

private theorem exists_monomialChartDerivationWeightBasis :
    ∃ β : Module.Basis J K (PointDerivation (p)),
      ∀ (a b : Kˣ) (h : (p).comp (chartScaleEquiv (w := ferrersWords (diagramFerrersIndex D)) a b).toAlgHom = p) i,
        pullbackPointDerivation (chartScaleEquiv (w := ferrersWords (diagramFerrersIndex D)) a b).toAlgHom h (β i) =
          diagonalMonomialConormalWeight K D a b i • β i :=
  exists_namedChartDerivationWeightBasis D (p) (monomialPointNamedIdeal K D)
    ((Fintype.card_ulift (Fin D.card)).trans (Fintype.card_fin D.card))

private abbrev monomialChartDerivationBasis : Module.Basis J K (PointDerivation (p)) :=
  (exists_monomialChartDerivationWeightBasis K D).choose

private theorem monomialChartDerivationBasis_scale (i : J) :
    pullbackPointDerivation (σ).toAlgHom (hσ) (monomialChartDerivationBasis K D i) =
      diagonalMonomialConormalWeight K D s t i • monomialChartDerivationBasis K D i :=
  (exists_monomialChartDerivationWeightBasis K D).choose_spec s t (hσ) i

local instance monomialDiagonalTensorRing : CommRing
    (CoordinateRing K (ferrersWords (diagramFerrersIndex D)) ⊗[K]
      CoordinateRing K (ferrersWords (diagramFerrersIndex D))) :=
  @Algebra.TensorProduct.instCommRing K A A inferInstance inferInstance inferInstance inferInstance inferInstance

variable [Algebra ℚ K]

local instance monomialDiagonalFactorFormallySmooth :
    Algebra.FormallySmooth K (CoordinateRing K (ferrersWords (diagramFerrersIndex D))) :=
  coordinateRing_formallySmooth K (ferrersWords (diagramFerrersIndex D))

local instance monomialDiagonalTensorFormallySmooth : Algebra.FormallySmooth K
    (CoordinateRing K (ferrersWords (diagramFerrersIndex D)) ⊗[K]
      CoordinateRing K (ferrersWords (diagramFerrersIndex D))) :=
  Algebra.FormallySmooth.comp K A (A ⊗[K] A)

/-- The intrinsic conormal fibre in the common monomial chart. -/
abbrev diagonalMonomialConormal := PointConormalFiber m (p)

local notation "V" => diagonalMonomialConormal K D

local instance diagonalMonomialConormalFinite : FiniteDimensional K (diagonalMonomialConormal K D) := by
  have hMul : Function.Surjective m := fun x ↦ ⟨x ⊗ₜ[K] (1 : A),
    (lmul'_apply_tmul x 1).trans (mul_one x)⟩
  let : FiniteDimensional K (PointDerivation (p)) := finiteDimensional_chartDerivation (p)
  let e := diagonalPointNormalEquiv (p)
  let : FiniteDimensional K (PointDerivation ((p).comp m) ⧸ (restrictPointDerivation (p) m).range) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let n := normalTangentEquivConormalDual m hMul (p)
  let : FiniteDimensional K (Module.Dual K V) := Module.Finite.of_surjective n.toLinearMap n.surjective
  exact (Module.finite_dual_iff K).mp ‹FiniteDimensional K (Module.Dual K V)›

/-- The basis of the monomial diagonal's conormal fibre indexed by the two
hook weights of each cell. -/
def diagonalMonomialConormalBasis : Module.Basis J K V :=
  (monomialChartDerivationBasis K D).dualBasis.map (diagonalPointConormalEquiv (p)).symm

/-- The simultaneous chart action on the conormal fibre. -/
abbrev diagonalMonomialConormalAction : V ≃ₗ[K] V :=
  pointConormalAutomorphism (Algebra.TensorProduct.congr (σ) (σ))
    (diagonalPointTensorEquiv_fixesPoint (p) (σ) (hσ)) (diagonalPointTensorEquiv_preservesKernel (σ))

/-- The genuine conormal action has the lower and upper hook eigenvalues. -/
theorem diagonalMonomialConormalBasis_scale (i : J) :
    diagonalMonomialConormalAction K D s t (diagonalMonomialConormalBasis K D i) =
      diagonalMonomialConormalWeight K D s t i • diagonalMonomialConormalBasis K D i := by
  let f := diagonalPointConormalEquiv (p)
  let β := monomialChartDerivationBasis K D
  let L := pullbackPointDerivation (σ).toAlgHom (hσ)
  have h : f (diagonalMonomialConormalAction K D s t (diagonalMonomialConormalBasis K D i)) =
      L.dualMap (f (diagonalMonomialConormalBasis K D i)) :=
    DFunLike.congr_fun (diagonalPointConormalEquiv_intertwines (p) (σ) (hσ))
      (diagonalMonomialConormalBasis K D i)
  apply f.injective
  rw [h, map_smul]
  change L.dualMap (f (f.symm (β.dualBasis i))) = _ • f (f.symm (β.dualBasis i))
  rw [f.apply_symm_apply]
  apply β.ext
  intro j
  classical
  simp only [LinearMap.dualMap_apply, show L (β j) = diagonalMonomialConormalWeight K D s t j • β j from
    monomialChartDerivationBasis_scale K D s t j, map_smul, LinearMap.smul_apply,
    Module.Basis.dualBasis_apply_self]
  split_ifs with hij
  · subst j
    rfl
  · simp

end QtSelection.Geometry.Character
