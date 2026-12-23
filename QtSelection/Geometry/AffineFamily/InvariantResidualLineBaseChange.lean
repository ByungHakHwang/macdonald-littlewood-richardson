import QtSelection.Geometry.AffineFamily.InvariantResidualChart
import QtSelection.Geometry.AffineFamily.ProjectiveLineChartLocus
import QtSelection.Geometry.AffineFamily.ResidualCoordinateLineBaseChange

/-!
# Change of coefficients for invariant residual lines
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

set_option quotPrecheck false
set_option hygiene false
local notation "GT" => G.baseChange (algebraMap R T)
local notation "AT" => MvPolynomial σ T ⧸ (AffineFamily.ideal GT)
local notation "BT" => residualSublineChartBasis G b T
local notation "Mtx" => residualSublineShiftMatrix G (fun _ ↦ 0) b
local notation "Coord" => invariantResidualCoordinate G b T j
local notation "Chart" => invariantResidualChartPointEquiv G b T j
local notation "GV" => G.baseChange (algebraMap R V)
local notation "GTV" => AffineFamily.baseChange (algebraMap T V) (GT)
local notation "AV" => MvPolynomial σ V ⧸ (AffineFamily.ideal GV)
local notation "ATV" => MvPolynomial σ V ⧸ (AffineFamily.ideal GTV)
local notation "BV" => residualSublineChartBasis G b V
set_option hygiene true

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
  {σ ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (G : AffineFamily σ R (n + 1))
  (b : Module.Basis ι R (MvPolynomial σ R ⧸ G.ideal))

set_option backward.isDefEq.respectTransparency true in
/-- The residual line written in the full frame of the larger tautological algebra. -/
def invariantResidualCoordinateLine (F : ContainedSubfamily (GT)) :
    SplitRankOneSubmodule T (ι → T) := by
  let L : ResidualSubline (GT) (fun s ↦ residualPoint (GT) F.property (X s)) :=
    subfamilySupportedLine (GT) F
  let e : AT ≃ₗ[T] (ι → T) := (BT).equivFun
  let h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v ↦ e.symm_apply_apply v
  exact (⟨L.line, L.split, L.rank_one⟩ : SplitRankOneSubmodule T AT).map
    e.toLinearMap e.symm.toLinearMap h

omit [DecidableEq ι] in
/-- The line is equivalently the coordinate preimage of the actual residual kernel. -/
theorem invariantResidualCoordinateLine_eq_comap (F : ContainedSubfamily (GT)) :
    (invariantResidualCoordinateLine G b F).line =
      (containmentKernel F.val (GT) F.property).comap (BT).equivFun.symm.toLinearMap := by
  change (containmentKernel F.val (GT) F.property).map (BT).equivFun.toLinearMap = _
  rw [Submodule.map_equiv_eq_comap_symm]

variable (j : ι)

/-- On the affine chart, the full coordinate line is spanned by the vector
of evaluated homogeneous coordinates. -/
theorem invariantResidualChartPointEquiv_symm_line (f : InvariantLineChartRing (Mtx) j →ₐ[R] T) :
    (invariantResidualCoordinateLine G b ((Chart).symm f).val).line =
      Submodule.span T {fun i ↦ f (Ideal.Quotient.mk _ (invariantLineChartCoordinate (R := R) j i))} := by
  let v := ((invariantLineChartPointEquiv (Mtx) j T).symm f).val
  let z := (invariantResidualChartSolutionEquiv G b T j).symm
    ((invariantLineChartPointEquiv (Mtx) j T).symm f)
  have hz : z.val = (BT).equivFun.symm v := rfl
  rw [invariantResidualCoordinateLine_eq_comap]
  change (containmentKernel (invariantResidualVectorSubfamily (GT) (Coord) z).val (GT)
    (invariantResidualVectorSubfamily (GT) (Coord) z).property).comap (BT).equivFun.symm.toLinearMap = _
  rw [invariantResidualVectorSubfamily_containmentKernel, ← Submodule.map_equiv_eq_comap_symm,
    Submodule.map_span, Set.image_singleton, hz]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rfl

omit [DecidableEq ι] in
/-- The coordinate condition of the invariant affine chart means that its
functional evaluates to an isomorphism on the actual residual line. -/
theorem invariantResidualCoordinateLine_chart_iff (F : ContainedSubfamily (GT)) :
    Function.Bijective (lineCoordinate (invariantResidualCoordinateLine G b F).line j) ↔
      Function.Bijective ((Coord).comp (containmentKernel F.val (GT) F.property).subtype) := by
  rw [invariantResidualCoordinateLine_eq_comap]
  let L := containmentKernel F.val (GT) F.property
  let e := Submodule.equivMapOfInjective (BT).equivFun.toLinearMap (BT).equivFun.injective L
  let Fwd := e.trans (LinearEquiv.ofEq _ _ (Submodule.map_equiv_eq_comap_symm (BT).equivFun L))
  have h : ((Coord).comp L.subtype : L → T) =
      lineCoordinate (L.comap (BT).equivFun.symm.toLinearMap) j ∘ Fwd := rfl
  rw [h]
  exact (Fwd.toEquiv.bijective_comp _).symm

variable {V : Type*} [CommRing V] [Algebra R V] [Algebra T V] [IsScalarTower R T V]

private theorem invariantChart_baseChangeTower : GTV = GV := by
  rw [AffineFamily.baseChange_comp, ← IsScalarTower.algebraMap_eq R T V]

private def invariantChart_quotaTower : ATV ≃ₐ[V] AV :=
  Ideal.quotientEquivAlgOfEq V (congrArg AffineFamily.ideal (invariantChart_baseChangeTower G))

local notation "Q" => invariantChart_quotaTower (T := T) (V := V) G
private abbrev invariantChart_baseChangeQuotient : V ⊗[T] AT ≃ₐ[V] ATV :=
  quotientBaseChangeEquiv (S := V) (AffineFamily.ideal GT)

local notation "q₀" => invariantChart_baseChangeQuotient (T := T) (V := V) G

omit [Algebra R V] [IsScalarTower R T V] in
private theorem invariantChart_baseChangeQuotient_mk (p : MvPolynomial σ T) :
    (q₀) (1 ⊗ₜ[T] Ideal.Quotient.mk (AffineFamily.ideal GT) p) =
      Ideal.Quotient.mk (AffineFamily.ideal GTV) (MvPolynomial.map (algebraMap T V) p) :=
  quotientBaseChangeEquiv_one_tmul_mk (AffineFamily.ideal GT) p
local notation "e" => TensorProduct.piScalarRight T V V ι

omit [DecidableEq ι] in
private theorem invariantCoordinate_tower_one (v : ι → T) :
    (Q) (q₀ (1 ⊗ₜ[T] (BT).equivFun.symm v)) =
      (BV).equivFun.symm (fun j ↦ algebraMap T V (v j)) := by
  let f := IsScalarTower.toAlgHom R T V
  calc
    _ = residualSublineChartCoefficientMap G f ((BT).equivFun.symm v) := by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((BT).equivFun.symm v)
      rw [← hp, invariantChart_baseChangeQuotient_mk, residualSublineChartCoefficientMap_mk]
      exact Ideal.quotientEquivAlgOfEq_mk _ _ _
    _ = _ := residualSublineChartCoefficientMap_coordinates G b f v

private theorem invariantCoordinate_baseChange_comp :
    (((Q).toLinearMap.comp (q₀).toLinearMap)).comp
      (LinearMap.baseChange V (BT).equivFun.symm.toLinearMap) =
      (BV).equivFun.symm.toLinearMap.comp (e).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro v z
  change (Q) (q₀ (LinearMap.baseChange V (BT).equivFun.symm.toLinearMap
      (v ⊗ₜ[T] z))) = (BV).equivFun.symm ((e) (v ⊗ₜ[T] z))
  have hz : (e) (v ⊗ₜ[T] z) = v • (fun i ↦ algebraMap T V (z i)) := by
    funext i
    simp [TensorProduct.piScalarRight_apply, Algebra.smul_def, Pi.smul_apply, mul_comm]
  have hMul : v ⊗ₜ[T] (BT).equivFun.symm z =
      v • ((1 : V) ⊗ₜ[T] (BT).equivFun.symm z) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
  rw [hz, hMul, map_smul, map_smul, map_smul,
    invariantCoordinate_tower_one G b]

/-- Changing the coefficient algebra extends the full residual coordinate
line, even when the residual support point varies. -/
theorem invariantResidualCoordinateLine_baseChange (F : ContainedSubfamily (GT))
    (hF : (GV).ideal ≤ (F.val.baseChange (algebraMap T V)).ideal) :
    lineBaseChange V (invariantResidualCoordinateLine G b F).line =
      (invariantResidualCoordinateLine G b ⟨F.val.baseChange (algebraMap T V), hF⟩).line := by
  let FV := F.val.baseChange (algebraMap T V)
  let hT := baseChange_ideal_le F.val (GT) F.property (algebraMap T V)
  rw [invariantResidualCoordinateLine_eq_comap, invariantResidualCoordinateLine_eq_comap]
  change (((containmentKernel F.val (GT) F.property).comap (BT).equivFun.symm.toLinearMap).baseChange V).map
      (e).toLinearMap = _
  rw [baseChange_coordinateComap_eq (BT).equivFun.symm.toLinearMap (BV).equivFun.symm.toLinearMap
    (BV).equivFun.symm.injective (e) ((Q).toLinearMap.comp (q₀).toLinearMap)
    (invariantCoordinate_baseChange_comp G b) _ (by rw [LinearEquiv.range]; exact le_top)]
  have hK : ((containmentKernel F.val (GT) F.property).baseChange V).map (q₀).toLinearMap =
      containmentKernel FV (GTV) hT := by
    rw [Submodule.baseChange, ← LinearMap.range_comp, ← containmentKernel_baseChange_eq_range V F.val (GT) F.property]
  rw [Submodule.map_comp, hK]
  congr 1
  apply (Submodule.comap_injective_of_surjective (f := (Q).toLinearMap) (Q).surjective)
  rw [Submodule.comap_map_eq_of_injective (Q).injective]
  ext z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine Iff.trans ?_ (Submodule.mem_comap (f := (Q).toLinearMap)).symm
  rw [AlgEquiv.toLinearMap_apply, show (Q) (Ideal.Quotient.mk (AffineFamily.ideal GTV) p) =
    Ideal.Quotient.mk (AffineFamily.ideal GV) p from Ideal.quotientEquivAlgOfEq_mk _ _ _]
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, containmentQuotient_mk]
  exact Iff.rfl

end QtSelection.Geometry.AffineFamily
