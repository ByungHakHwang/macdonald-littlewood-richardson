import QtSelection.Geometry.HamiltonianFlow.FerrersRowObservables
import QtSelection.Geometry.Replication.NamedChartDerivation

/-!
# The row-coefficient differential in the corner degree

The dual-number lift of a monomial point in a horizontal corner direction
gives a row equation whose next-to-leading coefficient evaluates to the
negative corner reading.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication
  RowPolynomials TraceBridge DualPolynomial TrivSqZeroExt MvPolynomial
open QuadraticChart (Plane PlaneVar)

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (D : FerrersIndex.{0} n)

local notation "W" => ferrersWords D
local notation "A" => CoordinateRing ℂ W
local notation "μ" => D.down.val
local notation "Δ" => DualNumber ℂ

private theorem affineFamily_cast_ideal {a b : ℕ} (h : a = b)
    (F : AffineFamily PlaneVar Δ a) : (h ▸ F : AffineFamily PlaneVar Δ b).ideal = F.ideal := by
  subst b
  rfl

private theorem namedPlaneEquiv_map_rowPolynomial {height : ℕ} (d : ℕ) (i : Fin height) :
    namedPlaneEquiv Δ (MvPolynomial.map (inlHom ℂ ℂ)
      (rowPolynomial ℂ (fun _ ↦ d) i)) = word (d, i.val) := by
  simp only [rowPolynomial, map_mul, map_pow, MvPolynomial.map_X, namedPlaneEquiv_X_zero,
    namedPlaneEquiv_X_one, word]

/-- The differential of the actual next-to-leading row observable agrees
with the negative row reading of a corner tangent. -/
theorem ferrersRowCoeffObservable_derivation_eq_cornerReading
    (e : A →ₐ[ℂ] ℂ) (he : (pointOfHom e).toOperators.ideal =
      (diagramIdeal ℂ μ).map (namedPlaneEquiv ℂ).toRingHom)
    (v : PointDerivation e)
    (hφ : namedDiagramChartDerivationEquiv μ e he v ∈ lowerSector ℂ μ 1 0)
    (i : Fin ((μ).colLen 0)) :
    v (ferrersRowCoeffObservable D i ((μ).rowLen i - 1)) =
      -rowReading ℂ μ 1 0 (namedDiagramChartDerivationEquiv μ e he v) i := by
  classical
  let φ := namedDiagramChartDerivationEquiv μ e he v
  let r := rowReading ℂ μ 1 0 φ i
  let d := (μ).rowLen i
  let i' : GeneratorRow μ := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  have hi : (i.val, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr i.isLt
  have hd : 0 < d := YoungDiagram.mem_iff_lt_rowLen.mp hi
  let p : MvPolynomial (Fin 2) ℂ := (rowGenerator ℂ μ i').val
  let q := rowPolynomial ℂ (fun _ ↦ d - 1) i
  have hφq : φ (rowGenerator ℂ μ i') =
      Ideal.Quotient.mk (diagramIdeal ℂ μ) (r • q) := by
    dsimp only [q]
    rw [lowerSector_image_eq_monomial ℂ μ 1 0 hφ, rowPolynomial_eq_monomial, smul_monomial]
    simp [lowerTarget, i', d, r, φ, smul_eq_mul]
  let u : MvPolynomial (Fin 2) Δ :=
    MvPolynomial.map (inlHom ℂ ℂ) p +
      C (DualNumber.eps : Δ) * MvPolynomial.map (inlHom ℂ ℂ) (-r • q)
  have hu : u ∈ (tangentAffineFamily ℂ μ φ).ideal := by
    let s := polynomialDualEquiv (σ := Fin 2) (K := ℂ)
    have hsplit : s u = ⟨p, -r • q⟩ := by
      change splitDualCoefficients u = _
      simp only [u, map_add, splitDualCoefficients_map_inl, splitDualCoefficients_C_eps_mul_map_inl]
      exact TrivSqZeroExt.ext (by simp) (by simp)
    have hmem : s u ∈ idealOfHom (diagramIdeal ℂ μ) φ := by
      rw [hsplit, mem_idealOfHom_iff]
      refine ⟨(rowGenerator ℂ μ i').prop, ?_⟩
      change Ideal.Quotient.mk (diagramIdeal ℂ μ) (-r • q) = -φ (rowGenerator ℂ μ i')
      rw [hφq, neg_smul, map_neg]
    rw [← tangentAffineFamily_splitIdeal] at hmem
    exact (Ideal.mem_map_iff_of_surjective s.toRingHom s.surjective).mp hmem |>.elim
      fun a ⟨ha, ha'⟩ ↦ (s.injective ha') ▸ ha
  let ê := dualPointOfDerivation e v
  let P := pointOfHom ê
  have hJ : P.toOperators.ideal = (namedTangentAffineFamily ℂ μ φ).ideal := by
    have hF := chartAffineFamily_dualPointOfDerivation_eq_namedTangent μ e he v
      (show Fintype.card (ULift.{0} (Fin n)) = n by simp) D.down.prop
    rw [show P.toOperators.ideal = (chartAffineFamily ê (by simp : Fintype.card (ULift.{0} (Fin n)) = n)).ideal from rfl,
      hF, affineFamily_cast_ideal]
  have hu' : namedPlaneEquiv Δ u ∈ P.toOperators.ideal := by
    rw [hJ, namedTangentAffineFamily_ideal]
    exact Ideal.mem_map_of_mem (namedPlaneEquiv Δ).toRingHom hu
  have hEquation : namedPlaneEquiv Δ u = word (d, i.val) -
      (inr r : Δ) • word (d - 1, i.val) := by
    have hp : namedPlaneEquiv Δ (MvPolynomial.map (inlHom ℂ ℂ) p) = word (d, i.val) :=
      namedPlaneEquiv_map_rowPolynomial d i'
    have hq : namedPlaneEquiv Δ (MvPolynomial.map (inlHom ℂ ℂ) q) = word (d - 1, i.val) :=
      namedPlaneEquiv_map_rowPolynomial (d - 1) i
    have hScalar : (DualNumber.eps : Δ) * (inlHom ℂ ℂ (-r)) = -inr r := by
      apply TrivSqZeroExt.ext
      · change (0 : ℂ) * (-r) = -0
        rw [zero_mul, neg_zero]
      · change (0 : ℂ) * 0 + 1 * (-r) = -r
        rw [zero_mul, zero_add, one_mul]
    have hMap : (MvPolynomial.map (inlHom ℂ ℂ)) (-r • q) =
        C (inlHom ℂ ℂ (-r)) * (MvPolynomial.map (inlHom ℂ ℂ)) q := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C]
    simp only [u, map_add, map_mul (namedPlaneEquiv Δ), hMap, hp, hq]
    simp only [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rw [← mul_assoc, ← map_mul, hScalar, map_neg, neg_mul, ← sub_eq_add_neg,
      Algebra.smul_def]
  obtain ⟨j, hj⟩ := (mem_range_ferrersWords_iff D (d - 1, i.val)).mpr
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt hd Nat.one_pos))
  have hOrbit := (P.toOperators.mem_ideal_iff_orbit_eq_zero _).mp hu'
  rw [hEquation, map_sub, map_smul, ← hj, Operators.orbit_word, sub_eq_zero] at hOrbit
  have hOrbitj : P.toOperators.orbit (word (d, i.val)) j = inr r := by
    simpa only [Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      using congrFun hOrbit j
  have hFilter : Finset.univ.filter (fun k ↦ (W k).2 = i.val ∧ (W k).1 = d - 1) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hf⟩
      apply ferrersWords_injective D
      rw [hj]
      exact Prod.ext hf hs
    · rintro rfl
      simp [hj]
  have hCoeff := eval_ferrersRowCoeffObservable_eq_orbit D ê i (d - 1)
  change ê (ferrersRowCoeffObservable D i (d - 1)) =
    -∑ k ∈ Finset.univ.filter (fun k ↦ (W k).2 = i.val ∧ (W k).1 = d - 1),
      P.toOperators.orbit (word (d, i.val)) k at hCoeff
  rw [hFilter, Finset.sum_singleton, hOrbitj] at hCoeff
  exact congrArg TrivSqZeroExt.snd hCoeff

/-- The first-order row coefficients distinguish horizontal corner
derivations at the monomial point. -/
theorem ferrersRowCoeffObservables_injOn_corner
    (e : A →ₐ[ℂ] ℂ) (he : (pointOfHom e).toOperators.ideal =
      (diagramIdeal ℂ μ).map (namedPlaneEquiv ℂ).toRingHom) :
    Set.InjOn (fun v : PointDerivation e ↦ fun i : Fin ((μ).colLen 0) ↦
      v (ferrersRowCoeffObservable D i ((μ).rowLen i - 1)))
      {v | namedDiagramChartDerivationEquiv μ e he v ∈ lowerSector ℂ μ 1 0} := by
  intro v hv w hw hEq
  let τ := namedDiagramChartDerivationEquiv μ e he
  let v' : lowerSector ℂ μ 1 0 := ⟨τ v, hv⟩
  let w' : lowerSector ℂ μ 1 0 := ⟨τ w, hw⟩
  suffices h : v' = w' by exact τ.injective (congrArg Subtype.val h)
  apply (lowerSectorEquivReadings ℂ μ 1 0).injective
  apply Subtype.ext
  funext i
  change rowReading ℂ μ 1 0 (τ v) i = rowReading ℂ μ 1 0 (τ w) i
  by_cases hi : i < (μ).colLen 0
  · have h := congrFun hEq ⟨i, hi⟩
    exact neg_injective ((ferrersRowCoeffObservable_derivation_eq_cornerReading
      D e he v hv ⟨i, hi⟩).symm.trans
        (h.trans (ferrersRowCoeffObservable_derivation_eq_cornerReading D e he w hw ⟨i, hi⟩)))
  · have hIneligible : ¬ Eligible μ 1 0 i := fun h ↦ hi h.lt_height
    rw [rowReading_of_not_eligible _ _ _ _ _ hIneligible,
      rowReading_of_not_eligible _ _ _ _ _ hIneligible]

end QtSelection.Geometry.HamiltonianFlow
