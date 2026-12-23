import QtSelection.Geometry.Character.GraphClosureEmptyInputSignTensorIso
import QtSelection.Geometry.Character.OrderedMatchingSignScale
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.StandardCharts
import QtSelection.Hook.Statistics

/-!
# The one-input matching determinant under coordinate scaling

In the matching with one empty input, simultaneous scaling of the two
ordered charts descends to the actual matching quotient. The normalized
Ferrers determinant has the weight of its product of monomials.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option maxHeartbeats 1300000

set_option quotPrecheck false
set_option hygiene false
local notation "x" => algebraMap K R (a : K)
local notation "y" => algebraMap K R (b : K)
local notation "A" => orderedChartFiberRing K D R
local notation "I" => singleOrderedChartMatchingIdeal K D L R
local notation "Q" => A ⧸ I
local notation "poly" => orderedPolynomialScaleOver n x y σ
local notation "s" => orderedChartFiberScaleOver K D R a b σ hD
local notation "hI" => singleOrderedChartMatchingIdeal_map_relabel K D L R hn
local notation "ρQ" => emptyInputChartQuotientRelabel K D R hn I hI
local notation "W" => emptyInputChartQuotientSignSpace K D R hn I hI
set_option hygiene true

variable (K : Type u) [Field K] {n : ℕ} (D L : FerrersIndex.{u} n)
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (a b : Kˣ) (σ : R →+* R)

private theorem emptyInputChartFiberScaleOver_comp_eval (E : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords E)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
    (h : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
      (algebraMap (CoordinateRing K (ferrersWords E)) R).comp
        (chartScale K (ferrersWords E) a b).toRingHom) :
    (orderedChartFiberScaleOver K E R a b σ h).comp (orderedChartFiberEval K E R).toRingHom =
      (orderedChartFiberEval K E R).toRingHom.comp poly := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change orderedChartFiberScaleOver K E R a b σ h (orderedChartFiberEval K E R (C r)) =
      orderedChartFiberEval K E R (poly (C r))
    rw [orderedPolynomialScaleOver_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, orderedChartFiberScaleOver_algebraMap]
  · intro i
    change orderedChartFiberScaleOver K E R a b σ h (orderedChartFiberEval K E R (X i)) =
      orderedChartFiberEval K E R (poly (X i))
    rw [orderedPolynomialScaleOver_X, map_smul]
    simpa only [orderedChartFiberEval, aeval_X] using orderedChartFiberScaleOver_coordinate K E R a b σ h i

variable {hD : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom}
  {hL : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom}

include hL in
/-- Simultaneous scaling preserves the output ideal in the surviving ordered input. -/
theorem emptyInputMatchingIdeal_map_scaleOver_le : (I).map (s) ≤ I := by
  let e := orderedChartFiberEval K L R
  have hKer : (RingHom.ker e.toRingHom).map poly ≤ RingHom.ker e.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change e (poly r) = 0
    change e r = 0 at hr
    have hEq := DFunLike.congr_fun (emptyInputChartFiberScaleOver_comp_eval K R a b σ L hL) r
    change orderedChartFiberScaleOver K L R a b σ hL (e r) = e (poly r) at hEq
    rw [← hEq, hr, map_zero]
  unfold singleOrderedChartMatchingIdeal
  rw [Ideal.map_map, emptyInputChartFiberScaleOver_comp_eval, ← Ideal.map_map]
  exact Ideal.map_mono hKer

include hL in
/-- The actual quotient of the surviving ordered input has the simultaneous
coordinate scaling induced by its two ordered point maps. -/
def emptyInputMatchingQuotientScaleOver : Q →+* Q :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk I).comp s)
    (fun _ hz ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (emptyInputMatchingIdeal_map_scaleOver_le K D L R a b σ (hD := hD) (hL := hL)
        (Ideal.mem_map_of_mem s hz)))

local notation "sQ" => emptyInputMatchingQuotientScaleOver K D L R a b σ (hD := hD) (hL := hL)

@[simp]
theorem emptyInputMatchingQuotientScaleOver_mk (u : A) :
    sQ (Ideal.Quotient.mk I u) = Ideal.Quotient.mk I (s u) := rfl

omit [Algebra K R] in
private theorem emptyInputChartFiberScaleOver_smul (r : R) (u : A) : s (r • u) = σ r • s u := by
  calc
    s (r • u) = s (algebraMap R A r * u) := congrArg (s) (Algebra.smul_def r u)
    _ = σ r • s u := by
      rw [map_mul, orderedChartFiberScaleOver_algebraMap]
      exact (Algebra.smul_def (σ r) (s u)).symm

theorem emptyInputMatchingQuotientScaleOver_smul (r : R) (q : Q) :
    sQ (r • q) = σ r • sQ q := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
  change sQ (r • Ideal.Quotient.mkₐ R I u) = σ r • sQ (Ideal.Quotient.mkₐ R I u)
  rw [← map_smul, Ideal.Quotient.mkₐ_eq_mk, emptyInputMatchingQuotientScaleOver_mk,
    emptyInputChartFiberScaleOver_smul, emptyInputMatchingQuotientScaleOver_mk]
  exact map_smul (Ideal.Quotient.mkₐ R I) (σ r) (s u)

variable (hn : 0 < n)

theorem emptyInputMatchingQuotientScaleOver_commutes_relabel
    (g : Equiv.Perm (OrderedLabel.{u} n)) (q : Q) : sQ (ρQ g q) = ρQ g (sQ q) := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [emptyInputChartQuotientRelabel_mk, emptyInputMatchingQuotientScaleOver_mk,
    orderedChartFiberScaleOver_commutes_relabel]

private theorem emptyInputMatchingQuotientScaleOver_mem_sign (q : Q) (hq : q ∈ W) : sQ q ∈ W := by
  rw [emptyInputChartQuotientSignSpace, SignIdeal.mem_commonCharacterEigenspace] at hq ⊢
  intro g
  change ρQ g (sQ q) = ((Equiv.Perm.sign g : ℤ) : R) • sQ q
  have hqg : ρQ g q = ((Equiv.Perm.sign g : ℤ) : R) • q := hq g
  rw [← emptyInputMatchingQuotientScaleOver_commutes_relabel K D L R a b σ hn,
    hqg, emptyInputMatchingQuotientScaleOver_smul, map_intCast]

/-- The semilinear coordinate scaling of the remaining matching sign space. -/
def emptyInputMatchingQuotientSignScale : W →ₛₗ[σ] W where
  toFun q := ⟨sQ q.val, emptyInputMatchingQuotientScaleOver_mem_sign K D L R a b σ hn q.val q.property⟩
  map_add' q q' := Subtype.ext (map_add sQ q.val q'.val)
  map_smul' r q := Subtype.ext (emptyInputMatchingQuotientScaleOver_smul K D L R a b σ r q.val)

/-- The weight of the single surviving Ferrers determinant. -/
def emptyInputDeterminantWeight : K :=
  (a : K) ^ (∑ j, (ferrersWords D j).1) * (b : K) ^ (∑ j, (ferrersWords D j).2)

private theorem sum_ferrersWords_swap (f : ℕ × ℕ → ℕ) :
    (∑ i, f (ferrersWords D i)) = ∑ c ∈ D.down.val.cells, f c.swap := by
  let e₀ (i : OrderedLabel.{u} n) : ↥D.down.val.cells :=
    ⟨(ferrersWords D i).swap, (mem_range_ferrersWords_iff D _).mp ⟨i, rfl⟩⟩
  have hBij : Function.Bijective e₀ := by
    constructor
    · intro i j h
      exact ferrersWords_injective D (Prod.swap_injective (congrArg Subtype.val h))
    · intro c
      obtain ⟨i, hi⟩ := (mem_range_ferrersWords_iff D c.val.swap).mpr (by simpa only [Prod.swap_swap] using c.property)
      exact ⟨i, Subtype.ext ((congrArg Prod.swap hi).trans (Prod.swap_swap c.val))⟩
  let e := Equiv.ofBijective e₀ hBij
  exact (Fintype.sum_equiv e _ (fun c ↦ f c.val.swap) (fun _ ↦ rfl)).trans
    (Finset.sum_coe_sort D.down.val.cells (fun c ↦ f c.swap))

/-- The scaling determinant weight is indexed by the total arm and leg
lengths. -/
theorem emptyInputDeterminantWeight_eq_hookStatistics :
    emptyInputDeterminantWeight K D a b =
      (a : K) ^ (∑ c ∈ D.down.val.cells, arm D.down.val c) *
        (b : K) ^ (∑ c ∈ D.down.val.cells, leg D.down.val c) := by
  rw [emptyInputDeterminantWeight, sum_ferrersWords_swap D Prod.fst, sum_ferrersWords_swap D Prod.snd]
  exact congrArg₂ (· * ·)
    (congrArg ((a : K) ^ ·) (sum_arm_eq_column_sum D.down.val).symm)
    (congrArg ((b : K) ^ ·) (sum_leg_eq_row_sum D.down.val).symm)

private theorem normalizer_inv_fixed (u : Rˣ) (hu : (u : R) = (n.factorial : R)) :
    σ (↑u⁻¹ : R) = (↑u⁻¹ : R) := by
  have hFix : Units.map σ.toMonoidHom u = u := by
    apply Units.ext
    change σ (u : R) = (u : R)
    rw [hu, map_natCast]
  exact congrArg (fun z : Rˣ ↦ (z : R))
    (show Units.map σ.toMonoidHom u⁻¹ = u⁻¹ by rw [map_inv, hFix])

/-- The normalized single determinant in the literal matching quotient
scales with its Ferrers monomial weight. -/
theorem emptyInputMatchingQuotientScaleOver_normalizedDeterminant (u : Rˣ)
    (hu : (u : R) = (n.factorial : R)) :
    let v := (↑u⁻¹ : R) • Ideal.Quotient.mk I (orderedChartBaseChangeSignVector K D hn R)
    sQ v = algebraMap K R (emptyInputDeterminantWeight K D a b) • v := by
  dsimp only
  rw [emptyInputMatchingQuotientScaleOver_smul, normalizer_inv_fixed R σ u hu,
    emptyInputMatchingQuotientScaleOver_mk, orderedChartFiberScaleOver_signVector]
  simp only [emptyInputDeterminantWeight, map_mul, map_pow]
  let v := orderedChartBaseChangeSignVector K D hn R
  let w := algebraMap K R (a : K) ^ (∑ j, (ferrersWords D j).1) *
    algebraMap K R (b : K) ^ (∑ j, (ferrersWords D j).2)
  change (↑u⁻¹ : R) • Ideal.Quotient.mkₐ R I (w • v) = w • ((↑u⁻¹ : R) • Ideal.Quotient.mkₐ R I v)
  rw [map_smul, smul_comm (↑u⁻¹ : R) w]

section NormalizedFrame

open Column

variable [CharZero K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)]

omit [Algebra K R] in
/-- The normalized Vandermonde itself is the image of `1` in the actual
matching sign line over its coefficient quotient. -/
theorem exists_emptyInputMatchingQuotientNormalizedSignFrame_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) (u : Rˣ) (hu : (u : R) = (n.factorial : R)) :
    ∃ p : A →ₗ[R] R, SignIdeal.IsPerfect p ∧
      ∃ e : (R ⧸ SignIdeal.projectedIdeal p I) ≃ₗ[R] W,
        ∀ r : R, (e (Ideal.Quotient.mk _ r) : Q) =
          r • ((↑u⁻¹ : R) • Ideal.Quotient.mk I (orderedChartBaseChangeSignVector K D hn R)) := by
  obtain ⟨alt, ⟨hAlt, hPerfect⟩, _⟩ :=
    reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_flat_of_socle K D hn hSocle R
  let p : A →ₗ[R] R := Module.Dual.baseChange R alt
  let v := orderedChartBaseChangeSignVector K D hn R
  let c : R := ↑u⁻¹
  let ℓ : A := c • v
  let G := Equiv.Perm (OrderedLabel.{u} n)
  let ρ := orderedChartFiberLabelRepresentation K D R hn
  let w (g : G) : R := ((Equiv.Perm.sign g : ℤ) : R)
  have hℓ : p ℓ = 1 := by
    change p (c • v) = 1
    rw [map_smul, smul_eq_mul, show p v = (n.factorial : R) from
      orderedChartBaseChangeAlternate_vandermonde K D hn R alt hAlt, ← hu]
    exact Units.inv_mul u
  have hLine (g : G) : ρ g ℓ = w g • ℓ := by
    change ρ g (c • v) = w g • (c • v)
    rw [map_smul]
    change c • orderedChartFiberRelabel K D R g v = _
    rw [orderedChartBaseChangeSignVector_relabel, smul_comm c]
  have hSquare (g : G) : w g * w g = 1 := by
    simpa only [w, Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤˣ ↦ ((z : ℤ) : R)) (Int.units_mul_self (Equiv.Perm.sign g))
  have hNorm : c * (Fintype.card G : R) = 1 := by
    change (↑u⁻¹ : R) * (Fintype.card G : R) = 1
    rw [Fintype.card_perm, Fintype.card_ulift, Fintype.card_fin, ← hu]
    exact Units.inv_mul u
  have hOrbit (z : A) : p z • ℓ = c • ∑ g : G, w g • ρ g z := by
    change p z • (c • v) = _
    rw [smul_comm (p z) c]
    apply congrArg (c • ·)
    rw [← orderedChartBaseChange_signedOrbit_eq_alternate_smul K D hn R alt hAlt]
    apply Finset.sum_congr rfl
    intro g _
    rw [Units.smul_def]
    exact (Int.cast_smul_eq_zsmul R (Equiv.Perm.sign g : ℤ) (ρ g z)).symm
  have hPreserves (g : G) (z : A) (hz : z ∈ I) : ρ g z ∈ I := by
    change orderedChartFiberRelabel K D R g z ∈ I
    rw [← hI g]
    exact Ideal.mem_map_of_mem (orderedChartFiberRelabel K D R g).toRingHom hz
  let hStable := SignIdeal.smul_mem_of_weightedOrbit I (fun (g : G) z ↦ ρ g z) w c p ℓ
    hPreserves hOrbit
  let e := SignIdeal.quotientCharacterEquiv p I (ℓ := ℓ) hℓ hStable ρ (fun g ↦ (ρQ g).toLinearMap)
    w c (emptyInputChartQuotientRelabel_mk K D R hn I hI) hLine hSquare hNorm hOrbit
  refine ⟨p, splittingProductPairing_isPerfect _ hPerfect.surjective, e, fun r ↦ ?_⟩
  change SignIdeal.nativeQuotientLine p I ℓ hStable (Ideal.Quotient.mk _ r) = _
  rw [SignIdeal.nativeQuotientLine_apply_mk]
  change r • Ideal.Quotient.mkₐ R I (c • v) = r • (c • Ideal.Quotient.mkₐ R I v)
  rw [map_smul]

end NormalizedFrame

end QtSelection.Geometry.Character
