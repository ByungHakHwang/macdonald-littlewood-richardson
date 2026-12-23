import QtSelection.Geometry.HamiltonianFlow.TransverseCurve
import QtSelection.Geometry.RowPolynomial.LocalShape
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The common-translate curve in row coefficient coordinates
-/

open Filter Set Polynomial
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {ι : Type*} (d : ι → ℕ)

/-- The nonleading row coefficients in a chart with fixed row degrees. -/
abbrev RowCoefficientSpace := (Σ i, Fin (d i)) → ℂ

/-- Simultaneously translating the monomial rows by the same center. -/
noncomputable def translatedRowCoefficients (z : ℂ) : RowCoefficientSpace d :=
  fun k ↦ ((X - C z) ^ d k.1).coeff k.2

theorem translatedRowCoefficients_apply (z : ℂ) (k : Σ i, Fin (d i)) :
    translatedRowCoefficients d z k = (-z) ^ (d k.1 - (k.2 : ℕ)) *
      ((d k.1).choose k.2 : ℂ) := by
  rw [translatedRowCoefficients, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]

variable [Fintype ι]

/-- The common-translate curve is analytic in the row chart. -/
theorem translatedRowCoefficients_analyticAt (z : ℂ) :
    AnalyticAt ℂ (translatedRowCoefficients d) z := by
  apply AnalyticAt.pi
  intro k
  simp only [translatedRowCoefficients_apply]
  fun_prop

/-- The coefficient next to the leading coefficient of a positive-degree
row recovers the common translation by a fixed linear formula. -/
noncomputable def translationParameter (i : ι) (hi : 0 < d i) : RowCoefficientSpace d →L[ℂ] ℂ :=
  (-(d i : ℂ))⁻¹ • ContinuousLinearMap.proj (R := ℂ)
    (⟨i, ⟨d i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩⟩ : Σ i, Fin (d i))

omit [Fintype ι] in
@[simp]
theorem translationParameter_translatedRowCoefficients (i : ι) (hi : 0 < d i) (z : ℂ) :
    translationParameter d i hi (translatedRowCoefficients d z) = z := by
  let k : Σ i, Fin (d i) := ⟨i, ⟨d i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩⟩
  change (-(d i : ℂ))⁻¹ * translatedRowCoefficients d z k = z
  have hd : d i - (d i - 1) = 1 := by omega
  have hc : (d i).choose (d i - 1) = d i := by
    rw [Nat.choose_symm (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hi)), Nat.choose_one_right]
  have hn : (d i : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hi
  rw [translatedRowCoefficients_apply]
  change (-(d i : ℂ))⁻¹ * ((-z) ^ (d i - (d i - 1)) * ((d i).choose (d i - 1) : ℂ)) = z
  rw [hd, hc, pow_one]
  field_simp

/-- The tangent space of the reparametrized monomial rows is a complex line. -/
theorem finrank_commonTranslate_tangentSpace (i : ι) (hi : 0 < d i) (z : ℂ) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ (translatedRowCoefficients d) z).toLinearMap) = 1 := by
  let p := translationParameter d i hi
  let D := fderiv ℂ (translatedRowCoefficients d) z
  have hF : HasFDerivAt (translatedRowCoefficients d) D z :=
    (translatedRowCoefficients_analyticAt d z).differentiableAt.hasFDerivAt
  have hId : p ∘ translatedRowCoefficients d = id := funext fun x ↦
    translationParameter_translatedRowCoefficients d i hi x
  have hComp := p.hasFDerivAt.comp z hF
  rw [hId] at hComp
  have hMap : p.comp D = ContinuousLinearMap.id ℂ ℂ := hComp.unique (hasFDerivAt_id z)
  have hInv : Function.LeftInverse p D := fun x ↦ DFunLike.congr_fun hMap x
  rw [LinearMap.finrank_range_of_inj hInv.injective, Module.finrank_self]

/-- Any local trajectory transverse to the complex common-translation line
leaves the common-translate locus at all sufficiently close noninitial times. -/
theorem eventually_notMem_commonTranslate_of_transverse
    (i : ι) (hi : 0 < d i) {γ : ℝ → RowCoefficientSpace d} {t₀ : ℝ}
    {v : RowCoefficientSpace d} {z₀ : ℂ}
    (hγ : HasDerivAt γ v t₀) (hInit : γ t₀ = translatedRowCoefficients d z₀)
    (hv : v ∉ LinearMap.range (fderiv ℂ (translatedRowCoefficients d) z₀).toLinearMap) :
    ∀ᶠ t in 𝓝[≠] t₀, γ t ∉ range (translatedRowCoefficients d) := by
  let p := translationParameter d i hi
  let D := fderiv ℂ (translatedRowCoefficients d) z₀
  have hBase : p (γ t₀) = z₀ := by rw [hInit]; exact translationParameter_translatedRowCoefficients d i hi z₀
  have hCurve : HasFDerivAt (translatedRowCoefficients d) (D.restrictScalars ℝ) (p (γ t₀)) := by
    rw [hBase]
    exact (translatedRowCoefficients_analyticAt d z₀).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hTrans : v ∉ LinearMap.range (D.restrictScalars ℝ).toLinearMap := hv
  refine eventually_notMem_of_transverse_parametricCurve hγ ⟨z₀, hInit.symm⟩ hCurve
    (p.restrictScalars ℝ).hasFDerivAt hTrans (Eventually.of_forall ?_)
  rintro _ ⟨z, rfl⟩
  simp [p]

namespace RowTriple

open QtSelection.Geometry.RowPolynomials

/-- The rows of the left, right, and output charts have separate indices. -/
abbrev Index (hL hM hN : ℕ) := Fin hL ⊕ (Fin hM ⊕ Fin hN)

variable {hL hM hN : ℕ}
variable (L : RowPolynomials ℂ hL) (M : RowPolynomials ℂ hM) (N : RowPolynomials ℂ hN)

/-- The actual row polynomials in the three roles. -/
noncomputable def polynomial : Index hL hM hN → Polynomial ℂ
  | .inl i => L.polynomial i
  | .inr (.inl j) => M.polynomial j
  | .inr (.inr k) => N.polynomial k

/-- The point of the fixed-degree row coefficient chart of a triple. -/
noncomputable def coefficientPoint (w : Index hL hM hN → ℕ) : RowCoefficientSpace w :=
  fun k ↦ (polynomial L M N k.1).coeff k.2

/-- Having at most one specified centre forces the actual row coefficients
to be those of the common translate by that centre. -/
theorem coefficientPoint_eq_commonTranslate_of_singleCenter
    (w : Index hL hM hN → ℕ) (hw : ∀ i, (polynomial L M N i).natDegree = w i)
    (z : ℂ) (hz : tripleCentres L M N ⊆ {z}) :
    coefficientPoint L M N w = translatedRowCoefficients w z := by
  have hLz : L.centres ⊆ {z} := fun a ha ↦ hz ((mem_tripleCentres a).mpr (.inl ha))
  have hMz : M.centres ⊆ {z} := fun a ha ↦ hz ((mem_tripleCentres a).mpr (.inr (.inl ha)))
  have hNz : N.centres ⊆ {z} := fun a ha ↦ hz ((mem_tripleCentres a).mpr (.inr (.inr ha)))
  have hPoly (i : Index hL hM hN) :
      polynomial L M N i = (X - C z) ^ (polynomial L M N i).natDegree := by
    rcases i with i | j | k
    · exact L.polynomial_eq_pow_of_centres_subset_singleton z hLz i (IsAlgClosed.splits _)
    · exact M.polynomial_eq_pow_of_centres_subset_singleton z hMz j (IsAlgClosed.splits _)
    · exact N.polynomial_eq_pow_of_centres_subset_singleton z hNz k (IsAlgClosed.splits _)
  funext k
  change (polynomial L M N k.1).coeff k.2 = ((X - C z) ^ w k.1).coeff k.2
  exact congrArg (fun p : Polynomial ℂ ↦ p.coeff k.2) ((hPoly k.1).trans
    (congrArg (fun n : ℕ ↦ (X - C z) ^ n) (hw k.1)))

/-- A triple with a single specified centre lies on the common-translate curve. -/
theorem coefficientPoint_mem_commonTranslate_of_singleCenter
    (w : Index hL hM hN → ℕ) (hw : ∀ i, (polynomial L M N i).natDegree = w i)
    (z : ℂ) (hz : tripleCentres L M N ⊆ {z}) :
    coefficientPoint L M N w ∈ range (translatedRowCoefficients w) :=
  ⟨z, (coefficientPoint_eq_commonTranslate_of_singleCenter L M N w hw z hz).symm⟩

/-- A point outside the common-translate curve has at least two actual
support centres. -/
theorem one_lt_card_tripleCentres_of_notMem_commonTranslate
    (w : Index hL hM hN → ℕ) (hw : ∀ i, (polynomial L M N i).natDegree = w i)
    (h : coefficientPoint L M N w ∉ range (translatedRowCoefficients w)) :
    1 < (tripleCentres L M N).card := by
  by_contra! hc
  obtain ⟨z, hz⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
  apply h (coefficientPoint_mem_commonTranslate_of_singleCenter L M N w hw z ?_)
  intro a ha
  simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using hz ha

/-- A transverse trajectory of actual row polynomial triples separates the
support centres at every sufficiently close noninitial time. -/
theorem eventually_one_lt_card_tripleCentres_of_transverse
    {left : ℝ → RowPolynomials ℂ hL} {right : ℝ → RowPolynomials ℂ hM}
    {output : ℝ → RowPolynomials ℂ hN} (w : Index hL hM hN → ℕ)
    (i : Index hL hM hN) (hi : 0 < w i) {t₀ : ℝ} {z₀ : ℂ}
    (hw : ∀ᶠ t in 𝓝 t₀, ∀ j, (polynomial (left t) (right t) (output t) j).natDegree = w j)
    (hInit : tripleCentres (left t₀) (right t₀) (output t₀) ⊆ {z₀})
    {v : RowCoefficientSpace w}
    (hTrajectory : HasDerivAt (fun t ↦ coefficientPoint (left t) (right t) (output t) w) v t₀)
    (hTrans : v ∉ LinearMap.range (fderiv ℂ (translatedRowCoefficients w) z₀).toLinearMap) :
    ∀ᶠ t in 𝓝[≠] t₀, 1 < (tripleCentres (left t) (right t) (output t)).card := by
  have hPoint := coefficientPoint_eq_commonTranslate_of_singleCenter (left t₀) (right t₀)
    (output t₀) w hw.self_of_nhds z₀ hInit
  have hEscape := eventually_notMem_commonTranslate_of_transverse w i hi hTrajectory hPoint hTrans
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds, hEscape] with t hDegree hNot
  exact one_lt_card_tripleCentres_of_notMem_commonTranslate (left t) (right t) (output t) w hDegree hNot

end RowTriple

end QtSelection.Geometry.HamiltonianFlow
