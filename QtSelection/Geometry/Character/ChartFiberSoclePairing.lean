import QtSelection.Geometry.Character.LocalSoclePairing
import QtSelection.Geometry.Character.ChartFiberSignedAlternate
import QtSelection.Geometry.Character.StableLineCharacter
import QtSelection.Geometry.Character.SymmetricScalarCharacter
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.FullInvariants

/-!
# The one-dimensional socle criterion on a local ordered chart fibre

A nonzero vector in a one-dimensional socle transforms by a scalar label
character. The full invariants are constants. A nonzero invariant socle
vector forces the whole fibre algebra to be one-dimensional, where the
specialized evaluation determinant identifies its label character with sign. The signed orbit identity then
shows that alternation detects the socle.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MonomialChart.Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "Fiber" => orderedChartFiberRing S D K
local notation "ρ" => orderedChartFiberLabelRepresentation S D K h
local notation "δ" => reducedOrderedChartVandermonde S D h
local notation "δFiber" => orderedChartFiberVandermonde S D K h
local notation "qMap" => orderedChartTautologicalQuotientAlgHom S D h
local notation "Socle" => localAlgebraSocle K Fiber
set_option hygiene true

variable (K : Type u) [Field K] [Algebra (CoordinateRing S (ferrersWords D)) K] (h : 0 < n)

private abbrev orderedLabelsAt (_ : Type u) (n : ℕ) := OrderedLabel.{u} n

local notation "Labels" => orderedLabelsAt K n
local notation "G" => Equiv.Perm Labels

variable [IsLocalRing (orderedChartFiberRing S D K)]

private theorem chartFiberLabel_mem_socle (σ : G) {x : Fiber} (hx : x ∈ Socle) : ρ σ x ∈ Socle :=
  algEquiv_apply_mem_localAlgebraSocle K Fiber (orderedChartFiberRelabelEquiv S D K h σ) hx

variable [Algebra ℚ S] [CharZero K]

/-- A one-dimensional socle of the actual local fibre transforms by sign. -/
theorem orderedChartFiberSocle_isSign_of_finrank_one
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (qMap).toLinearMap = orderedChartAlternate S D)
    (hV : Function.Injective (fun c : Chart ↦ c • δ))
    (hdim : Module.finrank K Socle = 1) {x : Fiber} (hx : x ∈ Socle) (σ : G) :
    ρ σ x = Equiv.Perm.sign σ • x := by
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, smul_zero]
  have hSpan : Socle = Submodule.span K ({x} : Set Fiber) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdim hx hx0
  obtain ⟨χ, hχ⟩ := exists_scalarCharacter_of_stable_vector (ρ) x hx0
    (fun τ ↦ hSpan ▸ chartFiberLabel_mem_socle S D K h τ hx)
  rcases symmetricScalarCharacter_eq_one_or_sign χ with htrivial | hsign
  · have hInv (τ : G) : ρ τ x = x := by
      rw [hχ, htrivial]
      simp
    have hxFixed : x ∈ orderedChartFiberFullInvariantSubalgebra S D K := by
      exact (mem_fixedSubalgebra _).mpr hInv
    rw [orderedChartFiberFullInvariantSubalgebra_eq_bot S D K h, Algebra.mem_bot] at hxFixed
    obtain ⟨c, hc'⟩ := hxFixed
    have hc0 : c ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hc'
      exact hx0 hc'.symm
    have hu : IsUnit x := hc' ▸ (isUnit_iff_ne_zero.mpr hc0).map (algebraMap K Fiber)
    have hTop : Socle = ⊤ :=
      localAlgebraSocle_eq_top_of_maximalIdeal_eq_bot K Fiber
        (maximalIdeal_eq_bot_of_isUnit_mem_localAlgebraSocle K Fiber hx hu)
    have hAll (y : Fiber) : ρ σ y = y := by
      have hy : y ∈ Submodule.span K ({x} : Set Fiber) := by
        rw [← hSpan, hTop]
        exact Submodule.mem_top
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, hInv σ]
    have hδ0 : δFiber ≠ 0 := by
      intro hz
      have he := orderedChartFiberAlternate_vandermonde S D K h a ha hV
      rw [hz, map_zero] at he
      exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : K) ≠ 0) he.symm
    have hδeq : Equiv.Perm.sign σ • δFiber = δFiber :=
      (orderedChartFiberVandermonde_isSign S D K h σ).symm.trans (hAll _)
    have hscalar : ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
      apply smul_left_injective K hδ0
      simpa only [Units.smul_def, Int.cast_smul_eq_zsmul, one_smul] using hδeq
    rw [hAll, Units.smul_def, ← Int.cast_smul_eq_zsmul K, hscalar, one_smul]
  · rw [hχ, hsign, Units.smul_def]
    exact Int.cast_smul_eq_zsmul K (Equiv.Perm.sign σ : ℤ) x

/-- The actual specialized determinant induces a perfect pairing if the fibre
has one-dimensional socle. -/
theorem orderedChartFiberAlternate_pairing_bijective_of_socle
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (qMap).toLinearMap = orderedChartAlternate S D)
    (hV : Function.Injective (fun c : Chart ↦ c • δ))
    (hdim : Module.finrank K Socle = 1) :
    Function.Bijective (splittingProductPairing (orderedChartFiberAlternate S D K a)) := by
  let _ : FiniteDimensional K Fiber := orderedChartFiberRing_finite S D K h
  have hNotBot : Socle ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hdim
    exact Nat.zero_ne_one hdim
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNotBot
  apply splittingProductPairing_bijective_of_socle _ hdim
  refine ⟨x, hx, orderedChartFiberAlternate_ne_zero_of_isSign S D K h a ha hx0 ?_⟩
  exact orderedChartFiberSocle_isSign_of_finrank_one S D K h a ha hV hdim hx

/-- Perfectness of the descended determinant pairing is equivalent to the
one-dimensional socle condition on the actual local fibre with scalar residue. -/
theorem orderedChartFiberAlternate_pairing_bijective_iff_socle
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (qMap).toLinearMap = orderedChartAlternate S D)
    (hV : Function.Injective (fun c : Chart ↦ c • δ))
    (hResidue : ∀ x : Fiber, ∃ c : K, x - algebraMap K Fiber c ∈ IsLocalRing.maximalIdeal Fiber) :
    Function.Bijective (splittingProductPairing (orderedChartFiberAlternate S D K a)) ↔
      Module.finrank K Socle = 1 := by
  let _ : FiniteDimensional K Fiber := orderedChartFiberRing_finite S D K h
  exact ⟨fun hp ↦ ((splittingProductPairing_bijective_iff_socle _ hResidue).mp hp).1,
    orderedChartFiberAlternate_pairing_bijective_of_socle S D K h a ha hV⟩

end QtSelection.Geometry.Character
