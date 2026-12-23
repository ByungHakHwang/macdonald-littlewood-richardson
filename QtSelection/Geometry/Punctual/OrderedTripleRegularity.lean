import Mathlib.Algebra.CharZero.Infinite
import QtSelection.Geometry.Character.KoszulGlobalExpectedHeight
import QtSelection.Geometry.Punctual.AffineAltitude
import QtSelection.Geometry.Punctual.OrderedTripleEquations
import QtSelection.Geometry.Punctual.OrderedTripleOverlapDimension

/-!
# Height and regularity of the actual ordered triple equations
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Ideal RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

open Punctual

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable {A : Type u} [CommRing A]
variable (c : Spec (CommRingCat.of A) ⟶ isospectralTriple K hn hm h)

local notation "I" => orderedUnionTripleChartIdeal K hn hm h c
local notation "a" => orderedUnionTripleChartEquation K hn hm h c
local notation "q" => 2 * (n + m)

/-- The finite list of actual coordinate differences generates the actual
defining ideal on an affine chart of the ambient ordered triple. -/
theorem orderedUnionTripleChartIdeal_eq_ofList :
    I = Ideal.ofList (List.ofFn a) := by
  rw [orderedUnionTripleChartIdeal_eq_span_equations]
  congr 1
  ext r
  exact (List.mem_ofFn' _ _).symm

variable [IsOpenImmersion c]

/-- Restricting the actual ordered triple to an ambient affine open
preserves the dimension upper bound. -/
theorem orderedUnionTripleChartQuotient_ringKrullDim_le :
    ringKrullDim (A ⧸ I) ≤ (q : ℕ) := by
  let e := orderedUnionTripleChartSpecIso K hn hm h c
  let p := pullback.snd c (orderedUnionTripleInclusion K hn hm h)
  calc
    ringKrullDim (A ⧸ I) = topologicalKrullDim (pullback c (orderedUnionTripleInclusion K hn hm h) : Scheme) :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (A ⧸ I)).symm.trans
        (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm
    _ ≤ topologicalKrullDim (orderedUnionTriple K hn hm h) :=
      p.isOpenEmbedding.isInducing.topologicalKrullDim_le
    _ ≤ (q : ℕ) := orderedUnionTriple_topologicalKrullDim_le K hn hm h

variable [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]

/-- The ideal of coordinate differences has the expected height when the
ambient affine chart has dimension four times the total length. -/
theorem orderedUnionTripleChartIdeal_expectedHeight
    (hDim : ((q + q : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A) :
    ((q : ℕ) : ℕ∞) ≤ (I).height :=
  nat_le_height_of_ringKrullDim_quotient_le K A I q q hDim
    (orderedUnionTripleChartQuotient_ringKrullDim_le K hn hm h c)

/-- Every prime minimal over the actual equations has the expected height. -/
theorem orderedUnionTripleChartIdeal_minimalPrime_height
    (hDim : ((q + q : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A)
    (P : Ideal A) (hP : P ∈ (I).minimalPrimes) : P.height = ((q : ℕ) : ℕ∞) := by
  classical
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let s : Finset A := Finset.univ.image a
  have hSpan : Ideal.span (↑s : Set A) = I := by
    simp [s, orderedUnionTripleChartIdeal_eq_span_equations K hn hm h c]
  apply le_antisymm _ ((orderedUnionTripleChartIdeal_expectedHeight K hn hm h c hDim).trans
    (Ideal.height_mono hP.le))
  have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (hSpan.symm ▸ hP)
  have hCard : s.card ≤ q := (Finset.card_image_le (f := a) (s := Finset.univ)).trans_eq
    (Finset.card_univ.trans (Fintype.card_fin q))
  exact h.trans (by exact_mod_cast hCard)

/-- Every affine component of the actual ordered triple has dimension
twice the total length. -/
theorem orderedUnionTripleChartIdeal_minimalPrime_quotient_dim
    (hDim : ringKrullDim A = ((q + q : ℕ) : WithBot ℕ∞))
    (P : Ideal A) (hP : P ∈ (I).minimalPrimes) : ringKrullDim (A ⧸ P) = (q : ℕ) := by
  let : P.IsPrime := hP.isPrime
  have he := height_add_ringKrullDim_quotient_of_finiteType K A P
  rw [orderedUnionTripleChartIdeal_minimalPrime_height K hn hm h c hDim.ge P hP,
    hDim, Nat.cast_add] at he
  exact ENat.WithBot.natCast_add_cancel.mp (by exact_mod_cast he)

/-- In a locally Cohen–Macaulay ambient chart, the actual coordinate
equations are a regular sequence at every prime that contains them. -/
theorem orderedUnionTripleChartEquation_isRegular_atPrime
    (hDim : ((q + q : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A)
    (hCM : ∀ (P : Ideal A) [P.IsPrime],
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime P))
    (P : Ideal A) [P.IsPrime] (hP : I ≤ P) :
    IsRegular (Localization.AtPrime P)
      ((List.ofFn a).map (algebraMap A (Localization.AtPrime P))) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  apply QtSelection.Algebra.isRegular_atPrime_of_length_le_height_of_localDepth_eq_krullDim
    (K := K) (List.ofFn a) P
  · rwa [← orderedUnionTripleChartIdeal_eq_ofList K hn hm h c]
  · rw [← orderedUnionTripleChartIdeal_eq_ofList K hn hm h c, List.length_ofFn]
    exact orderedUnionTripleChartIdeal_expectedHeight K hn hm h c hDim
  · exact hCM

/-- The Koszul complex for the actual coordinate equations is globally
exact in positive degrees on a locally Cohen–Macaulay ambient chart. -/
theorem orderedUnionTripleChartEquation_koszul_exactAt_succ
    (hDim : ((q + q : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A)
    (hCM : ∀ (P : Ideal A) [P.IsPrime],
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime P))
    (p : ℕ) : (QtSelection.Geometry.Koszul.complex (QtSelection.Geometry.Koszul.finEquations a)).ExactAt (p + 1) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  apply QtSelection.Geometry.Koszul.complex_exactAt_succ_of_globalExpectedHeight
    (K := K) a _ hCM p
  simpa only [← orderedUnionTripleChartIdeal_eq_span_equations K hn hm h c] using
    orderedUnionTripleChartIdeal_expectedHeight K hn hm h c hDim

end

end QtSelection.Geometry.MonomialChart.Atlas
