import QtSelection.Algebra.RegularGeneratorsAtPrime
import QtSelection.Geometry.Character.KoszulLocalExactness
import QtSelection.Geometry.Character.KoszulTor
import QtSelection.Geometry.Character.KoszulUnit

/-!
# Global Koszul resolutions at the expected height
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

universe u

namespace QtSelection.Geometry.Koszul

variable {K R : Type u} [hField : Field K] [hInfinite : Infinite K]
variable [CommRing R] [hAlg : Algebra K R] [IsNoetherianRing R] {n : ℕ}

variable (a : Fin n → R)
variable (hH : (n : ℕ∞) ≤ (Ideal.span (Set.range a)).height)
variable (hCM : ∀ (P : Ideal R) [P.IsPrime],
  (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) : WithBot ℕ∞) =
    ringKrullDim (Localization.AtPrime P))

include hField hInfinite hAlg hH hCM in
/-- Equations of the expected height on a Cohen–Macaulay ring have an exact
Koszul complex in positive degrees. -/
theorem complex_exactAt_succ_of_globalExpectedHeight (p : ℕ) :
    (complex (finEquations a)).ExactAt (p + 1) := by
  apply complex_exactAt_succ_of_localizations
  intro P _
  let b : Fin n → Localization.AtPrime P := algebraMap R (Localization.AtPrime P) ∘ a
  change (complex (finEquations b)).ExactAt (p + 1)
  by_cases hP : Ideal.span (Set.range a) ≤ P
  · have hSpan : Ideal.ofList (List.ofFn a) = Ideal.span (Set.range a) :=
      congrArg Ideal.span (Set.ext fun x ↦ List.mem_ofFn' a x)
    have hReg := Algebra.isRegular_atPrime_of_length_le_height_of_localDepth_eq_krullDim
      (K := K) (List.ofFn a) P (by simpa only [hSpan] using hP)
      (by simpa only [hSpan, List.length_ofFn] using hH) hCM
    exact complex_exactAt_succ_of_isWeaklyRegular b (by simpa only [b, List.map_ofFn] using hReg.1) p
  · have hu : ∃ i, a i ∉ P := by
      by_contra! h
      apply hP
      exact Ideal.span_le.mpr (fun _ ⟨i, hi⟩ ↦ hi ▸ h i)
    obtain ⟨i, hi⟩ := hu
    apply complex_exactAt_succ_of_exists_isUnit (finEquations b) _ p
    exact ⟨ULift.up i, IsLocalization.map_units (Localization.AtPrime P) (⟨a i, hi⟩ : P.primeCompl)⟩

end QtSelection.Geometry.Koszul
