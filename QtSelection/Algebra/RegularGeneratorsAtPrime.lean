module

public import QtSelection.Algebra.PrimeLocalGrade

/-!
# Regular generators at every prime over the ideal
-/

public section

open CategoryTheory Ideal Pointwise RingTheory.Sequence
open scoped TensorProduct

universe u

namespace QtSelection.Algebra

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- Equations of the expected height are a regular sequence at every prime
containing them when the original ring is Cohen–Macaulay at all primes. -/
theorem isRegular_atPrime_of_length_le_height_of_localDepth_eq_krullDim
    {K : Type u} [Field K] [Infinite K] [Algebra K R]
    (rs : List R) (P : Ideal R) [P.IsPrime] (hP : ofList rs ≤ P)
    (hH : (rs.length : ℕ∞) ≤ (ofList rs : Ideal R).height)
    (hCM : ∀ (p : Ideal R) [p.IsPrime],
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime p)) :
    IsRegular (Localization.AtPrime P) (rs.map (algebraMap R (Localization.AtPrime P))) := by
  let I := ofList rs
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top IsPrime.ne_top' hP
  have hIM : I • (⊤ : Submodule R R) < ⊤ := by
    change I • (⊤ : Ideal R) < ⊤
    simpa using hI.lt_top
  have hD (p : Ideal R) [p.IsPrime] (hIp : I ≤ p) : (rs.length : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule.AtPrime p R)) := by
    rw [IsLocalRing.depth_eq_of_iso (localizedAtPrimeSelfLinearEquiv p).toModuleIso]
    apply WithBot.coe_le_coe.mp
    rw [hCM p, IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact WithBot.coe_le_coe.mpr (hH.trans (Ideal.height_mono hIp))
  obtain ⟨ws, hlen, hmem, hrec⟩ :=
    exists_regular_list_of_primeLocalDepth_ge_of_smulTop_lt_top I hIM rs.length hD
  let A := Localization.AtPrime P
  let f := algebraMap R A
  let hFlat : Module.Flat R A := inferInstanceAs (Module.Flat R (Localization P.primeCompl))
  let hKA : Algebra K A := (f.comp (algebraMap K R)).toAlgebra
  have hMapLe : I.map f ≤ IsLocalRing.maximalIdeal A := by
    apply Ideal.map_le_iff_le_comap.mpr
    change I ≤ (IsLocalRing.maximalIdeal A).under R
    rwa [IsLocalization.AtPrime.under_maximalIdeal A P]
  have hMap (x : A) (hx : x ∈ ws.map f) : x ∈ I.map f := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Ideal.mem_map_of_mem f (hmem y hy)
  have hWeak : IsWeaklyRegular A (ws.map f) := by
    have ht : IsWeaklyRegular (A ⊗[R] R) ws := hrec.1.isWeaklyRegular_lTensor
    have hr := ((Algebra.TensorProduct.rid R A A).toLinearEquiv.restrictScalars R
      |>.isWeaklyRegular_congr ws).mp ht
    exact (isWeaklyRegular_map_algebraMap_iff A A ws).mpr hr
  have hReg : IsRegular A (ws.map f) :=
    IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A (fun x hx ↦ hMapLe (hMap x hx)) hWeak
  have hProper : I.map f ≠ ⊤ := ne_top_of_le_ne_top IsPrime.ne_top' hMapLe
  have hGrade := le_idealDepth_of_regular_list (ideal_smul_top_lt_top_of_ne_top (M := A) hProper) hReg hMap
  have hSpan : ofList (rs.map f) = I.map f := (Ideal.map_ofList f rs).symm
  apply isRegular_of_length_le_idealDepth_ofList K (rs.map f)
  · rwa [hSpan]
  · simpa only [List.length_map, hlen, hSpan] using hGrade

end QtSelection.Algebra
