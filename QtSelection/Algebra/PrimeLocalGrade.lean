module

public import QtSelection.Algebra.IdealGrade
public import QtSelection.Algebra.LocalizedScalarQuotient
public import QtSelection.Algebra.PrimeLocalRegularElement
public import QtSelection.Algebra.RegularGenerators
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.Height

/-!
# Regular generators from local depths and height
-/

public section

open CategoryTheory Ideal Pointwise RingTheory.Sequence
open scoped TensorProduct

universe u

namespace QtSelection.Algebra

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

private theorem isSMulRegular_localizedAtPrime {p : Ideal R} [p.IsPrime] {r : R}
    (hr : IsSMulRegular M r) :
    IsSMulRegular (LocalizedModule.AtPrime p M) (algebraMap R (Localization.AtPrime p) r) := by
  let A := Localization.AtPrime p
  let hFlat : Module.Flat R A := inferInstanceAs (Module.Flat R (Localization p.primeCompl))
  let e := LocalizedModule.isBaseChange (S := p.primeCompl) (M := M) |>.equiv
  have ht : IsSMulRegular (A ⊗[R] M) r := IsSMulRegular.lTensor A hr
  have hl := ((e.restrictScalars R).isSMulRegular_congr r).mp ht
  intro a b h
  apply hl
  simpa only [algebraMap_smul (Localization.AtPrime p)] using h

private theorem smulTop_quotSMulTop_lt_top {I : Ideal R} {r : R} (hr : r ∈ I)
    (hI : I • (⊤ : Submodule R M) < ⊤) :
    I • (⊤ : Submodule R (QuotSMulTop r M)) < ⊤ := by
  apply Ne.lt_top
  by_contra eq
  absurd congrArg (Submodule.comap (Submodule.mkQ _)) eq
  simpa [Submodule.comap_smul_top_of_surjective I _ (Submodule.mkQ_surjective _),
    Submodule.smul_mono_left ((span_singleton_le_iff_mem I).mpr hr),
    ← Submodule.ideal_span_singleton_smul] using hI.ne

variable [IsNoetherianRing R] [Module.Finite R M]

/-- A lower bound on the depths at all primes containing an ideal
gives a regular list of that length in the ideal. -/
theorem exists_regular_list_of_primeLocalDepth_ge_of_smulTop_lt_top
    (I : Ideal R) (hI : I • (⊤ : Submodule R M) < ⊤) (n : ℕ)
    (hD : ∀ (p : Ideal R) [p.IsPrime], I ≤ p → (n : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule.AtPrime p M))) :
    ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ I) ∧ IsRegular M rs := by
  induction n generalizing M with
  | zero =>
    let hM : Nontrivial M := (Submodule.nontrivial_iff R).mp (nontrivial_of_lt _ _ hI)
    exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, IsRegular.nil R M⟩
  | succ n ih =>
    have hpos (p : Ideal R) [p.IsPrime] (hp : I ≤ p) : 0 <
        IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule.AtPrime p M)) :=
      (by simp : (0 : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)).trans_le (hD p hp)
    obtain ⟨r, hrI, hr⟩ := exists_isSMulRegular_mem_of_primeLocalDepth_pos (M := M) I hpos
    have hNext (p : Ideal R) [p.IsPrime] (hp : I ≤ p) : (n : ℕ∞) ≤
        IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime p) (LocalizedModule.AtPrime p (QuotSMulTop r M))) := by
      rw [IsLocalRing.depth_eq_of_iso (localizedAtPrimeScalarQuotientEquiv (M := M) p r).toModuleIso]
      exact le_idealDepth_quotSMulTop (isSMulRegular_localizedAtPrime (p := p) hr)
        (by simpa only [IsLocalRing.depth, Nat.cast_succ] using hD p hp)
    obtain ⟨rs, hlen, hmem, hreg⟩ := ih (smulTop_quotSMulTop_lt_top hrI hI) hNext
    exact ⟨r :: rs, by simp [hlen], List.forall_mem_cons.mpr ⟨hrI, hmem⟩,
      (isRegular_cons_iff M r rs).mpr ⟨hr, hreg⟩⟩

variable [IsLocalRing R]

end QtSelection.Algebra
