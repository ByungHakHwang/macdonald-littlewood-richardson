import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import QtSelection.Algebra.FiniteLocalizedZero

/-!
# Regular scalars on localized quotients

Regularity of multiplication on a quotient of a noetherian ring spreads
from a localization to one distinguished neighborhood. The proof uses
the finite kernel of scalar multiplication.
-/

noncomputable section

open IsLocalizedModule LocalizedModule

namespace QtSelection.Algebra

variable {R : Type*} [CommRing R]

section Scalar

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (S : Submonoid R)

private theorem localizedMap_lsmul (f : M →ₗ[R] N) [IsLocalizedModule S f] (r : R) :
    IsLocalizedModule.map S f f (LinearMap.lsmul R M r) = LinearMap.lsmul R N r := by
  apply IsLocalizedModule.linearMap_ext S f f
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.lsmul_apply, map_smul]

/-- Regularity of scalar multiplication can be read on any model of the same localization. -/
theorem isSMulRegular_iff_localizedMap_lsmul (f : M →ₗ[R] N) [IsLocalizedModule S f] (r : R) :
    IsSMulRegular N r ↔
      Function.Injective (IsLocalizedModule.map S (mkLinearMap S M) (mkLinearMap S M)
        (LinearMap.lsmul R M r)) := by
  let e : LocalizedModule S M ≃ₗ[R] N := IsLocalizedModule.iso S f
  let a := IsLocalizedModule.map S (mkLinearMap S M) (mkLinearMap S M) (LinearMap.lsmul R M r)
  have h (x : LocalizedModule S M) : r • e x = e (a x) := by
    have hc := IsLocalizedModule.map_iso_commute S f f (LinearMap.lsmul R M r)
    rw [localizedMap_lsmul] at hc
    exact LinearMap.congr_fun hc x
  constructor
  · intro hr x y hxy
    apply e.injective
    apply hr
    change a x = a y at hxy
    change r • e x = r • e y
    rw [h x, h y, hxy]
  · intro ha x y hxy
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    apply congrArg e
    apply ha
    apply e.injective
    change e (a u) = e (a v)
    change r • e u = r • e v at hxy
    rwa [← h u, ← h v]

end Scalar

section FiniteFamily

variable {ι : Type*} {M N : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]

private abbrev localizedFamilyMap (T : Submonoid R) (g : ∀ i, M i →ₗ[R] N i) (i : ι) :=
  IsLocalizedModule.map T (mkLinearMap T (M i)) (mkLinearMap T (N i)) (g i)

private def familyKerLocalizationMap (T : Submonoid R) (g : ∀ i, M i →ₗ[R] N i) (i : ι) :
    LinearMap.ker (g i) →ₗ[R] LinearMap.ker (localizedFamilyMap T g i) :=
  LinearMap.toKerIsLocalized T (mkLinearMap T (M i)) (mkLinearMap T (N i)) (g i)

private instance familyKerLocalizationMap_isLocalized (T : Submonoid R)
    (g : ∀ i, M i →ₗ[R] N i) (i : ι) : IsLocalizedModule T (familyKerLocalizationMap T g i) :=
  LinearMap.toKerLocalized_isLocalizedModule (Localization T) T
    (mkLinearMap T (M i)) (mkLinearMap T (N i)) (g i)

/-- A finite family of maps with finite kernels becomes simultaneously
injective on one distinguished neighborhood of the localization. -/
theorem exists_common_injective_away_of_localized_injective [Fintype ι] (S : Submonoid R) (s₀ : S)
    (g : ∀ i, M i →ₗ[R] N i) [∀ i, Module.Finite R (LinearMap.ker (g i))]
    (h : ∀ i, Function.Injective (localizedFamilyMap S g i)) :
    ∃ s : S, (s₀ : R) ∣ (s : R) ∧ ∀ i, Function.Injective (localizedFamilyMap (Submonoid.powers (s : R)) g i) := by
  classical
  have hAnn (i : ι) : ∃ s : S, ∀ m : LinearMap.ker (g i), (s : R) • m = 0 := by
    let _ : Subsingleton (LinearMap.ker (localizedFamilyMap S g i)) := by
      rw [LinearMap.ker_eq_bot.mpr (h i)]
      infer_instance
    exact exists_common_annihilator_of_localized_subsingleton S (familyKerLocalizationMap S g i)
  choose d hd using hAnn
  let s : S := s₀ * ∏ i, d i
  let T := Submonoid.powers (s : R)
  let t : T := ⟨s, ⟨1, pow_one (s : R)⟩⟩
  refine ⟨s, ⟨(↑(∏ i, d i) : R), rfl⟩, fun i => ?_⟩
  change Function.Injective (localizedFamilyMap T g i)
  have hs (m : LinearMap.ker (g i)) : (s : R) • m = 0 := by
    have hi : d i ∣ s := dvd_trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
      ⟨s₀, by simp only [s, mul_comm]⟩
    obtain ⟨u, hu⟩ : (d i : R) ∣ (s : R) := map_dvd S.subtype hi
    rw [hu, mul_comm, mul_smul, hd i, smul_zero]
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro y hy
  let k : LinearMap.ker (localizedFamilyMap T g i) := ⟨y, hy⟩
  have hk : k = 0 := by
    obtain ⟨⟨m, b⟩, hb⟩ := IsLocalizedModule.mk'_surjective T (familyKerLocalizationMap T g i) k
    rw [← hb]
    exact (IsLocalizedModule.mk'_eq_zero' (familyKerLocalizationMap T g i) b).2 ⟨t, hs m⟩
  exact congrArg Subtype.val hk

end FiniteFamily

section Quotient

variable (S : Submonoid R) {L : Type*} [CommRing L] [Algebra R L] [IsLocalization S L]

/-- Regularity on the actual quotient of the localized ring is exactly
injectivity of the localized scalar map on the original quotient. -/
theorem isSMulRegular_localizedQuotient_iff (I : Ideal R) (r : R) :
    IsSMulRegular (L ⧸ I.map (algebraMap R L)) (algebraMap R L r) ↔
      Function.Injective (IsLocalizedModule.map S (mkLinearMap S (R ⧸ I)) (mkLinearMap S (R ⧸ I))
        (LinearMap.lsmul R (R ⧸ I) r)) := by
  rw [← Ideal.localized'_eq_map L S I]
  let f := (I : Submodule R R).toLocalizedQuotient' L S (Algebra.linearMap R L)
  have h := isSMulRegular_iff_localizedMap_lsmul S f r
  simpa only [IsSMulRegular, IsScalarTower.algebraMap_smul] using h

/-- A finite collection of scalar regularity conditions on quotients
holds on one distinguished neighborhood. -/
theorem exists_common_isSMulRegular_localizedQuotient_away [IsNoetherianRing R]
    (s₀ : S) {ι : Type*} [Fintype ι] (I : ι → Ideal R) (r : ι → R)
    (h : ∀ i, IsSMulRegular (L ⧸ (I i).map (algebraMap R L)) (algebraMap R L (r i))) :
    ∃ s : S, (s₀ : R) ∣ (s : R) ∧ ∀ i, IsSMulRegular
      (Localization.Away (s : R) ⧸ (I i).map (algebraMap R (Localization.Away (s : R))))
      (algebraMap R (Localization.Away (s : R)) (r i)) := by
  let g (i : ι) := LinearMap.lsmul R (R ⧸ I i) (r i)
  have hh (i : ι) : Function.Injective (localizedFamilyMap S g i) :=
    (isSMulRegular_localizedQuotient_iff S (I i) (r i)).1 (h i)
  obtain ⟨s, hDvd, hs⟩ := exists_common_injective_away_of_localized_injective S s₀ g hh
  exact ⟨s, hDvd, fun i => (isSMulRegular_localizedQuotient_iff (Submonoid.powers (s : R)) (I i) (r i)).2 (hs i)⟩

end Quotient

end QtSelection.Algebra
