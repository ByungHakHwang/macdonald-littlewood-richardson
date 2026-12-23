import QtSelection.Geometry.Column.SplittingPairingTower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Multiplication pairings from the socle of a local algebra

Nilpotence of the maximal ideal makes the socle meet every nonzero principal
ideal. For a finite-dimensional local algebra, a functional injective on the
socle therefore gives a perfect pairing by multiplication.
-/

noncomputable section

namespace QtSelection.Geometry.Character

section Socle

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] [IsLocalRing A]

/-- The socle of a commutative local algebra, viewed over its coefficient ring. -/
def localAlgebraSocle : Submodule K A :=
  ((IsLocalRing.maximalIdeal A : Submodule A A).annihilator : Submodule A A).restrictScalars K

@[simp]
theorem mem_localAlgebraSocle {x : A} :
    x ∈ localAlgebraSocle K A ↔ ∀ t ∈ IsLocalRing.maximalIdeal A, t * x = 0 := by
  change x ∈ (IsLocalRing.maximalIdeal A : Submodule A A).annihilator ↔ _
  rw [Submodule.mem_annihilator]
  simp only [smul_eq_mul, mul_comm]

/-- Algebra automorphisms preserve the socle. -/
theorem algEquiv_apply_mem_localAlgebraSocle (e : A ≃ₐ[K] A) {x : A}
    (hx : x ∈ localAlgebraSocle K A) : e x ∈ localAlgebraSocle K A := by
  rw [mem_localAlgebraSocle] at hx ⊢
  intro t ht
  have he : e.symm t ∈ IsLocalRing.maximalIdeal A := by
    change ¬ IsUnit (e.symm t)
    intro ht'
    exact (IsLocalRing.mem_maximalIdeal t).mp ht (by simpa using ht'.map e.toRingHom)
  calc
    t * e x = e (e.symm t * x) := by rw [map_mul, e.apply_symm_apply]
    _ = 0 := by rw [hx _ he, map_zero]

/-- A unit in the socle forces the maximal ideal to vanish. -/
theorem maximalIdeal_eq_bot_of_isUnit_mem_localAlgebraSocle {z : A}
    (hz : z ∈ localAlgebraSocle K A) (hu : IsUnit z) : IsLocalRing.maximalIdeal A = ⊥ := by
  apply le_antisymm _ bot_le
  intro t ht
  have h : t * z = 0 * z := by simpa using (mem_localAlgebraSocle K A).mp hz t ht
  exact Ideal.mem_bot.mpr ((IsUnit.mul_left_inj hu).mp h)

/-- If the maximal ideal vanishes, the socle is the whole algebra. -/
theorem localAlgebraSocle_eq_top_of_maximalIdeal_eq_bot (h : IsLocalRing.maximalIdeal A = ⊥) :
    localAlgebraSocle K A = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  rw [mem_localAlgebraSocle, h]
  intro t ht
  rw [Ideal.mem_bot.mp ht, zero_mul]

/-- Every nonzero principal ideal of an Artinian local algebra meets its socle nontrivially. -/
theorem exists_mul_mem_localAlgebraSocle [IsArtinianRing A] {a : A} (ha : a ≠ 0) :
    ∃ b : A, b * a ∈ localAlgebraSocle K A ∧ b * a ≠ 0 := by
  let m := IsLocalRing.maximalIdeal A
  obtain ⟨n, hn⟩ : IsNilpotent m := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
  have witness (k : ℕ) (x : A) (hx : x ≠ 0) (hpow : ∀ y ∈ m ^ k, y * x = 0) :
      ∃ b : A, b * x ∈ localAlgebraSocle K A ∧ b * x ≠ 0 := by
    induction k generalizing x with
    | zero =>
      exact (hx (by simpa using hpow 1 (by simp))).elim
    | succ k ih =>
      by_cases hs : x ∈ localAlgebraSocle K A
      · exact ⟨1, by simpa using hs, by simpa using hx⟩
      · have hm : ¬ ∀ t ∈ m, t * x = 0 := (mem_localAlgebraSocle K A).not.mp hs
        push Not at hm
        obtain ⟨t, ht, htx⟩ := hm
        have hnext (y : A) (hy : y ∈ m ^ k) : y * (t * x) = 0 := by
          have hyt : y * t ∈ m ^ (k + 1) := by
            rw [pow_succ]
            exact Ideal.mul_mem_mul hy ht
          simpa only [mul_assoc] using hpow (y * t) hyt
        obtain ⟨b, hb, hb0⟩ := ih (t * x) htx hnext
        exact ⟨b * t, by simpa only [mul_assoc] using hb, by simpa only [mul_assoc] using hb0⟩
  apply witness n a ha
  intro y hy
  rw [hn] at hy
  have hy0 : y = 0 := Ideal.mem_bot.mp hy
  simp [hy0]

end Socle

section Pairing

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [IsLocalRing A]
  [FiniteDimensional K A]

/-- A functional injective on the socle induces a perfect multiplication pairing. -/
theorem splittingProductPairing_bijective_of_socle_injective (τ : A →ₗ[K] K)
    (hτ : Function.Injective (τ.comp (localAlgebraSocle K A).subtype)) :
    Function.Bijective (Column.splittingProductPairing τ) := by
  let _ : IsArtinianRing A := IsArtinianRing.of_finite K A
  have hinj : Function.Injective (Column.splittingProductPairing τ) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra hne
    obtain ⟨b, hb, hb0⟩ := exists_mul_mem_localAlgebraSocle K A hne
    have hab : τ (a * b) = 0 := LinearMap.congr_fun ha b
    have he : (τ.comp (localAlgebraSocle K A).subtype) ⟨b * a, hb⟩ =
        (τ.comp (localAlgebraSocle K A).subtype) 0 := by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_zero,
        map_zero, mul_comm] using hab
    exact hb0 (congrArg Subtype.val (hτ he))
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  change Module.finrank K A = Module.finrank K (Module.Dual K A)
  simp

/-- A functional nonzero on a one-dimensional socle induces a perfect multiplication pairing. -/
theorem splittingProductPairing_bijective_of_socle (τ : A →ₗ[K] K)
    (hdim : Module.finrank K (localAlgebraSocle K A) = 1)
    (hτ : ∃ z ∈ localAlgebraSocle K A, τ z ≠ 0) :
    Function.Bijective (Column.splittingProductPairing τ) := by
  obtain ⟨z, hz, hτz⟩ := hτ
  let v : localAlgebraSocle K A := ⟨z, hz⟩
  let φ := τ.comp (localAlgebraSocle K A).subtype
  have hvφ : φ v ≠ 0 := hτz
  have hv : v ≠ 0 := fun h ↦ hvφ (by rw [h, map_zero])
  apply splittingProductPairing_bijective_of_socle_injective τ
  change Function.Injective φ
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hv w
  have hcφ : c * φ v = 0 := by simpa only [map_smul, smul_eq_mul] using hw
  rw [(mul_eq_zero.mp hcφ).resolve_right hvφ, zero_smul]


/-- When the residue field is the coefficient field, a multiplication pairing is perfect
exactly when the socle is one-dimensional and the functional is nonzero there. -/
theorem splittingProductPairing_bijective_iff_socle (τ : A →ₗ[K] K)
    (hResidue : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ IsLocalRing.maximalIdeal A) :
    Function.Bijective (Column.splittingProductPairing τ) ↔
      Module.finrank K (localAlgebraSocle K A) = 1 ∧
        ∃ z ∈ localAlgebraSocle K A, τ z ≠ 0 := by
  constructor
  · intro hτ
    let φ := τ.comp (localAlgebraSocle K A).subtype
    have hInj : Function.Injective φ := by
      apply (injective_iff_map_eq_zero φ).mpr
      intro z hz
      change τ (z : A) = 0 at hz
      apply Subtype.ext
      change (z : A) = 0
      apply hτ.1
      apply LinearMap.ext
      intro a
      obtain ⟨c, hc⟩ := hResidue a
      have hAnn := (mem_localAlgebraSocle K A).mp z.property _ hc
      rw [sub_mul, sub_eq_zero] at hAnn
      calc
        Column.splittingProductPairing τ (z : A) a = τ (a * (z : A)) := by
          rw [Column.splittingProductPairing_apply, mul_comm]
        _ = τ (algebraMap K A c * (z : A)) := congrArg τ hAnn
        _ = Column.splittingProductPairing τ 0 a := by
          rw [← Algebra.smul_def, map_smul, hz, smul_zero,
            Column.splittingProductPairing_apply, zero_mul, map_zero]
    let : IsArtinianRing A := IsArtinianRing.of_finite K A
    obtain ⟨b, hb, hb0⟩ := exists_mul_mem_localAlgebraSocle K A (one_ne_zero : (1 : A) ≠ 0)
    let w : localAlgebraSocle K A := ⟨b * 1, hb⟩
    have hw : w ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
    have hφw : φ w ≠ 0 := fun h ↦ hw (hInj (h.trans (map_zero φ).symm))
    have hSurj : Function.Surjective φ := by
      intro c
      exact ⟨(c / φ w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφw]⟩
    refine ⟨?_, b * 1, hb, hφw⟩
    simpa using (LinearEquiv.ofBijective φ ⟨hInj, hSurj⟩).finrank_eq
  · exact fun ⟨hdim, hτ⟩ ↦ splittingProductPairing_bijective_of_socle τ hdim hτ

end Pairing

end QtSelection.Geometry.Character
