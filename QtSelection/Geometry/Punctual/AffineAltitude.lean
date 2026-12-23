module

public import QtSelection.Geometry.Punctual.AffineMaximalHeight
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# The altitude formula for affine domains

Normalize the prime quotient and lift its polynomial parameters to the domain.
After inverting nonzero elements of the polynomial subring, the prime becomes
maximal, its height stays the same, and the transcendence degrees add.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Punctual

universe u

open scoped nonZeroDivisors TensorProduct

/-- A prime whose quotient is integral over the base becomes maximal upon
inverting all nonzero elements of that base. -/
private theorem isMaximal_map_of_integral_quotient
    (C A : Type u) [CommRing C] [IsDomain C] [CommRing A] [Algebra C A]
    (p : Ideal A) [p.IsPrime] [Algebra.IsIntegral C (A ⧸ p)]
    (hDisjoint : Disjoint (Algebra.algebraMapSubmonoid A C⁰ : Set A) p) :
    (p.map (algebraMap A (Localization (Algebra.algebraMapSubmonoid A C⁰)))).IsMaximal := by
  let F := FractionRing C
  let M := Algebra.algebraMapSubmonoid A C⁰
  let T := Localization M
  let q := p.map (algebraMap A T)
  let Q := T ⧸ q
  let : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M T p inferInstance hDisjoint
  let : IsScalarTower C F Q := IsScalarTower.to₁₂₄ C F T Q
  let f : (A ⧸ p) →ₐ[C] Q :=
    Ideal.quotientMapₐ q (IsScalarTower.toAlgHom C A T) Ideal.le_comap_map
  have hIntegralA (a : A) : IsIntegral F (Ideal.Quotient.mk q (algebraMap A T a)) := by
    have h := (Algebra.IsIntegral.isIntegral (R := C) (Ideal.Quotient.mk p a)).map f
    exact h.tower_top (A := F)
  let : Algebra.IsIntegral F Q := ⟨fun x ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    obtain ⟨c, hc, hcs⟩ := s.property
    have hcF : algebraMap C F c ≠ 0 :=
      fun h ↦ nonZeroDivisors.ne_zero hc ((IsFractionRing.injective C F) (h.trans (map_zero _).symm))
    have hMap : algebraMap F Q (algebraMap C F c) =
        Ideal.Quotient.mk q (algebraMap A T s) := by
      rw [← IsScalarTower.algebraMap_apply C F Q, IsScalarTower.algebraMap_apply C A Q,
        IsScalarTower.algebraMap_apply A T Q, hcs]
      rfl
    apply IsIntegral.of_mul_unit (r := (algebraMap C F c)⁻¹)
        (y := algebraMap F Q (algebraMap C F c))
    · rw [← map_mul, inv_mul_cancel₀ hcF, map_one]
    · rw [hMap, ← map_mul, IsLocalization.mk'_spec]
      exact hIntegralA a⟩
  exact Ideal.Quotient.maximal_of_isField q (isField_of_isIntegral_of_isField' (R := F) (S := Q)
    (Field.toIsField F))

/-- The sum of the height of a prime ideal of a finite type domain over a
field and the dimension of its quotient is the dimension of the domain. -/
theorem height_add_ringKrullDim_quotient_of_finiteType (K A : Type u) [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] (p : Ideal A) [p.IsPrime] :
    (p.height : WithBot ℕ∞) + ringKrullDim (A ⧸ p) = ringKrullDim A := by
  obtain ⟨n, f, hInjective, hIntegral⟩ := exists_integral_inj_algHom_of_fg K (A ⧸ p)
  let C := MvPolynomial (Fin n) K
  have hLift (i : Fin n) : ∃ a : A, Ideal.Quotient.mkₐ K p a = f (MvPolynomial.X i) :=
    Ideal.Quotient.mkₐ_surjective K p _
  choose v hv using hLift
  let g : C →ₐ[K] A := MvPolynomial.aeval v
  have hComp : (Ideal.Quotient.mkₐ K p).comp g = f := by
    ext i
    simpa [g] using hv i
  let : Algebra C A := g.toRingHom.toAlgebra
  let : IsScalarTower K C A := IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have hEq (x : C) : algebraMap C (A ⧸ p) x = f x := AlgHom.congr_fun hComp x
  let : FaithfulSMul C (A ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective C (A ⧸ p)).mpr fun x y h ↦
      hInjective ((hEq x).symm.trans (h.trans (hEq y)))
  let : Algebra.IsIntegral C (A ⧸ p) := by
    have hMap : algebraMap C (A ⧸ p) = f.toRingHom := RingHom.ext hEq
    rw [← algebraMap_isIntegral_iff, hMap]
    exact hIntegral
  let F := FractionRing C
  let M := Algebra.algebraMapSubmonoid A C⁰
  let T := Localization M
  have hDisjoint : Disjoint (M : Set A) p := by
    rw [Set.disjoint_left]
    rintro a ⟨c, hc, rfl⟩ ha
    apply nonZeroDivisors.ne_zero hc
    apply hInjective
    rw [← hEq, map_zero, IsScalarTower.algebraMap_apply C A (A ⧸ p)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hM : M ≤ A⁰ := fun a ha ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦ Set.disjoint_left.mp hDisjoint ha (h ▸ p.zero_mem)
  let : IsDomain T := IsLocalization.isDomain_localization hM
  let : FaithfulSMul A T :=
    (faithfulSMul_iff_algebraMap_injective A T).mpr (IsLocalization.injective T hM)
  let : IsScalarTower K C T := IsScalarTower.to₁₂₄ K C A T
  let : IsScalarTower K F T := IsScalarTower.to₁₃₄ K C F T
  let : Algebra.FiniteType C A := Algebra.FiniteType.of_restrictScalars_finiteType K C A
  let : Algebra.FiniteType F T :=
    Algebra.FiniteType.equiv (by infer_instance : Algebra.FiniteType F (F ⊗[C] A))
      (Localization.tensorRightAlgEquiv C⁰ A)
  let q := p.map (algebraMap A T)
  let : q.IsMaximal := isMaximal_map_of_integral_quotient C A p hDisjoint
  have hHeight : (p.height : WithBot ℕ∞) = ringKrullDim T := by
    rw [← IsLocalization.height_map_of_disjoint (S := T) M p hDisjoint]
    exact height_maximal_eq_ringKrullDim_of_finiteType F T q
  have hTrdeg : Algebra.trdeg F T + Algebra.trdeg K (A ⧸ p) = Algebra.trdeg K A := by
    let : Algebra.IsAlgebraic A T := IsLocalization.isAlgebraic T M
    have hA : Algebra.trdeg K T = Algebra.trdeg K A := by
      simpa only [trdeg_eq_zero, add_zero] using (trdeg_add_eq K A (A := T)).symm
    have hQuot : Algebra.trdeg K (A ⧸ p) = Algebra.trdeg K C := by
      simpa only [trdeg_eq_zero, add_zero] using (trdeg_add_eq K C (A := A ⧸ p)).symm
    rw [add_comm, hQuot, ← trdeg_eq_of_isFractionRing K C F,
      trdeg_add_eq K F (A := T), hA]
  obtain ⟨d, hd, hd'⟩ := exists_ringKrullDim_eq_and_trdeg_eq_nat K A
  obtain ⟨e, he, he'⟩ := exists_ringKrullDim_eq_and_trdeg_eq_nat K (A ⧸ p)
  obtain ⟨m, hm, hm'⟩ := exists_ringKrullDim_eq_and_trdeg_eq_nat F T
  rw [hd', he', hm'] at hTrdeg
  have hNat : m + e = d := by exact_mod_cast hTrdeg
  rw [hHeight, hm, he, hd, ← hNat, Nat.cast_add]

/-- A dimension bound on an affine quotient gives a lower bound on the height
of its defining ideal. -/
theorem nat_le_height_of_ringKrullDim_quotient_le (K A : Type u) [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] (I : Ideal A) (r s : ℕ)
    (hA : ((r + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A)
    (hI : ringKrullDim (A ⧸ I) ≤ s) : (r : ℕ∞) ≤ I.height := by
  rw [I.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun p hp ↦ ?_
  let : p.IsPrime := hp.isPrime
  have hQuot : ringKrullDim (A ⧸ p) ≤ s :=
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hp.le)
      (Ideal.Quotient.factor_surjective hp.le)).trans hI
  have h := hA.trans ((height_add_ringKrullDim_quotient_of_finiteType K A p).symm.le.trans
    (add_le_add_right hQuot (p.height : WithBot ℕ∞)))
  rw [Nat.cast_add] at h
  have h' : (r : ℕ∞) + s ≤ p.height + s := by exact_mod_cast h
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top s)).mp h'

end QtSelection.Geometry.Punctual
