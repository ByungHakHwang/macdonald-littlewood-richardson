import QtSelection.Algebra.DualPolynomial
import QtSelection.Geometry.IdealTangent.InfinitesimalAction

/-!
# Derivation transport over two infinitesimal parameters

The extension of an ideal and its quotient to the first dual-number ring
have coefficientwise coordinates. Transporting an outer tangent by the
inner derivation automorphism adds the commutator in the mixed coefficient.
-/

noncomputable section

open TrivSqZeroExt

namespace QtSelection.Geometry

open DualPolynomial

variable {A : Type*} [CommRing A]

/-- The ideal extended to the dual numbers. -/
abbrev dualBaseIdeal (I : Ideal A) : Ideal (DualNumber A) :=
  I.map (algebraMap A (DualNumber A))

/-- Both coefficients of an element of the extended ideal lie in the ideal. -/
def dualBaseIdealPairEquiv (I : Ideal A) : dualBaseIdeal I ≃ I × I where
  toFun z :=
    let h := (mem_dualBaseChange_iff I z.val).mp z.prop
    (⟨z.val.fst, h.1⟩, ⟨z.val.snd, h.2⟩)
  invFun v := ⟨⟨v.1.val, v.2.val⟩, (mem_dualBaseChange_iff I _).mpr ⟨v.1.prop, v.2.prop⟩⟩
  left_inv _ := Subtype.ext (TrivSqZeroExt.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private theorem dualBaseIdealPair_add (I : Ideal A) (v w : dualBaseIdeal I) :
    dualBaseIdealPairEquiv I (v + w) =
      ((dualBaseIdealPairEquiv I v).1 + (dualBaseIdealPairEquiv I w).1,
        (dualBaseIdealPairEquiv I v).2 + (dualBaseIdealPairEquiv I w).2) := by
  exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private theorem dualBaseIdealPair_smul (I : Ideal A) (z : DualNumber A)
    (v : dualBaseIdeal I) :
    dualBaseIdealPairEquiv I (z • v) =
      (z.fst • (dualBaseIdealPairEquiv I v).1,
        z.fst • (dualBaseIdealPairEquiv I v).2 + z.snd • (dualBaseIdealPairEquiv I v).1) := by
  exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private abbrev dualQuotientMap (I : Ideal A) : DualNumber A →+* DualNumber (A ⧸ I) :=
  mapDualRingHom (Ideal.Quotient.mk I)

private theorem dualQuotientMap_surjective (I : Ideal A) :
    Function.Surjective (dualQuotientMap I) := by
  intro w
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective w.fst
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective w.snd
  exact ⟨⟨a, b⟩, TrivSqZeroExt.ext ha hb⟩

private theorem dualBaseIdeal_eq_ker_dualQuotientMap (I : Ideal A) :
    dualBaseIdeal I = RingHom.ker (dualQuotientMap I) := by
  ext z
  rw [mem_dualBaseChange_iff, RingHom.mem_ker]
  constructor
  · rintro ⟨ha, hb⟩
    exact TrivSqZeroExt.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  · intro hz
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp (congrArg TrivSqZeroExt.fst hz),
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg TrivSqZeroExt.snd hz)⟩

/-- Quotienting the extended ideal reduces the two coefficients individually. -/
def dualBaseQuotientEquiv (I : Ideal A) :
    (DualNumber A ⧸ dualBaseIdeal I) ≃+* DualNumber (A ⧸ I) :=
  (Ideal.quotEquivOfEq (dualBaseIdeal_eq_ker_dualQuotientMap I)).trans
    (RingHom.quotientKerEquivOfSurjective (dualQuotientMap_surjective I))

@[simp] theorem dualBaseQuotientEquiv_mk (I : Ideal A) (z : DualNumber A) :
    dualBaseQuotientEquiv I (Ideal.Quotient.mk (dualBaseIdeal I) z) =
      (⟨Ideal.Quotient.mk I z.fst, Ideal.Quotient.mk I z.snd⟩ : DualNumber (A ⧸ I)) := by
  rw [dualBaseQuotientEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

private theorem dualBaseQuotientEquiv_smul (I : Ideal A) (z : DualNumber A)
    (w : DualNumber A ⧸ dualBaseIdeal I) :
    dualBaseQuotientEquiv I (z • w) =
      dualQuotientMap I z * dualBaseQuotientEquiv I w := by
  change dualBaseQuotientEquiv I (Ideal.Quotient.mk (dualBaseIdeal I) z * w) = _
  rw [map_mul, dualBaseQuotientEquiv_mk]
  rfl

private def dualBaseTangentCoordinates (I : Ideal A)
    (φ : I →ₗ[A] A ⧸ I) (v : dualBaseIdeal I) : DualNumber (A ⧸ I) :=
  ⟨φ (dualBaseIdealPairEquiv I v).1, φ (dualBaseIdealPairEquiv I v).2⟩

/-- Extend a tangent map by applying it to both coefficients. -/
def dualBaseExtendTangent (I : Ideal A) (φ : I →ₗ[A] A ⧸ I) :
    dualBaseIdeal I →ₗ[DualNumber A] (DualNumber A ⧸ dualBaseIdeal I) where
  toFun v := (dualBaseQuotientEquiv I).symm (dualBaseTangentCoordinates I φ v)
  map_add' v w := by
    apply (dualBaseQuotientEquiv I).injective
    rw [RingEquiv.apply_symm_apply, map_add, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp only [dualBaseTangentCoordinates, dualBaseIdealPair_add, map_add]
    exact TrivSqZeroExt.ext rfl rfl
  map_smul' z v := by
    apply (dualBaseQuotientEquiv I).injective
    rw [RingHom.id_apply, RingEquiv.apply_symm_apply,
      dualBaseQuotientEquiv_smul, RingEquiv.apply_symm_apply]
    simp only [dualBaseTangentCoordinates, dualBaseIdealPair_smul, map_add, map_smul]
    exact TrivSqZeroExt.ext rfl rfl

@[simp] theorem dualBaseQuotientEquiv_dualBaseExtendTangent (I : Ideal A)
    (φ : I →ₗ[A] A ⧸ I) (v : dualBaseIdeal I) :
    dualBaseQuotientEquiv I (dualBaseExtendTangent I φ v) =
      ⟨φ (dualBaseIdealPairEquiv I v).1, φ (dualBaseIdealPairEquiv I v).2⟩ :=
  (dualBaseQuotientEquiv I).apply_symm_apply _

section Witness

variable {K : Type*} [CommRing K] [Algebra K A]

/-- Introduce an inner infinitesimal, then apply the derivation automorphism to both
outer coefficients. -/
def mixedDerivationMap (D : Derivation K A A) : DualNumber A →+* DualNumber (DualNumber A) :=
  (dualNumberCongr (derivationAutomorphism D).toRingEquiv).toRingHom.comp
    (mapDualRingHom (inlHom A A))

@[simp] theorem mixedDerivationMap_mk (D : Derivation K A A) (b c : A) :
    mixedDerivationMap D (⟨b, c⟩ : DualNumber A) =
      (⟨⟨b, D b⟩, ⟨c, D c⟩⟩ : DualNumber (DualNumber A)) := by
  change (⟨derivationAutomorphism D (inl b), derivationAutomorphism D (inl c)⟩ :
    DualNumber (DualNumber A)) = _
  apply TrivSqZeroExt.ext
  · change derivationAutomorphism D (inl b) = components b (D b)
    apply TrivSqZeroExt.ext
    · rfl
    · change 0 + D b = D b
      rw [zero_add]
  · change derivationAutomorphism D (inl c) = components c (D c)
    apply TrivSqZeroExt.ext
    · rfl
    · change 0 + D c = D c
      rw [zero_add]

/-- Subtracting the inner infinitesimal times the lift of the derivative cancels the
inner term in the outer constant coefficient, leaving the indicated mixed term. -/
theorem mixedDerivationMap_sub_eps_mul (D : Derivation K A A) (b c c' : A) :
    mixedDerivationMap D (⟨b, c⟩ : DualNumber A) -
      (inl (DualNumber.eps : DualNumber A) : DualNumber (DualNumber A)) *
        mixedDerivationMap D (⟨D b, c'⟩ : DualNumber A) =
      (⟨inl b, ⟨c, D c - c'⟩⟩ : DualNumber (DualNumber A)) := by
  rw [mixedDerivationMap_mk, mixedDerivationMap_mk]
  apply TrivSqZeroExt.ext
  · change components b (D b) -
      (DualNumber.eps : DualNumber A) * components (D b) (D (D b)) = inl b
    apply TrivSqZeroExt.ext
    · change b - 0 * D b = b
      simp
    · change D b - (0 * D (D b) + 1 * D b) = 0
      simp
  · change components c (D c) -
      ((DualNumber.eps : DualNumber A) * components c' (D c') +
        (0 : DualNumber A) * components (D b) (D (D b))) = components c (D c - c')
    rw [zero_mul, add_zero]
    apply TrivSqZeroExt.ext
    · change c - 0 * c' = c
      simp
    · change D c - (0 * D c' + 1 * c') = D c - c'
      simp

/-- Two original outer lifts produce the mixed commutator witness in the transported ideal. -/
theorem mixedDerivationWitness_mem (D : Derivation K A A) (L : Ideal (DualNumber A))
    {b c c' : A} (h : (⟨b, c⟩ : DualNumber A) ∈ L) (h' : (⟨D b, c'⟩ : DualNumber A) ∈ L) :
    (⟨inl b, ⟨c, D c - c'⟩⟩ : DualNumber (DualNumber A)) ∈ L.map (mixedDerivationMap D) := by
  rw [← mixedDerivationMap_sub_eps_mul D b c c']
  exact (L.map (mixedDerivationMap D)).sub_mem
    (Ideal.mem_map_of_mem _ h)
    ((L.map (mixedDerivationMap D)).mul_mem_left _ (Ideal.mem_map_of_mem _ h'))

/-- With the signed ideal-to-quotient convention, the mixed witness coefficient
reduces to the negative commutator. -/
theorem mixedDerivationWitness_quotientCoefficient (D : Derivation K A A) (I : Ideal A)
    (hD : ∀ ⦃a⦄, a ∈ I → D a ∈ I) (φ : I →ₗ[A] A ⧸ I) (b : I)
    (c c' : A) (hc : Ideal.Quotient.mk I c = -φ b)
    (hc' : Ideal.Quotient.mk I c' = -φ ⟨D b, hD b.prop⟩) :
    Ideal.Quotient.mk I (D c - c') = -derivationCommutator D I hD φ b := by
  rw [map_sub, ← quotientDerivation_mk D I hD c, hc, hc', map_neg,
    derivationCommutator_apply, neg_sub]
  abel

end Witness

end QtSelection.Geometry
