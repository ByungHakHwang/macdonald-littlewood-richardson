import QtSelection.Geometry.AffineFamily.CoordinateChange.Infinitesimal
import QtSelection.Geometry.IdealTangent.MixedDerivation

/-!
# Mixed coordinate changes of affine families

Split the outer polynomial coefficients first, and then the inner ones
in both resulting polynomials. This identifies the mixed coordinate
change on a family with the corresponding map of its tangent ideal.
-/

noncomputable section

open MvPolynomial TrivSqZeroExt

namespace QtSelection.Geometry

open DualPolynomial

section Splitting

variable {σ R S : Type*} [CommRing R] [CommRing S]

private theorem splitDualCoefficients_map_dual (f : R →+* S)
    (p : MvPolynomial σ (DualNumber R)) :
    splitDualCoefficients (MvPolynomial.map (mapDualRingHom f) p) =
      mapDualRingHom (MvPolynomial.map f) (splitDualCoefficients p) := by
  have h : splitDualCoefficients.comp (MvPolynomial.map (σ := σ) (mapDualRingHom f)) =
      (mapDualRingHom (MvPolynomial.map f)).comp splitDualCoefficients := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, splitDualCoefficients_X,
        mapDualRingHom_apply, fst_inl, snd_inl, map_zero]
      rfl
  exact RingHom.congr_fun h p

private theorem splitDualCoefficients_extend_inl
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)
    (p : MvPolynomial σ (DualNumber R)) :
    splitDualCoefficients (PolynomialCoordinateChange.extend (inlHom R R) e p) =
      dualNumberCongr e.toRingEquiv (splitDualCoefficients p) := by
  let d := PolynomialCoordinateChange.extend (inlHom R R) e
  have h : splitDualCoefficients.comp d.toRingHom =
      (dualNumberCongr e.toRingEquiv).toRingHom.comp splitDualCoefficients := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hC (x : R) : e (C x) = C x := e.commutes x
      have hdC : d (C c) = C c := d.commutes c
      change splitDualCoefficients (d (C c)) = dualNumberCongr e.toRingEquiv (splitDualCoefficients (C c))
      rw [hdC, splitDualCoefficients_C]
      apply TrivSqZeroExt.ext
      · exact (hC c.fst).symm
      · exact (hC c.snd).symm
    · intro i
      change splitDualCoefficients (d (X i)) = dualNumberCongr e.toRingEquiv (splitDualCoefficients (X i))
      dsimp only [d]
      rw [PolynomialCoordinateChange.extend_X, splitDualCoefficients_map_inl, splitDualCoefficients_X]
      apply TrivSqZeroExt.ext
      · rfl
      · exact e.map_zero.symm
  exact RingHom.congr_fun h p

end Splitting

section Polynomial

variable (σ K : Type*) [CommRing K]

/-- Split outer coefficients first and then split the inner coefficients. -/
def doublePolynomialSplit :
    MvPolynomial σ (DualNumber (DualNumber K)) ≃+* DualNumber (DualNumber (MvPolynomial σ K)) :=
  (polynomialDualEquiv (σ := σ) (K := DualNumber K)).trans
    (dualNumberCongr (polynomialDualEquiv (σ := σ) (K := K)))

variable {σ K}

local notation "A" => MvPolynomial σ K
local notation "doubleSplit" => doublePolynomialSplit σ K
local notation "innerSplit" => polynomialDualEquiv (σ := σ) (K := K)
local notation "extendBase" => mapDualRingHom (inlHom K K)
local notation "outerInl" => inlHom (DualNumber K) (DualNumber K)

theorem doublePolynomialSplit_apply (p : MvPolynomial σ (DualNumber (DualNumber K))) :
    doubleSplit p = mapDualRingHom (innerSplit).toRingHom (splitDualCoefficients p) :=
  rfl

@[simp] theorem doublePolynomialSplit_C (c : DualNumber (DualNumber K)) :
    doubleSplit (C c) =
      components (components (C c.fst.fst) (C c.fst.snd))
        (components (C c.snd.fst) (C c.snd.snd)) := by
  rw [doublePolynomialSplit_apply, splitDualCoefficients_C]
  apply TrivSqZeroExt.ext
  · exact splitDualCoefficients_C c.fst
  · exact splitDualCoefficients_C c.snd

@[simp] theorem doublePolynomialSplit_X (i : σ) :
    doubleSplit (X i) = inl (inl (X i : A)) := by
  rw [doublePolynomialSplit_apply, splitDualCoefficients_X]
  apply TrivSqZeroExt.ext
  · exact splitDualCoefficients_X i
  · exact map_zero (innerSplit).toRingHom

/-- After splitting, embedding the original outer dual numbers extends each
outer coefficient by the inner constant inclusion. -/
theorem doublePolynomialSplit_comp_map_extendBase :
    (doubleSplit).toRingHom.comp (MvPolynomial.map extendBase) =
      (mapDualRingHom (inlHom A A)).comp (innerSplit).toRingHom := by
  apply RingHom.ext
  intro p
  change mapDualRingHom (innerSplit).toRingHom
    (splitDualCoefficients (MvPolynomial.map extendBase p)) =
      mapDualRingHom (inlHom A A) (splitDualCoefficients p)
  rw [splitDualCoefficients_map_dual]
  apply TrivSqZeroExt.ext
  · exact splitDualCoefficients_map_inl _
  · exact splitDualCoefficients_map_inl _

/-- The extended infinitesimal coordinate change applies the given derivation
automorphism to both outer coefficients after splitting. -/
theorem doublePolynomialSplit_comp_extend_derivation (D : Derivation K A A) :
    (doubleSplit).toRingHom.comp
        (PolynomialCoordinateChange.extend (R := DualNumber (DualNumber K)) outerInl
          (derivationPolynomialAutomorphism D)).toRingHom =
      (dualNumberCongr (derivationAutomorphism D).toRingEquiv).toRingHom.comp (doubleSplit).toRingHom := by
  apply RingHom.ext
  intro p
  change mapDualRingHom (innerSplit).toRingHom
    (splitDualCoefficients (PolynomialCoordinateChange.extend
      (R := DualNumber (DualNumber K)) outerInl (derivationPolynomialAutomorphism D) p)) =
      dualNumberCongr (derivationAutomorphism D).toRingEquiv
        (mapDualRingHom (innerSplit).toRingHom (splitDualCoefficients p))
  rw [splitDualCoefficients_extend_inl]
  apply TrivSqZeroExt.ext
  · exact split_derivationPolynomialAutomorphism D _
  · exact split_derivationPolynomialAutomorphism D _

end Polynomial

namespace AffineFamily

variable {σ K : Type*} [Field K] {n : ℕ}

local notation "A" => MvPolynomial σ K
local notation "innerSplit" => polynomialDualAlgEquiv (σ := σ) (R := K)
local notation "doubleSplit" => doublePolynomialSplit σ K
local notation "extendBase" => mapDualRingHom (inlHom K K)
local notation "outerInl" => inlHom (DualNumber K) (DualNumber K)
local notation "outerResidue" => AlgHom.toRingHom (fstHom K (DualNumber K) (DualNumber K))
local notation "innerResidue" => AlgHom.toRingHom (fstHom K K K)

/-- View the tangent family over two dual-number parameters and apply the
inner derivation coordinate change. -/
def mixedDerivationFamily (F : AffineFamily σ K n)
    (D : Derivation K A A) (φ : F.ideal →ₗ[A] A ⧸ F.ideal) :
    AffineFamily σ (DualNumber (DualNumber K)) n :=
  ((F.tangentEquiv.symm φ).val.baseChange extendBase).coordinateChange
    (PolynomialCoordinateChange.extend (R := DualNumber (DualNumber K)) outerInl
      (derivationPolynomialAutomorphism D))

/-- The mixed family ideal in split polynomial coordinates is exactly the
image of the original tangent ideal under the mixed derivation. -/
theorem mixedDerivationFamily_map_ideal (F : AffineFamily σ K n)
    (D : Derivation K A A) (φ : F.ideal →ₗ[A] A ⧸ F.ideal) :
    (F.mixedDerivationFamily D φ).ideal.map (doubleSplit).toRingHom =
      (idealOfHom F.ideal φ).map (mixedDerivationMap D) := by
  rw [mixedDerivationFamily, coordinateChange_ideal, Ideal.map_map,
    doublePolynomialSplit_comp_extend_derivation, baseChange_ideal,
    Ideal.map_map, RingHom.comp_assoc, doublePolynomialSplit_comp_map_extendBase,
    ← RingHom.comp_assoc, ← Ideal.map_map]
  change ((F.tangentEquiv.symm φ).val.ideal.map (innerSplit).toRingHom).map
    (mixedDerivationMap D) = _
  rw [tangentEquiv_symm_splitIdeal]

/-- Two lifts for the original tangent map yield the mixed witness in the
split ideal of the transformed family. -/
theorem mixedDerivationFamily_splitWitness_mem (F : AffineFamily σ K n)
    (D : Derivation K A A) (φ : F.ideal →ₗ[A] A ⧸ F.ideal) (b : F.ideal)
    (hDb : D b ∈ F.ideal) (c c' : A) (hc : Ideal.Quotient.mk F.ideal c = -φ b)
    (hc' : Ideal.Quotient.mk F.ideal c' = -φ ⟨D b, hDb⟩) :
    (⟨inl (b : A), ⟨c, D c - c'⟩⟩ : DualNumber (DualNumber A)) ∈
      (F.mixedDerivationFamily D φ).ideal.map (doubleSplit).toRingHom := by
  rw [mixedDerivationFamily_map_ideal]
  exact mixedDerivationWitness_mem D (idealOfHom F.ideal φ)
    ((mem_idealOfHom_iff φ _).mpr ⟨b.prop, hc⟩)
    ((mem_idealOfHom_iff φ _).mpr ⟨hDb, hc'⟩)

private theorem coordinateChange_derivation_eq_of_stable (F : AffineFamily σ K n)
    (D : Derivation K A A) (hD : ∀ ⦃a⦄, a ∈ F.ideal → D a ∈ F.ideal)
    (G : F.TangentFibre) :
    G.val.coordinateChange (derivationPolynomialAutomorphism D) = G.val := by
  have hzero : derivationIdealHom D F.ideal = 0 := by
    apply LinearMap.ext
    intro a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hD a.prop)
  have h := F.tangentEquiv_symm_sub_derivationIdealHom D (F.tangentEquiv G)
  rw [hzero, sub_zero, Equiv.symm_apply_apply] at h
  exact h.symm

/-- When the derivation stabilizes the special-fibre ideal, the mixed family
reduces in the outer parameter to the constant family over the inner dual numbers. -/
theorem mixedDerivationFamily_outerResidue (F : AffineFamily σ K n)
    (D : Derivation K A A) (hD : ∀ ⦃a⦄, a ∈ F.ideal → D a ∈ F.ideal)
    (φ : F.ideal →ₗ[A] A ⧸ F.ideal) :
    (F.mixedDerivationFamily D φ).baseChange outerResidue = F.baseChange (inlHom K K) := by
  let G := F.tangentEquiv.symm φ
  have hInl : (outerResidue).comp outerInl = RingHom.id (DualNumber K) := RingHom.ext fun _ ↦ rfl
  have hBase : (outerResidue).comp extendBase = (inlHom K K).comp innerResidue :=
    RingHom.ext fun _ ↦ rfl
  change ((G.val.baseChange extendBase).coordinateChange
    (PolynomialCoordinateChange.extend (R := DualNumber (DualNumber K)) outerInl
      (derivationPolynomialAutomorphism D))).baseChange
      outerResidue = F.baseChange (inlHom K K)
  rw [coordinateChange_baseChange, hInl, PolynomialCoordinateChange.extend_id, baseChange_comp,
    hBase, ← baseChange_comp, G.prop]
  let Fε : F.TangentFibre := ⟨F.baseChange (inlHom K K), by
    rw [baseChange_comp, show (innerResidue).comp (inlHom K K) = RingHom.id K from
      RingHom.ext fun _ ↦ rfl, baseChange_id]⟩
  exact coordinateChange_derivation_eq_of_stable F D hD Fε

end AffineFamily

end QtSelection.Geometry
