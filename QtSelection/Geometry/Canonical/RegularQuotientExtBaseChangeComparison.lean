import QtSelection.Geometry.Canonical.CochainLinearDualExtBaseChangeComparison
import QtSelection.Geometry.Canonical.KoszulQuotientLocalizationNormalization
import QtSelection.Geometry.Canonical.RegularQuotientTopExtLocalization

/-!
# Resolution comparison for flat base change of regular quotient Ext
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex RingTheory.Sequence
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

set_option hygiene false
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "I" => RingHom.ker (algebraMap R B)
local notation "J" => RingHom.ker (algebraMap S D)
set_option hygiene true

variable {R S B D : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra R S] [Algebra R B] [Algebra S D]

section Quotient

/-- The scalar extension of a surjective algebra map, identified with a
second quotient algebra through the equality of the extended kernels. -/
def surjectiveAlgebraQuotientExtendScalarsIso
    (hB : Function.Surjective (algebraMap R B)) (hD : Function.Surjective (algebraMap S D))
    (hKer : (I).map (algebraMap R S) = J) :
    (E).obj (ModuleCat.of R B) ≅ ModuleCat.of S D :=
  (E).mapIso (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R B) hB).symm.toLinearEquiv.toModuleIso ≪≫
    Koszul.extendScalarsQuotientIso (algebraMap R S) (I) ≪≫
    (Ideal.quotientEquivAlgOfEq S hKer).toLinearEquiv.toModuleIso ≪≫
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S D) hD).toLinearEquiv.toModuleIso

/-- The canonical comparison extends the scalar representative of a
generator of the quotient. -/
theorem surjectiveAlgebraQuotientExtendScalarsIso_hom_one_tmul
    (hB : Function.Surjective (algebraMap R B)) (hD : Function.Surjective (algebraMap S D))
    (hKer : (I).map (algebraMap R S) = J) (r : R) :
    (surjectiveAlgebraQuotientExtendScalarsIso hB hD hKer).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] (algebraMap R B r)) =
        algebraMap S D (algebraMap R S r) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R B) hB
  let e' := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S D) hD
  let q := Koszul.extendScalarsQuotientIso (algebraMap R S) (I)
  let t := Ideal.quotientEquivAlgOfEq S hKer
  change e' (t (q.hom ((1 : S) ⊗ₜ[R, algebraMap R S] e.symm (algebraMap R B r)))) = _
  have hr : e.symm (algebraMap R B r) = Ideal.Quotient.mk (I) r :=
    e.symm_apply_eq.mpr (Ideal.quotientKerAlgEquivOfSurjective_mk (f := Algebra.ofId R B) hB r).symm
  have hs : q.hom ((1 : S) ⊗ₜ[R, algebraMap R S] (Ideal.Quotient.mk (I) r)) =
      Ideal.Quotient.mk ((I).map (algebraMap R S)) (algebraMap R S r) := by
    simpa only [mul_one] using Koszul.extendScalarsQuotientIso_hom_app_tmul_mk
      (algebraMap R S) (I) (1 : S) r
  rw [hr, hs]
  exact (congrArg e' (Ideal.quotientEquivAlgOfEq_mk S hKer _)).trans
    (Ideal.quotientKerAlgEquivOfSurjective_mk (f := Algebra.ofId S D) hD _)

end Quotient

/-- Extending the kernel of the original equation ideal gives the kernel
of the extended equation ideal. -/
theorem regularQuotient_kernel_map {q : ℕ} (a : Fin q → R)
    (hGenR : Ideal.ofList (List.ofFn a) = I)
    (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = J) :
    (I).map (algebraMap R S) = J :=
  (congrArg (Ideal.map (algebraMap R S)) ((Koszul.koszulSpan_eq_ofList a).trans hGenR)).symm.trans
    ((Koszul.koszulEquationIdeal_map a).trans
      ((Koszul.koszulSpan_eq_ofList (algebraMap R S ∘ a)).trans hGenS))

variable [Module.Flat R S]
  {n : ℕ} (a : Fin (n + 1) → R)
  (hB : Function.Surjective (algebraMap R B)) (hRegR : IsWeaklyRegular R (List.ofFn a))
  (hD : Function.Surjective (algebraMap S D))
  (hRegS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))

local notation "qTop" => (n + 1)
local notation "IR" => Ideal.span (Set.range (Koszul.finEquations a))
local notation "IS" => Ideal.span (Set.range (Koszul.finEquations (algebraMap R S ∘ a)))
local notation "QR" => ModuleCat.of R (R ⧸ IR)
local notation "BR" => ModuleCat.of R B
local notation "FR" => (linearExtFunctor R (ModuleCat R) qTop).flip.obj (ModuleCat.of R R)
local notation "FS" => (linearExtFunctor S (ModuleCat S) qTop).flip.obj (ModuleCat.of S S)

/-- The quotient identification induced by the two Koszul resolutions
is the canonical identification through scalar extension of the kernel. -/
theorem surjectiveAlgebraQuotientExtendScalarsIso_eq_koszul
    (hGenR : Ideal.ofList (List.ofFn a) = I)
    (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = J)
    (hKer : (I).map (algebraMap R S) = J) :
    surjectiveAlgebraQuotientExtendScalarsIso hB hD hKer =
      (E).mapIso (koszulQuotientAlgEquiv a hGenR hB).symm.toLinearEquiv.toModuleIso ≪≫
        Koszul.koszulQuotientExtendScalarsIso a hRegR hRegS ≪≫
        (koszulQuotientAlgEquiv (algebraMap R S ∘ a) hGenS hD).toLinearEquiv.toModuleIso := by
  let e := koszulQuotientAlgEquiv a hGenR hB
  let eR := e.toLinearEquiv.toModuleIso
  let eS := (koszulQuotientAlgEquiv (algebraMap R S ∘ a) hGenS hD).toLinearEquiv.toModuleIso
  apply Iso.ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro b
  obtain ⟨r, hr⟩ := hB b
  change (surjectiveAlgebraQuotientExtendScalarsIso hB hD hKer).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] b) =
    (eS).hom ((Koszul.koszulQuotientExtendScalarsIso a hRegR hRegS).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] (eR).inv b))
  rw [← hr, surjectiveAlgebraQuotientExtendScalarsIso_hom_one_tmul]
  have hR : (eR).inv (algebraMap R B r) = Ideal.Quotient.mk (IR) r := by
    change e.symm (algebraMap R B r) = _
    apply e.symm_apply_eq.mpr
    rfl
  have hS : (eS).hom (Ideal.Quotient.mk (IS) (algebraMap R S r)) =
      algebraMap S D (algebraMap R S r) := rfl
  rw [hR, Koszul.koszulQuotientExtendScalarsIso_one_tmul_mk, hS]

local notation "PR" => Koszul.projectiveResolutionOfIsWeaklyRegular a hRegR
local notation "KR" => ProjectiveResolution.cochainComplex (PR)

local instance regularQuotientKoszulTermsFinite :
    ∀ i : ℤ, Module.Finite R ((KR).X i) := by
  let _ (j : ℕ) : Module.Finite R ((PR).complex.X j) :=
    (Koszul.projectiveResolutionOfIsWeaklyRegular_finite_free a hRegR j).1
  exact projectiveResolution_cochainComplex_finite (PR)

local instance regularQuotientKoszulTermsProjective :
    ∀ i : ℤ, Module.Projective R ((KR).X i) :=
  fun i ↦ ((KR).X i).projective_of_module_projective

private theorem extKoszulQuotientLinearEquiv_symm_toModuleIso {q : ℕ} (c : Fin q → S)
    (hGen : Ideal.ofList (List.ofFn c) = J) (hD : Function.Surjective (algebraMap S D)) (i : ℕ) :
    (extKoszulQuotientLinearEquiv c hGen hD i).symm.toModuleIso =
      ((linearExtFunctor S (ModuleCat.{u} S) i).flip.obj (ModuleCat.of S S)).mapIso
        (koszulQuotientAlgEquiv c hGen hD).toLinearEquiv.toModuleIso.symm.op := rfl

set_option maxHeartbeats 1400000 in
private theorem regularQuotientTopExtFlatBaseChangeIso_eq_koszulResolution
    (hGenR : Ideal.ofList (List.ofFn a) = I)
    (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = J)
    (hKer : (I).map (algebraMap R S) = J) :
    extDualFlatBaseChangeIso R S (KR) 0 (BR) qTop
        (projectiveResolutionHomologyZeroIso (PR) ≪≫
          (koszulQuotientAlgEquiv a hGenR hB).toLinearEquiv.toModuleIso) ≪≫
      (FS).mapIso (surjectiveAlgebraQuotientExtendScalarsIso hB hD hKer).symm.op =
    regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS := by
  let eR := (koszulQuotientAlgEquiv a hGenR hB).toLinearEquiv.toModuleIso
  let s := (koszulQuotientAlgEquiv (algebraMap R S ∘ a) hGenS hD).toLinearEquiv.toModuleIso
  let hQ := projectiveResolutionHomologyZeroIso (PR)
  let hR := hQ ≪≫ eR
  let kQ := extDualFlatBaseChangeIso R S (KR) 0 (QR) qTop hQ
  let kR := extDualFlatBaseChangeIso R S (KR) 0 (BR) qTop hR
  let q := Koszul.koszulQuotientExtendScalarsIso a hRegR hRegS
  let b := surjectiveAlgebraQuotientExtendScalarsIso hB hD hKer
  let ρ := (FR).mapIso (eR).op
  let τ := (FS).mapIso ((E).mapIso (eR)).op
  have h₀ : homologyMap (𝟙 (KR)) 0 ≫ hR.hom = hQ.hom ≫ (eR).hom := by
    rw [homologyMap_id, Category.id_comp]
    rfl
  have hNat : (E).map ρ.hom ≫ kQ.hom = kR.hom ≫ τ.hom :=
    extDualFlatBaseChangeIso_naturality R S (KR) (KR) 0 0 (QR) (BR) qTop hQ hR
      (𝟙 (KR)) (eR).hom h₀
  have hb : b = (E).mapIso (eR).symm ≪≫ q ≪≫ s :=
    surjectiveAlgebraQuotientExtendScalarsIso_eq_koszul a hB hRegR hD hRegS hGenR hGenS hKer
  have hF : (FS).mapIso b.symm.op = τ ≪≫ (FS).mapIso q.symm.op ≪≫ (FS).mapIso s.symm.op := by
    rw [hb]
    simp only [Iso.trans_symm, Iso.op_trans, ← Functor.mapIso_symm, Iso.symm_symm_eq,
      Functor.mapIso_trans, Iso.trans_assoc, τ]
  have h₁ : (extKoszulQuotientLinearEquiv a hGenR hB qTop).toModuleIso = ρ := rfl
  -- The type is not repeated: elaborating it for the composite tuple is slow.
  have h₂ := extKoszulQuotientLinearEquiv_symm_toModuleIso (algebraMap R S ∘ a) hGenS hD qTop
  have h₃ : Koszul.koszulExtFlatBaseChangeIso a hRegR hRegS qTop = kQ ≪≫ (FS).mapIso q.symm.op := by
    unfold Koszul.koszulExtFlatBaseChangeIso
    rfl
  rw [regularQuotientTopExtFlatBaseChangeIso, h₁, h₂, h₃, hF]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  exact ((reassoc_of% hNat) _).symm

/-- Flat base change of top Ext computed with any bounded-above resolution
of the quotient by finite projective modules agrees with its Koszul formula. -/
theorem regularQuotientTopExtFlatBaseChangeIso_eq
    (hGenR : Ideal.ofList (List.ofFn a) = I)
    (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = J)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ)
    [K.IsStrictlyLE d] [K.IsGE 0] [K.IsLE 0]
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    (hK : K.homology 0 ≅ BR) (hKer : (I).map (algebraMap R S) = J) :
    extDualFlatBaseChangeIso R S K d (BR) qTop hK ≪≫
      (FS).mapIso (surjectiveAlgebraQuotientExtendScalarsIso hB hD hKer).symm.op =
    regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS := by
  rw [extDualFlatBaseChangeIso_independent R S K (KR) d 0 (BR) qTop hK
    (projectiveResolutionHomologyZeroIso (PR) ≪≫
      (koszulQuotientAlgEquiv a hGenR hB).toLinearEquiv.toModuleIso)]
  exact regularQuotientTopExtFlatBaseChangeIso_eq_koszulResolution a hB hRegR hD hRegS hGenR hGenS hKer

end QtSelection.Geometry.Canonical
