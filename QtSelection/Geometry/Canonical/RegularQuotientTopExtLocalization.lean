import QtSelection.Geometry.Canonical.KoszulTopExtLocalization
import QtSelection.Geometry.Canonical.SchemeModuleStalkRegularExt

/-!
# Normalization of top regular quotient Ext under flat coefficient extension
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "qTop" => (n + 1)
set_option hygiene true

variable {R S B D : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra R S] [Algebra R B] [Algebra S D] [Module.Flat R S]
  {n : ℕ} (a : Fin (n + 1) → R)
  (hGenR : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R B))
  (hB : Function.Surjective (algebraMap R B)) (hRegR : IsWeaklyRegular R (List.ofFn a))
  (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = RingHom.ker (algebraMap S D))
  (hD : Function.Surjective (algebraMap S D))
  (hRegS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))

/-- Flat coefficient extension of top Ext between regular quotients
identified by the original quotient maps. -/
def regularQuotientTopExtFlatBaseChangeIso :
    (E).obj (ModuleCat.of R (Ext (ModuleCat.of R B) (ModuleCat.of R R) qTop)) ≅
      ModuleCat.of S (Ext (ModuleCat.of S D) (ModuleCat.of S S) qTop) :=
  (E).mapIso (extKoszulQuotientLinearEquiv a hGenR hB qTop).toModuleIso ≪≫
    Koszul.koszulExtFlatBaseChangeIso a hRegR hRegS qTop ≪≫
    (extKoszulQuotientLinearEquiv (algebraMap R S ∘ a) hGenS hD qTop).symm.toModuleIso

set_option maxRecDepth 2100 in
/-- In the regular quotient comparison the normalized Koszul Ext class
goes to the normalized class with the extended coefficient. -/
theorem regularQuotientTopExtFlatBaseChangeIso_hom_tmul_class (r : R) :
    (regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S]
          (extKoszulQuotientLinearEquiv a hGenR hB qTop).symm (Koszul.topKoszulExtClass a hRegR r)) =
      (extKoszulQuotientLinearEquiv (algebraMap R S ∘ a) hGenS hD qTop).symm
        (Koszul.topKoszulExtClass (algebraMap R S ∘ a) hRegS (algebraMap R S r)) := by
  let eR := extKoszulQuotientLinearEquiv a hGenR hB qTop
  let eS := extKoszulQuotientLinearEquiv (algebraMap R S ∘ a) hGenS hD qTop
  let c := Koszul.topKoszulExtClass a hRegR r
  change eS.symm ((Koszul.koszulExtFlatBaseChangeIso a hRegR hRegS qTop).hom
    ((1 : S) ⊗ₜ[R, algebraMap R S] eR (eR.symm c))) = _
  rw [eR.apply_symm_apply]
  exact congrArg eS.symm (Koszul.topKoszulExtClass_baseChange a hRegR hRegS r)

variable [Algebra R D] [Algebra B D] [IsScalarTower R S D] [IsScalarTower R B D]

/-- The actual dual conormal functional, evaluated on the volume of the
normalized equations, is carried to the same value after coefficient extension. -/
theorem extRegularQuotientTopEquiv_baseChange_eval
    (ξ : Ext (ModuleCat.of R B) (ModuleCat.of R R) qTop) :
    extRegularQuotientTopEquiv (algebraMap R S ∘ a) hGenS hD hRegS
        ((regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS).hom
          ((1 : S) ⊗ₜ[R, algebraMap R S] ξ))
        (exteriorPower.ιMulti D qTop (regularQuotientConormalBasis (algebraMap R S ∘ a) hGenS hRegS)) =
      algebraMap B D (extRegularQuotientTopEquiv a hGenR hB hRegR ξ
        (exteriorPower.ιMulti B qTop (regularQuotientConormalBasis a hGenR hRegR))) := by
  let eR := extKoszulQuotientLinearEquiv a hGenR hB qTop
  let eS := extKoszulQuotientLinearEquiv (algebraMap R S ∘ a) hGenS hD qTop
  let vS := exteriorPower.ιMulti D qTop (regularQuotientConormalBasis (algebraMap R S ∘ a) hGenS hRegS)
  let lS := extRegularQuotientTopEquiv (algebraMap R S ∘ a) hGenS hD hRegS
  obtain ⟨r, hr⟩ := Koszul.topKoszulExtClass_surjective a hRegR (eR ξ)
  have hξ : eR.symm (Koszul.topKoszulExtClass a hRegR r) = ξ :=
    (congrArg eR.symm hr).trans (eR.symm_apply_apply ξ)
  have hImg := regularQuotientTopExtFlatBaseChangeIso_hom_tmul_class a hGenR hB hRegR hGenS hD hRegS r
  change (regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] (eR.symm (Koszul.topKoszulExtClass a hRegR r))) =
    eS.symm (Koszul.topKoszulExtClass (algebraMap R S ∘ a) hRegS (algebraMap R S r)) at hImg
  rw [hξ] at hImg
  have hR := extRegularQuotientTopEquiv_apply_topKoszulExtClass a hGenR hB hRegR r
  change extRegularQuotientTopEquiv a hGenR hB hRegR
      (eR.symm (Koszul.topKoszulExtClass a hRegR r)) _ = _ at hR
  rw [hξ] at hR
  have hS := extRegularQuotientTopEquiv_apply_topKoszulExtClass (algebraMap R S ∘ a) hGenS hD hRegS
    (algebraMap R S r)
  have hTower : algebraMap S D (algebraMap R S r) = algebraMap B D (algebraMap R B r) := by
    rw [← IsScalarTower.algebraMap_apply R S D, ← IsScalarTower.algebraMap_apply R B D]
  exact (congrArg (fun x ↦ lS x vS) hImg).trans
    (hS.trans (hTower.trans (congrArg (algebraMap B D) hR.symm)))

end QtSelection.Geometry.Canonical
