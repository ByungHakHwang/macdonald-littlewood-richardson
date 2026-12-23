import QtSelection.Geometry.Canonical.RegularQuotientTopExtLocalization

/-!
# Top Ext of finite free quotient modules under flat coefficient extension
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

section Coordinates

variable {R B U ι : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup U] [Module R U] [Module B U] [IsScalarTower R B U] [Fintype ι]
  {n : ℕ} (a : Fin (n + 1) → R)
  (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R B))
  (hB : Function.Surjective (algebraMap R B)) (hReg : IsWeaklyRegular R (List.ofFn a))
  (b : Module.Basis ι B U)

/-- The top Ext dual evaluates on a free basis vector by restricting the
class along the corresponding quotient span. -/
theorem extFiniteFreeRegularQuotientTopEquiv_apply_basis
    (ξ : Ext (ModuleCat.of R U) (ModuleCat.of R R) (n + 1)) (i : ι) :
    extFiniteFreeRegularQuotientTopEquiv a hGen hB hReg b ξ (b i) =
      extRegularQuotientTopEquiv a hGen hB hReg
        (extOfFiniteFreeAlgebraLinearEquiv b (ModuleCat.of R R) (n + 1) ξ i) := by
  let W := Module.Dual B (⋀[B]^(n + 1) (B ⊗[R] RingHom.ker (algebraMap R B)))
  let e := extRegularQuotientTopEquiv a hGen hB hReg
  let c := extOfFiniteFreeAlgebraLinearEquiv b (ModuleCat.of R R) (n + 1)
  change (b.constr B : (ι → W) ≃ₗ[B] U →ₗ[B] W) (fun j ↦ e (c ξ j)) (b i) = _
  exact Module.Basis.constr_basis b B (fun j ↦ e (c ξ j)) i

end Coordinates

section Flat

variable {R S B D U V ι : Type u}
  [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra R S] [Algebra R B] [Algebra S D] [Module.Flat R S]
  [AddCommGroup U] [Module R U] [Module B U] [IsScalarTower R B U]
  [AddCommGroup V] [Module S V] [Module D V] [IsScalarTower S D V] [Fintype ι]
  {n : ℕ} (a : Fin (n + 1) → R)
  (hGenR : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R B))
  (hB : Function.Surjective (algebraMap R B)) (hRegR : IsWeaklyRegular R (List.ofFn a))
  (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = RingHom.ker (algebraMap S D))
  (hD : Function.Surjective (algebraMap S D))
  (hRegS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))
  (bR : Module.Basis ι B U) (bS : Module.Basis ι D V)

local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "qTop" => (n + 1)
local notation "ExtB" => Ext (ModuleCat.of R B) (ModuleCat.of R R) qTop
local notation "ExtU" => Ext (ModuleCat.of R U) (ModuleCat.of R R) qTop
local notation "ExtV" => Ext (ModuleCat.of S V) (ModuleCat.of S S) qTop

/-- Flat coefficient extension of top Ext for finite free quotient modules
with corresponding chosen basis vectors. -/
def finiteFreeQuotientTopExtFlatBaseChangeIso :
    (E).obj (ModuleCat.of R ExtU) ≅ ModuleCat.of S ExtV := by
  classical
  let eR := extOfFiniteFreeAlgebraLinearEquiv bR (ModuleCat.of R R) qTop
  let eS := extOfFiniteFreeAlgebraLinearEquiv bS (ModuleCat.of S S) qTop
  let p := TensorProduct.piRight R S S (fun _ : ι ↦ ExtB)
  let c := (extendScalarsAlongAlgebraMapIso R S (ModuleCat.of R ExtB)).symm ≪≫
    regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS
  exact (E).mapIso eR.toModuleIso ≪≫
    extendScalarsAlongAlgebraMapIso R S (ModuleCat.of R (ι → ExtB)) ≪≫ p.toModuleIso ≪≫
    (LinearEquiv.piCongrRight (fun _ : ι ↦ c.toLinearEquiv)).toModuleIso ≪≫ eS.symm.toModuleIso

set_option maxRecDepth 2200 in
/-- In finite free quotient coordinates, extension acts by extension of
the corresponding top quotient class on each basis span. -/
theorem finiteFreeQuotientTopExtFlatBaseChangeIso_hom_tmul_coordinate (ξ : ExtU) (i : ι) :
    extOfFiniteFreeAlgebraLinearEquiv bS (ModuleCat.of S S) qTop
      ((finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] ξ)) i =
      (regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] (extOfFiniteFreeAlgebraLinearEquiv bR (ModuleCat.of R R) qTop ξ i)) := by
  classical
  let eR := extOfFiniteFreeAlgebraLinearEquiv bR (ModuleCat.of R R) qTop
  let eS := extOfFiniteFreeAlgebraLinearEquiv bS (ModuleCat.of S S) qTop
  let t := regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS
  change eS (eS.symm (fun j ↦ t.hom ((1 : S) ⊗ₜ[R, algebraMap R S] (eR ξ j)))) i = _
  rw [eS.apply_symm_apply]

variable [Algebra R D] [Algebra B D] [IsScalarTower R S D] [IsScalarTower R B D]

/-- The coefficient comparison preserves the top dual conormal
evaluation on each corresponding free basis vector and conormal volume. -/
theorem extFiniteFreeRegularQuotientTopEquiv_baseChange_eval_basis (ξ : ExtU) (i : ι) :
    extFiniteFreeRegularQuotientTopEquiv (algebraMap R S ∘ a) hGenS hD hRegS bS
      ((finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] ξ))
      (bS i) (exteriorPower.ιMulti D qTop (regularQuotientConormalBasis (algebraMap R S ∘ a) hGenS hRegS)) =
      algebraMap B D (extFiniteFreeRegularQuotientTopEquiv a hGenR hB hRegR bR ξ
        (bR i) (exteriorPower.ιMulti B qTop (regularQuotientConormalBasis a hGenR hRegR))) := by
  rw [extFiniteFreeRegularQuotientTopEquiv_apply_basis, extFiniteFreeRegularQuotientTopEquiv_apply_basis]
  have h := finiteFreeQuotientTopExtFlatBaseChangeIso_hom_tmul_coordinate a hGenR hB hRegR hGenS hD hRegS
    bR bS ξ i
  rw [h]
  exact extRegularQuotientTopEquiv_baseChange_eval a hGenR hB hRegR hGenS hD hRegS
    (extOfFiniteFreeAlgebraLinearEquiv bR (ModuleCat.of R R) qTop ξ i)

end Flat

end QtSelection.Geometry.Canonical
