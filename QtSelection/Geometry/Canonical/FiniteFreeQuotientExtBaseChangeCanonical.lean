import QtSelection.Geometry.Canonical.FiniteFreeQuotientExtBaseChangeComparison
import QtSelection.Geometry.Canonical.RegularQuotientExtBaseChangeComparison

/-!
# Top Ext base change for finite free modules over regular quotients
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex RingTheory.Sequence
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "qTop" => (n + 1)
local notation "Sext" => Functor.obj (Functor.flip (linearExtFunctor S (ModuleCat S) qTop)) (ModuleCat.of S S)
set_option hygiene true

variable {R S B D U V ι : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra R S] [Algebra R B] [Algebra S D] [Algebra B D] [Algebra R D]
  [IsScalarTower R B D] [IsScalarTower R S D] [Module.Flat R S]
  [AddCommGroup U] [Module R U] [Module B U] [IsScalarTower R B U]
  [AddCommGroup V] [Module S V] [Module D V] [IsScalarTower S D V] [Module B V] [IsScalarTower B D V]
  [Fintype ι]
  {n : ℕ} (a : Fin (n + 1) → R)
  (hGenR : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R B))
  (hB : Function.Surjective (algebraMap R B)) (hRegR : IsWeaklyRegular R (List.ofFn a))
  (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = RingHom.ker (algebraMap S D))
  (hD : Function.Surjective (algebraMap S D)) (hRegS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))

/-- The intrinsic flat Ext map agrees with the finite-free coordinate map
when the module comparison is normalized on pure-tensor generators. -/
theorem finiteFreeQuotientTopExtFlatBaseChangeIso_eq_of_tmul
    (bR : Module.Basis ι B U) (bS : Module.Basis ι D V)
    (L : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ)
    [L.IsStrictlyLE d] [L.IsGE 0] [L.IsLE 0]
    [∀ i : ℤ, Module.Finite R (L.X i)] [∀ i : ℤ, Module.Projective R (L.X i)]
    (hL : L.homology 0 ≅ ModuleCat.of R U)
    (eU : (E).obj (ModuleCat.of R U) ≅ ModuleCat.of S V)
    (l : U →ₗ[B] V) (hl : ∀ i, l (bR i) = bS i)
    (he : ∀ x : U, eU.hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) = l x) :
    extDualFlatBaseChangeIso R S L d (ModuleCat.of R U) qTop hL ≪≫ (Sext).mapIso eU.symm.op =
      finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS := by
  let hKer := regularQuotient_kernel_map a hGenR hGenS
  let eB := surjectiveAlgebraQuotientExtendScalarsIso hB hD hKer
  let P := Koszul.projectiveResolutionOfIsWeaklyRegular a hRegR
  let K := P.cochainComplex
  let _ (i : ℕ) : Module.Finite R (P.complex.X i) :=
    (Koszul.projectiveResolutionOfIsWeaklyRegular_finite_free a hRegR i).1
  let _ : ∀ i : ℤ, Module.Finite R (K.X i) := projectiveResolution_cochainComplex_finite P
  let _ (i : ℤ) : Module.Projective R (K.X i) := (K.X i).projective_of_module_projective
  let hK : K.homology 0 ≅ ModuleCat.of R B := projectiveResolutionHomologyZeroIso P ≪≫
    (koszulQuotientAlgEquiv a hGenR hB).toLinearEquiv.toModuleIso
  have hQ := regularQuotientTopExtFlatBaseChangeIso_eq a hB hRegR hD hRegS hGenR hGenS K 0 hK hKer
  apply finiteFreeQuotientTopExtFlatBaseChangeIso_eq_of_compatible a hGenR hB hRegR hGenS hD hRegS
    bR bS K L 0 d hK hL eB eU hQ
  intro j
  apply ModuleCat.ExtendScalars.hom_ext
  intro u
  obtain ⟨r, rfl⟩ := hB u
  change eU.hom ((1 : S) ⊗ₜ[R, algebraMap R S] (algebraMap R B r • bR j)) =
    eB.hom ((1 : S) ⊗ₜ[R, algebraMap R S] (algebraMap R B r)) • bS j
  rw [he, map_smul, hl, surjectiveAlgebraQuotientExtendScalarsIso_hom_one_tmul,
      ← IsScalarTower.algebraMap_apply R S D, IsScalarTower.algebraMap_apply R B D,
      ← IsScalarTower.algebraMap_smul D]

end QtSelection.Geometry.Canonical
