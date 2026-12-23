import QtSelection.Geometry.Canonical.CochainLinearDualExtBaseChangeComparison
import QtSelection.Geometry.Canonical.FiniteFreeQuotientTopExtLocalization

/-!
# Resolution and coordinate computations of finite free quotient Ext base change
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex RingTheory.Sequence
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
set_option hygiene true

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- Any module map has the prescribed effect on flat Ext base change;
there is no need to specify a comparison between its resolutions. -/
theorem extDualFlatBaseChangeIso_naturality_of_moduleMap
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (dK dL : ℤ)
    [K.IsStrictlyLE dK] [K.IsGE 0] [K.IsLE 0]
    [L.IsStrictlyLE dL] [L.IsGE 0] [L.IsLE 0]
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    [∀ i : ℤ, Module.Finite R (L.X i)] [∀ i : ℤ, Module.Projective R (L.X i)]
    (M N : ModuleCat.{u} R) (n : ℕ) (hM : K.homology 0 ≅ M) (hN : L.homology 0 ≅ N)
    (g : M ⟶ N) :
    (E).map (ModuleCat.ofHom (Ext.precompOfLinear (Ext.mk₀ g) R (ModuleCat.of R R) (zero_add n))) ≫
        (extDualFlatBaseChangeIso R S K dK M n hM).hom =
      (extDualFlatBaseChangeIso R S L dL N n hN).hom ≫
        ModuleCat.ofHom (Ext.precompOfLinear (Ext.mk₀ ((E).map g)) S (ModuleCat.of S S) (zero_add n)) := by
  let _ (i : ℤ) : Projective (K.X i) := ModuleCat.projective_of_categoryTheory_projective _
  obtain ⟨f, hf⟩ := exists_boundedProjectiveCochainMap_of_homologyZero K L dK (hM.hom ≫ g ≫ hN.inv)
  have h : homologyMap f 0 ≫ hN.hom = hM.hom ≫ g := by
    rw [hf, Category.assoc, Category.assoc, hN.inv_hom_id, Category.comp_id]
  exact extDualFlatBaseChangeIso_naturality R S K L dK dL M N n hM hN f g h

section Coordinates

variable {B D U V ι : Type u} [CommRing B] [CommRing D] [Algebra R B] [Algebra S D]
  [AddCommGroup U] [Module R U] [Module B U] [IsScalarTower R B U]
  [AddCommGroup V] [Module S V] [Module D V] [IsScalarTower S D V] [Fintype ι]
  {n : ℕ} (a : Fin (n + 1) → R)
  (hGenR : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R B))
  (hB : Function.Surjective (algebraMap R B)) (hRegR : IsWeaklyRegular R (List.ofFn a))
  (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = RingHom.ker (algebraMap S D))
  (hD : Function.Surjective (algebraMap S D)) (hRegS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))
  (bR : Module.Basis ι B U) (bS : Module.Basis ι D V)

local notation "qTop" => (n + 1)
local notation "Sext" => Functor.obj (Functor.flip (linearExtFunctor S (ModuleCat S) qTop)) (ModuleCat.of S S)

/-- If the quotient comparison and the basis spans are compatible with
flat extension, the coordinatewise and resolution-defined top Ext maps agree. -/
theorem finiteFreeQuotientTopExtFlatBaseChangeIso_eq_of_compatible
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (dK dL : ℤ)
    [K.IsStrictlyLE dK] [K.IsGE 0] [K.IsLE 0]
    [L.IsStrictlyLE dL] [L.IsGE 0] [L.IsLE 0]
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    [∀ i : ℤ, Module.Finite R (L.X i)] [∀ i : ℤ, Module.Projective R (L.X i)]
    (hK : K.homology 0 ≅ ModuleCat.of R B) (hL : L.homology 0 ≅ ModuleCat.of R U)
    (eB : (E).obj (ModuleCat.of R B) ≅ ModuleCat.of S D)
    (eU : (E).obj (ModuleCat.of R U) ≅ ModuleCat.of S V)
    (hQuot : extDualFlatBaseChangeIso R S K dK (ModuleCat.of R B) qTop hK ≪≫
        (Sext).mapIso eB.symm.op = regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS)
    (hBasis : ∀ i : ι,
      (E).map (ModuleCat.ofHom ((LinearMap.toSpanSingleton B U (bR i)).restrictScalars R)) ≫ eU.hom =
        eB.hom ≫ ModuleCat.ofHom ((LinearMap.toSpanSingleton D V (bS i)).restrictScalars S)) :
    extDualFlatBaseChangeIso R S L dL (ModuleCat.of R U) qTop hL ≪≫ (Sext).mapIso eU.symm.op =
      finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS := by
  let e := extOfFiniteFreeAlgebraLinearEquiv bS (ModuleCat.of S S) qTop
  let q := regularQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS
  let k := extDualFlatBaseChangeIso R S K dK (ModuleCat.of R B) qTop hK
  let l := extDualFlatBaseChangeIso R S L dL (ModuleCat.of R U) qTop hL
  apply Iso.ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro ξ
  apply e.injective
  funext i
  let f : ModuleCat.of R B ⟶ ModuleCat.of R U :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton B U (bR i)).restrictScalars R)
  let g : ModuleCat.of S D ⟶ ModuleCat.of S V :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton D V (bS i)).restrictScalars S)
  have hArrow : g ≫ eU.inv = eB.inv ≫ (E).map f := by
    apply (cancel_mono eU.hom).mp
    rw [Category.assoc, eU.inv_hom_id, Category.comp_id, Category.assoc, hBasis i,
      eB.inv_hom_id_assoc]
  have hRight := finiteFreeQuotientTopExtFlatBaseChangeIso_hom_tmul_coordinate a hGenR hB hRegR
    hGenS hD hRegS bR bS ξ i
  change e (((Sext).map eU.symm.op.hom) (l.hom ((1 : S) ⊗ₜ[R, algebraMap R S] ξ))) i =
    extOfFiniteFreeAlgebraLinearEquiv bS (ModuleCat.of S S) qTop
      ((finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] ξ)) i
  rw [hRight]
  dsimp only [e]
  rw [extOfFiniteFreeAlgebraLinearEquiv_apply, extOfFiniteFreeAlgebraLinearEquiv_apply]
  let x := l.hom ((1 : S) ⊗ₜ[R, algebraMap R S] ξ)
  change (Ext.mk₀ g).comp ((Ext.mk₀ eU.inv).comp x (zero_add qTop)) (zero_add qTop) =
    q.hom ((1 : S) ⊗ₜ[R, algebraMap R S] (Ext.mk₀ f).comp ξ (zero_add qTop))
  rw [Ext.mk₀_comp_mk₀_assoc, hArrow, ← Ext.mk₀_comp_mk₀_assoc]
  let F := ModuleCat.ofHom (Ext.precompOfLinear (Ext.mk₀ f) R (ModuleCat.of R R) (zero_add qTop))
  have hNat := extDualFlatBaseChangeIso_naturality_of_moduleMap (S := S) K L dK dL _ _ qTop hK hL f
  have hEval := congrArg (fun (v : (E).obj (ModuleCat.of R (Ext (ModuleCat.of R U) (ModuleCat.of R R) qTop)) ⟶
    ModuleCat.of S (Ext ((E).obj (ModuleCat.of R B)) (ModuleCat.of S S) qTop)) ↦
      v ((1 : S) ⊗ₜ[R, algebraMap R S] ξ)) hNat
  change k.hom ((1 : S) ⊗ₜ[R, algebraMap R S] F ξ) = (Ext.mk₀ ((E).map f)).comp x (zero_add qTop) at hEval
  have hQuot' : (Sext).map eB.inv.op (k.hom ((1 : S) ⊗ₜ[R, algebraMap R S] F ξ)) =
      q.hom ((1 : S) ⊗ₜ[R, algebraMap R S] F ξ) :=
    congrArg (fun (v : (E).obj (ModuleCat.of R (Ext (ModuleCat.of R B) (ModuleCat.of R R) qTop)) ≅
      ModuleCat.of S (Ext (ModuleCat.of S D) (ModuleCat.of S S) qTop)) ↦
        v.hom ((1 : S) ⊗ₜ[R, algebraMap R S] F ξ)) hQuot
  exact (congrArg (fun z ↦ (Ext.mk₀ eB.inv).comp z (zero_add qTop)) hEval.symm).trans hQuot'

end Coordinates

end QtSelection.Geometry.Canonical
