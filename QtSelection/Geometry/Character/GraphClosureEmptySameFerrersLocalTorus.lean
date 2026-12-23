import QtSelection.Geometry.AffineBaseStalk
import QtSelection.Geometry.Character.GraphClosureEmptySameFerrersLocalScale
import QtSelection.Geometry.Character.GraphClosureEmptySameFerrersNativeTorus

/-!
# The native torus action on the ambient stalk of the empty-input diagonal
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Algebra.TensorProduct
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option backward.isDefEq.respectTransparency false

section Affine

variable {K : Type u} [CommRing K] {B : CommRingCat.{u}} [Algebra K B]

/-- The contravariant scheme automorphism attached to an algebra automorphism. -/
def specAlgEquivIso (σ : B ≃ₐ[K] B) : Spec B ≅ Spec B :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

@[simp] theorem specAlgEquivIso_hom (σ : B ≃ₐ[K] B) :
    (specAlgEquivIso σ).hom = Spec.map (CommRingCat.ofHom σ.toRingHom) := rfl

/-- A prime fixed by the pullback of an algebra automorphism is a fixed point of its spectrum. -/
theorem specAlgEquivIso_fixesPoint (σ : B ≃ₐ[K] B) (x : PrimeSpectrum B)
    (h : x.asIdeal.comap σ.toRingHom = x.asIdeal) : (specAlgEquivIso σ).hom x = x :=
  PrimeSpectrum.ext h

/-- The affine stalk isomorphism identifies the actual fixed-point stalk pullback
with the localized action of the original algebra automorphism. -/
theorem specStalkIso_primeLocalizationAlgEquiv (σ : B ≃ₐ[K] B) (x : PrimeSpectrum B)
    (h : x.asIdeal.comap σ.toRingHom = x.asIdeal) :
    (fixedPointStalkIso (specAlgEquivIso σ) x (specAlgEquivIso_fixesPoint σ x h)).hom ≫
      (Spec.stalkIso B x).hom =
    (Spec.stalkIso B x).hom ≫ CommRingCat.ofHom (primeLocalizationAlgEquiv σ x.asIdeal h).toRingHom := by
  let i := Spec.stalkIso B x
  let s := fixedPointStalkIso (specAlgEquivIso σ) x (specAlgEquivIso_fixesPoint σ x h)
  let v := CommRingCat.ofHom (algebraMap B (Localization.AtPrime x.asIdeal))
  have hs := fixedPointStalkIso_fromSpecStalk (specAlgEquivIso σ) x
    (specAlgEquivIso_fixesPoint σ x h)
  rw [specAlgEquivIso_hom, Spec.fromSpecStalk_eq, ← Spec.algebraMap_stalkIso_inv] at hs
  change Spec.map s.hom ≫ Spec.map (v ≫ i.inv) =
    Spec.map (v ≫ i.inv) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) at hs
  rw [← Spec.map_comp, ← Spec.map_comp] at hs
  have hc := Spec.map_injective hs
  change s.hom ≫ i.hom = i.hom ≫ _
  apply (cancel_epi i.inv).mp
  simp only [Iso.inv_hom_id_assoc]
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext x.asIdeal.primeCompl
  have hcomp := congrArg (· ≫ i.hom) hc
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hcomp
  change (v ≫ i.inv ≫ s.hom ≫ i.hom).hom = _
  rw [hcomp]
  apply RingHom.ext
  intro r
  exact (primeLocalizationAlgEquiv_algebraMap σ x.asIdeal h r).symm

/-- An open affine chart identifies the ambient stalk with its coordinate localization. -/
def openAffineStalkIso {X : Scheme.{u}} (c : Spec B ⟶ X) [IsOpenImmersion c]
    (x : PrimeSpectrum B) : X.presheaf.stalk (c x) ≅
      CommRingCat.of (Localization.AtPrime x.asIdeal) := by
  let : IsIso (c.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion c›).2 x
  exact asIso (c.stalkMap x) ≪≫ Spec.stalkIso B x

/-- An equivariant open chart identifies the fixed-point stalk action with localization. -/
theorem openAffineStalkIso_torus {X : Scheme.{u}} (c : Spec B ⟶ X) [IsOpenImmersion c]
    (g : X ≅ X) (σ : B ≃ₐ[K] B) (x : PrimeSpectrum B)
    (hp : x.asIdeal.comap σ.toRingHom = x.asIdeal)
    (h : c ≫ g.hom = (specAlgEquivIso σ).hom ≫ c) (hx : g.hom (c x) = c x) :
    (fixedPointStalkIso g (c x) hx).hom ≫ (openAffineStalkIso c x).hom =
      (openAffineStalkIso c x).hom ≫
        CommRingCat.ofHom (primeLocalizationAlgEquiv σ x.asIdeal hp).toRingHom := by
  have hn := fixedPointStalkIso_naturality c (specAlgEquivIso σ) g h x
    (specAlgEquivIso_fixesPoint σ x hp) hx
  simp only [openAffineStalkIso, Iso.trans_hom, asIso_hom, ← Category.assoc]
  rw [hn, Category.assoc, specStalkIso_primeLocalizationAlgEquiv σ x hp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The actual germ in an open affine chart corresponds to the chart ring localization. -/
theorem openAffineStalkIso_germ (R : Type u) [CommRing R] {X : Scheme.{u}}
    (c : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion c]
    (x : PrimeSpectrum (CommRingCat.of R)) (hx : c x ∈ c.opensRange) :
    X.presheaf.germ c.opensRange (c x) hx ≫ c.stalkMap x ≫ (Spec.stalkIso (CommRingCat.of R) x).hom =
      (graphAmbientChartSectionIso c).hom ≫
        CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal)) := by
  rw [Scheme.Hom.germ_stalkMap_assoc, graphAmbientChartSectionIso_hom, Scheme.Hom.appLE]
  simp only [Category.assoc]
  rw [← Spec.germ_stalkMapIso_hom (R := CommRingCat.of R) x, TopCat.Presheaf.germ_res_assoc]

end Affine

section Pair

open MonomialChart.Atlas MonomialChart.Representable

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n) (a b : Kˣ)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => A ⊗[K] A
local notation "B" => CommRingCat.of R
local notation "μ" => (lmul' K : R →ₐ[K] A)
local notation "σ" => chartScaleEquiv (w := ferrersWords D) a b
local notation "c" => chartPairInclusion K D D hn hn
local notation "g" => emptyInputGraphAmbientTorusIso K hn a b

variable (e : CoordinateRing K (ferrersWords D) →ₐ[K] K)
variable (he : e.comp (chartScaleEquiv (w := ferrersWords D) a b).toAlgHom = e)

local notation "q" => RingHom.ker (AlgHom.toRingHom e)
local notation "p" => (Ideal.comap (AlgHom.toRingHom (μ)) (q) : Ideal R)
local instance : (q).IsPrime := RingHom.ker_isPrime e.toRingHom
local instance : IsOpenImmersion (c) := (chartPairOpenCover K hn hn).map_prop (D, D)

/-- The prime of the diagonal rational point in the simultaneous Ferrers chart. -/
def emptyInputSameFerrersPairPrime : PrimeSpectrum B := ⟨p, inferInstance⟩

local notation "x" => emptyInputSameFerrersPairPrime K D e

/-- The actual Hilbert pair point corresponding to the prime of the diagonal rational point. -/
def emptyInputSameFerrersPairPoint : emptyInputGraphAmbient K hn := (c) (x)

end Pair

end QtSelection.Geometry.Character
