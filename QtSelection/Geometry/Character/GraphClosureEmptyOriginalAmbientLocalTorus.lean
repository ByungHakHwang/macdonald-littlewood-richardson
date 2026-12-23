import QtSelection.Geometry.Character.GraphClosureEmptyMatchingTorusTransport
import QtSelection.Geometry.Character.GraphClosureEmptySameFerrersLocalTorus

/-!
# Local torus coordinates on the original one-input Hilbert triple
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Algebra.TensorProduct
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false

section RationalPoint

variable {K B : Type u} [Field K] [CommRing B] [Algebra K B] (e : B →ₐ[K] K)

local notation "R" => CommRingCat.of B
local notation "φ" => CommRingCat.ofHom e.toRingHom
local notation "y" => (Spec.map (φ)) (IsLocalRing.closedPoint K)

/-- The image of the field's closed point is the prime given by the
kernel of its affine rational evaluation. -/
theorem spec_rationalPoint_asIdeal : (y).asIdeal = RingHom.ker e.toRingHom := by
  change (IsLocalRing.maximalIdeal K).comap e.toRingHom = _
  rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]

/-- The actual stalk evaluation of an affine rational point is the extension
of evaluation to the localization at its kernel. -/
theorem spec_rationalPoint_stalkClosedPointTo :
    Scheme.stalkClosedPointTo (Spec.map (φ)) = (Spec.stalkIso R (y)).hom ≫
      CommRingCat.ofHom (rationalPointAtPrime (y).asIdeal e (spec_rationalPoint_asIdeal e)).toRingHom := by
  let z := Spec.stalkIso R (y)
  let v := rationalPointAtPrime (y).asIdeal e (spec_rationalPoint_asIdeal e)
  apply (cancel_epi z.inv).mp
  change z.inv ≫ Scheme.stalkClosedPointTo (Spec.map (φ)) = z.inv ≫ z.hom ≫ CommRingCat.ofHom v.toRingHom
  rw [Iso.inv_hom_id_assoc]
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (y).asIdeal.primeCompl
  have hz : CommRingCat.ofHom (algebraMap B (Localization.AtPrime (y).asIdeal)) ≫ z.inv =
      (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ (y) trivial :=
    Spec.algebraMap_stalkIso_inv («R» := R) (x := y)
  have h : CommRingCat.ofHom (algebraMap B (Localization.AtPrime (y).asIdeal)) ≫ z.inv ≫
      Scheme.stalkClosedPointTo (Spec.map (φ)) = (φ) := by
    rw [← Category.assoc, hz, Category.assoc,
      Scheme.germ_stalkClosedPointTo_Spec, Iso.inv_hom_id_assoc]
  exact (congrArg CommRingCat.Hom.hom h).trans
    (RingHom.ext (rationalPointAtPrime_algebraMap (y).asIdeal e (spec_rationalPoint_asIdeal e))).symm

/-- Evaluation at the image of a rational point in an affine open is
computed by the actual chart stalk map and the affine local evaluation. -/
theorem openAffine_rationalPoint_stalkClosedPointTo {X : Scheme.{u}} (c : Spec R ⟶ X) :
    Scheme.stalkClosedPointTo (Spec.map (φ) ≫ c) = c.stalkMap (y) ≫ (Spec.stalkIso R (y)).hom ≫
      CommRingCat.ofHom (rationalPointAtPrime (y).asIdeal e (spec_rationalPoint_asIdeal e)).toRingHom := by
  rw [Scheme.stalkClosedPointTo_comp, spec_rationalPoint_stalkClosedPointTo]

end RationalPoint

section Original

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
  {X : Scheme.{u}} (eX : X ≅ emptyInputGraphAmbient K hn) (a b : Kˣ)
  (e : CoordinateRing K (ferrersWords D) →ₐ[K] K)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => A ⊗[K] A
local notation "B" => CommRingCat.of R
local notation "c" => emptyInputHilbertSameFerrersPairChart K D hn
local notation "τ" => emptyInputSameFerrersPairScale K D a b
local notation "η" => eX ≪≫ emptyInputGraphAmbientTorusIso K hn a b ≪≫ eX.symm
local notation "x" => emptyInputSameFerrersPairPrime K D e

/-- The same Ferrers chart on the original Hilbert triple uses both
different tensor-factor algebra maps. -/
abbrev emptyInputOriginalSameFerrersPairChart : Spec B ⟶ X := (c) ≫ eX.inv

local notation "c₀" => emptyInputOriginalSameFerrersPairChart K D hn eX

instance emptyInputOriginalSameFerrersPairChart_isOpenImmersion : IsOpenImmersion (c₀) := by
  unfold emptyInputOriginalSameFerrersPairChart
  infer_instance

theorem emptyInputOriginalSameFerrersPairChart_torus :
    Spec.map (CommRingCat.ofHom (τ).toRingHom) ≫ (c₀) = (c₀) ≫ (η).hom := by
  have h : Spec.map (CommRingCat.ofHom (τ).toRingHom) ≫ (c) =
      (c) ≫ (emptyInputGraphAmbientTorusIso K hn a b).hom := by
    rw [emptyInputHilbertSameFerrersPairChart_eq K D hn]
    exact emptyInputSameFerrersPairChart_torus K D hn a b
  change Spec.map (CommRingCat.ofHom (τ).toRingHom) ≫ (c) ≫ eX.inv =
    ((c) ≫ eX.inv) ≫ (η).hom
  rw [← Category.assoc, h]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- The actual original-ambient point on the same Ferrers chart. -/
def emptyInputOriginalSameFerrersPairPoint : X := (c₀) (x)

local notation "y" => emptyInputOriginalSameFerrersPairPoint K D hn eX e

instance emptyInputOriginalSameFerrersPairPoint_mem :
    Fact ((y) ∈ (c₀).opensRange) := ⟨⟨(x), rfl⟩⟩

/-- The literal stalk of the original Hilbert triple is the localization
of the tensor chart at the diagonal evaluation prime. -/
abbrev emptyInputOriginalSameFerrersPairStalkIso :=
  openAffineStalkIso («B» := B) (c₀) (x)

variable (he : e.comp (chartScaleEquiv (w := ferrersWords D) a b).toAlgHom = e)

include he in
theorem emptyInputOriginalSameFerrersPairPoint_torus : (η).hom (y) = y := by
  have h := congrArg (fun f : Spec B ⟶ X ↦ f (x))
    (emptyInputOriginalSameFerrersPairChart_torus K D hn eX a b)
  have hx := specAlgEquivIso_fixesPoint («B» := B) (τ) (x)
    (emptyInputSameFerrersPairScale_comap K D a b e he)
  exact h.symm.trans (congrArg (c₀) hx)

include he in
abbrev emptyInputOriginalSameFerrersPairStalkIso_torus :=
  openAffineStalkIso_torus («B» := B) (c₀) (η) (τ) (x)
    (emptyInputSameFerrersPairScale_comap K D a b e he)
    (emptyInputOriginalSameFerrersPairChart_torus K D hn eX a b).symm
    (emptyInputOriginalSameFerrersPairPoint_torus K D hn eX a b e he)

abbrev emptyInputOriginalSameFerrersPairStalkIso_germ :=
  openAffineStalkIso_germ R (c₀) (x) (Fact.out : (y) ∈ (c₀).opensRange)

end Original

end QtSelection.Geometry.Character
