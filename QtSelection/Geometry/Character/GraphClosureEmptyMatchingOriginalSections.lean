import QtSelection.Geometry.Character.GraphClosureEmptyMatchingTorusTransport
import QtSelection.Geometry.Character.GraphClosureEmptyNativeChartTorus
import QtSelection.Geometry.Character.GraphClosureEmptyInputNativeChartScale

/-!
# Matching sections over the original empty-input Hilbert ambient
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Geometry.Canonical

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "I" => singleOrderedChartMatchingIdeal K D L R
local notation "Q" => orderedChartFiberRing K D R ⧸ I
local notation "c₀" => emptyInputHilbertChartViaIso K hn eX D L R
local notation "U" => (c₀).opensRange
local notation "V" => p ⁻¹ᵁ (U)
local notation "f" => emptyInputGraphAmbientTorusViaIso K hn eX a b
local notation "ε" => graphAmbientCoefficientEquiv (c₀)
local notation "H" => emptyInputOrderedMatchingChartViaIso_native_isPullback K hn e eX p D L R hp
local notation "sQ" => emptyInputMatchingQuotientScaleOver K D L R a b σ (hD := hD) (hL := hL)
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) (a b : Kˣ)
  {W X : Scheme.{u}} (e : W ≅ emptyInputOrderedMatching K hn)
  (eX : X ≅ emptyInputGraphAmbient K hn) (p : W ⟶ X)
  (D L : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  [IsOpenImmersion (emptyInputHilbertChart K D L R hn)]

variable (hp : p ≫ eX.hom = emptyInputMatchingToNormalizedAmbient K hn e)
  (σ : R →+* R)
  {hD : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom}
  {hL : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom}

include hD hL in
omit [CharZero K] in
/-- The original ambient open chart is invariant under the coordinate torus. -/
theorem emptyInputOriginalAmbientChart_range_le : (U) ≤ (f) ⁻¹ᵁ (U) := by
  apply graphChart_range_le_preimage (f) (Spec.map (CommRingCat.ofHom σ))
  apply emptyInputHilbertChartViaIso_coordinateTorus K hn eX D L R a b σ
  exact emptyInputHilbertChart_coordinateTorus K R hn a b σ D L hD hL

section Relabel

private abbrev OriginalLabelPermutations (_ : Type u) (n : ℕ) := Equiv.Perm (OrderedLabel.{u} n)

local notation "χ" => (fun g : OriginalLabelPermutations K n ↦ (Equiv.Perm.sign g : ℤ))
local notation "r₀" g => emptyInputMatchingRelabelViaIso K hn e g

include hp in
private theorem originalMatchingRelabel_toAmbient (g : OriginalLabelPermutations K n) :
    (r₀ g) ≫ p = p := by
  apply (cancel_mono eX.hom).mp
  rw [Category.assoc, hp, emptyInputMatchingRelabelViaIso_toAmbient]

/-- The simultaneous label action on the literal matching over the original Hilbert triple. -/
def emptyInputMatchingOriginalModuleAction (g : OriginalLabelPermutations K n) :
    End (schemeClosedStructureModule p) :=
  End.of (structurePushforwardMapOver (r₀ g) (originalMatchingRelabel_toAmbient K hn e eX p hp g))

/-- The actual sign eigensheaf on the original Hilbert triple. -/
abbrev emptyInputMatchingOriginalSignSheaf :=
  schemeModuleSignEigensheaf (emptyInputMatchingOriginalModuleAction K hn e eX p hp) χ

local notation "A" => orderedChartFiberRing K D R
local notation "j" => emptyInputOrderedMatchingChart K D L R hn
local notation "o" => isospectralToOrderedPoints K hn
local notation "q" => Spec.map (CommRingCat.ofHom (R := A) (S := Q) (Ideal.Quotient.mk I))
local notation "i" => emptyInputOrderedFiberChart K R hn D
local notation "hI" => singleOrderedChartMatchingIdeal_map_relabel K D L R hn
local notation "J" g => emptyInputChartQuotientRelabel K D R hn I hI g
local notation "ρ" => emptyInputMatchingOriginalModuleAction K hn e eX p hp

omit [IsOpenImmersion (emptyInputHilbertChart K D L R hn)] in
private theorem originalMatchingChart_quotientRelabel (g : OriginalLabelPermutations K n) :
    Spec.map (CommRingCat.ofHom (R := Q) (S := Q) (J g).toRingHom) ≫ (j) =
      (j) ≫ emptyInputOrderedMatchingRelabel K hn g := by
  let G := Spec.map (CommRingCat.ofHom (R := Q) (S := Q) (J g).toRingHom)
  let G' := Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K D R g).toRingHom)
  have hq : G ≫ (q) = (q) ≫ G' := by
    have he : (J g).toRingHom.comp (Ideal.Quotient.mk I) =
        (Ideal.Quotient.mk I).comp (orderedChartFiberRelabel K D R g).toRingHom := by
      apply RingHom.ext
      intro x
      exact emptyInputChartQuotientRelabel_mk K D R hn I hI g x
    simp only [G, G', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun v : A →+* Q ↦ Spec.map (CommRingCat.ofHom (R := A) (S := Q) v)) he
  have hi : G' ≫ (i) = (i) ≫ (isospectralRelabelIso K hn g).hom :=
    orderedGraphChartFiberPoint_relabel K D R hn g
  apply emptyInputMatching_hom_ext K hn
  · have hj := emptyInputOrderedMatchingChart_fst K D L R hn
    rw [Category.assoc G, Category.assoc (j), hj, emptyInputOrderedMatchingRelabel_fst,
      ← Category.assoc (j) (pullback.fst (o) (o)), hj, ← Category.assoc G, hq,
      Category.assoc, hi, Category.assoc]
  · let v := Spec.algebraMap R Q
    let c := emptyInputHilbertChart K D L R hn
    let π := emptyInputOrderedMatchingToAmbient K hn
    have hv : G ≫ v = v := by
      simp only [G, v, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun u : R →+* Q ↦ Spec.map (CommRingCat.ofHom (R := R) (S := Q) u))
        (AlgHom.comp_algebraMap (J g).toAlgHom)
    have hj : v ≫ c = (j) ≫ π := (emptyInputOrderedMatchingChart_isPullback K D L R hn).w
    change (G ≫ (j)) ≫ π = ((j) ≫ emptyInputOrderedMatchingRelabel K hn g) ≫ π
    rw [Category.assoc G, Category.assoc (j), ← hj, emptyInputOrderedMatchingRelabel_toAmbient,
      ← Category.assoc G, hv, hj]

omit [IsOpenImmersion (emptyInputHilbertChart K D L R hn)] in
private theorem originalMatchingChart_relabel (g : OriginalLabelPermutations K n) :
    Spec.map (CommRingCat.ofHom (R := Q) (S := Q) (J g).toRingHom) ≫
        emptyInputOrderedMatchingChartViaIso K hn e D L R =
      emptyInputOrderedMatchingChartViaIso K hn e D L R ≫ (r₀ g) := by
  apply (cancel_mono e.hom).mp
  simpa only [Category.assoc, emptyInputOrderedMatchingChartViaIso, Iso.inv_hom_id, Category.comp_id,
    emptyInputMatchingRelabelViaIso_hom, Iso.inv_hom_id_assoc] using
    originalMatchingChart_quotientRelabel K hn D L R g

local instance : RingHomInvPair (ε).toRingHom (ε).symm.toRingHom := RingHomInvPair.of_ringEquiv (ε)
local instance : RingHomInvPair (ε).symm.toRingHom (ε).toRingHom := RingHomInvPair.of_ringEquiv_symm (ε)

private def originalMatchingSectionsEquiv : Γ(schemeClosedStructureModule p, U) ≃ₛₗ[(ε).toRingHom] Q :=
  graphChartSectionsSemilinearEquiv (c₀) (H)

private theorem originalMatchingSectionsEquiv_action (g : OriginalLabelPermutations K n)
    (x : Γ(schemeClosedStructureModule p, U)) :
    originalMatchingSectionsEquiv K hn e eX p D L R hp (((ρ) g).asHom.app (U) x) =
      (J g) (originalMatchingSectionsEquiv K hn e eX p D L R hp x) :=
  graphChartSections_mapOver (H) (H) (r₀ g) (originalMatchingRelabel_toAmbient K hn e eX p hp g)
    (J g).toRingHom (originalMatchingChart_relabel K hn e D L R g) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x

/-- Actual sign sections on the original Hilbert ambient identify with the sign part of the literal quotient. -/
def emptyInputMatchingOriginalSignSectionsEquiv :
    Γ(emptyInputMatchingOriginalSignSheaf K hn e eX p hp, U) ≃ₛₗ[(ε).toRingHom]
      emptyInputChartQuotientSignSpace K D R hn I hI :=
  graphSignSectionsEquivOfSemilinear (U) (ρ) χ (ε) (originalMatchingSectionsEquiv K hn e eX p D L R hp)
    (fun g ↦ (J g).toLinearMap) (originalMatchingSectionsEquiv_action K hn e eX p D L R hp)

local notation "Out" => emptyInputMatchingOriginalSignSheaf K hn e eX p hp
local notation "ζ" => emptyInputMatchingOriginalSignSectionsEquiv K hn e eX p D L R hp

include hD hL in
/-- Pullback on the signed sections of the literal matching over the original Hilbert triple. -/
def emptyInputMatchingOriginalSignSectionScale (hU : (U) ≤ (f) ⁻¹ᵁ (U)) :
    Γ(Out, U) →ₛₗ[((f).appLE _ _ hU).hom] Γ(Out, U) where
  toFun z := (ζ).symm
    (emptyInputMatchingQuotientSignScale K D L R a b σ (hD := hD) (hL := hL) hn ((ζ) z))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' r z := by
    let s := emptyInputMatchingQuotientSignScale K D L R a b σ (hD := hD) (hL := hL) hn
    change (ζ).symm (s ((ζ) (r • z))) = (f).appLE (U) (U) hU r • (ζ).symm (s ((ζ) z))
    apply (ζ).injective
    rw [(ζ).apply_symm_apply, map_smulₛₗ, s.map_smulₛₗ, (ζ).map_smulₛₗ, (ζ).apply_symm_apply]
    exact congrArg (· • s ((ζ) z))
      (graphAmbientChartSectionIso_appLE_of_commuting (f) σ
        (emptyInputHilbertChartViaIso_coordinateTorus K hn eX D L R a b σ
          (emptyInputHilbertChart_coordinateTorus K R hn a b σ D L hD hL)) hU r).symm

include hD hL in
/-- The normalized determinant has the same weight on either original Hilbert triple. -/
theorem emptyInputMatchingOriginalSignSectionScale_weight
    (hU : (U) ≤ (f) ⁻¹ᵁ (U)) (z : Γ(Out, U)) (v : Rˣ) (hv : (v : R) = (n.factorial : R))
    (hz : ((ζ) z : Q) = (↑v⁻¹ : R) • Ideal.Quotient.mk I (orderedChartBaseChangeSignVector K D hn R)) :
    emptyInputMatchingOriginalSignSectionScale K hn a b e eX p D L R hp σ (hD := hD) (hL := hL) hU z =
      (ε).symm (algebraMap K R (emptyInputDeterminantWeight K D a b)) • z := by
  let s := emptyInputMatchingQuotientSignScale K D L R a b σ (hD := hD) (hL := hL) hn
  change (ζ).symm (s ((ζ) z)) = _
  apply (ζ).injective
  rw [(ζ).apply_symm_apply, map_smulₛₗ]
  apply Subtype.ext
  change (sQ) ((ζ) z : Q) = (ε)
    ((ε).symm (algebraMap K R (emptyInputDeterminantWeight K D a b))) • ((ζ) z : Q)
  rw [RingEquiv.apply_symm_apply, hz]
  exact emptyInputMatchingQuotientScaleOver_normalizedDeterminant K D L R a b σ
    (hD := hD) (hL := hL) hn v hv

local notation "C" E => CoordinateRing K (ferrersWords E)
local notation "family" E => (chartAffineFamily (IsScalarTower.toAlgHom K (C E) R) (by simp) :
  AffineFamily PlaneVar R n)

/-- The two coefficient families determine the annihilator of the matching sign generator. -/
abbrev emptyInputMatchingOriginalCoefficientIdeal : Ideal R := (family D).containmentIdeal (family L)

variable [IsAlgClosed K] [flat : Flat (isospectralToHilbert K hn)]

include flat in
/-- The original sign sections contain the normalized determinant generator. -/
theorem exists_emptyInputMatchingOriginalNormalizedSignFrame_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) (v : Rˣ) (hv : (v : R) = (n.factorial : R)) :
    ∃ z : Γ(Out, U),
      ((ζ) z : Q) = (↑v⁻¹ : R) • Ideal.Quotient.mk I (orderedChartBaseChangeSignVector K D hn R) ∧
      (∀ w : Γ(Out, U), ∃ r : Γ(X, U), r • z = w) ∧
      (∀ r : Γ(X, U), r • z = 0 ↔ (ε) r ∈ emptyInputMatchingOriginalCoefficientIdeal K D L R) := by
  obtain ⟨ell, hPerfect, E, hE⟩ :=
    exists_emptyInputMatchingQuotientNormalizedSignFrame_of_flat_of_socle K D L R hn hSocle v hv
  let coefficientIdeal := SignIdeal.projectedIdeal ell I
  let z := (ζ).symm (E (Ideal.Quotient.mk coefficientIdeal 1))
  have hζ : (ζ) z = E (Ideal.Quotient.mk coefficientIdeal 1) := (ζ).apply_symm_apply _
  have hsmul (r : Γ(X, U)) : (ζ) (r • z) = E (Ideal.Quotient.mk coefficientIdeal ((ε) r)) := by
    apply Subtype.ext
    rw [map_smulₛₗ, hζ]
    change (ε) r • (E (Ideal.Quotient.mk coefficientIdeal 1) : Q) =
      (E (Ideal.Quotient.mk coefficientIdeal ((ε) r)) : Q)
    rw [hE 1, hE ((ε) r), one_smul]
  have hz := hE (1 : R)
  rw [one_smul] at hz
  refine ⟨z, ?_, ?_, fun r ↦ ?_⟩
  · rw [hζ]
    exact hz
  · intro w
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (E.symm ((ζ) w))
    refine ⟨(ε).symm r, (ζ).injective ?_⟩
    rw [hsmul, RingEquiv.apply_symm_apply, hr, E.apply_symm_apply]
  · have hIdeal : coefficientIdeal = emptyInputMatchingOriginalCoefficientIdeal K D L R := by
      let : Module.Finite R A := orderedChartFiberRing_finite K D R hn
      let : Module.Projective R A := orderedChartFiberRing_projective_of_flat_of_socle K D R hn
      exact singleOrderedChartProjectedMatchingIdeal_eq_containment K D L R hn hPerfect
    have hZero : r • z = 0 ↔ Ideal.Quotient.mk coefficientIdeal ((ε) r) = 0 := by
      constructor
      · intro hr
        apply E.injective
        simpa only [hr, map_zero] using (hsmul r).symm
      · intro hr
        apply (ζ).injective
        rw [hsmul, hr, map_zero, map_zero]
    exact hZero.trans (Ideal.Quotient.eq_zero_iff_mem.trans (by rw [hIdeal]))

end Relabel

end QtSelection.Geometry.Character
