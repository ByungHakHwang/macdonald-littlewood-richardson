import QtSelection.Geometry.Canonical.ClosedImmersionAffinePushforwardEvaluation
import QtSelection.Geometry.Character.HaimanIsospectralSignSections
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantOverlap

/-!
# Vandermonde frames of the actual sign sheaf

The chart Vandermonde is the restriction of a global ordered polynomial
alternant, and its scalar coordinate changes by the Ferrers determinant.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem isFrameOn_of_affineSections {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (M : X.Modules) [M.IsQuasicoherent] (s : Γ(M, U))
    (hs : Function.Bijective (fun r : Γ(X, U) ↦ r • s)) : IsFrameOn s U := by
  let j := hU.fromSpec
  let N := ModuleCat.of Γ(X, U) Γ(M, U)
  let e := quasicoherentRestrictFromSpecIsoTildeSections M hU
  have ht := isFrameOn_tilde_toOpen_top (N := N) s hs
  have hFrame := isFrameOn_image_of_restrict j (ht.map_iso e.symm)
  have he := quasicoherentRestrictFromSpecIsoTildeSections_inv_toOpen M hU ⊤ s
  change IsFrameOn (M := M) (e.inv.app ⊤ (tilde.toOpen N ⊤ s)) (j ''ᵁ ⊤) at hFrame
  rw [he] at hFrame
  have hTop : j ''ᵁ ⊤ = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  have move {V : X.Opens} (h : V = U) :
      IsFrameOn (M.presheaf.map (homOfLE h.le).op s) V → IsFrameOn s U := by
    subst V
    rw [show (homOfLE (le_refl U)).op = 𝟙 _ from Subsingleton.elim _ _, M.presheaf.map_id]
    exact id
  exact move hTop hFrame

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n)

local notation "X" => ferrersScheme K hn
local notation "Y" => isospectralHilbertScheme K hn
local notation "p" => isospectralToHilbert K hn
local notation "q" => isospectralToOrderedPoints K hn
local notation "P" => isospectralStructureDirectImage K hn
local notation "S" => isospectralStructureSignSheaf K hn

/-- The inclusion of the native sign eigensheaf in the ordered structure algebra. -/
abbrev isospectralStructureSignInclusion : S ⟶ P :=
  schemeModuleSignEigensheafι (isospectralStructureDirectImageAction K hn)
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ))

/-- The ordinary ordered polynomial, pulled back as a section over any open. -/
def isospectralOrderedPolynomialSection (U : (X).Opens) (f : OrderedCoordinateRing K n) : Γ(P, U) :=
  (q).appLE ⊤ ((p) ⁻¹ᵁ U) (by rw [Scheme.Hom.preimage_top]; exact le_top)
    ((Scheme.ΓSpecIso (CommRingCat.of (OrderedCoordinateRing K n))).inv f)

theorem isospectralOrderedPolynomialSection_restrict {U V : (X).Opens} (h : V ≤ U)
    (f : OrderedCoordinateRing K n) :
    (P).presheaf.map (homOfLE h).op (isospectralOrderedPolynomialSection K hn U f) =
      isospectralOrderedPolynomialSection K hn V f := by
  let z := (Scheme.ΓSpecIso (CommRingCat.of (OrderedCoordinateRing K n))).inv f
  let e : (p) ⁻¹ᵁ U ≤ (q) ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  let t : op ((p) ⁻¹ᵁ U) ⟶ op ((p) ⁻¹ᵁ V) := (homOfLE ((p).preimage_mono h)).op
  change (Y).presheaf.map t ((q).appLE ⊤ ((p) ⁻¹ᵁ U) e z) = _
  exact congrArg (fun a : Γ(orderedPointSpace K n, ⊤) ⟶ Γ(Y, (p) ⁻¹ᵁ V) ↦ a z)
    ((q).appLE_map e t)

variable (D : FerrersIndex.{u} n)

local notation "R" => CoordinateRing K (ferrersWords D)
local notation "A" => reducedOrderedChartRing K D
local notation "j" => ferrersChartInclusion K hn D
local notation "i" => isospectralChartInclusion K hn D
local notation "U" => (j).opensRange
local notation "δ" => reducedOrderedChartVandermonde K D hn
local notation "eR" => isospectralSignChartScalarEquiv K hn D
local notation "eP" => isospectralStructureChartSectionsEquiv K hn D
local notation "eS" => isospectralSignChartSectionsEquiv K hn D

private theorem isospectralOrderedPolynomialSection_chart_value (f : OrderedCoordinateRing K n) :
    (eP) (isospectralOrderedPolynomialSection K hn U f) = reducedOrderedChartOrderedHom K D f := by
  let R₀ := CommRingCat.of (OrderedCoordinateRing K n)
  let z := (Scheme.ΓSpecIso R₀).inv f
  let e : (p) ⁻¹ᵁ U ≤ (q) ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  let W : (Spec (CommRingCat.of A)).Opens := ⊤
  have h : W ≤ (i) ⁻¹ᵁ ((p) ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, (isospectralChartInclusion_isPullback K hn D).w,
      Scheme.Hom.comp_preimage,
      (j).preimage_opensRange, Scheme.Hom.preimage_top]
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    ((i).appLE ((p) ⁻¹ᵁ U) W h ((q).appLE ⊤ ((p) ⁻¹ᵁ U) e z)) = _
  have hc : (i).appLE ((p) ⁻¹ᵁ U) W h ((q).appLE ⊤ ((p) ⁻¹ᵁ U) e z) =
      ((i) ≫ (q)).appLE ⊤ W (by rw [Scheme.Hom.preimage_top]) z := by
    have key {X₁ Y₁ Z₁ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (U₁ : Z₁.Opens)
        (V₁ : Y₁.Opens) (W₁ : X₁.Opens) (e₁ : V₁ ≤ g₁ ⁻¹ᵁ U₁) (e₂ : W₁ ≤ f₁ ⁻¹ᵁ V₁)
        (e₃ : W₁ ≤ (f₁ ≫ g₁) ⁻¹ᵁ U₁) (x : Γ(Z₁, U₁)) :
        f₁.appLE V₁ W₁ e₂ (g₁.appLE U₁ V₁ e₁ x) = (f₁ ≫ g₁).appLE U₁ W₁ e₃ x :=
      congrArg (fun a ↦ a x) (Scheme.Hom.appLE_comp_appLE f₁ g₁ U₁ V₁ W₁ e₁ e₂)
    exact key (i) (q) _ _ _ e h _ z
  rw [hc]
  have he : ((i) ≫ (q)).appLE ⊤ W
      (by rw [Scheme.Hom.preimage_top]) = ((i) ≫ (q)).appTop := by
    simp [W, Scheme.Hom.appLE]
  rw [he, isospectralChartInclusion_toOrderedPoints]
  let g : R₀ ⟶ CommRingCat.of A := CommRingCat.ofHom (orderedProjectionRingHom K D)
  have hg := congrArg (fun a : Γ(Spec R₀, ⊤) ⟶ CommRingCat.of A ↦ a z) (Scheme.ΓSpecIso_naturality g)
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((Spec.map g).appTop z) =
    g ((Scheme.ΓSpecIso R₀).hom z) at hg
  refine hg.trans (congrArg g ?_)
  exact congr($( (Scheme.ΓSpecIso R₀).inv_hom_id) f)

/-- The intrinsic sign section whose coordinate in the ordered algebra is the
ordinary evaluation determinant, with no factorial factor. -/
def isospectralSignChartVandermonde : Γ(S, U) :=
  (eS).symm ⟨δ, by
    rw [SignIdeal.mem_commonCharacterEigenspace]
    intro σ
    change reducedOrderedChartRelabel K D σ δ = ((Equiv.Perm.sign σ : ℤ) : R) • δ
    exact (reducedOrderedChartRelabel_vandermonde K D hn σ).trans
      (Int.cast_smul_eq_zsmul R (Equiv.Perm.sign σ : ℤ) δ).symm⟩

theorem isospectralSignChartVandermonde_coordinate :
    ((eS) (isospectralSignChartVandermonde K hn D) : A) = δ :=
  congrArg Subtype.val ((eS).apply_symm_apply _)

private theorem isospectralSignChartInclusion_coordinate (s : Γ(S, U)) :
    (eP) ((isospectralStructureSignInclusion K hn).app U s) = ((eS) s : A) :=
  (graphSignSectionsEquivOfSemilinear_apply_coe U (isospectralStructureDirectImageAction K hn)
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ)) (eR) (eP)
    (fun σ ↦ (reducedOrderedChartRelabel K D σ).toLinearMap)
    (isospectralStructureDirectImageAction_app_chart K hn D) s).symm

variable [IsAlgClosed K]

/-- The evaluation determinant is a frame of the native sign eigensheaf. -/
theorem isFrameOn_isospectralSignChartVandermonde :
    IsFrameOn (isospectralSignChartVandermonde K hn D) U := by
  let := isospectralStructureSignSheaf_isQuasicoherent K hn
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : IsDomain R := ferrersChart_isDomain_of_isIntegral K D hn
  let s := isospectralSignChartVandermonde K hn D
  let eSign := eS
  have hV := reducedOrderedChartVandermonde_faithful_of_domain_grid K D hn
  have hs : (eSign s : A) = δ := isospectralSignChartVandermonde_coordinate K hn D
  have he (r : Γ(X, U)) : (eSign (r • s) : A) = eR r • δ := by
    rw [eSign.map_smulₛₗ]
    exact congrArg (eR r • ·) hs
  apply isFrameOn_of_affineSections (isAffineOpen_opensRange (j)) (S) s
  constructor
  · intro a b hab
    exact (eR).injective (hV ((he a).symm.trans ((congrArg (fun z ↦ (eSign z : A)) hab).trans (he b))))
  · intro x
    have hx (σ : Equiv.Perm (OrderedLabel.{u} n)) :
        reducedOrderedChartRelabel K D σ (eSign x : A) = Equiv.Perm.sign σ • (eSign x : A) := by
      have h := (SignIdeal.mem_commonCharacterEigenspace _ _ _).mp (eSign x).property σ
      change reducedOrderedChartRelabel K D σ (eSign x : A) = ((Equiv.Perm.sign σ : ℤ) : R) • (eSign x : A) at h
      exact h.trans (Int.cast_smul_eq_zsmul R (Equiv.Perm.sign σ : ℤ) (eSign x : A))
    obtain ⟨r, hr⟩ := (reducedOrderedChart_isSign_iff_rat K D hn (eSign x : A)).1 hx
    refine ⟨(eR).symm r, eSign.injective (Subtype.ext ?_)⟩
    rw [he, RingEquiv.apply_symm_apply, ← hr]

omit [IsAlgClosed K] in
/-- The ambient image of the sign frame is the polynomial alternant of its chart. -/
theorem isospectralSignChartVandermonde_inclusion :
    (isospectralStructureSignInclusion K hn).app U (isospectralSignChartVandermonde K hn D) =
      isospectralOrderedPolynomialSection K hn U (orderedPolynomialAlternant K (ferrersWords D)) := by
  apply (eP).injective
  rw [isospectralSignChartInclusion_coordinate, isospectralSignChartVandermonde_coordinate,
    isospectralOrderedPolynomialSection_chart_value, reducedOrderedChartVandermonde_eq_alternant]

omit [IsAlgClosed K] in
/-- The ordered alternant of any monomial list is measured by its ordinary
basis-change determinant in the Ferrers sign frame. -/
theorem isospectralOrderedAlternant_chart_smul (w : OrderedLabel.{u} n → ℕ × ℕ) :
    isospectralOrderedPolynomialSection K hn U (orderedPolynomialAlternant K w) =
      (eR).symm (overlapDeterminant K (ferrersWords D) w) •
        (isospectralStructureSignInclusion K hn).app U (isospectralSignChartVandermonde K hn D) := by
  apply (eP).injective
  have hr : (eR).toRingHom ((eR).symm (overlapDeterminant K (ferrersWords D) w)) =
      overlapDeterminant K (ferrersWords D) w := (eR).apply_symm_apply _
  rw [isospectralOrderedPolynomialSection_chart_value, (eP).map_smulₛₗ, hr,
    isospectralSignChartInclusion_coordinate, isospectralSignChartVandermonde_coordinate,
    Algebra.smul_def, mul_comm]
  exact (reducedOrderedChartVandermonde_mul_overlapDeterminant K D hn w).symm

end QtSelection.Geometry.Character
