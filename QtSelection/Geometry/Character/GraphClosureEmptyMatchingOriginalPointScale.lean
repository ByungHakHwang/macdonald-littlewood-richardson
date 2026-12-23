import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPointAction
import QtSelection.Geometry.Character.GraphClosureEmptyMatchingOriginalSections

/-!
# The matching sign action on the original Hilbert triple stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "I" => singleOrderedChartMatchingIdeal K D L R
local notation "Q" => orderedChartFiberRing K D R ⧸ I
local notation "c₀" => emptyInputHilbertChartViaIso K hn eX D L R
local notation "U" => (c₀).opensRange
local notation "Out" => emptyInputMatchingOriginalSignSheaf K hn e eX p hp
local notation "η" => eX ≪≫ emptyInputGraphAmbientTorusIso K hn a b ≪≫ eX.symm
local notation "f" => emptyInputGraphAmbientTorusViaIso K hn eX a b
local notation "ζ" => emptyInputMatchingOriginalSignSectionsEquiv K hn e eX p D L R hp
local notation "ε" => graphAmbientCoefficientEquiv (c₀)
local notation "hU" =>
  emptyInputOriginalAmbientChart_range_le K hn a b eX D L R σ (hD := hD) (hL := hL)
local notation "v" => emptyInputMatchingOriginalSignSectionScale K hn a b e eX p D L R hp σ
  (hD := hD) (hL := hL) (hU)
local notation "α" => ((f).appLE U U (hU)).hom
local notation "w" => (ε).symm (algebraMap K R (emptyInputDeterminantWeight K D a b))
local notation "S" => X.presheaf.stalk x
local notation "N" => schemeModuleStalk (Out) x
local notation "hX" => (Fact.out : x ∈ U)
local notation "β" => (fixedPointStalkIso (η) x hx).hom.hom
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
  (hp : p ≫ eX.hom = emptyInputMatchingToNormalizedAmbient K hn e)
  (σ : R →+* R)
  {hD : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom}
  {hL : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom}

local instance emptyInputMatchingOriginalSignQuasicoherent : (Out).IsQuasicoherent := by
  have h : p = e.hom ≫ emptyInputOrderedMatchingToAmbient K hn ≫ eX.inv := by
    apply (cancel_mono eX.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hp
  let _ : IsFinite p := h.symm ▸ inferInstanceAs
    (IsFinite (e.hom ≫ emptyInputOrderedMatchingToAmbient K hn ≫ eX.inv))
  let _ : (schemeClosedStructureModule p).IsQuasicoherent := schemeClosedStructureModule_isQuasicoherent p
  exact schemeModuleSignEigensheaf_isQuasicoherent _ _

variable (x : X) [Fact (x ∈ (emptyInputHilbertChartViaIso K hn eX D L R).opensRange)]
  (hx : (eX ≪≫ emptyInputGraphAmbientTorusIso K hn a b ≪≫ eX.symm).hom x = x)

include hD hL in
/-- The original Hilbert triple's local ring and matching sign stalk carry
the action of the same coordinate torus. -/
def emptyInputMatchingOriginalPointSignScale : N ⟶ (ModuleCat.restrictScalars β).obj N :=
  schemeModuleAffineOpenPointSemilinear x (Out) α β
    (fun r ↦ (fixedPointStalkIso_germ_appLE x (η) hx (hU) r).symm) (v)
    (isAffineOpen_opensRange (c₀))

include hD hL in
/-- On any original one-input Hilbert chart, a cyclic normalized matching
sign section gives a stalk quotient frame with the same determinant weight. -/
theorem exists_emptyInputMatchingOriginalPointSignScale_frame
    (J : Ideal R) (z : Γ(Out, U)) (s : Rˣ) (hs : (s : R) = (n.factorial : R))
    (hz : ((ζ) z : Q) =
      (↑s⁻¹ : R) • Ideal.Quotient.mk I (orderedChartBaseChangeSignVector K D hn R))
    (hSpan : ∀ y : Γ(Out, U), ∃ r : Γ(X, U), r • z = y)
    (hKer : ∀ r : Γ(X, U), r • z = 0 ↔ (ε) r ∈ J) :
    ∃ i : (S ⧸ (J.comap (ε).toRingHom).map (X.presheaf.germ U x (hX)).hom) ≃ₗ[S] N,
      (emptyInputMatchingOriginalPointSignScale K hn a b e eX p D L R hp σ (hD := hD) (hL := hL)
        x hx (i 1) : N) = X.presheaf.germ U x (hX) (w) • i 1 := by
  let J₀ := J.comap (ε).toRingHom
  obtain ⟨i, hi⟩ := exists_affineCyclicFrame_of_annihilator J₀ z hSpan hKer
  let hAff := isAffineOpen_opensRange (c₀)
  have hwz := emptyInputMatchingOriginalSignSectionScale_weight K hn a b e eX p D L R hp σ
    (hD := hD) (hL := hL) (hU) z s hs hz
  have hw : (v) (i 1) = (w) • i 1 :=
    (congrArg (fun t : Γ(Out, U) ↦ (v) t) hi).trans
      (hwz.trans (congrArg (fun t : Γ(Out, U) ↦ (w) • t) hi.symm))
  exact ⟨schemeModuleAffineOpenPointQuotientFrame x (Out) hAff J₀ i,
    schemeModuleAffineOpenPointQuotientFrame_weight x (Out) α β
      (fun r ↦ (fixedPointStalkIso_germ_appLE x (η) hx (hU) r).symm) (v) hAff J₀ i (w) hw⟩

include hD hL in
/-- The original matching sign stalk has the extended containment ideal as
its annihilator and the weight of the surviving Ferrers determinant. -/
theorem exists_emptyInputMatchingOriginalPointSignScale_frame_of_flat_of_socle
    [IsAlgClosed K] [Flat (isospectralToHilbert K hn)]
    (hSocle : punctualOrderedFiberSocleOne K) (s : Rˣ) (hs : (s : R) = (n.factorial : R)) :
    let J := emptyInputMatchingOriginalCoefficientIdeal K D L R
    ∃ i : (S ⧸ (J.comap (ε).toRingHom).map (X.presheaf.germ U x (hX)).hom) ≃ₗ[S] N,
      (emptyInputMatchingOriginalPointSignScale K hn a b e eX p D L R hp σ (hD := hD) (hL := hL)
        x hx (i 1) : N) = X.presheaf.germ U x (hX) (w) • i 1 := by
  obtain ⟨z, hz, hSpan, hKer⟩ := exists_emptyInputMatchingOriginalNormalizedSignFrame_of_flat_of_socle
    K hn e eX p D L R hp hSocle s hs
  exact exists_emptyInputMatchingOriginalPointSignScale_frame K hn a b e eX p D L R hp σ
    (hD := hD) (hL := hL) x hx (emptyInputMatchingOriginalCoefficientIdeal K D L R)
    z s hs hz hSpan hKer

end QtSelection.Geometry.Character
