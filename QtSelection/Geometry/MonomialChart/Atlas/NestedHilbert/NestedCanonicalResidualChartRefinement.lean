import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualSpanning
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalExteriorCoefficientComparison
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalSheafNativeSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartResidualActualCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualAffineCoordinates

/-!
# Affine refinement of native canonical chart sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u v

set_option quotPrecheck false

private theorem affineExteriorGenerator_restrict {S R T : Type u}
    [CommRing S] [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (q : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion q]
    (hj : j ≫ p = Spec.algebraMap S R) (hq : q ≫ p = Spec.algebraMap S T)
    (f : R →ₐ[S] T) (hf : q = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j)
    (k : ℕ) (U : (Spec (CommRingCat.of R)).Opens) (hU : q.opensRange = j ''ᵁ U)
    (z : (CommRingCat.KaehlerDifferential (CommRingCat.ofHom
      (algebraMap S R))).exteriorPower k)
    (x : moduleSpecΓFunctor.obj ((relativeExteriorCotangentSheaf S p k).restrict j))
    (hx : (affineModuleGlobalSectionsIso j (relativeExteriorCotangentSheaf S p k)).hom x =
      (affineChartExteriorSectionsIso S p j hj k).hom z) :
    letI : Algebra R T := f.toRingHom.toAlgebra
    let L := relativeExteriorCotangentSheaf S p k
    (affineModuleSectionsIsoOfFactor j q hf U hU L).hom
      ((L.restrict j).val.map U.leTop.op x) =
      (affineChartExteriorSectionsIso S p q hq k).hom (affineNativeExteriorCoefficientMap S k f z) := by
  let : Algebra R T := f.toRingHom.toAlgebra
  let L := relativeExteriorCotangentSheaf S p k
  let r := (homOfLE (affineSpecOpen_le_of_factor j q (CommRingCat.ofHom f.toRingHom) hf)).op
  exact (affineModuleSectionsIsoOfFactor_restrict j q hf U hU L x).trans
    ((congrArg (L.presheaf.map r) hx).trans
      (affineChartExteriorSectionsIso_restrict S p j q hj hq k f hf z))

set_option hygiene false
local notation "C" => nestedChartRing S D E
local notation "d" => 2 * (n + 1)
local notation "ΩC" => CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap S C))
local notation "j" => nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "q" => Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (j)
local notation "q₀" => Spec.map (CommRingCat.ofHom (AlgHom.id S C).toRingHom) ≫ (j)
local notation "π" => nestedHilbertToBase S n (n + 1)
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "ωₙ" => relativeExteriorCotangentSheaf S (π) (d)
local notation "U₀" => (Spec (CommRingCat.of C)).Opens
local notation "p₀" => (q₀) ≫ nestedHilbertInclusion S n (n + 1)
local notation "F₀" => nestedHilbertFirstFamily S n (n + 1) (p₀)
local notation "G₀" => nestedHilbertSecondFamily S n (n + 1) (p₀)
local notation "L₀" => AffineFamily.containmentKernel (F₀) (G₀)
  (nestedHilbert_affinePoint_containment S n (q₀))
local notation "W" => ModuleCat.of C (Dual C (L₀))
local notation "h₀" => nestedChartToGlobal_over_base S D E hn (Nat.succ_pos n)
local notation "hq" => nestedResidualRefinement_overBase S D E hn f
local notation "κ" => affineNativeExteriorObjIso S C (d) ≪≫
  (nestedCanonicalSheafChartModuleEquiv S D E hDE ix hs hn).toModuleIso
set_option hygiene true

variable (S : Type u) [CommRing S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  {T : Type u} [CommRing T] [Algebra S T] (f : nestedChartRing S D E →ₐ[S] T)

variable [Algebra ℚ S]
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)

private theorem moduleIso_trans_hom_apply {R : Type u} [CommRing R]
    {A B N : ModuleCat.{u} R} (a : A ≅ B) (b : B ≅ N) (x : A) :
    (a ≪≫ b).hom x = b.hom (a.hom x) :=
  ModuleCat.comp_apply a.hom b.hom x

private theorem moduleIso_trans_inv_apply_compare {R : Type u} [CommRing R]
    {A B N : ModuleCat.{u} R} {P : Type u} (a : A ≅ B) (b : B ≅ N)
    (F : B → P) (G : N → P) (h : ∀ w : B, F w = G (b.hom w)) (x : N) :
    F (a.hom ((a ≪≫ b).inv x)) = G x :=
  (h _).trans (congrArg G ((moduleIso_trans_hom_apply a b ((a ≪≫ b).inv x)).symm.trans
    ((a ≪≫ b).inv_hom_id_apply x)))

private theorem comp_iso_inv_hom {K : Type v} [Category.{u} K]
    {M N P : K} (t : M ⟶ N) (e : P ≅ N) :
    (t ≫ e.inv) ≫ e.hom = t := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem nativeCanonicalChartSectionsIso_inv_comp :
    (nestedCanonicalSheafChartSectionsIso S D E hDE ix hs hn).inv ≫
        (affineModuleGlobalSectionsIso (j) (ωₙ)).hom =
      (κ).inv ≫
        (affineChartExteriorSectionsIso S (π) (j) (h₀) (d)).hom := by
  let e := nestedCanonicalSheafChartSectionsIso S D E hDE ix hs hn
  let a := (κ)
  let g := affineModuleGlobalSectionsIso (j) (ωₙ)
  let θ := affineChartExteriorSectionsIso S (π) (j) (h₀) (d)
  have he : e.inv = (a.inv ≫ θ.hom) ≫ g.inv := rfl
  exact (congrArg (fun t ↦ t ≫ g.hom) he).trans (comp_iso_inv_hom (a.inv ≫ θ.hom) g)

private theorem chartNativeExteriorCoefficientDual
    (hf : f.toRingHom.FormallyEtale) (w : ⋀[C]^(d) (KaehlerDifferential S C)) :
    letI : Algebra C T := f.toRingHom.toAlgebra
    chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
      (chartAffineOpenExteriorCoefficientMap S D E f hf w) =
      (nestedChartResidualCoefficientMap_isBaseChange S D E hn f).toDual
        ((nestedCanonicalSheafChartModuleEquiv S D E hDE ix hs hn).toModuleIso.hom w) := by
  let : Algebra C T := f.toRingHom.toAlgebra
  let hb := nestedChartResidualCoefficientMap_isBaseChange S D E hn f
  let a := nestedCanonicalSheafChartModuleEquiv S D E hDE ix hs hn
  apply hb.algHom_ext
  intro y
  exact (chartAffineOpenCanonicalActualEquiv_coefficient S D E hDE ix hs hn f hf w y).trans
    (hb.toDual_comp_apply (a.toModuleIso.hom w) y).symm

variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))]

/-- The actual section on the image of an affine refinement represented by
an associated-module generator of the native canonical chart. -/
def nestedCanonicalSheafChartRefinementSection (U : U₀)
    (hU : (q).opensRange = (j) ''ᵁ U) (η : W) : Γ(ω, (q).opensRange) :=
  letI : Algebra C T := f.toRingHom.toAlgebra
  (affineModuleSectionsIsoOfFactor (j) (q) rfl U hU (ω)).hom
    ((nestedCanonicalSheafChartIsoOfSections S D E hDE ix hs hn).inv.val.app
      (op U) (tilde.toOpen (W) U η))

private theorem nestedCanonicalSheafChartRefinementSection_eq
    (U : U₀) (hU : (q).opensRange = (j) ''ᵁ U) (η : W) :
    nestedCanonicalSheafChartRefinementSection S D E f hDE ix hs hn U hU η =
      (affineChartExteriorSectionsIso S (π) (q) (hq) (d)).hom
        (affineNativeExteriorCoefficientMap S (d) f
          ((κ).inv η)) := by
  let : Algebra C T := f.toRingHom.toAlgebra
  let t := affineModuleSectionsIsoOfFactor (j) (q) rfl U hU (ω)
  let e := nestedCanonicalSheafChartSectionsIso S D E hDE ix hs hn
  let a := (κ)
  let z := a.inv η
  have hΓ := nativeCanonicalChartSectionsIso_inv_comp S D E hDE ix hs hn
  have hΓx := congrArg (fun t ↦ ModuleCat.Hom.hom t η) hΓ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hΓx
  have hu := nestedCanonicalSheafChartIsoOfSections_inv_toOpen S D E hDE ix hs hn U η
  exact (congrArg t.hom hu).trans
    (affineExteriorGenerator_restrict (π) (j) (q) (h₀) (hq) f rfl (d) U hU z (e.inv η) hΓx)

private theorem nestedCanonicalResidualCoordinates_hom_exterior
    {K R : Type u} [CommRing K] [CommRing R] [Algebra K R] {m : ℕ}
    (p : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme K m (m + 1))
    [IsOpenImmersion p] (hp : p ≫ nestedHilbertToBase K m (m + 1) = Spec.algebraMap K R)
    (F : (⋀[R]^(2 * (m + 1)) (KaehlerDifferential K R)) ≃ₗ[R]
      Dual R (nestedChartResidualModuleAt K R p))
    (v : (CommRingCat.KaehlerDifferential (CommRingCat.ofHom
      (algebraMap K R))).exteriorPower (2 * (m + 1))) :
    (nestedCanonicalResidualAffineSectionCoordinates K R p hp F).hom
      ((affineChartExteriorSectionsIso K (nestedHilbertToBase K m (m + 1))
        p hp (2 * (m + 1))).hom v) =
      F ((affineNativeExteriorObjIso K R (2 * (m + 1))).hom v) := by
  let θ := affineChartExteriorSectionsIso K (nestedHilbertToBase K m (m + 1)) p hp (2 * (m + 1))
  let ε := affineNativeExteriorObjIso K R (2 * (m + 1))
  exact congrArg (fun x ↦ F (ε.hom x)) (θ.hom_inv_id_apply v)

private theorem chartNativeExteriorCoefficientCoordinates
    (hf : f.toRingHom.FormallyEtale) (z : (ΩC).exteriorPower (d)) :
    (nestedCanonicalResidualAffineSectionCoordinates S T (q) (hq)
      (chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf)).hom
      ((affineChartExteriorSectionsIso S (π) (q) (hq) (d)).hom
        (affineNativeExteriorCoefficientMap S (d) f z)) =
      chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
        (chartAffineOpenExteriorCoefficientMap S D E f hf
          ((affineNativeExteriorObjIso S C (d)).hom z)) := by
  let b := chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
  let z' := affineNativeExteriorCoefficientMap S (d) f z
  exact (nestedCanonicalResidualCoordinates_hom_exterior (q) (hq) b z').trans
    (congrArg b (chartNativeExteriorCoefficientObj_apply S D E f hf z))

private theorem chartRefinementSection_coordinates
    (hf : f.toRingHom.FormallyEtale)
    (U : U₀) (hU : (q).opensRange = (j) ''ᵁ U) (η : W) :
    (nestedCanonicalResidualAffineSectionCoordinates S T (q) (hq)
      (chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf)).hom
      (nestedCanonicalSheafChartRefinementSection S D E f hDE ix hs hn U hU η) =
      chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
        (chartAffineOpenExteriorCoefficientMap S D E f hf
          ((affineNativeExteriorObjIso S C (d)).hom ((κ).inv η))) := by
  let b := chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
  let g := (nestedCanonicalResidualAffineSectionCoordinates S T (q) (hq) b).hom
  exact (congrArg g (nestedCanonicalSheafChartRefinementSection_eq S D E f hDE ix hs hn U hU η)).trans
    (chartNativeExteriorCoefficientCoordinates S D E f hDE ix hs hn hf ((κ).inv η))

omit [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))] in
private theorem chartRefinementCoefficientDual (hf : f.toRingHom.FormallyEtale) (η : W) :
    letI : Algebra C T := f.toRingHom.toAlgebra
    chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
      (chartAffineOpenExteriorCoefficientMap S D E f hf
        ((affineNativeExteriorObjIso S C (d)).hom ((κ).inv η))) =
      (nestedChartResidualCoefficientMap_isBaseChange S D E hn f).toDual η := by
  let : Algebra C T := f.toRingHom.toAlgebra
  let a := (nestedCanonicalSheafChartModuleEquiv S D E hDE ix hs hn).toModuleIso
  let c := affineNativeExteriorObjIso S C (d)
  let hb := nestedChartResidualCoefficientMap_isBaseChange S D E hn f
  let b := chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
  exact moduleIso_trans_inv_apply_compare c a
    (fun w ↦ b (chartAffineOpenExteriorCoefficientMap S D E f hf w)) hb.toDual
    (chartNativeExteriorCoefficientDual S D E f hDE ix hs hn hf) η

/-- Reading the restriction of an affine generator of the native
canonical chart isomorphism amounts to extending its residual functional. -/
theorem nestedCanonicalSheafChartIsoOfSections_restrict_toOpen
    (hf : f.toRingHom.FormallyEtale)
    (U : U₀) (hU : (q).opensRange = (j) ''ᵁ U) (η : W) :
    letI : Algebra C T := f.toRingHom.toAlgebra
    (nestedCanonicalResidualAffineSectionCoordinates S T (q) (hq)
      (chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf)).hom
      (nestedCanonicalSheafChartRefinementSection S D E f hDE ix hs hn U hU η) =
      (nestedChartResidualCoefficientMap_isBaseChange S D E hn f).toDual η := by
  let : Algebra C T := f.toRingHom.toAlgebra
  exact (chartRefinementSection_coordinates S D E f hDE ix hs hn hf U hU η).trans
    (chartRefinementCoefficientDual S D E f hDE ix hs hn hf η)

end QtSelection.Geometry.MonomialChart.Atlas
