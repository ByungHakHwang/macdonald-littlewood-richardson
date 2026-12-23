import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCotangentAffineOpen
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedCanonicalProjectiveOverlap

/-!
# Canonical-residual evaluation on a common affine refinement
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator TraceBridge Representable QtSelection.Algebra

universe u

private abbrev chartTopDegree {ι κ : Type u} [Fintype ι] (_ : Option ι ≃ κ) : ℕ :=
  2 * (1 + Fintype.card ι)

variable (S : Type u) [CommRing S] [rat : Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n) {R : Type u} [CommRing R] [Algebra S R]
  (f : AlgHom S (nestedChartRing S D E) R) (hf : f.toRingHom.FormallyEtale)

local notation "P" => adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) f
local notation "top" => chartTopDegree ix
local notation "Big[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint T))
local notation "Small[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint T))

/-- The top differential of the common affine coefficient ring evaluates
against the residual quotient line in the given compatible frame. -/
def chartAffineOpenCanonicalEquiv (hf : f.toRingHom.FormallyEtale)
    (hDE : D.down.val.cells ⊆ E.down.val.cells) :
    ⋀[R]^(2 * (n + 1)) (KaehlerDifferential S R) ≃ₗ[R] Dual R (AdaptedResidualLine P) := by
  have hd : 2 * (n + 1) = top := by simp [Nat.add_comm]
  exact (projectiveExteriorDegreeIso hd).trans
    ((exteriorMapEquiv top (chartAffineOpenCotangentEquiv S D E hDE ix hs hn f hf)).trans
      (adaptedCotangentDeterminantProjective P))

section Overlap

variable (D' : FerrersIndex.{u} n) (E' : FerrersIndex.{u} (n + 1))
  (ix' : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs' : ∀ i : ULift.{u} (Fin n), ferrersWords E' (ix' (some i)) = ferrersWords D' i)
  (g : AlgHom S (nestedChartRing S D' E') R) (hg : g.toRingHom.FormallyEtale)
  (hfg : nestedChartAmbientPoint S D E hn (Nat.succ_pos n) f = nestedChartAmbientPoint S D' E' hn (Nat.succ_pos n) g)

local notation "Q" => adaptedNestedChartPointEquiv S D' E' ix' hs' hn (Nat.succ_pos n) g

include hfg in
omit rat in
/-- Both dual-number points are the restriction of the same dual-number
point of the refinement. -/
theorem chartAffineOpenDualPoint_overlap (δ : Derivation S R R) :
    nestedChartAmbientPoint S D E hn (Nat.succ_pos n)
        (dualPointOfDerivation f (chartRestrictDerivation S D E f δ)) =
      nestedChartAmbientPoint S D' E' hn (Nat.succ_pos n)
        (dualPointOfDerivation g (chartRestrictDerivation S D' E' g δ)) := by
  let idR := AlgHom.id S R
  let d : PointDerivation idR := δ
  let u := dualPointOfDerivation idR d
  have h₁ : dualPointOfDerivation f (chartRestrictDerivation S D E f δ) = u.comp f :=
    AlgHom.ext (fun _ ↦ rfl)
  have h₂ : dualPointOfDerivation g (chartRestrictDerivation S D' E' g δ) = u.comp g :=
    AlgHom.ext (fun _ ↦ rfl)
  have hmap {C : Type u} [CommRing C] [Algebra S C] (a : C →ₐ[S] R) :
      Spec.map (CommRingCat.ofHom (u.comp a).toRingHom) =
        Spec.map (CommRingCat.ofHom u.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) := by
    change Spec.map (CommRingCat.ofHom (u.toRingHom.comp a.toRingHom)) = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [h₁, h₂, nestedChartAmbientPoint, hmap, Category.assoc]
  exact congrArg (fun k ↦ Spec.map (CommRingCat.ofHom u.toRingHom) ≫ k) hfg

private def affineOpenGaugeTransition
    (hLarge : Big[P] = Big[Q]) (hSmall : Small[P] = Small[Q]) :
    AdaptedDirectionSlice P ≃ₗ[R] AdaptedDirectionSlice Q :=
  adaptedGaugeSliceTransition (R := R) (ι := ULift.{u} (Fin n)) (κ := ULift.{u} (Fin n))
    P Q hLarge hSmall

private def affineOpenResidualTransition
    (hLarge : Big[P] = Big[Q]) (hSmall : Small[P] = Small[Q]) :
    AdaptedResidualLine P ≃ₗ[R] AdaptedResidualLine Q :=
  adaptedResidualLineTransition (R := R) (ι := ULift.{u} (Fin n)) (κ := ULift.{u} (Fin n))
    P Q hLarge hSmall

local notation "w" => affineOpenGaugeTransition S D E ix hs hn f D' E' ix' hs' g
local notation "u" => affineOpenResidualTransition S D E ix hs hn f D' E' ix' hs' g

include hfg in
omit rat in
/-- The actual derivation of the refinement gives the same tangent under
the intrinsic transition between its two compatible frames. -/
theorem chartAffineOpenTangentEquiv_overlap
    (hLarge : Big[P] = Big[Q]) (hSmall : Small[P] = Small[Q]) (δ : Derivation S R R) :
    (w hLarge hSmall) (chartAffineOpenTangentEquiv S D E ix hs hn f hf δ) =
      chartAffineOpenTangentEquiv S D' E' ix' hs' hn g hg δ := by
  have ha := chartAffineOpenTangentEquiv_apply S D E ix hs hn f hf δ
  have hb := chartAffineOpenTangentEquiv_apply S D' E' ix' hs' hn g hg δ
  have hc := chartPointDerivationLinearEquivSlice_overlap S D E ix hs hn (Nat.succ_pos n)
    D' E' ix' hs' f g hfg
    (chartRestrictDerivation S D E f δ) (chartRestrictDerivation S D' E' g δ)
    (chartAffineOpenDualPoint_overlap S D E hn f D' E' g hfg δ)
  exact (congrArg (w hLarge hSmall) ha).trans (hc.trans hb.symm)

set_option maxHeartbeats 3000000 in
include hfg in
/-- The native relative cotangent of the same affine refinement has the
dual transition of the adapted tangent coordinates. -/
theorem chartAffineOpenCotangentEquiv_overlap
    (hLarge : Big[P] = Big[Q]) (hSmall : Small[P] = Small[Q])
    (hDE : D.down.val.cells ⊆ E.down.val.cells) (hDE' : D'.down.val.cells ⊆ E'.down.val.cells)
    (z : KaehlerDifferential S R) :
    chartAffineOpenCotangentEquiv S D' E' hDE' ix' hs' hn g hg z =
      (w hLarge hSmall).symm.dualMap (chartAffineOpenCotangentEquiv S D E hDE ix hs hn f hf z) := by
  apply LinearMap.ext
  intro x
  obtain ⟨δ, rfl⟩ := (chartAffineOpenTangentEquiv S D' E' ix' hs' hn g hg).surjective x
  have ha := chartAffineOpenCotangentEquiv_apply S D E hDE ix hs hn f hf z δ
  have hb := chartAffineOpenCotangentEquiv_apply S D' E' hDE' ix' hs' hn g hg z δ
  have hc := chartAffineOpenTangentEquiv_overlap S D E ix hs hn f hf
    D' E' ix' hs' g hg hfg hLarge hSmall δ
  have hd := congrArg (w hLarge hSmall).symm hc
  rw [LinearEquiv.symm_apply_apply] at hd
  change _ = chartAffineOpenCotangentEquiv S D E hDE ix hs hn f hf z
    ((w hLarge hSmall).symm (chartAffineOpenTangentEquiv S D' E' ix' hs' hn g hg δ))
  exact hb.trans (ha.symm.trans (congrArg _ hd))

include hfg in
/-- The canonical form and the residual line have frame-independent
evaluation on the common affine refinement. -/
theorem chartAffineOpenCanonicalEquiv_overlap
    (hLarge : Big[P] = Big[Q]) (hSmall : Small[P] = Small[Q])
    (hDE : D.down.val.cells ⊆ E.down.val.cells) (hDE' : D'.down.val.cells ⊆ E'.down.val.cells)
    (z : ⋀[R]^(2 * (n + 1)) (KaehlerDifferential S R)) (y : AdaptedResidualLine P) :
    chartAffineOpenCanonicalEquiv S D' E' ix' hs' hn g hg hDE' z ((u hLarge hSmall) y) =
      chartAffineOpenCanonicalEquiv S D E ix hs hn f hf hDE z y := by
  let c := chartAffineOpenCotangentEquiv S D E hDE ix hs hn f hf
  let c' := chartAffineOpenCotangentEquiv S D' E' hDE' ix' hs' hn g hg
  have h : c'.toLinearMap = (w hLarge hSmall).symm.dualMap.toLinearMap.comp c.toLinearMap :=
    LinearMap.ext (chartAffineOpenCotangentEquiv_overlap S D E ix hs hn f hf
      D' E' ix' hs' g hg hfg hLarge hSmall hDE hDE')
  let hd : 2 * (n + 1) = top := by simp [Nat.add_comm]
  let a := projectiveExteriorDegreeIso hd z
  let t := exteriorPower.map top c.toLinearMap a
  let gDual := (w hLarge hSmall).symm.dualMap.toLinearMap
  let ell := u hLarge hSmall
  let yQ := ell y
  let φ : Dual R (AdaptedResidualLine P) := adaptedCotangentDeterminantProjective P t
  have hForm : exteriorPower.map top c'.toLinearMap a = exteriorPower.map top gDual t :=
    (congrArg (fun F ↦ exteriorPower.map top F a) h).trans
      (LinearMap.congr_fun (exteriorPower.map_comp c.toLinearMap gDual) a)
  have hNat : adaptedCotangentDeterminantProjective Q (exteriorPower.map top gDual t) =
      ell.symm.dualMap φ :=
    adaptedCotangentDeterminantProjective_natural P Q hLarge hSmall t
  have hEval : ell.symm.dualMap φ yQ = φ y :=
    (LinearEquiv.dualMap_apply ell.symm φ yQ).trans
      (congrArg (fun x : AdaptedResidualLine P ↦ φ x) (ell.symm_apply_apply y))
  change adaptedCotangentDeterminantProjective Q (exteriorPower.map top c'.toLinearMap a) yQ =
    adaptedCotangentDeterminantProjective P t y
  exact (congrArg (fun x ↦ adaptedCotangentDeterminantProjective Q x yQ) hForm).trans
    ((congrArg (fun p : Dual R (AdaptedResidualLine Q) ↦ p yQ) hNat).trans hEval)

end Overlap

end QtSelection.Geometry.MonomialChart.Atlas
