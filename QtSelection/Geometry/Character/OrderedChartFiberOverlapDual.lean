import QtSelection.Geometry.Character.OrderedChartAlternateTransition
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantOverlap

/-!
# The relative dual transition on actual Ferrers overlaps

Two Ferrers descriptions of the same affine family give its same ordered
fibre. The comparison preserves labelled coordinates, and its transition
for alternation is the Ferrers change-of-basis determinant.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
variable (D E : FerrersIndex.{u} n) (hn : 0 < n) (T : Type u) [CommRing T]
variable [Algebra (CoordinateRing S (ferrersWords D)) T]
variable [Algebra (CoordinateRing S (ferrersWords E)) T]


local notation "CD" => CoordinateRing S (ferrersWords D)
local notation "CE" => CoordinateRing S (ferrersWords E)
local notation "VD" => orderedChartFiberRing S D T
local notation "VE" => orderedChartFiberRing S E T

variable (h : Spec.algebraMap (CoordinateRing S (ferrersWords D)) T ≫ ferrersChartInclusion S hn D =
  Spec.algebraMap (CoordinateRing S (ferrersWords E)) T ≫ ferrersChartInclusion S hn E)

private theorem pullbackComparison_fst {A B X P Q : Scheme.{u}}
    {a a' : A ⟶ X} (b : B ⟶ X) (h : a = a')
    (i : pullback a b ≅ P) (j : pullback a' b ≅ Q) :
    (i.symm ≪≫ pullback.congrHom h rfl ≪≫ j).hom ≫ j.inv ≫ pullback.fst a' b =
      i.inv ≫ pullback.fst a b := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]

private theorem pullbackComparison_snd {A B X P Q : Scheme.{u}}
    {a a' : A ⟶ X} (b : B ⟶ X) (h : a = a')
    (i : pullback a b ≅ P) (j : pullback a' b ≅ Q) :
    (i.symm ≪≫ pullback.congrHom h rfl ≪≫ j).hom ≫ j.inv ≫ pullback.snd a' b =
      i.inv ≫ pullback.snd a b := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]

private def orderedChartFiberOverlapSpecIso : Spec (CommRingCat.of VD) ≅ Spec (CommRingCat.of VE) :=
  (isospectralChartFiberCoordinateIso S D T hn).symm ≪≫
    pullback.congrHom h rfl ≪≫ isospectralChartFiberCoordinateIso S E T hn

private theorem orderedChartFiberOverlapSpecIso_toBase :
    (orderedChartFiberOverlapSpecIso S D E hn T h).hom ≫ Spec.algebraMap T VE =
      Spec.algebraMap T VD := by
  let m := (orderedChartFiberOverlapSpecIso S D E hn T h).hom
  let i := isospectralChartFiberCoordinateIso S D T hn
  let j := isospectralChartFiberCoordinateIso S E T hn
  calc
    m ≫ Spec.algebraMap T VE = m ≫ j.inv ≫ pullback.fst _ _ :=
      congrArg (m ≫ ·) (isospectralChartFiberCoordinateIso_inv_fst S E T hn).symm
    _ = i.inv ≫ pullback.fst _ _ := pullbackComparison_fst (isospectralToHilbert S hn) h i j
    _ = Spec.algebraMap T VD := isospectralChartFiberCoordinateIso_inv_fst S D T hn

private theorem orderedChartFiberOverlapSpecIso_toOrdered :
    (orderedChartFiberOverlapSpecIso S D E hn T h).hom ≫
        Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom S E T)) =
      Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom S D T)) := by
  let m := (orderedChartFiberOverlapSpecIso S D E hn T h).hom
  let i := isospectralChartFiberCoordinateIso S D T hn
  let j := isospectralChartFiberCoordinateIso S E T hn
  let f := isospectralToOrderedPoints S hn
  calc
    m ≫ Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom S E T)) =
        m ≫ j.inv ≫ pullback.snd _ _ ≫ f :=
      congrArg (m ≫ ·) (isospectralChartFiberCoordinateIso_inv_toOrderedPoints S E T hn).symm
    _ = i.inv ≫ pullback.snd _ _ ≫ f := by
      have hp : m ≫ j.inv ≫ pullback.snd _ _ = i.inv ≫ pullback.snd _ _ :=
        pullbackComparison_snd (isospectralToHilbert S hn) h i j
      calc
        _ = (m ≫ j.inv ≫ pullback.snd _ _) ≫ f := by simp only [Category.assoc]
        _ = (i.inv ≫ pullback.snd _ _) ≫ f := congrArg (· ≫ f) hp
        _ = _ := Category.assoc _ _ _
    _ = _ := isospectralChartFiberCoordinateIso_inv_toOrderedPoints S D T hn

private def orderedChartFiberOverlapRingIso : CommRingCat.of VE ≅ CommRingCat.of VD :=
  (Scheme.Spec.preimageIso (orderedChartFiberOverlapSpecIso S D E hn T h)).unop

private theorem orderedChartFiberOverlapRingIso_Spec :
    Spec.map (orderedChartFiberOverlapRingIso S D E hn T h).hom =
      (orderedChartFiberOverlapSpecIso S D E hn T h).hom := by
  simp [orderedChartFiberOverlapRingIso, ← Scheme.Spec_map]

/-- The two actual ordered affine fibres of one classifying point
identify as algebras over their common coefficient ring. -/
def orderedChartFiberOverlapEquiv : VE ≃ₐ[T] VD :=
  AlgEquiv.ofRingEquiv (f := (orderedChartFiberOverlapRingIso S D E hn T h).commRingCatIsoToRingEquiv)
    (fun t ↦ by
      let g := (orderedChartFiberOverlapRingIso S D E hn T h).hom
      have hg : CommRingCat.ofHom (algebraMap T VE) ≫ g = CommRingCat.ofHom (algebraMap T VD) := by
        apply Spec.map_injective
        rw [Spec.map_comp, orderedChartFiberOverlapRingIso_Spec]
        exact orderedChartFiberOverlapSpecIso_toBase S D E hn T h
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg) t)

/-- The spectrum of the affine overlap equivalence preserves the
projection to the common base of the ordered fibre. -/
@[reassoc]
theorem orderedChartFiberOverlapEquiv_specMap_fst :
    Spec.map (CommRingCat.ofHom (orderedChartFiberOverlapEquiv S D E hn T h).toRingHom) ≫
      Spec.algebraMap T VE = Spec.algebraMap T VD := by
  have he : Spec.map (CommRingCat.ofHom (orderedChartFiberOverlapEquiv S D E hn T h).toRingHom) =
      (orderedChartFiberOverlapSpecIso S D E hn T h).hom :=
    orderedChartFiberOverlapRingIso_Spec S D E hn T h
  rw [he]
  exact orderedChartFiberOverlapSpecIso_toBase S D E hn T h

/-- The same equivalence preserves the projection to the actual
isospectral Hilbert scheme. -/
@[reassoc]
theorem orderedChartFiberOverlapEquiv_specMap_snd :
    Spec.map (CommRingCat.ofHom (orderedChartFiberOverlapEquiv S D E hn T h).toRingHom) ≫
      (isospectralChartFiberCoordinateIso S E T hn).inv ≫ pullback.snd _ _ =
      (isospectralChartFiberCoordinateIso S D T hn).inv ≫ pullback.snd _ _ := by
  have he : Spec.map (CommRingCat.ofHom (orderedChartFiberOverlapEquiv S D E hn T h).toRingHom) =
      (orderedChartFiberOverlapSpecIso S D E hn T h).hom :=
    orderedChartFiberOverlapRingIso_Spec S D E hn T h
  rw [he]
  exact pullbackComparison_snd (isospectralToHilbert S hn) h
    (isospectralChartFiberCoordinateIso S D T hn) (isospectralChartFiberCoordinateIso S E T hn)

theorem orderedChartFiberOverlapEquiv_ordered (q : OrderedCoordinateRing S n) :
    orderedChartFiberOverlapEquiv S D E hn T h (orderedChartFiberProjectionRingHom S E T q) =
      orderedChartFiberProjectionRingHom S D T q := by
  let g := (orderedChartFiberOverlapRingIso S D E hn T h).hom
  have hg : CommRingCat.ofHom (orderedChartFiberProjectionRingHom S E T) ≫ g =
      CommRingCat.ofHom (orderedChartFiberProjectionRingHom S D T) := by
    apply Spec.map_injective
    rw [Spec.map_comp, orderedChartFiberOverlapRingIso_Spec]
    exact orderedChartFiberOverlapSpecIso_toOrdered S D E hn T h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg) q

theorem orderedChartFiberOverlapEquiv_coordinate (i : OrderedLabel.{u} n × Bool) :
    orderedChartFiberOverlapEquiv S D E hn T h (orderedChartFiberCoordinate S E T i) =
      orderedChartFiberCoordinate S D T i :=
  orderedChartFiberOverlapEquiv_ordered S D E hn T h (X i)

private theorem orderedChartFiberOverlapEquiv_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) (x : VE) :
    orderedChartFiberOverlapEquiv S D E hn T h (orderedChartFiberRelabel S E T σ x) =
      orderedChartFiberRelabel S D T σ (orderedChartFiberOverlapEquiv S D E hn T h x) := by
  let l := (orderedChartFiberOverlapEquiv S D E hn T h).toAlgHom
  let v := orderedChartFiberEval S E T
  have he : (l.comp (orderedChartFiberRelabel S E T σ)).comp v =
      ((orderedChartFiberRelabel S D T σ).comp l).comp v := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, v, orderedChartFiberEval, MvPolynomial.aeval_X,
      orderedChartFiberRelabel_coordinate, l, AlgEquiv.toAlgHom_apply,
      orderedChartFiberOverlapEquiv_coordinate]
  obtain ⟨q, rfl⟩ := orderedChartFiberEval_surjective S E T x
  exact DFunLike.congr_fun he q

omit [Algebra ℚ S] in
private theorem affineOrderedChartFiberVandermonde_eq_polynomial (F : FerrersIndex.{u} n)
    [Algebra (CoordinateRing S (ferrersWords F)) T] :
    affineOrderedChartFiberVandermonde S F hn T =
      orderedChartFiberProjectionRingHom S F T (orderedPolynomialAlternant S (ferrersWords F)) :=
  congrArg (Algebra.TensorProduct.includeRight :
    reducedOrderedChartRing S F →ₐ[CoordinateRing S (ferrersWords F)] orderedChartFiberRing S F T)
    (reducedOrderedChartVandermonde_eq_alternant S F hn)

omit [Algebra ℚ S] in
/-- Scalar faithfulness of a chart's alternant persists under flat
coefficient extension. -/
theorem affineOrderedChartFiberVandermonde_faithful_of_flat [Module.Flat CD T]
    (hV : Function.Injective (fun r : CD ↦ r • reducedOrderedChartVandermonde S D hn)) :
    Function.Injective (fun r : T ↦ r • affineOrderedChartFiberVandermonde S D hn T) := by
  let f : CD →ₗ[CD] reducedOrderedChartRing S D :=
    LinearMap.id.smulRight (reducedOrderedChartVandermonde S D hn)
  let r := TensorProduct.AlgebraTensorModule.rid CD T T
  have h := (Module.Flat.lTensor_preserves_injective_linearMap (M := T) f hV).comp r.symm.injective
  have he : ((f.lTensor T) ∘ r.symm) = fun t : T ↦ t • affineOrderedChartFiberVandermonde S D hn T := by
    funext t
    have hr : r.symm t = t ⊗ₜ[CD] (1 : CD) := by
      apply r.injective
      rw [LinearEquiv.apply_symm_apply, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]
    change (f.lTensor T) (r.symm t) = t • ((1 : T) ⊗ₜ[CD] reducedOrderedChartVandermonde S D hn)
    rw [hr, LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [f, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  rwa [← he]

/-- The dual generator on an actual Ferrers overlap transforms by the
inverse of the distinguished alternant's transition. -/
theorem orderedChartFiberAlternate_overlap_of_vandermonde
    (a : reducedOrderedChartRing S D →ₗ[CD] CD)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D)
    (b : reducedOrderedChartRing S E →ₗ[CE] CE)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom S E hn).toLinearMap = orderedChartAlternate S E)
    (hV : Function.Injective (fun r : T ↦ r • affineOrderedChartFiberVandermonde S D hn T)) :
    (Module.Dual.baseChange T a).comp (orderedChartFiberOverlapEquiv S D E hn T h).toLinearMap =
      algebraMap CD T (overlapDeterminant S (ferrersWords D) (ferrersWords E)) •
        Module.Dual.baseChange T b := by
  apply orderedChartFiberAlternate_transition S D hn T E a ha b hb _
    (orderedChartFiberOverlapEquiv_relabel S D E hn T h) _
    _ hV
  let e := orderedChartFiberOverlapEquiv S D E hn T h
  let i : reducedOrderedChartRing S D →ₐ[CD] VD := Algebra.TensorProduct.includeRight
  let δ := overlapDeterminant S (ferrersWords D) (ferrersWords E)
  change e (affineOrderedChartFiberVandermonde S E hn T) =
    (algebraMap CD T δ) • i (reducedOrderedChartVandermonde S D hn)
  calc
    _ = e (orderedChartFiberProjectionRingHom S E T (orderedPolynomialAlternant S (ferrersWords E))) :=
      congrArg e (affineOrderedChartFiberVandermonde_eq_polynomial S hn T E)
    _ = orderedChartFiberProjectionRingHom S D T (orderedPolynomialAlternant S (ferrersWords E)) :=
      orderedChartFiberOverlapEquiv_ordered S D E hn T h _
    _ = _ := by
      change i (reducedOrderedChartOrderedHom S D (orderedPolynomialAlternant S (ferrersWords E))) =
        (algebraMap CD T δ) • i (reducedOrderedChartVandermonde S D hn)
      rw [← reducedOrderedChartVandermonde_mul_overlapDeterminant S D hn, map_mul, mul_comm, i.commutes]
      let v : VD := i (reducedOrderedChartVandermonde S D hn)
      exact (congrArg (· * v) (IsScalarTower.algebraMap_apply CD T VD δ)).trans
        (Algebra.smul_def (algebraMap CD T δ) v).symm

/-- Flat coefficient extension preserves the scalar faithfulness needed
for the transition of the dual generator. -/
theorem orderedChartFiberAlternate_overlap
    (a : reducedOrderedChartRing S D →ₗ[CD] CD)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D)
    (b : reducedOrderedChartRing S E →ₗ[CE] CE)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom S E hn).toLinearMap = orderedChartAlternate S E)
    [Module.Flat CD T]
    (hV : Function.Injective (fun r : CD ↦ r • reducedOrderedChartVandermonde S D hn)) :
    (Module.Dual.baseChange T a).comp (orderedChartFiberOverlapEquiv S D E hn T h).toLinearMap =
      algebraMap CD T (overlapDeterminant S (ferrersWords D) (ferrersWords E)) •
        Module.Dual.baseChange T b :=
  orderedChartFiberAlternate_overlap_of_vandermonde S D E hn T h a ha b hb
    (affineOrderedChartFiberVandermonde_faithful_of_flat S D hn T hV)

end QtSelection.Geometry.Character
