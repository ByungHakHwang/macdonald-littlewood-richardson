import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerInvariantChart
import QtSelection.Geometry.Replication.AffineFactorIsomorphism

/-!
# Invariant charts as actual open immersions
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily QuadraticChart

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "Y" => fixedLargerNested S A G
local notation "p" => fixedLargerNestedToBase S A G
local notation "j" => fixedLargerInvariantChartMap S A G basis i
local notation "Coord" => InvariantLineChartRing (residualSublineShiftMatrix G (fun _ ↦ 0) basis) i
set_option hygiene true

variable (S A : Type u) [CommRing S] [CommRing A] [Algebra S A] {n : ℕ}
  (G : AffineFamily PlaneVar A (n + 1))
  {ι : Type u} [Fintype ι] [DecidableEq ι]
  (basis : Module.Basis ι A (Plane (R := A) ⧸ G.ideal)) (i : ι)

section Test

variable {T : Type u} [CommRing T] [Algebra S T] [Algebra A T] [IsScalarTower S A T]
  (a : FixedLargerNestedPoint S A G T)

local notation "L" => invariantResidualCoordinateLine G basis (fixedLargerNestedPointEquivSubfamily S A G T a)

/-- On an affine test scheme this is the open where the chosen coordinate
trivializes the contained family's residual line. -/
abbrev fixedLargerInvariantChartLocus : (Spec (CommRingCat.of T)).Opens :=
  lineCoordinateOpen (L).line i

local notation "U" => fixedLargerInvariantChartLocus S A G basis i a

private theorem fixedLargerInvariantChartPullback_factor (V : CommRingCat.{u})
    (w : Spec V ⟶ Spec (CommRingCat.of T)) :
    (∃! x : Spec V ⟶ pullback j a.val, x ≫ pullback.snd j a.val = w) ↔
      ∃! x : Spec V ⟶ (U).toScheme, x ≫ (U).ι = w := by
  let r : T →+* V := (Spec.preimage w).hom
  let : Algebra T V := r.toAlgebra
  let : Algebra A V := (r.comp (algebraMap A T)).toAlgebra
  let : Algebra S V := ((algebraMap A V).comp (algebraMap S A)).toAlgebra
  let : IsScalarTower A T V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower S A V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : T →ₐ[A] V := IsScalarTower.toAlgHom A T V
  have hw : Spec.map (CommRingCat.ofHom r) = w := Spec.map_preimage w
  have ha : (w ≫ a.val) ≫ p = Spec.algebraMap A V := by
    rw [Category.assoc, a.property, ← hw]
    exact (Spec.map_comp _ _).symm
  let aV : FixedLargerNestedPoint S A G V := ⟨w ≫ a.val, ha⟩
  have hNat := fixedLargerNestedPointEquivSubfamily_baseChange_val S A G T g a
  let FV := fixedLargerNestedPointEquivSubfamily S A G V aV
  let FT := fixedLargerNestedPointEquivSubfamily S A G T a
  have hVal : FV.val = FT.val.baseChange (algebraMap T V) := by
    have hOver : (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ a.val) ≫ p =
        Spec.algebraMap A V := by rw [show Spec.map (CommRingCat.ofHom g.toRingHom) = w from hw]; exact ha
    let a' : FixedLargerNestedPoint S A G V := ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ a.val, hOver⟩
    have he : a' = aV := Subtype.ext (congrArg (· ≫ a.val) hw)
    change (fixedLargerNestedPointEquivSubfamily S A G V a').val = _ at hNat
    change (fixedLargerNestedPointEquivSubfamily S A G V aV).val = FT.val.baseChange g.toRingHom
    rwa [he] at hNat
  have hF : (G.baseChange (algebraMap A V)).ideal ≤ (FT.val.baseChange (algebraMap T V)).ideal :=
    hVal ▸ FV.property
  have hSub : FV = (⟨FT.val.baseChange (algebraMap T V), hF⟩ : ContainedSubfamily (G.baseChange (algebraMap A V))) :=
    Subtype.ext hVal
  have hLine : (invariantResidualCoordinateLine G basis FV).line = lineBaseChange V (L).line := by
    rw [hSub]
    exact (invariantResidualCoordinateLine_baseChange G basis FT hF).symm
  have hLocus := lineCoordinate_baseChange_bijective_iff_factors (S := V) (L) i
  have hChart := fixedLargerInvariantChartMap_existsUnique_factor S A G basis V i aV
  rw [hLine] at hChart
  have hOpen : (∃! x : Spec V ⟶ (U).toScheme, x ≫ (U).ι = w) ↔
      Function.Bijective (lineCoordinate (lineBaseChange V (L).line) i) := by
    rw [← hw]
    exact hLocus.symm
  rw [hOpen, ← hChart]
  constructor
  · rintro ⟨x, hx, hu⟩
    let z := x ≫ pullback.fst j a.val
    have hz : z ≫ j = aV.val := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
    refine ⟨z, hz, fun y hy ↦ ?_⟩
    have he := hu (pullback.lift y w hy) (pullback.lift_snd _ _ _)
    change y = x ≫ pullback.fst j a.val
    rw [← he, pullback.lift_fst]
  · rintro ⟨z, hz, hu⟩
    refine ⟨pullback.lift z w hz, pullback.lift_snd _ _ _, ?_⟩
    intro x hx
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hu
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
    · rw [pullback.lift_snd]
      exact hx

/-- After an affine test morphism, the actual chart is the open locus of
its distinguished residual coordinate. -/
def fixedLargerInvariantChartPullbackIso :
    {e : pullback j a.val ≅ (U).toScheme // e.hom ≫ (U).ι = pullback.snd j a.val} := by
  let p₁ := pullback.fst j a.val
  let p₂ := pullback.snd j a.val
  have hl (V : CommRingCat.{u}) (x : Spec V ⟶ pullback j a.val) :
      ∃! y : Spec V ⟶ (U).toScheme, y ≫ (U).ι = x ≫ p₂ := by
    let w := x ≫ p₂
    let r : T →+* V := (Spec.preimage w).hom
    let : Algebra A V := (r.comp (algebraMap A T)).toAlgebra
    let : Algebra S V := ((algebraMap A V).comp (algebraMap S A)).toAlgebra
    let : IsScalarTower S A V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have ha : (w ≫ a.val) ≫ p = Spec.algebraMap A V := by
      rw [Category.assoc, a.property, ← Spec.map_preimage w]
      exact (Spec.map_comp _ _).symm
    let aV : FixedLargerNestedPoint S A G V := ⟨w ≫ a.val, ha⟩
    have hx : (x ≫ p₁) ≫ j = aV.val := by
      simp only [Category.assoc, p₁, p₂, w, aV, pullback.condition]
    have hCond := fixedLargerInvariantChartMap_factor_condition S A G basis V i aV (x ≫ p₁) hx
    obtain ⟨z, hz, hu⟩ := (fixedLargerInvariantChartMap_existsUnique_factor S A G basis V i aV).mpr hCond
    apply (fixedLargerInvariantChartPullback_factor S A G basis i a V w).mp
    refine ⟨x, rfl, fun x' hx' ↦ ?_⟩
    apply pullback.hom_ext
    · apply (hu _ ?_).trans (hu _ hx).symm
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx']
    · exact hx'
  have hr (V : CommRingCat.{u}) (x : Spec V ⟶ (U).toScheme) :
      ∃! y : Spec V ⟶ pullback j a.val, y ≫ p₂ = x ≫ (U).ι := by
    apply (fixedLargerInvariantChartPullback_factor S A G basis i a V (x ≫ (U).ι)).mpr
    exact ⟨x, rfl, fun z hz ↦ (cancel_mono (U).ι).mp hz⟩
  exact ⟨schemeIsoOfAffineFactors p₂ (U).ι hl hr, schemeIsoOfAffineFactors_hom_comp p₂ (U).ι hl hr⟩

end Test

/-- The invariant residual charts are open immersions into the true
fixed-larger nested incidence. -/
instance fixedLargerInvariantChartMap_isOpenImmersion : IsOpenImmersion j := by
  let W := (Y).affineOpenCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsOpenImmersion) W.openCover).mpr
  intro b
  let T := W.X b
  let a : Spec T ⟶ Y := W.f b
  let r : A →+* T := (Spec.preimage (a ≫ p)).hom
  let : Algebra A T := r.toAlgebra
  let : Algebra S T := (r.comp (algebraMap S A)).toAlgebra
  let : IsScalarTower S A T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let atest : FixedLargerNestedPoint S A G T := ⟨a, (Spec.map_preimage _).symm⟩
  let e := fixedLargerInvariantChartPullbackIso S A G basis i atest
  change IsOpenImmersion (pullback.snd j a)
  rw [← e.property]
  infer_instance

omit i in
/-- Every point of the fixed-larger incidence has a nonzero residual coordinate
over its residue field. -/
theorem fixedLargerInvariantChartMap_jointlySurjective (y : Y) :
    ∃ i : ι, ∃ z : Spec (CommRingCat.of (InvariantLineChartRing
      (residualSublineShiftMatrix G (fun _ ↦ 0) basis) i)),
        fixedLargerInvariantChartMap S A G basis i z = y := by
  let k := (Y).residueField y
  let f : Spec (CommRingCat.of k) ⟶ Y := (Y).fromSpecResidueField y
  let : Algebra A k := (Spec.preimage (f ≫ p)).hom.toAlgebra
  let : Algebra S k := ((algebraMap A k).comp (algebraMap S A)).toAlgebra
  let : IsScalarTower S A k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let z : FixedLargerNestedPoint S A G k := ⟨f, (Spec.map_preimage _).symm⟩
  obtain ⟨i, hi⟩ := (invariantResidualCoordinateLine G basis
    (fixedLargerNestedPointEquivSubfamily S A G k z)).exists_chart_of_local
  obtain ⟨v, hv, _⟩ := (fixedLargerInvariantChartMap_existsUnique_factor S A G basis k i z).mpr hi
  let r : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  exact ⟨i, v r, (congrArg (fun a : Spec (CommRingCat.of k) ⟶ Y ↦ a r) hv).trans
    (Scheme.fromSpecResidueField_apply y r)⟩

omit i in
/-- The actual nested incidence is covered by the indicated polynomial quotient
spectra. -/
def fixedLargerInvariantChartOpenCover : (Y).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) ι
    (fun i ↦ Spec (CommRingCat.of (InvariantLineChartRing
      (residualSublineShiftMatrix G (fun _ ↦ 0) basis) i)))
    (fun i ↦ fixedLargerInvariantChartMap S A G basis i)
    (fixedLargerInvariantChartMap_jointlySurjective S A G basis) (fun _ ↦ inferInstance)

end QtSelection.Geometry.MonomialChart.Atlas
