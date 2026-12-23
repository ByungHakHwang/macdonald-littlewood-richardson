import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamily

/-!
# Affine charts of the plane over a classifying scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite TopologicalSpace
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane PlaneVar)

universe u

section AffineOpenCoordinates

variable {Y Z : Scheme.{u}} {B C : Type u} [CommRing B] [CommRing C]
  (b : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion b]

/-- The ring of sections on an affine image in the coordinates of its affine source. -/
def affineSpecOpenCoordinateIso : Γ(Y, b.opensRange) ≅ CommRingCat.of B :=
  let hb := isAffineOpen_opensRange b
  (Scheme.Spec.preimageIso (IsOpenImmersion.isoOfRangeEq b hb.fromSpec (by
    rw [hb.range_fromSpec]
    rfl))).unop

theorem affineSpecOpenCoordinateIso_Spec_map :
    Spec.map (affineSpecOpenCoordinateIso b).hom ≫ (isAffineOpen_opensRange b).fromSpec = b := by
  let hb := isAffineOpen_opensRange b
  let e := IsOpenImmersion.isoOfRangeEq b hb.fromSpec (by rw [hb.range_fromSpec]; rfl)
  have he : Spec.map (affineSpecOpenCoordinateIso b).hom = e.hom := by
    simp [affineSpecOpenCoordinateIso, e, ← Scheme.Spec_map]
  rw [he]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac b hb.fromSpec _

theorem affineSpecOpenCoordinateIso_comp (c : Spec (CommRingCat.of C) ⟶ Z) [IsOpenImmersion c]
    (p : Z ⟶ Y) (v : CommRingCat.of B ⟶ CommRingCat.of C)
    (hc : c ≫ p = Spec.map v ≫ b) (hbc : c.opensRange ≤ p ⁻¹ᵁ b.opensRange) :
    p.appLE b.opensRange c.opensRange hbc ≫ (affineSpecOpenCoordinateIso c).hom =
      (affineSpecOpenCoordinateIso b).hom ≫ v := by
  apply Spec.map_injective
  rw [← cancel_mono (isAffineOpen_opensRange b).fromSpec]
  simp only [Spec.map_comp, Category.assoc, affineSpecOpenCoordinateIso_Spec_map]
  rw [IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_opensRange b) (isAffineOpen_opensRange c) hbc,
      ← Category.assoc, affineSpecOpenCoordinateIso_Spec_map, hc]

end AffineOpenCoordinates

private theorem opensHomOfLE_eqToHom {Y : Scheme.{u}} {I J : Y.Opens} (e : I = J) :
    (homOfLE e.le : I ⟶ J) = eqToHom e := by
  subst J
  rfl

variable (S : Type u) [CommRing S] {X : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of S))
  {R : Type u} [CommRing R] [Algebra S R] (j : Spec (CommRingCat.of R) ⟶ X)
  (h : j ≫ a = Spec.algebraMap S R)

local notation "Ambient" => hilbertPlaneOver S a
local notation "PS" => Plane (R := S)
local notation "PR" => Plane (R := R)
local notation "π" => pullback.fst a (Spec.algebraMap S PS)
local notation "π₂" => pullback.snd a (Spec.algebraMap S PS)

private def planeTensorToPolynomial : Spec (CommRingCat.of PR) ⟶
    pullback (Spec.algebraMap S R) (Spec.algebraMap S PS) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.algebraTensorAlgEquiv (σ := PlaneVar) S R).toRingHom) ≫
    (pullbackSpecIso S R PS).inv

private instance : IsIso (planeTensorToPolynomial S (R := R)) := by
  unfold planeTensorToPolynomial
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := PlaneVar) S R).toRingEquiv.toCommRingCatIso
  change IsIso (Spec.map e.hom ≫ (pullbackSpecIso S R PS).inv)
  infer_instance

private def planeChartPullbackMap : pullback (Spec.algebraMap S R) (Spec.algebraMap S PS) ⟶ Ambient :=
  pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp)

/-- The polynomial-coordinate chart of the plane over an affine point. -/
def hilbertPlaneAffineChart : Spec (CommRingCat.of PR) ⟶ Ambient :=
  planeTensorToPolynomial S ≫ planeChartPullbackMap S a j h

instance [IsOpenImmersion j] : IsOpenImmersion (hilbertPlaneAffineChart S a j h) := by
  unfold hilbertPlaneAffineChart planeChartPullbackMap
  infer_instance

@[reassoc (attr := simp)]
theorem hilbertPlaneAffineChart_fst :
    hilbertPlaneAffineChart S a j h ≫ π = Spec.algebraMap R PR ≫ j := by
  simp only [hilbertPlaneAffineChart, Category.assoc, planeChartPullbackMap, pullback.map,
    pullback.lift_fst, planeTensorToPolynomial, pullbackSpecIso_inv_fst'_assoc]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  apply congrArg (fun g : R →+* PR ↦ Spec.map (CommRingCat.ofHom g) ≫ j)
  exact (MvPolynomial.algebraTensorAlgEquiv (σ := PlaneVar) S R).toAlgHom.comp_algebraMap

@[reassoc (attr := simp)]
theorem hilbertPlaneAffineChart_snd :
    hilbertPlaneAffineChart S a j h ≫ π₂ =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := PlaneVar) (algebraMap S R))) := by
  simp only [hilbertPlaneAffineChart, Category.assoc, planeChartPullbackMap, pullback.map,
    pullback.lift_snd, Category.comp_id, planeTensorToPolynomial, pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun g : PS →+* PR ↦ Spec.map (CommRingCat.ofHom g))
  apply RingHom.ext
  intro p
  change MvPolynomial.algebraTensorAlgEquiv (σ := PlaneVar) S R ((1 : R) ⊗ₜ[S] p) = _
  simp

theorem hilbertPlaneAffineChart_opensRange [IsOpenImmersion j] :
    (hilbertPlaneAffineChart S a j h).opensRange = π ⁻¹ᵁ j.opensRange := by
  let e := (pullback.congrHom h.symm rfl).hom ≫
    (pullbackRightPullbackFstIso a (Spec.algebraMap S PS) j).inv
  have he : planeChartPullbackMap S a j h = e ≫ pullback.snd j π := by
    apply pullback.hom_ext
    · simp [e, planeChartPullbackMap, pullback.congrHom_hom, pullback.map, Category.assoc]
    · simp [e, planeChartPullbackMap, pullback.congrHom_hom, pullback.map, Category.assoc]
  apply TopologicalSpace.Opens.ext
  change Set.range (hilbertPlaneAffineChart S a j h) = _
  rw [hilbertPlaneAffineChart, he]
  let _ : IsIso e := by dsimp [e]; infer_instance
  simp only [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Hom.opensRange_pullbackSnd]

theorem hilbertPlaneEvaluation_affineChart_comp :
    (hilbertPlaneEvaluation S a (hilbertPlaneAffineChart S a j h)).comp
        (MvPolynomial.map (σ := PlaneVar) (algebraMap R PR)) =
      RingHom.id PR := by
  rw [hilbertPlaneEvaluation_eq_of_snd S a _
    (MvPolynomial.map (σ := PlaneVar) (algebraMap S R)) (hilbertPlaneAffineChart_snd S a j h)]
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [MvPolynomial.algebraMap_eq]
  · intro v
    simp

section AffineOpen

variable [IsOpenImmersion j]

local notation "chart" => hilbertPlaneAffineChart S a j h

/-- The affine image of the displayed polynomial-coordinate chart. -/
def hilbertPlaneAffineOpen : Scheme.affineOpens Ambient :=
  ⟨(chart).opensRange, isAffineOpen_opensRange chart⟩

local notation "U" => hilbertPlaneAffineOpen S a j h
private theorem planeAffineOpen_isAffine : IsAffineOpen (U).1 := (U).2
local notation "hU" => planeAffineOpen_isAffine S a j h

/-- The section ring on the plane chart, expressed in its polynomial coordinates. -/
def hilbertPlaneAffineCoordinateIso : Γ(Ambient, (U).1) ≅ CommRingCat.of PR :=
  affineSpecOpenCoordinateIso chart

theorem hilbertPlaneAffineCoordinateIso_Spec_map :
    Spec.map (hilbertPlaneAffineCoordinateIso S a j h).hom ≫ (hU).fromSpec = chart :=
  affineSpecOpenCoordinateIso_Spec_map chart

/-- On a polynomial-coordinate affine chart over `j`, the universal ideal
is precisely the ideal of the family classified by the affine chart point. -/
theorem hilbertUniversalFamilyIdeal_affineChart {l : ℕ} (f : X ⟶ hilbertScheme S l) :
    ((hilbertUniversalFamilyIdeal S a f).ideal (U)).map
        (hilbertPlaneAffineCoordinateIso S a j h).hom.hom =
      (familyOfAffineHilbertPoint S l (j ≫ f)).ideal := by
  let g := (hilbertPlaneAffineCoordinateIso S a j h).hom
  have hg : Spec.map (CommRingCat.ofHom g.hom) ≫ (hU).fromSpec = chart :=
    hilbertPlaneAffineCoordinateIso_Spec_map S a j h
  change (((familyOfAffineHilbertPoint S l ((hU).fromSpec ≫ π ≫ f)).ideal).map
      (hilbertPlaneEvaluation S a (hU).fromSpec)).map g.hom = _
  rw [Ideal.map_map, ← hilbertPlaneEvaluation_comp, ← Ideal.map_map, ← AffineFamily.baseChange_ideal,
    ← familyOfAffineHilbertPoint_baseChange]
  rw [← Category.assoc (Spec.map (CommRingCat.ofHom g.hom)) (hU).fromSpec,
    hg, hilbertPlaneAffineChart_fst_assoc, familyOfAffineHilbertPoint_baseChange,
    AffineFamily.baseChange_ideal, Ideal.map_map, hilbertPlaneEvaluation_affineChart_comp, Ideal.map_id]

theorem hilbertUniversalFamilyAffine_preimage {l : ℕ} (f : X ⟶ hilbertScheme S l) :
    (hilbertUniversalFamilyToBase S a f) ⁻¹ᵁ j.opensRange =
      (hilbertUniversalFamilyIdeal S a f).subschemeι ⁻¹ᵁ (U).1 := by
  change ((hilbertUniversalFamilyIdeal S a f).subschemeι ≫ π) ⁻¹ᵁ j.opensRange =
    (hilbertUniversalFamilyIdeal S a f).subschemeι ⁻¹ᵁ (chart).opensRange
  rw [hilbertPlaneAffineChart_opensRange]
  rfl

/-- Restriction of the ambient section ring to the closed family's affine
section ring over the base chart. -/
def hilbertUniversalFamilyAffinePullback {l : ℕ} (f : X ⟶ hilbertScheme S l) :
    Γ(Ambient, (U).1) ⟶
      Γ(hilbertUniversalFamilyScheme S a f, (hilbertUniversalFamilyToBase S a f) ⁻¹ᵁ j.opensRange) :=
  (hilbertUniversalFamilyIdeal S a f).subschemeι.appLE (U).1 _
    (hilbertUniversalFamilyAffine_preimage S a j h f).le

theorem hilbertUniversalFamilyAffinePullback_surjective {l : ℕ} (f : X ⟶ hilbertScheme S l) :
    Function.Surjective (hilbertUniversalFamilyAffinePullback S a j h f) := by
  let I := hilbertUniversalFamilyIdeal S a f
  let he := hilbertUniversalFamilyAffine_preimage S a j h f
  change Function.Surjective
    (I.subschemeι.app (U).1 ≫ I.subscheme.presheaf.map (homOfLE he.le).op)
  rw [opensHomOfLE_eqToHom he]
  exact (ConcreteCategory.bijective_of_isIso (I.subscheme.presheaf.map (eqToHom he).op)).2.comp
    (I.subschemeι_app_surjective (U))

/-- Sections of the actual universal family over the affine base chart are
the finite coordinate algebra of the classified family. -/
def hilbertUniversalFamilyAffineSectionIso {l : ℕ} (f : X ⟶ hilbertScheme S l) :
    Γ(hilbertUniversalFamilyScheme S a f, (hilbertUniversalFamilyToBase S a f) ⁻¹ᵁ j.opensRange) ≅
      CommRingCat.of (PR ⧸ (familyOfAffineHilbertPoint S l (j ≫ f)).ideal) := by
  let I := hilbertUniversalFamilyIdeal S a f
  let hOpen := hilbertUniversalFamilyAffine_preimage S a j h f
  let e := (hilbertPlaneAffineCoordinateIso S a j h).commRingCatIsoToRingEquiv
  let q := Ideal.quotientEquiv (I.ideal (U)) (familyOfAffineHilbertPoint S l (j ≫ f)).ideal e
    (hilbertUniversalFamilyIdeal_affineChart S a j h f).symm
  exact I.subscheme.presheaf.mapIso (eqToIso hOpen.symm).op ≪≫
    I.subschemeObjIso (U) ≪≫ q.toCommRingCatIso

/-- In affine coordinates, the pullback of an ambient section to the
universal family is the polynomial quotient map. -/
theorem hilbertUniversalFamilyAffineSectionIso_pullback {l : ℕ} (f : X ⟶ hilbertScheme S l) :
    hilbertUniversalFamilyAffinePullback S a j h f ≫
      (hilbertUniversalFamilyAffineSectionIso S a j h f).hom =
    (hilbertPlaneAffineCoordinateIso S a j h).hom ≫
      CommRingCat.ofHom (Ideal.Quotient.mk (familyOfAffineHilbertPoint S l (j ≫ f)).ideal) := by
  let I := hilbertUniversalFamilyIdeal S a f
  let he := hilbertUniversalFamilyAffine_preimage S a j h f
  let q := Ideal.quotientEquiv (I.ideal (U)) (familyOfAffineHilbertPoint S l (j ≫ f)).ideal
    (hilbertPlaneAffineCoordinateIso S a j h).commRingCatIsoToRingEquiv
    (hilbertUniversalFamilyIdeal_affineChart S a j h f).symm
  change (I.subschemeι.app (U).1 ≫ I.subscheme.presheaf.map (homOfLE he.le).op) ≫
    I.subscheme.presheaf.map (eqToHom he.symm).op ≫ (I.subschemeObjIso (U)).hom ≫
      q.toCommRingCatIso.hom = _
  rw [opensHomOfLE_eqToHom he]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← op_comp, eqToHom_trans, eqToHom_refl]
  rw [CategoryTheory.op_id, I.subscheme.presheaf.map_id, Category.id_comp]
  rw [I.subschemeι_app (U), Category.assoc, Iso.inv_hom_id_assoc]
  apply CommRingCat.hom_ext
  ext r
  exact Ideal.quotientEquiv_mk (I.ideal (U)) (familyOfAffineHilbertPoint S l (j ≫ f)).ideal
    (hilbertPlaneAffineCoordinateIso S a j h).commRingCatIsoToRingEquiv
    (hilbertUniversalFamilyIdeal_affineChart S a j h f).symm r

/-- The affine section isomorphism sends each pulled-back base scalar
to its class as a constant polynomial. -/
theorem hilbertUniversalFamilyAffineSectionIso_base {l : ℕ} (f : X ⟶ hilbertScheme S l) :
    (hilbertUniversalFamilyToBase S a f).app j.opensRange ≫
      (hilbertUniversalFamilyAffineSectionIso S a j h f).hom =
    (affineSpecOpenCoordinateIso j).hom ≫
      CommRingCat.ofHom (algebraMap R (PR ⧸ (familyOfAffineHilbertPoint S l (j ≫ f)).ideal)) := by
  let I := hilbertUniversalFamilyIdeal S a f
  let p := hilbertUniversalFamilyToBase S a f
  let V := j.opensRange
  have hU' : (U).1 = π ⁻¹ᵁ V := hilbertPlaneAffineChart_opensRange S a j h
  let aLE := (π).appLE V (U).1 hU'.le
  have hcomp : p.app V = aLE ≫ hilbertUniversalFamilyAffinePullback S a j h f := by
    rw [p.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE I.subschemeι π V (U).1 (p ⁻¹ᵁ V) hU'.le _).symm
  have hconst :
      aLE ≫ (hilbertPlaneAffineCoordinateIso S a j h).hom =
        (affineSpecOpenCoordinateIso j).hom ≫ CommRingCat.ofHom (algebraMap R PR) := by
    exact affineSpecOpenCoordinateIso_comp j chart π (CommRingCat.ofHom (algebraMap R PR))
      (hilbertPlaneAffineChart_fst S a j h) hU'.le
  rw [hcomp, Category.assoc, hilbertUniversalFamilyAffineSectionIso_pullback, ← Category.assoc,
    hconst, Category.assoc, ← CommRingCat.ofHom_comp]

end AffineOpen

end QtSelection.Geometry.MonomialChart.Atlas
