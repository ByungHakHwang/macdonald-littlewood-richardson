import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Reduced closed subschemes
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry

variable {X Y : Scheme.{u}}

/-- Taking the radical of an ideal sheaf gives a reduced closed subscheme. -/
instance radicalSubscheme_isReduced (I : X.IdealSheafData) : IsReduced I.radical.subscheme := by
  let cover := I.radical.subschemeCover
  apply (IsReduced.iff_of_openCover _ cover.openCover).mpr
  intro U
  change X.affineOpens at U
  change IsReduced (Spec (CommRingCat.of (Γ(X, U.1) ⧸ I.radical.ideal U)))
  rw [affine_isReduced_iff]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

/-- The reduction is the closed subscheme cut out by the nilradical. -/
abbrev schemeReduction (X : Scheme.{u}) : Scheme.{u} := X.nilradical.subscheme

/-- The inclusion of the scheme reduction. -/
abbrev schemeReductionι (X : Scheme.{u}) : schemeReduction X ⟶ X := X.nilradical.subschemeι

instance (X : Scheme.{u}) : IsReduced (schemeReduction X) := by
  change IsReduced (⊥ : X.IdealSheafData).radical.subscheme
  infer_instance

instance (X : Scheme.{u}) : Surjective (schemeReductionι X) := by
  constructor
  rw [← Set.range_eq_univ, Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
  rfl

/-- A map from a reduced scheme kills the radical of any ideal sheaf it kills. -/
theorem radical_le_ker_of_le_ker (f : Y ⟶ X) [IsReduced Y]
    (I : X.IdealSheafData) (hI : I ≤ f.ker) : I.radical ≤ f.ker := by
  rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U a ha
  change a ∈ (I.ideal U).radical at ha
  obtain ⟨m, hm⟩ := ha
  have hzero := RingHom.mem_ker.mp (f.ideal_ker_le U (hI U hm))
  rw [RingHom.mem_ker]
  exact (show IsNilpotent ((f.app U).hom a) from ⟨m, (map_pow _ _ _).symm.trans hzero⟩).eq_zero

/-- The schematic image of a reduced scheme is reduced. -/
instance (f : Y ⟶ X) [IsReduced Y] : IsReduced f.image := by
  change IsReduced f.ker.subscheme
  rw [f.ker.le_radical.antisymm (radical_le_ker_of_le_ker f f.ker le_rfl)]
  infer_instance

/-- A map from a reduced scheme factors canonically through the reduction of its target. -/
def liftToSchemeReduction (f : Y ⟶ X) [IsReduced Y] : Y ⟶ schemeReduction X :=
  f.toImage ≫ Scheme.IdealSheafData.inclusion (radical_le_ker_of_le_ker f ⊥ bot_le)

@[reassoc (attr := simp)]
theorem liftToSchemeReduction_comp (f : Y ⟶ X) [IsReduced Y] :
    liftToSchemeReduction f ≫ schemeReductionι X = f := by
  change (f.toImage ≫ Scheme.IdealSheafData.inclusion _) ≫
    (⊥ : X.IdealSheafData).radical.subschemeι = f
  rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]

theorem liftToSchemeReduction_unique (f : Y ⟶ X) [IsReduced Y]
    (g : Y ⟶ schemeReduction X) (hg : g ≫ schemeReductionι X = f) :
    g = liftToSchemeReduction f := by
  apply (cancel_mono (schemeReductionι X)).mp
  simpa using hg

/-- Every morphism induces a morphism on reductions. -/
def schemeReductionMap (f : X ⟶ Y) : schemeReduction X ⟶ schemeReduction Y :=
  liftToSchemeReduction (schemeReductionι X ≫ f)

@[reassoc (attr := simp)]
theorem schemeReductionMap_comp (f : X ⟶ Y) :
    schemeReductionMap f ≫ schemeReductionι Y = schemeReductionι X ≫ f :=
  liftToSchemeReduction_comp _

@[simp]
theorem schemeReductionMap_id (X : Scheme.{u}) : schemeReductionMap (𝟙 X) = 𝟙 _ := by
  apply (cancel_mono (schemeReductionι X)).mp
  simp

theorem schemeReductionMap_comp_map {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    schemeReductionMap (f ≫ g) = schemeReductionMap f ≫ schemeReductionMap g := by
  apply (cancel_mono (schemeReductionι Z)).mp
  simp [Category.assoc]

/-- An isomorphism induces an isomorphism of reductions. -/
def schemeReductionIso (e : X ≅ Y) : schemeReduction X ≅ schemeReduction Y where
  hom := schemeReductionMap e.hom
  inv := schemeReductionMap e.inv
  hom_inv_id := by rw [← schemeReductionMap_comp_map, e.hom_inv_id, schemeReductionMap_id]
  inv_hom_id := by rw [← schemeReductionMap_comp_map, e.inv_hom_id, schemeReductionMap_id]

/-- Nilradicals restrict along open immersions. -/
theorem comap_nilradical_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] :
    Y.nilradical.comap f = X.nilradical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  simp only [Scheme.nilradical, Scheme.IdealSheafData.radical_ideal,
    Scheme.IdealSheafData.ideal_bot, Ideal.comap_radical]
  congr 1
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    (f.appIso U).symm.commRingCatIsoToRingEquiv.injective

/-- The reduction of an open subscheme is the restriction of the reduction. -/
def schemeReductionOpenIso (f : X ⟶ Y) [IsOpenImmersion f] :
    schemeReduction X ≅ pullback f (schemeReductionι Y) :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme (comap_nilradical_of_isOpenImmersion f).symm) ≪≫
    Y.nilradical.comapIso f

@[reassoc (attr := simp)]
theorem schemeReductionOpenIso_hom_fst (f : X ⟶ Y) [IsOpenImmersion f] :
    (schemeReductionOpenIso f).hom ≫ pullback.fst f (schemeReductionι Y) =
      schemeReductionι X := by
  have transport (I J : X.IdealSheafData) (h : I = J) :
      (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι =
        I.subschemeι := by
    subst J
    simp
  simpa only [schemeReductionOpenIso, Iso.trans_hom, Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst] using
    transport _ _ (comap_nilradical_of_isOpenImmersion f).symm

@[reassoc (attr := simp)]
theorem schemeReductionOpenIso_hom_snd (f : X ⟶ Y) [IsOpenImmersion f] :
    (schemeReductionOpenIso f).hom ≫ pullback.snd f (schemeReductionι Y) =
      schemeReductionMap f := by
  apply (cancel_mono (schemeReductionι Y)).mp
  rw [Category.assoc, ← pullback.condition, schemeReductionOpenIso_hom_fst_assoc,
    schemeReductionMap_comp]

/-- The square of an open immersion and the two reduction embeddings is cartesian. -/
theorem schemeReduction_isPullback_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] :
    IsPullback (schemeReductionMap f) (schemeReductionι X) (schemeReductionι Y) f := by
  exact (IsPullback.of_iso_pullback ⟨(schemeReductionMap_comp f).symm⟩
    (schemeReductionOpenIso f) (schemeReductionOpenIso_hom_fst f)
    (schemeReductionOpenIso_hom_snd f)).flip

/-- The reduction of an affine spectrum is the spectrum of its reduced ring. -/
def schemeReductionSpecIso (R : CommRingCat.{u}) :
    Spec (CommRingCat.of (R ⧸ nilradical R)) ≅ schemeReduction (Spec R) := by
  let : _root_.IsReduced (R ⧸ nilradical R) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R)))
  let : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let g := liftToSchemeReduction (X := Spec R) f
  have hg : g ≫ schemeReductionι _ = f := liftToSchemeReduction_comp f
  let : IsClosedImmersion (g ≫ schemeReductionι (Spec R)) := hg.symm ▸ ‹IsClosedImmersion f›
  let : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion _
    (schemeReductionι (Spec R))
  have hSurj : Function.Surjective f := by
    change Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical R)))
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _
      Ideal.Quotient.mk_surjective, Ideal.mk_ker, PrimeSpectrum.zeroLocus_nilradical]
  let : Surjective g := ⟨fun x ↦ by
    obtain ⟨y, hy⟩ := hSurj (schemeReductionι (Spec R) x)
    exact ⟨y, (schemeReductionι (Spec R)).isClosedEmbedding.injective (by simpa [← hg] using hy)⟩⟩
  let : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  exact asIso g

@[reassoc (attr := simp)]
theorem schemeReductionSpecIso_hom_comp (R : CommRingCat.{u}) :
    (schemeReductionSpecIso R).hom ≫ schemeReductionι (Spec R) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R))) := by
  let : _root_.IsReduced (R ⧸ nilradical R) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  exact liftToSchemeReduction_comp _

end QtSelection.Geometry
