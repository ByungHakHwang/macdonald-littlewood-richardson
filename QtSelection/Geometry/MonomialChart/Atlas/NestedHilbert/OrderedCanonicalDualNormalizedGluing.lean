import QtSelection.Geometry.Canonical.OpenChartMorphismCoordinate
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualInverseEvaluationGluing
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNormalizedChart

/-!
# Gluing the normalized ordered canonical determinant comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

set_option quotPrecheck false

namespace QtSelection.Geometry.Canonical

/-- An intertwining identity on an open chart transfers to the image-open
isomorphism. -/
theorem moduleIsoOnChartImage_hom_intertwine {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] {M N : X.Modules} (e : M.restrict j ≅ N.restrict j)
    (a : M ⟶ M) (b : N ⟶ N)
    (h : (Scheme.Modules.restrictFunctor j).map a ≫ e.hom =
      e.hom ≫ (Scheme.Modules.restrictFunctor j).map b) :
    (Scheme.Modules.restrictFunctor j.opensRange.ι).map a ≫ (moduleIsoOnChartImage j e).hom =
      (moduleIsoOnChartImage j e).hom ≫ (Scheme.Modules.restrictFunctor j.opensRange.ι).map b := by
  let q := j.isoOpensRange.inv
  let H := Scheme.Modules.restrictFunctor j.opensRange.ι
  let J := Scheme.Modules.restrictFunctor j
  let F := Scheme.Modules.restrictFunctor q
  let t : H ≅ J ⋙ F := (Scheme.Modules.restrictFunctorCongr j.isoOpensRange_inv_comp).symm ≪≫
    Scheme.Modules.restrictFunctorComp q j
  have ha : H.map a ≫ t.hom.app M = t.hom.app M ≫ F.map (J.map a) := t.hom.naturality a
  have hb : F.map (J.map b) ≫ t.inv.app N = t.inv.app N ≫ H.map b := t.inv.naturality b
  have he : F.map (J.map a) ≫ F.map e.hom = F.map e.hom ≫ F.map (J.map b) := by
    simpa only [Functor.map_comp] using F.congr_map h
  have hc : (moduleIsoOnChartImage j e).hom = t.hom.app M ≫ F.map e.hom ≫ t.inv.app N := by
    simp only [moduleIsoOnChartImage, t, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.app_hom, Functor.mapIso_hom, NatTrans.comp_app, Category.assoc]
    rfl
  rw [hc, ← Category.assoc (H.map a), ha]
  simp only [Category.assoc]
  rw [← Category.assoc (F.map (J.map a)), he, Category.assoc, hb]

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character

private abbrev normalizedDualChartIndex (_K : Type u) (k : ℕ) := CompatibleNestedFerrersPair.{u} (k + 1)

private theorem normalizedDual_restrictQuasicoherentOnSubopen {X : Scheme.{u}} (Q : X.Modules)
    {U V : X.Opens} (h : U ≤ V) [(Q.restrict V.ι).IsQuasicoherent] :
    (Q.restrict U.ι).IsQuasicoherent := by
  let f := X.homOfLE h
  have hf : f ≫ V.ι = U.ι := X.homOfLE_ι h
  let : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (X.homOfLE h))
  let e := (Scheme.Modules.restrictFunctorCongr hf).symm.app Q ≪≫
    (Scheme.Modules.restrictFunctorComp f V.ι).app Q
  have hQC : ((Q.restrict V.ι).restrict f).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso e.symm hQC

set_option hygiene false
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "p" => orderedNestedFirstToNested K k
local notation "O" => (SheafOfModules.unit (Z).ringCatSheaf : (Z).Modules)
local notation "E" => (Scheme.Modules.pushforward p).obj (O)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "F" => schemeModuleDualTensorInternalHomMap (E) (ω)
local notation "U" => orderedCanonicalDualChartOpen K k
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

local notation "I" => normalizedDualChartIndex K k

/-- The normalized determinant comparison on a compatible affine Ferrers chart. -/
def orderedCanonicalDualNormalizedAffineChartIso (i : I) :
    (M).restrict (orderedCanonicalDualChart K k i) ≅
      (G).restrict (orderedCanonicalDualChart K k i) :=
  let ix := exists_ferrersWords_optionEquiv i.val.1 i.val.2 i.property
  orderedCanonicalDualNormalizedChartIso K k i.val.1 i.val.2 i.property
    ix.choose ix.choose_spec.1 hSocle

/-- The normalized determinant comparison on the image of the chart. -/
def orderedCanonicalDualNormalizedChartOpenIso (i : I) :
    (M).restrict ((U) i).ι ≅ (G).restrict ((U) i).ι :=
  moduleIsoOnChartImage (orderedCanonicalDualChart K k i)
    (orderedCanonicalDualNormalizedAffineChartIso K k hSocle i)

local notation "e" => orderedCanonicalDualNormalizedChartOpenIso K k hSocle

/-- The two inverse chart maps give equal canonical sections when evaluated
on any finite-algebra section of their full intersection. -/
def OrderedCanonicalDualNormalizedInverseIntersectionAgreement : Prop :=
  ∀ (i j : I) (z : Γ(G, (U) i ⊓ (U) j)) (x : Γ(E, (U) i ⊓ (U) j)),
    schemeModuleInternalHomSectionEval (E) (ω) ((U) i ⊓ (U) j)
      ((F).app _ (moduleMorphismOnOpen ((U) i) ((e) i).inv inf_le_left z)) x =
    schemeModuleInternalHomSectionEval (E) (ω) ((U) i ⊓ (U) j)
      ((F).app _ (moduleMorphismOnOpen ((U) j) ((e) j).inv inf_le_right z)) x

local notation "Agreement" => OrderedCanonicalDualNormalizedInverseIntersectionAgreement K k hSocle

private theorem normalizedDual_inverseIntersection_agrees (h : Agreement) (i j : I)
    (z : Γ(G, (U) i ⊓ (U) j)) :
    moduleMorphismOnOpen ((U) i) ((e) i).inv inf_le_left z =
      moduleMorphismOnOpen ((U) j) ((e) j).inv inf_le_right z := by
  let : (O).IsQuasicoherent := structureModule_isQuasicoherent (Z)
  let : (E).IsQuasicoherent := isQuasicoherent_affinePushforward (p) (O)
  let V := (U) i ⊓ (U) j
  have hV : IsAffineOpen V := nestedChartOverlap_isAffineOpen K i.val.1 i.val.2
    j.val.1 j.val.2 (Nat.succ_pos k) (Nat.succ_pos (k + 1))
  let C := schemeModuleInternalHomAffineOpenEquiv (E) (ω) V hV
  let T := (SheafOfModules.evaluation (N).ringCatSheaf (op V)).mapIso
    (orderedNestedTwistedDualInternalHomIso K k)
  apply (ConcreteCategory.bijective_of_isIso T.hom).injective
  apply C.injective
  exact LinearMap.ext (h i j z)

private theorem normalizedDual_inverse_isCompatible (h : Agreement) (i j : I)
    {V : (N).Opens} (hi : V ≤ (U) i) (hj : V ≤ (U) j) (z : Γ(G, V)) :
    moduleMorphismOnOpen ((U) i) ((e) i).inv hi z =
      moduleMorphismOnOpen ((U) j) ((e) j).inv hj z := by
  let : ((G).restrict ((U) i).ι).IsQuasicoherent :=
    orderedNestedLargerDeterminantDirectImage_chartOpen_isQuasicoherent K k hSocle i
  let : ((M).restrict ((U) i).ι).IsQuasicoherent :=
    orderedNestedTwistedDualSheaf_chartOpen_isQuasicoherent K k hSocle i
  have hle : (U) i ⊓ (U) j ≤ (U) i := inf_le_left
  let : ((G).restrict ((U) i ⊓ (U) j).ι).IsQuasicoherent :=
    normalizedDual_restrictQuasicoherentOnSubopen (G) hle
  let : ((M).restrict ((U) i ⊓ (U) j).ι).IsQuasicoherent :=
    normalizedDual_restrictQuasicoherentOnSubopen (M) hle
  have hA : IsAffineOpen ((U) i ⊓ (U) j) := nestedChartOverlap_isAffineOpen K i.val.1 i.val.2
    j.val.1 j.val.2 (Nat.succ_pos k) (Nat.succ_pos (k + 1))
  exact moduleMorphismOnOpen_compatible_of_affineIntersection hA ((e) i).inv ((e) j).inv
    (normalizedDual_inverseIntersection_agrees K k hSocle h i j) hi hj z

/-- Agreement of inverse evaluations on the actual affine intersections
glues the normalized chart comparisons into the global determinant comparison. -/
def orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations
    (h : Agreement) : M ≅ G :=
  (moduleIsoGluing (U) (iSup_orderedCanonicalDualChartOpen K k) (fun i ↦ ((e) i).symm)
    (normalizedDual_inverse_isCompatible K k hSocle h)).symm

/-- The glued isomorphism retains the normalized comparison on every chart image. -/
theorem orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations_restrict
    (h : Agreement) (i : I) :
    (Scheme.Modules.restrictFunctor ((U) i).ι).mapIso
      (orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations K k hSocle h) =
      (e) i := by
  have hi := moduleIsoGluing_restrict (U) (iSup_orderedCanonicalDualChartOpen K k)
    (fun i ↦ ((e) i).symm) (normalizedDual_inverse_isCompatible K k hSocle h) i
  simpa only [orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations,
    Functor.mapIso_symm, Iso.symm_symm_eq] using congrArg Iso.symm hi

/-- The normalized global determinant comparison intertwines endomorphisms
when the actual affine chart maps intertwine their restrictions. -/
theorem orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations_hom_intertwine
    (h : Agreement) (a : M ⟶ M) (b : G ⟶ G)
    (hChart : ∀ i : I, (Scheme.Modules.restrictFunctor (orderedCanonicalDualChart K k i)).map a ≫
        (orderedCanonicalDualNormalizedAffineChartIso K k hSocle i).hom =
      (orderedCanonicalDualNormalizedAffineChartIso K k hSocle i).hom ≫
        (Scheme.Modules.restrictFunctor (orderedCanonicalDualChart K k i)).map b) :
    let t := orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations K k hSocle h
    a ≫ t.hom = t.hom ≫ b := by
  dsimp only
  apply moduleMorphism_ext_restrictCover (U) (iSup_orderedCanonicalDualChartOpen K k)
  intro i
  have hi := congrArg Iso.hom
    (orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations_restrict K k hSocle h i)
  simp only [Functor.mapIso_hom] at hi
  rw [Functor.map_comp, Functor.map_comp, hi]
  exact moduleIsoOnChartImage_hom_intertwine (orderedCanonicalDualChart K k i)
    (orderedCanonicalDualNormalizedAffineChartIso K k hSocle i) a b (hChart i)

end QtSelection.Geometry.MonomialChart.Atlas
