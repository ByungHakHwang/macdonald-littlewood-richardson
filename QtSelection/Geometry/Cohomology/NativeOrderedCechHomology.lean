import QtSelection.Geometry.Cohomology.NativeOrderedCechComparison
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import QtSelection.Geometry.Cohomology.IncreasingCechFunctor
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom

/-!
# Homology of native ordered Čech cochains

The categorical homology in positive degree identifies with the native
kernel modulo image of the section restrictions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  (F : OModulePresheaf f) (K : X.OrderedAffineCover)

private def nativeShortComplex (p : ℕ) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (ModuleCat.ofHom (F.d K p)) (ModuleCat.ofHom (F.d K (p + 1)))
    (nativeDifferential_squared F K p)

private def nativeShortComplexIso (p : ℕ) :
    (nativeComplex F K).sc' p (p + 1) (p + 1 + 1) ≅ nativeShortComplex F K p :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [nativeComplex, nativeShortComplex])
    (by simp [nativeComplex, nativeShortComplex])

private def nativeShortComplexQuotientIso (p : ℕ) :
    (nativeShortComplex F K p).homology ≅ ModuleCat.of R (F.HSucc K p) := by
  let S := nativeShortComplex F K p
  have hr := LinearMap.range_codRestrict S.g.hom.ker S.f.hom S.moduleCat_zero_apply
  exact S.moduleCatHomologyIso ≪≫ (Submodule.quotEquivOfEq _ _ hr).toModuleIso

/-- The homology of the native complex is the kernel modulo the preceding image. -/
def nativeHomologyIso (p : ℕ) :
    (nativeComplex F K).homology (p + 1) ≅ ModuleCat.of R (F.HSucc K p) :=
  (nativeComplex F K).homologyIsoSc' p (p + 1) (p + 1 + 1)
      (CochainComplex.prev_nat_succ p) (by simp) ≪≫
    ShortComplex.homologyMapIso (nativeShortComplexIso F K p) ≪≫
    nativeShortComplexQuotientIso F K p

/-- The increasing categorical Čech complex computes the native ordered affine-cover quotient. -/
def coordinateHomologyIso (p : ℕ) :
    (IncreasingCech.complex K.U (sectionFunctor F)).homology (p + 1) ≅
      ModuleCat.of R (F.HSucc K p) :=
  HomologicalComplex.homologyMapIso (coordinateComplexIso F K) (p + 1) ≪≫
    nativeHomologyIso F K p

private def nativeZeroShortComplex (F : OModulePresheaf f) (K : X.OrderedAffineCover) :
    ShortComplex (ModuleCat R) :=
  ShortComplex.mk (0 : ModuleCat.of R (F.cochain K 0) ⟶ ModuleCat.of R (F.cochain K 0))
    (ModuleCat.ofHom (F.d K 0)) (by simp)

private def nativeZeroShortComplexIso :
    (nativeComplex F K).sc' 0 0 1 ≅ nativeZeroShortComplex F K :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [nativeComplex, nativeZeroShortComplex, CochainComplex.of.d])
    (by
      simp only [Iso.refl_hom]
      change ModuleCat.ofHom (F.d K 0) = (nativeComplex F K).d 0 (0 + 1)
      simp only [nativeComplex, CochainComplex.of_d])

/-- The native complex's degree-zero homology identifies with its space of cocycles. -/
def nativeHomologyZeroIso :
    (nativeComplex F K).homology 0 ≅ ModuleCat.of R (F.H0 K) :=
  (nativeComplex F K).isoHomologyπ₀.symm ≪≫
    (nativeComplex F K).cyclesIsoSc' 0 0 1 CochainComplex.prev_nat_zero (by simp) ≪≫
    ShortComplex.cyclesMapIso (nativeZeroShortComplexIso F K) ≪≫
    (nativeZeroShortComplex F K).moduleCatCyclesIso

/-- Under the degree-zero isomorphism, the map from homology to cochains
is the original inclusion of cocycles. -/
@[reassoc]
theorem nativeHomologyZeroIso_inv_iCycles :
    (nativeHomologyZeroIso F K).inv ≫ (nativeComplex F K).isoHomologyπ₀.inv ≫
        (nativeComplex F K).iCycles 0 = ModuleCat.ofHom (F.H0 K).subtype := by
  simp only [nativeHomologyZeroIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    Iso.hom_inv_id_assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  change (nativeZeroShortComplex F K).moduleCatCyclesIso.inv ≫
      ShortComplex.cyclesMap (nativeZeroShortComplexIso F K).inv ≫ _ = _
  rw [ShortComplex.cyclesMap_i, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
  exact Category.comp_id (ModuleCat.ofHom (F.H0 K).subtype)

/-- The increasing complex's degree-zero homology identifies with native cocycles. -/
def coordinateHomologyZeroIso :
    (IncreasingCech.complex K.U (sectionFunctor F)).homology 0 ≅
      ModuleCat.of R (F.H0 K) :=
  HomologicalComplex.homologyMapIso (coordinateComplexIso F K) 0 ≪≫ nativeHomologyZeroIso F K

/-- The categorical cycles identify with the kernel of the native section differential. -/
def nativeCyclesIso (p : ℕ) :
    (nativeComplex F K).cycles (p + 1) ≅ ModuleCat.of R (LinearMap.ker (F.d K (p + 1))) :=
  (nativeComplex F K).cyclesIsoSc' p (p + 1) (p + 1 + 1) (CochainComplex.prev_nat_succ p) (by simp) ≪≫
    ShortComplex.cyclesMapIso (nativeShortComplexIso F K p) ≪≫
    (nativeShortComplex F K p).moduleCatCyclesIso

@[reassoc (attr := simp)]
theorem nativeCyclesIso_hom_subtype (p : ℕ) :
    (nativeCyclesIso F K p).hom ≫ ModuleCat.ofHom (LinearMap.ker (F.d K (p + 1))).subtype =
      (nativeComplex F K).iCycles (p + 1) := by
  simp only [nativeCyclesIso, Iso.trans_hom, Category.assoc]
  change _ ≫ ShortComplex.cyclesMap (nativeShortComplexIso F K p).hom ≫
      (nativeShortComplex F K p).moduleCatCyclesIso.hom ≫
        (nativeShortComplex F K p).moduleCatLeftHomologyData.i = _
  rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i]
  change _ ≫ ((nativeComplex F K).sc' p (p + 1) (p + 1 + 1)).iCycles ≫ 𝟙 _ = _
  rw [Category.comp_id, HomologicalComplex.cyclesIsoSc'_hom_iCycles]

private abbrev nativeBoundaries (p : ℕ) : Submodule R (LinearMap.ker (F.d K (p + 1))) :=
  (LinearMap.range (F.d K p)).comap (LinearMap.ker (F.d K (p + 1))).subtype

set_option backward.isDefEq.respectTransparency false in
/-- Under the native comparison, the categorical projection to cohomology is the original
quotient map on the kernel of the differential. -/
@[reassoc]
theorem nativeHomologyIso_homologyπ (p : ℕ) :
    (nativeComplex F K).homologyπ (p + 1) ≫ (nativeHomologyIso F K p).hom =
      (nativeCyclesIso F K p).hom ≫ ModuleCat.ofHom (nativeBoundaries F K p).mkQ := by
  let S := nativeShortComplex F K p
  have hr := LinearMap.range_codRestrict S.g.hom.ker S.f.hom S.moduleCat_zero_apply
  have hq : S.moduleCatLeftHomologyData.π ≫ (Submodule.quotEquivOfEq _ _ hr).toModuleIso.hom =
      ModuleCat.ofHom (nativeBoundaries F K p).mkQ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Submodule.quotEquivOfEq_mk _ _ hr x
  simp only [nativeHomologyIso, nativeCyclesIso, Iso.trans_hom, Category.assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc]
  change _ ≫ ((nativeComplex F K).sc' p (p + 1) (p + 1 + 1)).homologyπ ≫
    ShortComplex.homologyMap (nativeShortComplexIso F K p).hom ≫ _ = _
  rw [ShortComplex.homologyπ_naturality_assoc]
  change _ ≫ ShortComplex.cyclesMap (nativeShortComplexIso F K p).hom ≫
    S.homologyπ ≫ S.moduleCatHomologyIso.hom ≫ _ = _
  rw [ShortComplex.π_moduleCatCyclesIso_hom_assoc, hq]
  rfl

variable {F G : OModulePresheaf f}

/-- A morphism of native section presheaves as a natural transformation of the base-module
section functors. -/
def sectionFunctorMap (φ : OModulePresheaf.Hom F G) : sectionFunctor F ⟶ sectionFunctor G where
  app V := ModuleCat.ofHom (φ.app V.unop)
  naturality _ _ g := ModuleCat.hom_ext (φ.naturality (leOfHom g.unop))

variable [IsSeparated f]

/-- A morphism of native presheaves induces a map of their bundled ordered cochain complexes. -/
def nativeComplexMap (φ : OModulePresheaf.Hom F G) : nativeComplex F K ⟶ nativeComplex G K :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (φ.toAffHom.cochainMap K n)) fun n ↦ by
    simp only [nativeComplex, CochainComplex.of_d]
    exact ModuleCat.hom_ext (φ.toAffHom.cochainMap_comp_d K n).symm

/-- The product-to-native cochain comparison respects morphisms of section presheaves. -/
@[reassoc]
theorem coordinateComplexIso_naturality (φ : OModulePresheaf.Hom F G) :
    IncreasingCech.map K.U (sectionFunctorMap φ) ≫ (coordinateComplexIso G K).hom =
      (coordinateComplexIso F K).hom ≫ nativeComplexMap K φ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext x
  let x' : Index K.ι n := x
  let P := sectionFunctor F
  let Q := sectionFunctor G
  let A := IncreasingCech.mapDegree K.U (sectionFunctorMap φ) n
  change (coordinateCochainIso G K n).hom.hom (A.hom a) x =
    φ.toAffHom.cochainMap K n ((coordinateCochainIso F K n).hom.hom a) x
  have hx := congrArg (fun g : term K.U P n ⟶ Q.obj (op (Stacks.CategoryTheory.CechComplex.inter K.U x'.val)) =>
    g.hom a) (IncreasingCech.mapDegree_projection K.U (sectionFunctorMap φ) n x')
  let V := Stacks.CategoryTheory.CechComplex.inter K.U x.val
  let z : F.obj V := (projection K.U P x').hom a
  change (projection K.U Q x').hom (A.hom a) = φ.app V z at hx
  have hleft : (coordinateCochainIso G K n).hom.hom (A.hom a) x =
      G.res (inter_eq K x).ge ((projection K.U Q x').hom (A.hom a)) :=
    coordinateCochainIso_apply G K n (A.hom a) x
  have hright : (coordinateCochainIso F K n).hom.hom a x = F.res (inter_eq K x).ge z :=
    coordinateCochainIso_apply F K n a x
  calc
    _ = G.res (inter_eq K x).ge ((projection K.U Q x').hom (A.hom a)) := hleft
    _ = G.res (inter_eq K x).ge (φ.app V z) := congrArg (G.res (inter_eq K x).ge) hx
    _ = φ.app (K.inter x) (F.res (inter_eq K x).ge z) :=
      LinearMap.congr_fun (φ.naturality (inter_eq K x).ge).symm z
    _ = φ.app (K.inter x) ((coordinateCochainIso F K n).hom.hom a x) :=
      congrArg (φ.app (K.inter x)) hright.symm
    _ = _ := (OModulePresheaf.AffHom.cochainMap_apply K φ.toAffHom n
      ((coordinateCochainIso F K n).hom.hom a) x).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem nativeCyclesIso_naturality (φ : OModulePresheaf.Hom F G) (p : ℕ) :
    HomologicalComplex.cyclesMap (nativeComplexMap K φ) (p + 1) ≫ (nativeCyclesIso G K p).hom =
      (nativeCyclesIso F K p).hom ≫ ModuleCat.ofHom (φ.toAffHom.kerMap K (p + 1)) := by
  let j := ModuleCat.ofHom (LinearMap.ker (G.d K (p + 1))).subtype
  have hj : Mono j := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  apply (cancel_mono j).mp
  change _ ≫ (nativeCyclesIso G K p).hom ≫ j = _
  rw [nativeCyclesIso_hom_subtype, HomologicalComplex.cyclesMap_i, Category.assoc]
  have hw : ModuleCat.ofHom (φ.toAffHom.kerMap K (p + 1)) ≫ j =
      ModuleCat.ofHom (LinearMap.ker (F.d K (p + 1))).subtype ≫ (nativeComplexMap K φ).f (p + 1) := by
    rfl
  rw [hw, nativeCyclesIso_hom_subtype_assoc]

/-- The native kernel-quotient model represents the actual homology map. -/
@[reassoc]
theorem nativeHomologyIso_naturality (φ : OModulePresheaf.Hom F G) (p : ℕ) :
    HomologicalComplex.homologyMap (nativeComplexMap K φ) (p + 1) ≫ (nativeHomologyIso G K p).hom =
      (nativeHomologyIso F K p).hom ≫ ModuleCat.ofHom (φ.toAffHom.HSuccMap K p) := by
  apply (cancel_epi ((nativeComplex F K).homologyπ (p + 1))).mp
  simp only [HomologicalComplex.homologyπ_naturality_assoc,
    nativeHomologyIso_homologyπ, nativeHomologyIso_homologyπ_assoc, nativeCyclesIso_naturality_assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The cohomology of the categorical Čech map agrees with the native quotient map in every
positive degree. -/
@[reassoc]
theorem coordinateHomologyIso_naturality (φ : OModulePresheaf.Hom F G) (p : ℕ) :
    HomologicalComplex.homologyMap (IncreasingCech.map K.U (sectionFunctorMap φ)) (p + 1) ≫
      (coordinateHomologyIso G K p).hom =
        (coordinateHomologyIso F K p).hom ≫ ModuleCat.ofHom (φ.toAffHom.HSuccMap K p) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) (p + 1)
  change H.map (IncreasingCech.map K.U (sectionFunctorMap φ)) ≫
      (H.map ((coordinateComplexIso G K).hom) ≫ (nativeHomologyIso G K p).hom) =
    (H.map ((coordinateComplexIso F K).hom) ≫ (nativeHomologyIso F K p).hom) ≫
      ModuleCat.ofHom (φ.toAffHom.HSuccMap K p)
  rw [← Category.assoc, ← H.map_comp, coordinateComplexIso_naturality, H.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (fun k => H.map ((coordinateComplexIso F K).hom) ≫ k)
    (nativeHomologyIso_naturality K φ p)

end QtSelection.Geometry.Cohomology.IncreasingCech
