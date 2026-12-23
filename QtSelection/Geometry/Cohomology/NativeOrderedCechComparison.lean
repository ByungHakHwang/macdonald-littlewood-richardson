import QtSelection.Geometry.Cohomology.IncreasingCech
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech

/-!
# Comparison with native ordered affine-cover cochains

The module model of an ordered affine-cover cochain complex agrees with the categorical
product model of sections. The component comparison is restriction along the equality of
the two intersection constructions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  (F : OModulePresheaf f) (K : X.OrderedAffineCover)

/-- The `R`-linear restriction data of a presheaf of modules as a functor. -/
def sectionFunctor : X.Opensᵒᵖ ⥤ ModuleCat R where
  obj U := ModuleCat.of R (F.obj U.unop)
  map g := ModuleCat.ofHom (F.res (leOfHom g.unop))
  map_id U := ModuleCat.hom_ext (F.res_refl U.unop)
  map_comp g h := ModuleCat.hom_ext (F.res_comp (leOfHom h.unop) (leOfHom g.unop))

/-- Equality of the two coordinate intersections. -/
theorem inter_eq {n : ℕ} (x : K.Idx n) : inter K.U x.val = K.inter x :=
  inter_eq_iInf K.U x.val

private def back {n : ℕ} (x : K.Idx n) : F.obj (K.inter x) →ₗ[R] F.obj (inter K.U x.val) :=
  F.res (inter_eq K x).le

private def forth {n : ℕ} (x : K.Idx n) : F.obj (inter K.U x.val) →ₗ[R] F.obj (K.inter x) :=
  F.res (inter_eq K x).ge

private theorem back_forth {n : ℕ} (x : K.Idx n) (a : F.obj (inter K.U x.val)) :
    back F K x (forth F K x a) = a :=
  (F.res_res (inter_eq K x).le (inter_eq K x).ge a).trans (F.res_refl_apply _ a)

private theorem forth_back {n : ℕ} (x : K.Idx n) (a : F.obj (K.inter x)) :
    forth F K x (back F K x a) = a :=
  (F.res_res (inter_eq K x).ge (inter_eq K x).le a).trans (F.res_refl_apply _ a)

private def coordinateFan (n : ℕ) :
    Fan (fun x : IncreasingCech.Index K.ι n ↦
      (sectionFunctor F).obj (op (inter K.U x.val))) :=
  Fan.mk (ModuleCat.of R (F.cochain K n)) fun x ↦
    ModuleCat.ofHom ((back F K (show K.Idx n from x)).comp
      (LinearMap.proj (show K.Idx n from x)))

private def coordinateFanIsLimit (n : ℕ) : IsLimit (coordinateFan F K n) :=
  Fan.IsLimit.mk _
    (fun s ↦ ModuleCat.ofHom
      (LinearMap.pi fun x : K.Idx n ↦
        (forth F K x).comp (s.π.app (.mk (show IncreasingCech.Index K.ι n from x))).hom))
    (fun s x ↦ by
      apply ModuleCat.hom_ext
      ext a
      change back F K x (forth F K x ((s.π.app (.mk x)).hom a)) =
        (s.π.app (.mk x)).hom a
      exact back_forth F K x _)
    (fun s m hm ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      funext x
      have hx : back F K x (m.hom a x) = (s.π.app (.mk
        (show IncreasingCech.Index K.ι n from x))).hom a :=
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (hm x)) a
      change m.hom a x = forth F K x ((s.π.app (.mk x)).hom a)
      rw [← hx, forth_back])

/-- The categorical product of sections identifies with the original dependent cochain module. -/
def coordinateCochainIso (n : ℕ) :
    IncreasingCech.term K.U (sectionFunctor F) n ≅ ModuleCat.of R (F.cochain K n) :=
  (productIsProduct _).conePointUniqueUpToIso (coordinateFanIsLimit F K n)

/-- This degreewise identification sends a component to restriction along the equal opens. -/
theorem coordinateCochainIso_apply (n : ℕ)
    (a : ↑(IncreasingCech.term K.U (sectionFunctor F) n)) (x : K.Idx n) :
    (coordinateCochainIso F K n).hom.hom a x =
      forth F K x ((IncreasingCech.projection K.U (sectionFunctor F) x).hom a) := rfl

/-- The identification respects the alternating differential in each degree. -/
theorem coordinateCochainIso_commutes (n : ℕ) :
    IncreasingCech.differential K.U (sectionFunctor F) n ≫
        (coordinateCochainIso F K (n + 1)).hom =
      (coordinateCochainIso F K n).hom ≫ ModuleCat.ofHom (F.d K n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rw [coordinateCochainIso_apply, F.d_apply]
  let x' : IncreasingCech.Index K.ι (n + 1) := x
  have hx := congrArg (fun g : IncreasingCech.term K.U (sectionFunctor F) n ⟶
      (sectionFunctor F).obj (op (inter K.U x'.val)) => g.hom a)
    (IncreasingCech.differential_projection K.U (sectionFunctor F) n x')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply] at hx
  rw [hx]
  let w (j : Fin (n + 2)) : F.obj (inter K.U x.val) :=
    ((-1 : ℤ) ^ (j : ℕ)) •
      ((sectionFunctor F).map (interMap K.U x'.val j.succAbove).op).hom
        ((IncreasingCech.projection K.U (sectionFunctor F) (omitAt x' j)).hom a)
  change forth F K x (∑ j, w j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let y : K.Idx n := K.face x j
  let z := (IncreasingCech.projection K.U (sectionFunctor F) y).hom a
  let h : inter K.U x.val ≤ inter K.U y.val :=
    leOfHom (interMap K.U x.val j.succAbove)
  change forth F K x (((-1 : ℤ) ^ (j : ℕ)) • F.res h z) =
    ((-1 : ℤ) ^ (j : ℕ)) • F.res (K.inter_le_inter_face x j)
      ((coordinateCochainIso F K n).hom.hom a y)
  rw [map_zsmul, coordinateCochainIso_apply]
  congr 1
  change F.res (inter_eq K x).ge (F.res h z) =
    F.res (K.inter_le_inter_face x j) (F.res (inter_eq K y).ge z)
  exact (F.res_res (inter_eq K x).ge h z).trans
    (F.res_res (K.inter_le_inter_face x j) (inter_eq K y).ge z).symm

/-- Consecutive alternating restrictions in the native module model compose to zero. -/
theorem nativeDifferential_squared (n : ℕ) :
    ModuleCat.ofHom (F.d K n) ≫ ModuleCat.ofHom (F.d K (n + 1)) = 0 := by
  apply (cancel_epi (coordinateCochainIso F K n).hom).mp
  rw [comp_zero, ← Category.assoc, ← coordinateCochainIso_commutes, Category.assoc,
    ← coordinateCochainIso_commutes, ← Category.assoc, IncreasingCech.differential_squared,
    zero_comp]

/-- The cochain complex of native ordered affine-cover cochains. -/
def nativeComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (F.cochain K n))
    (fun n ↦ ModuleCat.ofHom (F.d K n)) (nativeDifferential_squared F K)

/-- The categorical increasing and native ordered Čech complexes agree. -/
def coordinateComplexIso : IncreasingCech.complex K.U (sectionFunctor F) ≅ nativeComplex F K :=
  HomologicalComplex.Hom.isoOfComponents (coordinateCochainIso F K) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    simpa only [IncreasingCech.complex, nativeComplex, CochainComplex.of_d] using
      (coordinateCochainIso_commutes F K i).symm

end QtSelection.Geometry.Cohomology.IncreasingCech
