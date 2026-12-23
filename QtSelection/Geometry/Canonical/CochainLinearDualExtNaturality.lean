import QtSelection.Geometry.Canonical.CochainLinearDualMap
import QtSelection.Geometry.Canonical.ExtOfBoundedProjectiveNaturality

/-!
# Precomposition naturality of the cochain Ext pairing
-/

noncomputable section

open CategoryTheory CochainComplex HomComplex HomologicalComplex
open CategoryTheory.Abelian

namespace QtSelection.Geometry.Canonical

universe u

variable {R : Type u} [CommRing R]

private abbrev RingSingle (R : Type u) [CommRing R] :=
  (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary transpose model for the linear Hom complex preserves precomposition. -/
@[reassoc]
theorem cochainLinearDualIso_naturality
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) :
    linearHomComplexPrecomp R f (RingSingle R) ≫ (cochainLinearDualIso K).hom =
      (cochainLinearDualIso L).hom ≫ cochainLinearDualMap f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨g, rfl⟩ := Cochain.toSingleMk_surjective x (-n) (show -n + n = 0 by omega)
  change (cochainLinearDualIso K).hom.f n
      ((linearHomComplexPrecomp R f (RingSingle R)).f n
        (Cochain.toSingleMk g (show -n + n = 0 by omega))) =
    (cochainLinearDualMap f).f n
      ((cochainLinearDualIso L).hom.f n (Cochain.toSingleMk g (show -n + n = 0 by omega)))
  rw [linearHomComplexPrecomp_f_apply, ← Cochain.toSingleMk_precomp]
  let ε : Rˣ := Units.map (Int.castRingHom R).toMonoidHom (n * (n + 1) / 2).negOnePow
  change ε • (Cochain.toSingleEquiv (show -n + n = 0 by omega)
      (Cochain.toSingleMk (f.f (-n) ≫ g) (show -n + n = 0 by omega))).hom =
    (f.f (-n)).hom.dualMap (ε • (Cochain.toSingleEquiv (show -n + n = 0 by omega)
      (Cochain.toSingleMk g (show -n + n = 0 by omega))).hom)
  rw [Cochain.toSingleEquiv_toSingleMk, Cochain.toSingleEquiv_toSingleMk]
  exact ((f.f (-n)).hom.dualMap.map_smul (ε : R) g.hom).symm

private def shiftedPairedHomIso (K L : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (e : L ≅ cochainLinearDual K) :
    linearHomComplex R (K⟦a⟧) (RingSingle R) ≅ L⟦-a⟧ :=
  cochainLinearDualIso (K⟦a⟧) ≪≫ cochainLinearDualShiftIso K a ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-a)).mapIso e.symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem shiftedPairedHomIso_naturality
    {K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ} (a : ℤ)
    (e : L ≅ cochainLinearDual K) (e' : L' ≅ cochainLinearDual K')
    (f : K ⟶ K') (l : L' ⟶ L)
    (h : l ≫ e.hom = e'.hom ≫ cochainLinearDualMap f) :
    linearHomComplexPrecomp R (f⟦a⟧') (RingSingle R) ≫ (shiftedPairedHomIso K L a e).hom =
      (shiftedPairedHomIso K' L' a e').hom ≫ l⟦-a⟧' := by
  let F := CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-a)
  have h' : cochainLinearDualMap f ≫ e.inv = e'.inv ≫ l := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc, h, e'.inv_hom_id_assoc]
  simp only [shiftedPairedHomIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [cochainLinearDualIso_naturality_assoc, reassoc_of% (cochainLinearDualShiftIso_naturality f a)]
  change _ ≫ _ ≫ F.map (cochainLinearDualMap f) ≫ F.map e.inv =
    _ ≫ _ ≫ F.map e'.inv ≫ F.map l
  rw [← F.map_comp, ← F.map_comp, h']

set_option backward.isDefEq.respectTransparency false in
/-- Shifted Ext isomorphisms take precomposition to the induced map on the paired complex. -/
theorem extLinearEquivOfBoundedPairedShift_precomp
    (K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ) (d d' a : ℤ)
    [K.IsStrictlyLE d] [K'.IsStrictlyLE d']
    [∀ j : ℤ, Projective (K.X j)] [∀ j : ℤ, Projective (K'.X j)]
    [K.IsGE a] [K.IsLE a] [K'.IsGE a] [K'.IsLE a]
    (A A' : ModuleCat.{u} R) (n : ℕ) (hA : K.homology a ≅ A) (hA' : K'.homology a ≅ A')
    (e : L ≅ cochainLinearDual K) (e' : L' ≅ cochainLinearDual K')
    (f : K ⟶ K') (l : L' ⟶ L) (g : A ⟶ A')
    (hK : homologyMap f a ≫ hA'.hom = hA.hom ≫ g)
    (hL : l ≫ e.hom = e'.hom ≫ cochainLinearDualMap f)
    (x : Ext A' (ModuleCat.of R R) n) :
    extLinearEquivOfBoundedPairedShift K L d a A n hA e ((Ext.mk₀ g).comp x (zero_add n)) =
      homologyMap l ((n : ℤ) - a) (extLinearEquivOfBoundedPairedShift K' L' d' a A' n hA' e' x) := by
  let : (K⟦a⟧).IsStrictlyLE (d - a) := K.isStrictlyLE_shift d a (d - a) (by omega)
  let : (K'⟦a⟧).IsStrictlyLE (d' - a) := K'.isStrictlyLE_shift d' a (d' - a) (by omega)
  let : ∀ j : ℤ, Projective ((K⟦a⟧).X j) := fun j => ‹∀ j, Projective (K.X j)› (j + a)
  let : ∀ j : ℤ, Projective ((K'⟦a⟧).X j) := fun j => ‹∀ j, Projective (K'.X j)› (j + a)
  let : (K⟦a⟧).IsGE 0 := K.isGE_shift a a 0 (by omega)
  let : (K'⟦a⟧).IsGE 0 := K'.isGE_shift a a 0 (by omega)
  let : (K⟦a⟧).IsLE 0 := K.isLE_shift a a 0 (by omega)
  let : (K'⟦a⟧).IsLE 0 := K'.isLE_shift a a 0 (by omega)
  let s := CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) a 0 a (by omega)
  let s' := CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) (-a) n
    ((n : ℤ) - a) (by omega)
  have hh : homologyMap (f⟦a⟧') 0 ≫ (s.app K' ≪≫ hA').hom = (s.app K ≪≫ hA).hom ≫ g := by
    have hn : homologyMap (f⟦a⟧') 0 ≫ (s.app K').hom = (s.app K).hom ≫ homologyMap f a :=
      s.hom.naturality f
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hn, hK]
  let C := ModuleCat.of R R
  let eK := shiftedPairedHomIso K L a e
  let eK' := shiftedPairedHomIso K' L' a e'
  let E := homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (n : ℤ)
  let y := extLinearEquivOfBoundedProjectiveConcentration R (K'⟦a⟧) (d' - a)
    A' C n (s.app K' ≪≫ hA') x
  have hE : E.map (linearHomComplexPrecomp R (f⟦a⟧') (RingSingle R)) ≫
      E.map eK.hom ≫ (s'.app L).hom = E.map eK'.hom ≫ (s'.app L').hom ≫ homologyMap l ((n : ℤ) - a) := by
    have hsn : E.map (l⟦-a⟧') ≫ (s'.app L).hom =
        (s'.app L').hom ≫ homologyMap l ((n : ℤ) - a) := s'.hom.naturality l
    rw [← Category.assoc, ← E.map_comp, shiftedPairedHomIso_naturality a e e' f l hL,
      E.map_comp, Category.assoc, hsn]
  change (E.map eK.hom ≫ (s'.app L).hom)
      (extLinearEquivOfBoundedProjectiveConcentration R (K⟦a⟧) (d - a)
        A C n (s.app K ≪≫ hA) ((Ext.mk₀ g).comp x (zero_add n))) = _
  have hExt := extLinearEquivOfBoundedProjectiveConcentration_precomp R
    (K⟦a⟧) (K'⟦a⟧) (d - a) (d' - a) A A' C n
      (s.app K ≪≫ hA) (s.app K' ≪≫ hA') (f⟦a⟧') g hh x
  rw [hExt]
  exact congrArg (fun v => v y) hE

end QtSelection.Geometry.Canonical
