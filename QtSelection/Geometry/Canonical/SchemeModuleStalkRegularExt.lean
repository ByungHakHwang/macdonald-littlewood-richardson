import QtSelection.Geometry.Canonical.ExtOfFiniteFreeQuotient
import QtSelection.Geometry.Canonical.KoszulTopDualExt
import QtSelection.Geometry.Canonical.SchemeModuleStalkExt
import QtSelection.Geometry.Canonical.TopExteriorCoordinate
import QtSelection.Geometry.Character.KoszulPointConormal
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Cohomology of the dual complex at a regular immersion stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

section Algebra

variable {R S E ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] [Fintype ι]
  {q : ℕ} (a : Fin q → R)

/-- The quotient used by the Koszul resolution is identified with the
coefficient algebra by the original algebra map. -/
def koszulQuotientAlgEquiv
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hS : Function.Surjective (algebraMap R S)) :
    (R ⧸ Ideal.span (Set.range (Koszul.finEquations a))) ≃ₐ[R] S :=
  (Ideal.quotientEquivAlgOfEq R ((Koszul.koszulSpan_eq_ofList a).trans hGen)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hS)

/-- Pullback along the Koszul quotient identification in the first Ext variable. -/
def extKoszulQuotientLinearEquiv
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hS : Function.Surjective (algebraMap R S)) (n : ℕ) :
    Ext (ModuleCat.of R S) (ModuleCat.of R R) n ≃ₗ[R]
      Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range (Koszul.finEquations a))))
        (ModuleCat.of R R) n := by
  let F := (linearExtFunctor R (ModuleCat.{u} R) n).flip.obj (ModuleCat.of R R)
  exact (F.mapIso (koszulQuotientAlgEquiv a hGen hS).toLinearEquiv.toModuleIso.op).toLinearEquiv

/-- Ext of a finite free module over the quotient by a regular sequence
vanishes outside the length of the sequence. -/
theorem extFiniteFreeRegularQuotient_subsingleton_of_ne [IsNoetherianRing R]
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hS : Function.Surjective (algebraMap R S)) (hReg : IsRegular R (List.ofFn a))
    (b : Module.Basis ι S E) (n : ℕ) (hn : n ≠ q) :
    Subsingleton (Ext (ModuleCat.of R E) (ModuleCat.of R R) n) := by
  let _ := Koszul.koszulExt_subsingleton_of_ne a hReg n hn
  let _ := (extKoszulQuotientLinearEquiv a hGen hS n).injective.subsingleton
  exact (extOfFiniteFreeAlgebraLinearEquiv b (ModuleCat.of R R) n).injective.subsingleton

set_option backward.isDefEq.respectTransparency false in
/-- The conormal basis defined by the images of the regular equations. -/
def regularQuotientConormalBasis
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hReg : IsWeaklyRegular R (List.ofFn a)) :
    Module.Basis (Fin q) S (S ⊗[R] RingHom.ker (algebraMap R S)) := by
  let J : Ideal R := Ideal.span (Set.range (Koszul.finEquations a))
  have hJ : J = RingHom.ker (algebraMap R S) := (Koszul.koszulSpan_eq_ofList a).trans hGen
  have hz (i : Fin q) : algebraMap R S (a i) = 0 := by
    apply RingHom.mem_ker.mp
    rw [← hJ]
    exact Ideal.subset_span ⟨ULift.up i, rfl⟩
  let e : J ≃ₗ[R] RingHom.ker (algebraMap R S) := LinearEquiv.ofEq _ _ hJ
  exact ((Koszul.pointConormalBasis S a hReg hz).reindex Equiv.ulift).map
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) e)

set_option backward.isDefEq.respectTransparency false in
/-- A conormal basis vector is the actual tensor class of its equation. -/
theorem regularQuotientConormalBasis_apply
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hReg : IsWeaklyRegular R (List.ofFn a)) (i : Fin q)
    (hi : a i ∈ RingHom.ker (algebraMap R S)) :
    regularQuotientConormalBasis a hGen hReg i = (1 : S) ⊗ₜ[R] ⟨a i, hi⟩ := by
  simp only [regularQuotientConormalBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Koszul.pointConormalBasis_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply]
  exact congrArg ((1 : S) ⊗ₜ[R] ·) (Subtype.ext rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The top Ext of the quotient itself has the coordinate of the dual
conormal determinant in the ordered regular-equations frame. -/
def extRegularQuotientTopEquiv {k : ℕ} (a : Fin (k + 1) → R)
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hS : Function.Surjective (algebraMap R S)) (hReg : IsWeaklyRegular R (List.ofFn a)) :
    Ext (ModuleCat.of R S) (ModuleCat.of R R) (k + 1) ≃ₗ[R]
      Module.Dual S (⋀[S]^(k + 1) (S ⊗[R] RingHom.ker (algebraMap R S))) := by
  let W := (⋀[S]^(k + 1) (S ⊗[R] RingHom.ker (algebraMap R S)))
  let frame : W ≃ₗ[S] S := topExteriorCoordinate (regularQuotientConormalBasis a hGen hReg)
  let c : Module.Dual S W ≃ₗ[S] S :=
    (Module.Dual.congr frame).trans (LinearMap.ringLmapEquivSelf S S S)
  exact (extKoszulQuotientLinearEquiv a hGen hS (k + 1)).trans
    ((Koszul.koszulTopExtEquiv a hReg).symm.trans
      ((koszulQuotientAlgEquiv a hGen hS).toLinearEquiv.trans (c.symm.restrictScalars R)))

set_option backward.isDefEq.respectTransparency false in
theorem koszulQuotientAlgEquiv_mk
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hS : Function.Surjective (algebraMap R S)) (r : R) :
    koszulQuotientAlgEquiv a hGen hS (Ideal.Quotient.mk _ r) = algebraMap R S r := by
  rw [koszulQuotientAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (f := Algebra.ofId R S) hS r

set_option backward.isDefEq.respectTransparency false in
/-- On the Koszul class with coefficient `r`, the dual conormal functional
has value equal to the image of `r` on the conormal volume. -/
theorem extRegularQuotientTopEquiv_apply_topKoszulExtClass {k : ℕ} (a : Fin (k + 1) → R)
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hS : Function.Surjective (algebraMap R S)) (hReg : IsWeaklyRegular R (List.ofFn a)) (r : R) :
    extRegularQuotientTopEquiv a hGen hS hReg
      ((extKoszulQuotientLinearEquiv a hGen hS (k + 1)).symm (Koszul.topKoszulExtClass a hReg r))
      (exteriorPower.ιMulti S (k + 1) (regularQuotientConormalBasis a hGen hReg)) =
        algebraMap R S r := by
  let b := regularQuotientConormalBasis a hGen hReg
  let frame := topExteriorCoordinate b
  let c := (Module.Dual.congr frame).trans (LinearMap.ringLmapEquivSelf S S S)
  have hq : (Koszul.koszulTopExtEquiv a hReg).symm (Koszul.topKoszulExtClass a hReg r) =
      Ideal.Quotient.mk _ r := by
    apply (Koszul.koszulTopExtEquiv a hReg).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hw : frame.symm 1 = exteriorPower.ιMulti S (k + 1) b := by
    apply frame.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (topExteriorCoordinate_ιMulti b b).trans (Module.Basis.det_self b) |>.symm
  change c.symm (koszulQuotientAlgEquiv a hGen hS
    ((Koszul.koszulTopExtEquiv a hReg).symm
      (extKoszulQuotientLinearEquiv a hGen hS (k + 1)
        ((extKoszulQuotientLinearEquiv a hGen hS (k + 1)).symm
          (Koszul.topKoszulExtClass a hReg r)))))
    (exteriorPower.ιMulti S (k + 1) b) = _
  rw [LinearEquiv.apply_symm_apply, hq, koszulQuotientAlgEquiv_mk, ← hw]
  exact c.apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The top Ext of a finite free quotient module is its dual over the
quotient with values in the dual determinant of the actual conormal module.
The Koszul and conormal frames both use the given ordered equations. -/
def extFiniteFreeRegularQuotientTopEquiv {k : ℕ} (a : Fin (k + 1) → R)
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hS : Function.Surjective (algebraMap R S))
    (hReg : IsWeaklyRegular R (List.ofFn a)) (b : Module.Basis ι S E) :
    Ext (ModuleCat.of R E) (ModuleCat.of R R) (k + 1) ≃ₗ[R]
      E →ₗ[S] Module.Dual S (⋀[S]^(k + 1) (S ⊗[R] RingHom.ker (algebraMap R S))) := by
  let W := (⋀[S]^(k + 1) (S ⊗[R] RingHom.ker (algebraMap R S)))
  let e := extRegularQuotientTopEquiv a hGen hS hReg
  exact (extOfFiniteFreeAlgebraLinearEquiv b (ModuleCat.of R R) (k + 1)).trans
    ((LinearEquiv.piCongrRight (fun _ : ι ↦ e)).trans
      ((b.constr S : (ι → Module.Dual S W) ≃ₗ[S] E →ₗ[S] Module.Dual S W).restrictScalars R))

end Algebra

section Scheme

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A scheme module is zero if all its native module stalks are zero. -/
theorem schemeModuleIsZero_of_stalk_isZero (M : X.Modules)
    (h : ∀ x : X, IsZero (schemeModuleStalk M x)) : IsZero M := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have hF : IsZero (F.obj M) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero (F.obj M)).mpr (fun x ↦ by
      change IsZero (M.presheaf.stalk x)
      exact @AddCommGrpCat.isZero_of_subsingleton _ (ModuleCat.subsingleton_of_isZero (h x)))
  apply (IsZero.iff_id_eq_zero M).mpr
  apply F.map_injective
  exact (F.map_id M).trans (((IsZero.iff_id_eq_zero (F.obj M)).mp hF).trans
    (F.map_zero M M).symm)

end Scheme

end QtSelection.Geometry.Canonical
