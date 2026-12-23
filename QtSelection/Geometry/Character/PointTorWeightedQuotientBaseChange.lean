import QtSelection.Geometry.Character.CyclicQuotientSemilinear
import Mathlib.LinearAlgebra.Trace

/-!
# The point-Tor trace of a weighted cyclic quotient under flat base change
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Koszul

universe u

set_option backward.isDefEq.respectTransparency false

@[simp]
theorem quotientWeightedSemilinear_mk {R : Type u} [CommRing R] (I : Ideal R) (α : R ≃+* R)
    (hI : I.map α.toRingHom ≤ I) (c r : R) :
    quotientWeightedSemilinear I α hI c (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk I (c * α r) := rfl

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
variable (f : R →+* S) (α : R ≃+* R) (β : S ≃+* S) (h : ∀ r, f (α r) = β (f r))
variable (I : Ideal R) (hI : I.map α.toRingHom ≤ I) (c : R)

/-- The scalar extension of a weighted quotient action has the extended
weight on the extended quotient. -/
theorem extendScalarsQuotientIso_weightedSemilinear :
    extendScalarsSemilinear f α β h (quotientWeightedSemilinear I α hI c) ≫
      (ModuleCat.restrictScalars β.toRingHom).map (extendScalarsQuotientIso f I).hom =
    (extendScalarsQuotientIso f I).hom ≫ quotientWeightedSemilinear (I.map f) β
      (quotient_map_stable f α β h I hI) (f c) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  simp only [ModuleCat.comp_apply]
  let e := (extendScalarsQuotientIso f I).hom
  let w := extendScalarsSemilinear f α β h (quotientWeightedSemilinear I α hI c)
  let q := quotientWeightedSemilinear (I.map f) β (quotient_map_stable f α β h I hI) (f c)
  let z₀ : (ModuleCat.extendScalars f).obj (ModuleCat.of R (R ⧸ I)) :=
    (1 : S) ⊗ₜ[R,f] Ideal.Quotient.mk I r
  let z₁ : (ModuleCat.extendScalars f).obj (ModuleCat.of R (R ⧸ I)) :=
    (1 : S) ⊗ₜ[R,f] Ideal.Quotient.mk I (c * α r)
  have hw : (show (ModuleCat.extendScalars f).obj (ModuleCat.of R (R ⧸ I)) from w z₀) = z₁ :=
    extendScalarsSemilinear_one_tmul f α β h (quotientWeightedSemilinear I α hI c) (Ideal.Quotient.mk I r)
  have he (t : R) : e ((1 : S) ⊗ₜ[R,f] Ideal.Quotient.mk I t) = Ideal.Quotient.mk (I.map f) (f t) :=
    (extendScalarsQuotientIso_hom_app_tmul_mk f I 1 t).trans (congrArg (Ideal.Quotient.mk (I.map f)) (mul_one _))
  have hCoeff : f (c * α r) = f c * β (f r) := (map_mul f c (α r)).trans (congrArg (f c * ·) (h r))
  change e (w z₀) = q (e z₀)
  exact (congrArg e hw).trans ((he (c * α r)).trans ((congrArg (Ideal.Quotient.mk (I.map f)) hCoeff).trans
    ((quotientWeightedSemilinear_mk (I.map f) β (quotient_map_stable f α β h I hI) (f c) (f r)).symm.trans
      (congrArg q (he r).symm))))

variable (g : S →+* A) (hf : f.Flat)
variable (hR : ∀ r, (g.comp f) (α r) = (g.comp f) r) (hS : ∀ s, g (β s) = g s)

/-- The comparison for weighted quotient point Tor intertwines the actions
on the two actual quotient modules. -/
theorem pointTorOver_quotientFlatBaseChange_weightedSemilinear (d : ℕ) :
    pointTorOverSemilinearAction (g.comp f) α hR (quotientWeightedSemilinear I α hI c) d ≫
        (pointTorOver_quotientFlatBaseChange f g hf I d).hom =
      (pointTorOver_quotientFlatBaseChange f g hf I d).hom ≫
        pointTorOverSemilinearAction g β hS
          (quotientWeightedSemilinear (I.map f) β (quotient_map_stable f α β h I hI) (f c)) d := by
  let v := quotientWeightedSemilinear I α hI c
  let w := quotientWeightedSemilinear (I.map f) β (quotient_map_stable f α β h I hI) (f c)
  let F := pointTorOver g d
  let e := (pointTorOver_flatBaseChange f g hf d).hom.app (ModuleCat.of R (R ⧸ I))
  let e' := (extendScalarsQuotientIso f I).hom
  let act := pointTorOverSemilinearAction (g.comp f) α hR v d
  let act' := pointTorOverSemilinearAction g β hS (extendScalarsSemilinear f α β h v) d
  let act'' := pointTorOverSemilinearAction g β hS w d
  change act ≫ (e ≫ F.map e') = (e ≫ F.map e') ≫ act''
  have h₁ : act ≫ e = e ≫ act' := pointTorOver_flatBaseChange_semilinear f g hf α β h hR hS v d
  have h₂ : act' ≫ F.map e' = F.map e' ≫ act'' :=
    pointTorOverSemilinearAction_naturality g β hS e' (extendScalarsSemilinear f α β h v) w
      (extendScalarsQuotientIso_weightedSemilinear f α β h I hI c) d
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

include hf in
/-- The equivariant flat base change of a weighted quotient preserves
the point-Tor trace in each degree. -/
theorem trace_pointTorOver_weightedQuotient_flatBaseChange (d : ℕ) :
    let v := quotientWeightedSemilinear I α hI c
    let w := quotientWeightedSemilinear (I.map f) β (quotient_map_stable f α β h I hI) (f c)
    LinearMap.trace A ((pointTorOver (g.comp f) d).obj (ModuleCat.of R (R ⧸ I)))
        (pointTorOverSemilinearAction (g.comp f) α hR v d).hom =
      LinearMap.trace A ((pointTorOver g d).obj (ModuleCat.of S (S ⧸ I.map f)))
        (pointTorOverSemilinearAction g β hS w d).hom := by
  let i := pointTorOver_quotientFlatBaseChange f g hf I d
  let e := i.toLinearEquiv
  let v := quotientWeightedSemilinear I α hI c
  let w := quotientWeightedSemilinear (I.map f) β (quotient_map_stable f α β h I hI) (f c)
  let l := (pointTorOverSemilinearAction (g.comp f) α hR v d).hom
  let r := (pointTorOverSemilinearAction g β hS w d).hom
  have hi : e.toLinearMap.comp l = r.comp e.toLinearMap :=
    ModuleCat.hom_ext_iff.mp
      (pointTorOver_quotientFlatBaseChange_weightedSemilinear f α β h I hI c g hf hR hS d)
  have hConj : e.conj l = r := by
    apply LinearMap.ext
    intro x
    change e (l (e.symm x)) = r x
    exact (DFunLike.congr_fun hi (e.symm x)).trans (congrArg r (e.apply_symm_apply x))
  change LinearMap.trace A _ l = LinearMap.trace A _ r
  rw [← hConj, LinearMap.trace_conj']

end QtSelection.Geometry.Koszul
