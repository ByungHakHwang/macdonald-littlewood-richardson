import QtSelection.Geometry.Character.PointTorQuotientBaseChange
import QtSelection.Geometry.Character.PointTorSemilinearBaseChange

/-!
# Semilinear point Tor after extending a quotient ideal
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Koszul

universe u


section Quotient

variable {R : Type u} [CommRing R]
variable (I : Ideal R) (α : R ≃+* R) (hI : I.map α.toRingHom ≤ I)

/-- A ring automorphism preserving an ideal acts semilinearly on the
quotient module. -/
def quotientSemilinear :
    ModuleCat.of R (R ⧸ I) ⟶ (ModuleCat.restrictScalars α.toRingHom).obj (ModuleCat.of R (R ⧸ I)) := by
  let X := ModuleCat.of R (R ⧸ I)
  let Y := (ModuleCat.restrictScalars α.toRingHom).obj X
  let q := Ideal.quotientMap I α.toRingHom (Ideal.map_le_iff_le_comap.mp hI)
  exact @ModuleCat.ofHom R _ X Y X.isAddCommGroup X.isModule Y.isAddCommGroup Y.isModule
    { toFun := q
      map_add' := map_add q
      map_smul' := fun r x ↦ by
        change q (r • x) = α r • q x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk I (α (r * x)) = Ideal.Quotient.mk I (α r * α x)
        rw [map_mul] }

@[simp]
theorem quotientSemilinear_mk (r : R) :
    quotientSemilinear I α hI (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I (α r) := rfl

end Quotient

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
variable (f : R →+* S) (α : R ≃+* R) (β : S ≃+* S) (h : ∀ r, f (α r) = β (f r))
variable (I : Ideal R) (hI : I.map α.toRingHom ≤ I)

include h hI in
/-- The extended automorphism preserves the extended ideal. -/
theorem quotient_map_stable : (I.map f).map β.toRingHom ≤ I.map f := by
  have he : f.comp α.toRingHom = β.toRingHom.comp f := RingHom.ext h
  have hmap : (I.map α.toRingHom).map f = (I.map f).map β.toRingHom :=
    (Ideal.map_map α.toRingHom f).trans ((congrArg I.map he).trans (Ideal.map_map f β.toRingHom).symm)
  exact hmap ▸ Ideal.map_mono hI

section Naturality

variable {B C : Type u} [CommRing B] [CommRing C]
variable (k : B →+* C) (σ : B ≃+* B) (hk : ∀ r, k (σ r) = k r)

/-- An intertwiner of semilinear operators gives an intertwiner on the
derived fibre of the fixed point. -/
@[reassoc]
theorem pointTorOverSemilinearAction_naturality {M N : ModuleCat.{u} B} (e : M ⟶ N)
    (v : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M)
    (w : N ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj N)
    (he : v ≫ (ModuleCat.restrictScalars σ.toRingHom).map e = e ≫ w) (d : ℕ) :
    pointTorOverSemilinearAction k σ hk v d ≫ (pointTorOver k d).map e =
      (pointTorOver k d).map e ≫ pointTorOverSemilinearAction k σ hk w d := by
  let F := pointTorOver k d
  let T := ModuleCat.restrictScalars.{u} σ.toRingHom
  let τ := (pointTorOverTwistIso k σ hk d).hom
  have ht : F.map (T.map e) ≫ τ.app N = τ.app M ≫ F.map e := τ.naturality e
  change (F.map v ≫ τ.app M) ≫ F.map e = F.map e ≫ (F.map w ≫ τ.app N)
  rw [Category.assoc, ← ht, ← Category.assoc, ← F.map_comp, he, F.map_comp, Category.assoc]

end Naturality

end QtSelection.Geometry.Koszul
