import QtSelection.Geometry.Canonical.ProjectiveFiniteStructurePresentation
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Reindexing finite twist presentations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 500000

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local notation "P" => projectiveSpace R (m + 1)
local notation "Tw" => negativeTwistingSheaf R (m + 1)
local notation "B" => projectiveTwistSheafBiproduct R m

section Biproducts

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
  {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

private def biproductIndexIso (F : I → C) (e : I' ≃ I) : (⨁ (F ∘ e)) ≅ ⨁ F :=
  biproduct.whiskerEquiv (f := F ∘ e) (g := F) e (fun _ => Iso.refl _)

private theorem biproductIndexIso_inv_π (F : I → C) (e : I' ≃ I) (i : I') :
    (biproductIndexIso F e).inv ≫ biproduct.π (F ∘ e) i = biproduct.π F (e i) := by
  rw [biproductIndexIso, biproduct.whiskerEquiv_inv_eq_lift, biproduct.lift_π]
  exact Category.comp_id _

private theorem biproductIndexIso_inv_ι (F : I → C) (e : I' ≃ I) (i : I') :
    biproduct.ι F (e i) ≫ (biproductIndexIso F e).inv = biproduct.ι (F ∘ e) i := by
  apply (cancel_mono (biproductIndexIso F e).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [biproductIndexIso, biproduct.whiskerEquiv_hom, biproduct.ι_desc]
  exact (Category.id_comp _).symm

private def biproductMatrixMap (S : J → C) (T : I → C) (p : ∀ i j, S j ⟶ T i) :
    (⨁ S) ⟶ ⨁ T :=
  biproduct.desc fun j => biproduct.lift fun i => p i j

private theorem biproductMatrixMap_component (S : J → C) (T : I → C) (p : ∀ i j, S j ⟶ T i)
    (i : I) (j : J) :
    biproduct.ι S j ≫ biproductMatrixMap S T p ≫ biproduct.π T i = p i j := by
  rw [biproductMatrixMap, biproduct.ι_desc_assoc, biproduct.lift_π]

private theorem biproductMatrixMap_reindex_comm (S : J → C) (T : I → C)
    (ea : I' ≃ I) (eb : J' ≃ J) (p : ∀ i j, S j ⟶ T i) :
    (biproductIndexIso S eb).inv ≫ biproductMatrixMap (S ∘ eb) (T ∘ ea) (fun i j => p (ea i) (eb j)) =
      biproductMatrixMap S T p ≫ (biproductIndexIso T ea).inv := by
  apply biproduct.hom_ext
  intro i
  apply biproduct.hom_ext'
  intro j
  obtain ⟨j', rfl⟩ := eb.surjective j
  simp only [Category.assoc]
  conv_lhs => rw [← Category.assoc, ← Category.assoc, biproductIndexIso_inv_ι]
  conv_rhs => rw [biproductIndexIso_inv_π]
  simp only [Category.assoc, biproductMatrixMap_component]

private theorem biproductMatrixMap_reindex_cokernel
    (S : J → C) (T : I → C) (ea : I' ≃ I) (eb : J' ≃ J)
    (p : ∀ i j, S j ⟶ T i) {Z : C} (g : (⨁ T) ⟶ Z)
    (h : biproductMatrixMap S T p ≫ g = 0) (hc : IsColimit (CokernelCofork.ofπ g h)) :
    let g' := (biproductIndexIso T ea).hom ≫ g
    ∃ hz : biproductMatrixMap (S ∘ eb) (T ∘ ea) (fun i j => p (ea i) (eb j)) ≫ g' = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ g' hz)) := by
  let ia := biproductIndexIso T ea
  let ib := biproductIndexIso S eb
  let f := biproductMatrixMap S T p
  let f' := biproductMatrixMap (S ∘ eb) (T ∘ ea) (fun i j => p (ea i) (eb j))
  let g' := ia.hom ≫ g
  have hs : ib.inv ≫ f' = f ≫ ia.inv := biproductMatrixMap_reindex_comm S T ea eb p
  have hz : f' ≫ g' = 0 := by
    apply (cancel_epi ib.inv).mp
    calc
      ib.inv ≫ (f' ≫ g') = (ib.inv ≫ f') ≫ g' := (Category.assoc _ _ _).symm
      _ = (f ≫ ia.inv) ≫ g' := congrArg (fun t => t ≫ g') hs
      _ = f ≫ (ia.inv ≫ ia.hom ≫ g) := Category.assoc _ _ _
      _ = f ≫ g := congrArg (fun t => f ≫ t) (Iso.inv_hom_id_assoc ia g)
      _ = 0 := h
      _ = ib.inv ≫ 0 := by simp only [comp_zero]
  refine ⟨hz, ⟨IsCokernel.ofIso f hc (CokernelCofork.ofπ g' hz) ib.symm ia.symm
    (Iso.refl _) hs ?_⟩⟩
  change ia.inv ≫ ia.hom ≫ g = g ≫ 𝟙 _
  rw [Iso.inv_hom_id_assoc, Category.comp_id]

end Biproducts

/-- A presentation may use standard finite ordinal indices, retaining the
shift bounds and the prescribed degree of every polynomial entry. -/
theorem hasPolynomialTwistPresentation_reindexFin {M : (P).Modules} {D : ℕ}
    (hM : HasPolynomialTwistPresentation R m M D) :
    ∃ (r s : ℕ) (a : Fin r → ℕ) (b : Fin s → ℕ)
      (p : ∀ i j, ProjectiveTwistMatrixEntry R m (b j) (a i)) (g : B a ⟶ M),
      (∀ i, D ≤ a i) ∧ (∀ j, D ≤ b j) ∧ (∀ i j, a i ≤ b j) ∧
      ∃ h : projectiveTwistSheafMatrixMap R m b a p ≫ g = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ g h)) := by
  obtain ⟨I, J, hI, hJ, a, b, p, g, ha, hb, hab, h, ⟨hi⟩⟩ := hM
  let ea := (Fintype.equivFin I).symm
  let eb := (Fintype.equivFin J).symm
  let ia := biproductIndexIso (fun i : I => Tw (a i)) ea
  obtain ⟨hz, hC⟩ := biproductMatrixMap_reindex_cokernel
    (fun j : J => Tw (b j)) (fun i : I => Tw (a i)) ea eb
    (fun i j => projectiveTwistMatrixEntrySheaf R m (p i j)) g h hi
  exact ⟨Fintype.card I, Fintype.card J, a ∘ ea, b ∘ eb, fun i j => p (ea i) (eb j), ia.hom ≫ g,
    fun i => ha (ea i), fun j => hb (eb j), fun i j => hab (ea i) (eb j), hz, hC⟩

end QtSelection.Geometry.Canonical.ProjectiveSpace
