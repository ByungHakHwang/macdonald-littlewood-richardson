import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# Closed immersions detected on field-valued fibres of a finite map
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace QtSelection.Geometry

private theorem algebraMap_surjective_of_finite_of_residueFibers
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (h : ∀ p : PrimeSpectrum R,
      Function.Surjective (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S))) :
    Function.Surjective (algebraMap R S) := by
  let L := LinearMap.range (Algebra.linearMap R S)
  let T := S ⧸ L
  have hL : L = ⊤ := by
    have hQ : Module.support R T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p
      rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
      intro hNontrivial
      obtain ⟨y, hy⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[R] T)
      obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective p.asIdeal.ResidueField
        (Submodule.mkQ_surjective L) y
      obtain ⟨a, rfl⟩ := h p z
      have hOne : L.mkQ (1 : S) = 0 :=
        (Submodule.Quotient.mk_eq_zero L).mpr ⟨1, map_one (algebraMap R S)⟩
      apply hy
      change (LinearMap.lTensor p.asIdeal.ResidueField L.mkQ) (a ⊗ₜ[R] (1 : S)) = 0
      rw [LinearMap.lTensor_tmul, hOne, tmul_zero]
    let : Subsingleton T := Module.support_eq_empty_iff.mp hQ
    apply top_unique
    intro x _
    exact (Submodule.Quotient.mk_eq_zero L).mp (Subsingleton.elim (L.mkQ x) 0)
  exact LinearMap.range_eq_top.mp hL

universe u

/-- A finite morphism is a closed immersion if each field-valued fibre
is a closed subscheme of the associated field spectrum. -/
theorem isClosedImmersion_of_finite_of_fieldFibers {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (h : ∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ Y),
      IsClosedImmersion (pullback.fst x f)) : IsClosedImmersion f := by
  wlog hY : ∃ R : CommRingCat.{u}, Y = Spec R generalizing X Y
  · refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) Y.affineOpenCover.openCover).mpr
      fun i ↦ this (pullback.snd f (Y.affineOpenCover.f i)) ?_ ⟨_, rfl⟩
    intro L _ x
    let j := Y.affineOpenCover.f i
    let q := pullback.snd f j
    let e := pullbackSymmetry x q ≪≫ pullbackLeftPullbackSndIso f j x ≪≫ pullbackSymmetry f (x ≫ j)
    have he : e.hom ≫ pullback.fst (x ≫ j) f = pullback.fst x q := by
      simp [e, q]
    rw [← he]
    let : IsClosedImmersion (pullback.fst (x ≫ j) f) := h L (x ≫ j)
    infer_instance
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ S : CommRingCat.{u}, X = Spec S
  · let hAffine : IsAffine X := isAffine_of_isAffineHom f
    let e := X.isoSpec
    let g := e.inv ≫ f
    have hG : ∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ Spec R),
        IsClosedImmersion (pullback.fst x g) := by
      intro L _ x
      let q := pullback.map x g x f (𝟙 _) e.inv (𝟙 _) (by simp) (by simp [g])
      have hq : q ≫ pullback.fst x f = pullback.fst x g := by simp [q]
      rw [← hq]
      let : IsClosedImmersion (pullback.fst x f) := h L x
      infer_instance
    let hFinite : IsFinite g := inferInstanceAs (IsFinite (e.inv ≫ f))
    have hg := this R g hG ⟨_, rfl⟩
    rw [← e.hom_inv_id_assoc f]
    exact inferInstanceAs (IsClosedImmersion (e.hom ≫ g))
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  algebraize [φ.hom]
  let : Module.Finite R S := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φ).mp ‹_›)
  apply IsClosedImmersion.spec_of_surjective
  apply algebraMap_surjective_of_finite_of_residueFibers
  intro p
  let L := p.asIdeal.ResidueField
  let x := Spec.algebraMap R L
  have hx := h L x
  have he := pullbackSpecIso_inv_fst' R L S
  change IsClosedImmersion (pullback.fst x (Spec.algebraMap R S)) at hx
  let : IsClosedImmersion (pullback.fst x (Spec.algebraMap R S)) := hx
  have hComp : IsClosedImmersion ((pullbackSpecIso R L S).inv ≫
      pullback.fst x (Spec.algebraMap R S)) := inferInstance
  rw [he] at hComp
  let a := CommRingCat.ofHom (algebraMap L (L ⊗[R] (S : Type u)))
  change IsClosedImmersion (Spec.map a) at hComp
  let hc : IsClosedImmersion (Spec.map a) := hComp
  have hs := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map a)).2
  change Function.Surjective a
  have hEq : (Scheme.ΓSpecIso _).inv ≫ (Spec.map a).appTop ≫ (Scheme.ΓSpecIso _).hom = a := by
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [← hEq]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).surjective.comp
    (hs.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)

end QtSelection.Geometry
