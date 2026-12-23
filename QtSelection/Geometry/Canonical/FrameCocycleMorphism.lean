import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle
import QtSelection.Geometry.Canonical.ModuleMorphismGluing

/-!
# Morphisms between line bundles given by coordinate cocycles

A morphism determines coefficients in the local frames. Those coefficients
are compatible with the quotient cocycle and determine a global section
of its line bundle. Local frame coefficients also determine the morphism.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Scheme.Modules
open Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical

universe u
variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
  (source target : UnitCocycle U)

private def restrictSection (M : X.Modules) {V W : X.Opens} (h : W ≤ V) :
    Γ(M, V) →+ Γ(M, W) := (M.presheaf.map (homOfLE h).op).hom

private theorem restrictSection_morphism {M N : X.Modules} (φ : M ⟶ N)
    {V W : X.Opens} (h : W ≤ V) (s : Γ(M, V)) :
    restrictSection N h (φ.app V s) = φ.app W (restrictSection M h s) :=
  (congrArg (fun g : Γ(M, V) ⟶ Γ(N, W) => g s) (φ.mapPresheaf.naturality (homOfLE h).op)).symm

private theorem restrictSection_smul (M : X.Modules) {V W : X.Opens} (h : W ≤ V)
    (r : Γ(X, V)) (s : Γ(M, V)) :
    restrictSection M h (r • s) = rO h r • restrictSection M h s := M.map_smul (homOfLE h) r s

private theorem glueFrame_bijective_self (c : UnitCocycle U) (i : ι) :
    Function.Bijective (fun r : Γ(X, U i) => r • glueFrame c i) := by
  have h := (isFrameOn_glueFrame c i).bijective (le_rfl : U i ≤ U i) le_rfl
  have hid : homOfLE (le_rfl : U i ≤ U i) = 𝟙 (U i) := Subsingleton.elim _ _
  have hmap : (glueOfCocycle c).presheaf.map (𝟙 (op (U i))) (glueFrame c i) = glueFrame c i :=
    congrArg (fun f : Γ(glueOfCocycle c, U i) ⟶ Γ(glueOfCocycle c, U i) => f (glueFrame c i))
      ((glueOfCocycle c).presheaf.map_id (op (U i)))
  simpa only [hid, op_id, hmap] using h

/-- The local coefficient of a morphism in the source and target glued frames. -/
def cocycleMorphismFrameCoefficient (φ : glueOfCocycle source ⟶ glueOfCocycle target) (i : ι) :
    Γ(X, U i) :=
  ((glueFrame_bijective_self target i).surjective (φ.app (U i) (glueFrame source i))).choose

/-- The local coefficient multiplies the target frame to the image of the source frame. -/
theorem cocycleMorphismFrameCoefficient_smul (φ : glueOfCocycle source ⟶ glueOfCocycle target) (i : ι) :
    cocycleMorphismFrameCoefficient source target φ i • glueFrame target i =
      φ.app (U i) (glueFrame source i) :=
  ((glueFrame_bijective_self target i).surjective (φ.app (U i) (glueFrame source i))).choose_spec

@[simp]
theorem cocycleMorphismFrameCoefficient_zero (i : ι) :
    cocycleMorphismFrameCoefficient source target 0 i = 0 := by
  apply (glueFrame_bijective_self target i).injective
  have h := cocycleMorphismFrameCoefficient_smul source target (0 : glueOfCocycle source ⟶ glueOfCocycle target) i
  simpa only [Hom.zero_app, AddCommGrpCat.zero_apply, zero_smul] using h

private theorem morphismFrame_restrict (φ : glueOfCocycle source ⟶ glueOfCocycle target)
    (i : ι) {W : X.Opens} (h : W ≤ U i) :
    φ.app W (restrictSection (glueOfCocycle source) h (glueFrame source i)) =
      rO h (cocycleMorphismFrameCoefficient source target φ i) •
        restrictSection (glueOfCocycle target) h (glueFrame target i) := by
  calc
    _ = restrictSection (glueOfCocycle target) h (φ.app (U i) (glueFrame source i)) :=
      (restrictSection_morphism φ h _).symm
    _ = _ := by
      rw [← cocycleMorphismFrameCoefficient_smul source target φ i, restrictSection_smul]

/-- The coefficients of a morphism transform by the quotient of the
cocycles of the two line bundles. -/
theorem cocycleMorphismFrameCoefficient_transition (quotient : UnitCocycle U)
    (hquotient : ∀ i j, quotient.u i j * source.u i j = target.u i j)
    (φ : glueOfCocycle source ⟶ glueOfCocycle target) (i j : ι) :
    rO (inf_le_left : U i ⊓ U j ≤ U i) (cocycleMorphismFrameCoefficient source target φ i) =
      quotient.u i j * rO (inf_le_right : U i ⊓ U j ≤ U j) (cocycleMorphismFrameCoefficient source target φ j) := by
  let W := U i ⊓ U j
  let hi : W ≤ U i := inf_le_left
  let hj : W ≤ U j := inf_le_right
  let a := rO hi (cocycleMorphismFrameCoefficient source target φ i)
  let b := rO hj (cocycleMorphismFrameCoefficient source target φ j)
  let si := restrictSection (glueOfCocycle source) hi (glueFrame source i)
  let sj := restrictSection (glueOfCocycle source) hj (glueFrame source j)
  let ti := restrictSection (glueOfCocycle target) hi (glueFrame target i)
  let tj := restrictSection (glueOfCocycle target) hj (glueFrame target j)
  have hs : sj = source.u i j • si := map_glueFrame_eq_smul source i j
  have ht : tj = target.u i j • ti := map_glueFrame_eq_smul target i j
  have hφi : φ.app W si = a • ti := morphismFrame_restrict source target φ i hi
  have hφj : φ.app W sj = b • tj := morphismFrame_restrict source target φ j hj
  have hl : (source.u i j * a) • ti = (b * target.u i j) • ti := by
    calc
      _ = source.u i j • (a • ti) := mul_smul _ _ _
      _ = source.u i j • φ.app W si := congrArg (source.u i j • ·) hφi.symm
      _ = φ.app W (source.u i j • si) := (φ.app_smul _ _).symm
      _ = φ.app W sj := congrArg (φ.app W) hs.symm
      _ = b • tj := hφj
      _ = b • (target.u i j • ti) := congrArg (b • ·) ht
      _ = _ := (mul_smul _ _ _).symm
  have he : source.u i j * a = b * target.u i j :=
    ((isFrameOn_glueFrame target i).bijective hi hi).injective hl
  apply (source.isUnit i j).mul_left_cancel
  exact he.trans (by rw [← hquotient i j]; ring)

/-- The frame coefficients of a morphism glue to a global section of the
quotient line bundle. -/
def cocycleMorphismSection (quotient : UnitCocycle U)
    (hquotient : ∀ i j, quotient.u i j * source.u i j = target.u i j)
    (φ : glueOfCocycle source ⟶ glueOfCocycle target) : Γ(glueOfCocycle quotient, ⊤) :=
  glueMk quotient ⊤ (fun i => rO inf_le_right (cocycleMorphismFrameCoefficient source target φ i))
    (by
      intro i j
      have h := congrArg (rO (leij ⊤ i j))
        (cocycleMorphismFrameCoefficient_transition source target quotient hquotient φ i j)
      simpa only [rO_rO, map_mul] using h)

/-- Restricting the glued coefficient section gives the original local coefficient. -/
theorem cocycleMorphismSection_component (quotient : UnitCocycle U)
    (hquotient : ∀ i j, quotient.u i j * source.u i j = target.u i j)
    (φ : glueOfCocycle source ⟶ glueOfCocycle target) (i : ι) :
    glueComponent quotient ⊤ i (cocycleMorphismSection source target quotient hquotient φ) =
      rO inf_le_right (cocycleMorphismFrameCoefficient source target φ i) := rfl

/-- The coefficients in a family of local generating frames determine the morphism. -/
theorem cocycleMorphism_ext_frameCoefficients (hU : ⨆ i, U i = ⊤)
    {φ ψ : glueOfCocycle source ⟶ glueOfCocycle target}
    (h : ∀ i, cocycleMorphismFrameCoefficient source target φ i =
      cocycleMorphismFrameCoefficient source target ψ i) : φ = ψ := by
  apply Scheme.Modules.hom_ext
  intro V
  ext s
  apply TopCat.Presheaf.IsSheaf.section_ext (glueOfCocycle target).isSheaf
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top x)
  let W := V ⊓ U i
  let hWV : W ≤ V := inf_le_left
  let hWi : W ≤ U i := inf_le_right
  have hframe : φ.app W (restrictSection (glueOfCocycle source) hWi (glueFrame source i)) =
      ψ.app W (restrictSection (glueOfCocycle source) hWi (glueFrame source i)) := by
    rw [morphismFrame_restrict, morphismFrame_restrict, h i]
  obtain ⟨r, hr⟩ := ((isFrameOn_glueFrame source i).bijective hWi hWi).surjective
    (restrictSection (glueOfCocycle source) hWV s)
  refine ⟨W, hWV, ⟨hx, hi⟩, ?_⟩
  change restrictSection (glueOfCocycle target) hWV (φ.app V s) =
    restrictSection (glueOfCocycle target) hWV (ψ.app V s)
  rw [restrictSection_morphism, restrictSection_morphism, ← hr, φ.app_smul, ψ.app_smul]
  exact congrArg (r • ·) hframe

end QtSelection.Geometry.Canonical
