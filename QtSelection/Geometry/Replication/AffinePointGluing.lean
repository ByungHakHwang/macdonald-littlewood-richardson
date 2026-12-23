import QtSelection.Geometry.MonomialChart.Atlas.AffineRepresentability

/-!
# Gluing maps specified on affine points

A natural transformation on the affine points of schemes over an affine base
is induced by a unique scheme morphism. Affine covers of the overlaps give
both gluing and the evaluation formula on arbitrary affine points.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


/-- Scheme morphisms agree if they agree after composition with every affine test morphism. -/
theorem schemeHom_ext_of_affine {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ (A : CommRingCat.{u}) (a : Spec A ⟶ X), a ≫ f = a ≫ g) : f = g := by
  apply X.affineOpenCover.openCover.hom_ext
  intro i
  exact h (X.affineOpenCover.X i) (X.affineOpenCover.f i)

variable {S : Type u} [CommRing S] {X Y : Scheme.{u}}
variable {π : X ⟶ Spec (CommRingCat.of S)} {ρ : Y ⟶ Spec (CommRingCat.of S)}

/-- The coefficient algebra on an affine scheme equipped with a map to the affine base. -/
abbrev affinePointAlgebra {A : CommRingCat.{u}} (f : Spec A ⟶ Spec (CommRingCat.of S)) :
    Algebra S A :=
  (Spec.preimage f).hom.toAlgebra

theorem affinePointAlgebra_map {A : CommRingCat.{u}}
    (f : Spec A ⟶ Spec (CommRingCat.of S)) :
    letI := affinePointAlgebra f
    Spec.algebraMap S A = f :=
  Spec.map_preimage f

variable (η : affinePointFunctor π ⟶ affinePointFunctor ρ)

/-- Evaluate a transformation of affine points as an ordinary scheme morphism. -/
def affinePointTransform {A : Type u} [CommRing A] [Algebra S A]
    (f : Spec (CommRingCat.of A) ⟶ X) (hf : f ≫ π = Spec.algebraMap S A) :
    Spec (CommRingCat.of A) ⟶ Y :=
  (η.app (CommAlgCat.of S A) ⟨f, hf⟩).val

theorem affinePointTransform_over_base {A : Type u} [CommRing A] [Algebra S A]
    (f : Spec (CommRingCat.of A) ⟶ X) (hf : f ≫ π = Spec.algebraMap S A) :
    affinePointTransform η f hf ≫ ρ = Spec.algebraMap S A :=
  (η.app (CommAlgCat.of S A) ⟨f, hf⟩).property

private theorem pointTransform_precomp {A B : Type u} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (f : Spec (CommRingCat.of B) ⟶ X)
    (hf : f ≫ π = Spec.algebraMap S B) (a : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B))
    (ha : a ≫ Spec.algebraMap S B = Spec.algebraMap S A) :
    a ≫ affinePointTransform η f hf =
      affinePointTransform η (a ≫ f) (by rw [Category.assoc, hf, ha]) := by
  let φ := Spec.homEquivAlgHom ⟨a, ha⟩
  have hSpec : Spec.map (CommRingCat.ofHom φ.toRingHom) = a :=
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨a, ha⟩)
  have hNat := ConcreteCategory.congr_hom (η.naturality (CommAlgCat.ofHom φ)) ⟨f, hf⟩
  have hNat' := (congrArg Subtype.val hNat).symm
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ affinePointTransform η f hf =
    affinePointTransform η (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f) _ at hNat'
  calc
    _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ affinePointTransform η f hf :=
      congrArg (· ≫ affinePointTransform η f hf) hSpec.symm
    _ = _ := hNat'
    _ = _ := congrArg (fun p : (affinePointFunctor π).obj (CommAlgCat.of S A) ↦ (η.app _ p).val)
      (Subtype.ext (congrArg (· ≫ f) hSpec))

private theorem pointTransform_eq_of_comp_eq {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra S B] [Algebra S C]
    (f : Spec (CommRingCat.of B) ⟶ X) (hf : f ≫ π = Spec.algebraMap S B)
    (g : Spec (CommRingCat.of C) ⟶ X) (hg : g ≫ π = Spec.algebraMap S C)
    (a : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B))
    (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of C)) (h : a ≫ f = b ≫ g) :
    a ≫ affinePointTransform η f hf = b ≫ affinePointTransform η g hg := by
  let _ : Algebra S A := affinePointAlgebra ((a ≫ f) ≫ π)
  have ha : a ≫ Spec.algebraMap S B = Spec.algebraMap S A := by
    rw [affinePointAlgebra_map ((a ≫ f) ≫ π), Category.assoc, hf]
  have hb : b ≫ Spec.algebraMap S C = Spec.algebraMap S A := by
    rw [← hg, ← Category.assoc, ← h, ← affinePointAlgebra_map ((a ≫ f) ≫ π)]
  rw [pointTransform_precomp η f hf a ha, pointTransform_precomp η g hg b hb]
  exact congrArg (fun p : (affinePointFunctor π).obj (CommAlgCat.of S A) ↦ (η.app _ p).val)
    (Subtype.ext h)

private def transformOnCover (i : X.affineOpenCover.I₀) :
    Spec (X.affineOpenCover.X i) ⟶ Y :=
  letI : Algebra S (X.affineOpenCover.X i) := affinePointAlgebra (X.affineOpenCover.f i ≫ π)
  affinePointTransform η (A := X.affineOpenCover.X i) (X.affineOpenCover.f i)
    (affinePointAlgebra_map _).symm

private theorem transformOnCover_compatible (i j : X.affineOpenCover.I₀) :
    pullback.fst (X.affineOpenCover.f i) (X.affineOpenCover.f j) ≫ transformOnCover η i =
    pullback.snd (X.affineOpenCover.f i) (X.affineOpenCover.f j) ≫ transformOnCover η j := by
  apply schemeHom_ext_of_affine
  intro A a
  rw [← Category.assoc, ← Category.assoc]
  unfold transformOnCover
  let _ : Algebra S (X.affineOpenCover.X i) := affinePointAlgebra (X.affineOpenCover.f i ≫ π)
  let _ : Algebra S (X.affineOpenCover.X j) := affinePointAlgebra (X.affineOpenCover.f j ≫ π)
  refine @pointTransform_eq_of_comp_eq S _ X Y π ρ η A
    (X.affineOpenCover.X i) (X.affineOpenCover.X j) _ _ _
    (affinePointAlgebra (X.affineOpenCover.f i ≫ π))
    (affinePointAlgebra (X.affineOpenCover.f j ≫ π)) _ _ _ _ _ _ ?_
  simpa only [Category.assoc] using congrArg (a ≫ ·)
    (pullback.condition (f := X.affineOpenCover.f i) (g := X.affineOpenCover.f j))

/-- Glue the affine maps from a natural transformation into a scheme morphism. -/
def affinePointTransformMorphism : X ⟶ Y :=
  X.affineOpenCover.openCover.glueMorphisms (transformOnCover η) (transformOnCover_compatible η)

private theorem affinePointTransformMorphism_restrict (i : X.affineOpenCover.I₀) :
    X.affineOpenCover.f i ≫ affinePointTransformMorphism η = transformOnCover η i :=
  Scheme.Cover.ι_glueMorphisms X.affineOpenCover.openCover _ _ i

theorem affinePointTransformMorphism_over_base : affinePointTransformMorphism η ≫ ρ = π := by
  apply X.affineOpenCover.openCover.hom_ext
  intro i
  change X.affineOpenCover.I₀ at i
  change X.affineOpenCover.f i ≫ affinePointTransformMorphism η ≫ ρ =
    X.affineOpenCover.f i ≫ π
  rw [← Category.assoc, affinePointTransformMorphism_restrict η i]
  unfold transformOnCover
  rw [affinePointTransform_over_base]
  exact affinePointAlgebra_map _

/-- The glued scheme morphism induces the prescribed transformation on every affine point. -/
theorem comp_affinePointTransformMorphism {A : Type u} [CommRing A] [Algebra S A]
    (f : Spec (CommRingCat.of A) ⟶ X) (hf : f ≫ π = Spec.algebraMap S A) :
    f ≫ affinePointTransformMorphism η = affinePointTransform η f hf := by
  apply Scheme.Cover.hom_ext (X.affineOpenCover.openCover.pullback₁ f)
  intro i
  change X.affineOpenCover.I₀ at i
  change pullback.fst f (X.affineOpenCover.f i) ≫ f ≫ affinePointTransformMorphism η =
    pullback.fst f (X.affineOpenCover.f i) ≫ affinePointTransform η f hf
  rw [pullback.condition_assoc, affinePointTransformMorphism_restrict]
  apply schemeHom_ext_of_affine
  intro B a
  rw [← Category.assoc, ← Category.assoc]
  unfold transformOnCover
  let _ : Algebra S (X.affineOpenCover.X i) := affinePointAlgebra (X.affineOpenCover.f i ≫ π)
  refine @pointTransform_eq_of_comp_eq S _ X Y π ρ η B
    (X.affineOpenCover.X i) A _ _ _
    (affinePointAlgebra (X.affineOpenCover.f i ≫ π)) _ _ _ _ _ _ _ ?_
  simpa only [Category.assoc] using congrArg (a ≫ ·)
    (pullback.condition (f := f) (g := X.affineOpenCover.f i)).symm

/-- Composition of transformations agrees with composition of the glued maps. -/
theorem affinePointTransformMorphism_comp {Z : Scheme.{u}} {σ : Z ⟶ Spec (CommRingCat.of S)}
    (θ : affinePointFunctor ρ ⟶ affinePointFunctor σ) :
    affinePointTransformMorphism (η ≫ θ) = affinePointTransformMorphism η ≫
      affinePointTransformMorphism θ := by
  apply schemeHom_ext_of_affine
  intro A a
  let _ : Algebra S A := affinePointAlgebra (a ≫ π)
  have ha : a ≫ π = Spec.algebraMap S A := (affinePointAlgebra_map (a ≫ π)).symm
  rw [comp_affinePointTransformMorphism _ a ha, ← Category.assoc,
    comp_affinePointTransformMorphism η a ha,
    comp_affinePointTransformMorphism θ _ (affinePointTransform_over_base η a ha)]
  rfl

@[simp] theorem affinePointTransformMorphism_id :
    affinePointTransformMorphism (𝟙 (affinePointFunctor π)) = 𝟙 X := by
  apply schemeHom_ext_of_affine
  intro A a
  let _ : Algebra S A := affinePointAlgebra (a ≫ π)
  have ha : a ≫ π = Spec.algebraMap S A := (affinePointAlgebra_map (a ≫ π)).symm
  rw [comp_affinePointTransformMorphism _ a ha, Category.comp_id]
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
