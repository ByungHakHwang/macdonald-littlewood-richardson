import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.UniversalProperty

/-!
# Classifying morphisms for embedded nested families
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable {S R T : Type u} [CommRing S] [CommRing R] [CommRing T] {n m : ℕ}

local notation "inc" => nestedHilbertInclusion S n m
local notation "first" => pullback.fst (hilbertToBase S n) (hilbertToBase S m)
local notation "second" => pullback.snd (hilbertToBase S n) (hilbertToBase S m)

/-- The structural morphism from the nested incidence to the coefficient base. -/
def nestedHilbertToBase (S : Type u) [CommRing S] (n m : ℕ) :
    nestedHilbertScheme S n m ⟶ Spec (CommRingCat.of S) :=
  nestedHilbertInclusion S n m ≫ pullback.fst _ _ ≫ hilbertToBase S n

theorem nestedHilbertToBase_eq_second :
    nestedHilbertToBase S n m = inc ≫ second ≫ hilbertToBase S m := by
  rw [nestedHilbertToBase, pullback.condition]

set_option backward.isDefEq.respectTransparency false in
/-- Affine points over the same base map are determined by the two families. -/
theorem nestedHilbert_affinePoint_ext
    (f g : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme S n m)
    (h₀ : f ≫ nestedHilbertToBase S n m = g ≫ nestedHilbertToBase S n m)
    (h₁ : nestedHilbertFirstFamily S n m (f ≫ inc) = nestedHilbertFirstFamily S n m (g ≫ inc))
    (h₂ : nestedHilbertSecondFamily S n m (f ≫ inc) = nestedHilbertSecondFamily S n m (g ≫ inc)) :
    f = g := by
  apply (cancel_mono inc).mp
  apply pullback.hom_ext
  · apply familyOfAffineHilbertPoint_injective_of_overBase S n
    · simpa only [nestedHilbertToBase, Category.assoc] using h₀
    · exact h₁
  · apply familyOfAffineHilbertPoint_injective_of_overBase S m
    · simpa only [nestedHilbertToBase_eq_second, Category.assoc] using h₀
    · exact h₂

variable [Algebra S R] [Algebra S T]

private abbrev classifyFamily {d : ℕ} (F : AffineFamily PlaneVar R d) :=
  (hilbertFamilyNaturalIso S d).hom.app (CommAlgCat.of S R) F

private def classifyingAmbient (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m) :
    Spec (CommRingCat.of R) ⟶ nestedHilbertAmbient S n m :=
  pullback.lift (classifyFamily (S := S) F).val (classifyFamily (S := S) G).val
    ((classifyFamily (S := S) F).property.trans (classifyFamily (S := S) G).property.symm)

private theorem classifyingAmbient_firstFamily (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) :
    nestedHilbertFirstFamily S n m (classifyingAmbient F G) = F := by
  apply familyOfAffineHilbertPoint_eq_of_classifying S n
  exact (pullback.lift_fst _ _ _).symm

private theorem classifyingAmbient_secondFamily (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) :
    nestedHilbertSecondFamily S n m (classifyingAmbient F G) = G := by
  apply familyOfAffineHilbertPoint_eq_of_classifying S m
  exact (pullback.lift_snd _ _ _).symm

private theorem classifyingAmbient_existsUnique (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    ∃! g : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme S n m, g ≫ inc = classifyingAmbient F G := by
  rw [nestedHilbert_existsUnique_affine_lift_iff, classifyingAmbient_firstFamily,
    classifyingAmbient_secondFamily]
  exact h

/-- The affine morphism to the actual nested Hilbert scheme of a contained pair. -/
def nestedHilbertClassifying (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (h : G.ideal ≤ F.ideal) : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme S n m :=
  (classifyingAmbient_existsUnique F G h).exists.choose

private theorem nestedHilbertClassifying_comp_inclusion (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    nestedHilbertClassifying F G h ≫ inc = classifyingAmbient F G :=
  (classifyingAmbient_existsUnique F G h).exists.choose_spec

@[reassoc (attr := simp)]
theorem nestedHilbertClassifying_overBase (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    nestedHilbertClassifying F G h ≫ nestedHilbertToBase S n m =
      Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
  rw [nestedHilbertToBase, ← Category.assoc, ← Category.assoc,
    nestedHilbertClassifying_comp_inclusion, classifyingAmbient, pullback.lift_fst]
  exact (classifyFamily (S := S) F).property

@[reassoc]
theorem nestedHilbertClassifying_fst (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    nestedHilbertClassifying (S := S) F G h ≫ inc ≫ first =
      ((hilbertFamilyNaturalIso S n).hom.app (CommAlgCat.of S R) F).val := by
  rw [← Category.assoc, nestedHilbertClassifying_comp_inclusion, classifyingAmbient, pullback.lift_fst]

@[reassoc]
theorem nestedHilbertClassifying_snd (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    nestedHilbertClassifying (S := S) F G h ≫ inc ≫ second =
      ((hilbertFamilyNaturalIso S m).hom.app (CommAlgCat.of S R) G).val := by
  rw [← Category.assoc, nestedHilbertClassifying_comp_inclusion, classifyingAmbient, pullback.lift_snd]

@[simp]
theorem nestedHilbertClassifying_firstFamily (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    nestedHilbertFirstFamily S n m (nestedHilbertClassifying F G h ≫ inc) = F := by
  rw [nestedHilbertClassifying_comp_inclusion, classifyingAmbient_firstFamily]

@[simp]
theorem nestedHilbertClassifying_secondFamily (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    nestedHilbertSecondFamily S n m (nestedHilbertClassifying F G h ≫ inc) = G := by
  rw [nestedHilbertClassifying_comp_inclusion, classifyingAmbient_secondFamily]

set_option backward.isDefEq.respectTransparency false in
/-- The affine classifying morphism respects arbitrary coefficient change. -/
theorem nestedHilbertClassifying_baseChange (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) (f : R →ₐ[S] T) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ nestedHilbertClassifying (S := S) F G h =
      nestedHilbertClassifying (S := S) (F.baseChange f.toRingHom) (G.baseChange f.toRingHom)
        (Ideal.map_mono h) := by
  apply nestedHilbert_affinePoint_ext
  · simp only [Category.assoc, nestedHilbertClassifying_overBase]
    exact spec_algHom_comp_algebraMap f
  · simp only [Category.assoc, nestedHilbertFirstFamily_baseChange,
      nestedHilbertClassifying_firstFamily]
  · simp only [Category.assoc, nestedHilbertSecondFamily_baseChange,
      nestedHilbertClassifying_secondFamily]

end QtSelection.Geometry.MonomialChart.Atlas
