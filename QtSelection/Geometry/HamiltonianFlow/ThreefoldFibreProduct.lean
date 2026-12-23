import QtSelection.Geometry.HamiltonianFlow.SchematicImageProduct

/-!
# Threefold fibre products over a common base
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.HamiltonianFlow

universe u

variable {S : Scheme.{u}} {X Y : Fin 3 → Scheme.{u}}

/-- The fibre product of three schemes over the same base. -/
abbrev tripleProduct (f : ∀ i, X i ⟶ S) : Scheme.{u} :=
  pullback (pullback.fst (f 0) (f 1) ≫ f 0) (f 2)

/-- The structure map of the threefold fibre product. -/
abbrev tripleProductToBase (f : ∀ i, X i ⟶ S) : tripleProduct f ⟶ S :=
  pullback.fst _ _ ≫ pullback.fst (f 0) (f 1) ≫ f 0

/-- The projection to one factor of the threefold fibre product. -/
def tripleProjection (f : ∀ i, X i ⟶ S) (i : Fin 3) : tripleProduct f ⟶ X i :=
  Fin.cases (pullback.fst _ _ ≫ pullback.fst (f 0) (f 1))
    (Fin.cases (pullback.fst _ _ ≫ pullback.snd (f 0) (f 1))
      (Fin.cases (pullback.snd _ _) (fun j ↦ Fin.elim0 j))) i

/-- Each projection gives the same structure map to the base. -/
@[reassoc]
theorem tripleProjection_toBase (f : ∀ i, X i ⟶ S) (i : Fin 3) :
    tripleProjection f i ≫ f i = tripleProductToBase f := by
  fin_cases i
  · exact Category.assoc _ _ _
  · change (pullback.fst _ _ ≫ pullback.snd (f 0) (f 1)) ≫ f 1 =
      pullback.fst _ _ ≫ pullback.fst (f 0) (f 1) ≫ f 0
    rw [Category.assoc, ← pullback.condition]
  · exact (pullback.condition (f := pullback.fst (f 0) (f 1) ≫ f 0) (g := f 2)).symm

/-- A compatible family of three maps over the base gives a map to the product. -/
def tripleLift (f : ∀ i, X i ⟶ S) {W : Scheme.{u}} (b : W ⟶ S)
    (a : ∀ i, W ⟶ X i) (ha : ∀ i, a i ≫ f i = b) : W ⟶ tripleProduct f :=
  pullback.lift (pullback.lift (a 0) (a 1) ((ha 0).trans (ha 1).symm)) (a 2) (by
    rw [pullback.lift_fst_assoc, ha 0, ha 2])

@[reassoc (attr := simp)]
theorem tripleLift_comp_projection (f : ∀ i, X i ⟶ S) {W : Scheme.{u}} (b : W ⟶ S)
    (a : ∀ i, W ⟶ X i) (ha : ∀ i, a i ≫ f i = b) (i : Fin 3) :
    tripleLift f b a ha ≫ tripleProjection f i = a i := by
  fin_cases i
  · change tripleLift f b a ha ≫ pullback.fst _ _ ≫ pullback.fst (f 0) (f 1) = a 0
    simp [tripleLift]
  · change tripleLift f b a ha ≫ pullback.fst _ _ ≫ pullback.snd (f 0) (f 1) = a 1
    simp [tripleLift]
  · exact pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem tripleLift_toBase (f : ∀ i, X i ⟶ S) {W : Scheme.{u}} (b : W ⟶ S)
    (a : ∀ i, W ⟶ X i) (ha : ∀ i, a i ≫ f i = b) :
    tripleLift f b a ha ≫ tripleProductToBase f = b := by
  rw [← tripleProjection_toBase f 0, tripleLift_comp_projection_assoc, ha]

/-- Maps to the threefold product are determined by their projections. -/
theorem tripleProduct_hom_ext (f : ∀ i, X i ⟶ S) {W : Scheme.{u}} {g h : W ⟶ tripleProduct f}
    (he : ∀ i, g ≫ tripleProjection f i = h ≫ tripleProjection f i) : g = h := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact he 0
    · rw [Category.assoc, Category.assoc]
      exact he 1
  · exact he 2

/-- The map of threefold products induced by maps of the individual factors. -/
def tripleMap (f : ∀ i, X i ⟶ S) (g : ∀ i, Y i ⟶ S) (a : ∀ i, X i ⟶ Y i)
    (ha : ∀ i, a i ≫ g i = f i) : tripleProduct f ⟶ tripleProduct g :=
  tripleLift g (tripleProductToBase f) (fun i ↦ tripleProjection f i ≫ a i) (fun i ↦ by
    rw [Category.assoc, ha, tripleProjection_toBase])

@[reassoc (attr := simp)]
theorem tripleMap_comp_projection (f : ∀ i, X i ⟶ S) (g : ∀ i, Y i ⟶ S) (a : ∀ i, X i ⟶ Y i)
    (ha : ∀ i, a i ≫ g i = f i) (i : Fin 3) :
    tripleMap f g a ha ≫ tripleProjection g i = tripleProjection f i ≫ a i :=
  tripleLift_comp_projection _ _ _ _ _

@[reassoc (attr := simp)]
theorem tripleMap_toBase (f : ∀ i, X i ⟶ S) (g : ∀ i, Y i ⟶ S) (a : ∀ i, X i ⟶ Y i)
    (ha : ∀ i, a i ≫ g i = f i) :
    tripleMap f g a ha ≫ tripleProductToBase g = tripleProductToBase f :=
  tripleLift_toBase _ _ _ _

/-- A property stable under composition and base change is inherited by the
threefold product of maps. -/
theorem tripleMap_mem_of_stable (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (f : ∀ i, X i ⟶ S) (g : ∀ i, Y i ⟶ S) (a : ∀ i, X i ⟶ Y i)
    (ha : ∀ i, a i ≫ g i = f i) (hp : ∀ i, P (a i)) : P (tripleMap f g a ha) := by
  let b := pullback.map (f 0) (f 1) (g 0) (g 1) (a 0) (a 1) (𝟙 S)
    (by simpa only [Category.comp_id] using (ha 0).symm)
    (by simpa only [Category.comp_id] using (ha 1).symm)
  have hb : P b := pullbackMap_mem_of_stable P _ _ _ _ _ _ (ha 0).symm (ha 1).symm (hp 0) (hp 1)
  have hbBase : b ≫ pullback.fst (g 0) (g 1) ≫ g 0 = pullback.fst (f 0) (f 1) ≫ f 0 := by
    simp [b, pullback.map, Category.assoc, ha]
  let c : tripleProduct f ⟶ tripleProduct g :=
    pullback.map _ _ _ _ b (a 2) (𝟙 S)
      (by simpa only [Category.comp_id] using hbBase.symm)
      (by simpa only [Category.comp_id] using (ha 2).symm)
  have hc : P c := pullbackMap_mem_of_stable P _ _ _ _ _ _ hbBase.symm (ha 2).symm hb (hp 2)
  have hEq : c = tripleMap f g a ha := by
    apply tripleProduct_hom_ext
    intro i
    rw [tripleMap_comp_projection]
    fin_cases i
    · change c ≫ pullback.fst _ _ ≫ pullback.fst (g 0) (g 1) =
        (pullback.fst _ _ ≫ pullback.fst (f 0) (f 1)) ≫ a 0
      simp [c, b, pullback.map, Category.assoc]
    · change c ≫ pullback.fst _ _ ≫ pullback.snd (g 0) (g 1) =
        (pullback.fst _ _ ≫ pullback.snd (f 0) (f 1)) ≫ a 1
      simp [c, b, pullback.map, Category.assoc]
    · change c ≫ pullback.snd _ _ = pullback.snd _ _ ≫ a 2
      simp [c, pullback.map]
  exact hEq ▸ hc

section Regroup

variable (f : ∀ i, X i ⟶ S) (g : ∀ i, Y i ⟶ S)

/-- The structure maps of the three rolewise products of the two triples. -/
abbrev pairedProductToBase (i : Fin 3) : pullback (f i) (g i) ⟶ S :=
  pullback.fst (f i) (g i) ≫ f i

private abbrev blockProduct :=
  pullback (tripleProductToBase f) (tripleProductToBase g)

private abbrev roleProduct := tripleProduct (pairedProductToBase f g)

private def regroupToRoles : blockProduct f g ⟶ roleProduct f g :=
  tripleLift (pairedProductToBase f g)
    (pullback.fst _ _ ≫ tripleProductToBase f)
    (fun i ↦ pullback.lift (pullback.fst _ _ ≫ tripleProjection f i)
      (pullback.snd _ _ ≫ tripleProjection g i) (by
        rw [Category.assoc, Category.assoc, tripleProjection_toBase f i,
          tripleProjection_toBase g i]
        exact pullback.condition))
    (fun i ↦ by simp only [pullback.lift_fst_assoc, Category.assoc, tripleProjection_toBase])

@[reassoc (attr := simp)]
private theorem regroupToRoles_left (i : Fin 3) :
    regroupToRoles f g ≫ tripleProjection (pairedProductToBase f g) i ≫ pullback.fst (f i) (g i) =
      pullback.fst _ _ ≫ tripleProjection f i := by
  simp only [regroupToRoles, tripleLift_comp_projection_assoc, pullback.lift_fst]

@[reassoc (attr := simp)]
private theorem regroupToRoles_right (i : Fin 3) :
    regroupToRoles f g ≫ tripleProjection (pairedProductToBase f g) i ≫ pullback.snd (f i) (g i) =
      pullback.snd _ _ ≫ tripleProjection g i := by
  simp only [regroupToRoles, tripleLift_comp_projection_assoc, pullback.lift_snd]

private def regroupToBlocks : roleProduct f g ⟶ blockProduct f g :=
  pullback.lift
    (tripleLift f (tripleProductToBase (pairedProductToBase f g))
      (fun i ↦ tripleProjection (pairedProductToBase f g) i ≫ pullback.fst (f i) (g i))
      (fun i ↦ by rw [Category.assoc]; exact tripleProjection_toBase _ _))
    (tripleLift g (tripleProductToBase (pairedProductToBase f g))
      (fun i ↦ tripleProjection (pairedProductToBase f g) i ≫ pullback.snd (f i) (g i))
      (fun i ↦ by rw [Category.assoc, ← pullback.condition]; exact tripleProjection_toBase _ _))
    (by simp only [tripleLift_toBase])

@[reassoc (attr := simp)]
private theorem regroupToBlocks_left (i : Fin 3) :
    regroupToBlocks f g ≫ pullback.fst _ _ ≫ tripleProjection f i =
      tripleProjection (pairedProductToBase f g) i ≫ pullback.fst (f i) (g i) := by
  simp only [regroupToBlocks, pullback.lift_fst_assoc, tripleLift_comp_projection]

@[reassoc (attr := simp)]
private theorem regroupToBlocks_right (i : Fin 3) :
    regroupToBlocks f g ≫ pullback.snd _ _ ≫ tripleProjection g i =
      tripleProjection (pairedProductToBase f g) i ≫ pullback.snd (f i) (g i) := by
  simp only [regroupToBlocks, pullback.lift_snd_assoc, tripleLift_comp_projection]

/-- The product of two triples can be regrouped into the triple of their
rolewise products. -/
def regroupTripleProducts : blockProduct f g ≅ roleProduct f g where
  hom := regroupToRoles f g
  inv := regroupToBlocks f g
  hom_inv_id := by
    apply pullback.hom_ext
    · apply tripleProduct_hom_ext
      intro i
      simp
    · apply tripleProduct_hom_ext
      intro i
      simp
  inv_hom_id := by
    apply tripleProduct_hom_ext
    intro i
    apply pullback.hom_ext
    · simp
    · simp

@[reassoc (attr := simp)]
theorem regroupTripleProducts_hom_left (i : Fin 3) :
    (regroupTripleProducts f g).hom ≫
        tripleProjection (pairedProductToBase f g) i ≫ pullback.fst (f i) (g i) =
      pullback.fst _ _ ≫ tripleProjection f i :=
  regroupToRoles_left f g i

@[reassoc (attr := simp)]
theorem regroupTripleProducts_hom_right (i : Fin 3) :
    (regroupTripleProducts f g).hom ≫
        tripleProjection (pairedProductToBase f g) i ≫ pullback.snd (f i) (g i) =
      pullback.snd _ _ ≫ tripleProjection g i :=
  regroupToRoles_right f g i

@[reassoc (attr := simp)]
theorem regroupTripleProducts_inv_left (i : Fin 3) :
    (regroupTripleProducts f g).inv ≫ pullback.fst _ _ ≫ tripleProjection f i =
      tripleProjection (pairedProductToBase f g) i ≫ pullback.fst (f i) (g i) :=
  regroupToBlocks_left f g i

@[reassoc (attr := simp)]
theorem regroupTripleProducts_inv_right (i : Fin 3) :
    (regroupTripleProducts f g).inv ≫ pullback.snd _ _ ≫ tripleProjection g i =
      tripleProjection (pairedProductToBase f g) i ≫ pullback.snd (f i) (g i) :=
  regroupToBlocks_right f g i

end Regroup

end QtSelection.Geometry.HamiltonianFlow
