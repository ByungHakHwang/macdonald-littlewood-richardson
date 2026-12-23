import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Gluing open chart maps to an isomorphism

Local open immersions glue in both directions when they agree on the two
sets of overlaps. Properness over a separated base comparison forces the
union of the target charts to be the entire irreducible target.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Blowup

universe u v

variable {X Y B W : Scheme.{u}}
variable (U : X.OpenCover.{v}) (a : ∀ i, U.X i ⟶ Y)

section Covers

variable [∀ i, IsOpenImmersion (a i)]
variable (hSource : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ a i = pullback.snd _ _ ≫ a j)
variable (hTarget : ∀ i j, pullback.fst (a i) (a j) ≫ U.f i = pullback.snd _ _ ≫ U.f j)

omit [∀ i, IsOpenImmersion (a i)] in
/-- The image of the glued map is the union of its chart images. -/
theorem range_glueChartMaps : Set.range (U.glueMorphisms a hSource) = ⋃ i, Set.range (a i) := by
  ext y
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, z, rfl⟩ := U.exists_eq x
    exact ⟨i, z, by rw [← Scheme.Hom.comp_apply, U.ι_glueMorphisms]⟩
  · rintro ⟨i, z, rfl⟩
    exact ⟨U.f i z, by rw [← Scheme.Hom.comp_apply, U.ι_glueMorphisms]⟩

/-- Compatible open charts covering both schemes glue to an isomorphism. -/
def isoOfCompatibleChartCovers (hCover : ∀ y : Y, ∃ i z, a i z = y) : X ≅ Y := by
  let V : Y.OpenCover.{v} := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) U.I₀ U.X a hCover
  let f := U.glueMorphisms a hSource
  let g := V.glueMorphisms U.f hTarget
  have hf (i : U.I₀) : U.f i ≫ f = a i := U.ι_glueMorphisms a hSource i
  have hg (i : U.I₀) : a i ≫ g = U.f i := V.ι_glueMorphisms U.f hTarget i
  refine ⟨f, g, U.hom_ext _ _ ?_, V.hom_ext _ _ ?_⟩
  · intro i
    rw [← Category.assoc, hf, hg, Category.comp_id]
  · intro i
    let k : U.I₀ := i
    change a k ≫ g ≫ f = a k ≫ 𝟙 Y
    rw [← Category.assoc, hg k, hf k, Category.comp_id]

@[reassoc]
theorem chart_comp_isoOfCompatibleChartCovers (hCover : ∀ y : Y, ∃ i z, a i z = y) (i : U.I₀) :
    U.f i ≫ (isoOfCompatibleChartCovers U a hSource hTarget hCover).hom = a i :=
  U.ι_glueMorphisms a hSource i

include hSource hTarget in
/-- A nonempty proper source and an irreducible target make the compatible
open chart maps into a global isomorphism over the base. -/
theorem exists_isoOfProperChartMaps [Nonempty X] [PreirreducibleSpace Y]
    (p : X ⟶ B) (q : Y ⟶ B) [IsProper p] [IsSeparated q]
    (hBase : ∀ i, a i ≫ q = U.f i ≫ p) :
    ∃ e : X ≅ Y, e.hom ≫ q = p ∧ ∀ i, U.f i ≫ e.hom = a i := by
  let f := U.glueMorphisms a hSource
  have hOver : f ≫ q = p := U.hom_ext _ _ fun i ↦ by
    rw [← Category.assoc, show U.f i ≫ f = a i from U.ι_glueMorphisms a hSource i, hBase]
  let hProper : IsProper (f ≫ q) := hOver.symm ▸ ‹IsProper p›
  let hProperF : IsProper f := IsProper.of_comp f q
  have hRange : Set.range f = ⋃ i, Set.range (a i) := range_glueChartMaps U a hSource
  have hOpen : IsOpen (Set.range f) := by
    rw [hRange]
    exact isOpen_iUnion fun i ↦ (a i).isOpenEmbedding.isOpen_range
  have hClosed : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hDense : Dense (Set.range f) := hOpen.dense (Set.range_nonempty f)
  have hTop : Set.range f = Set.univ := hClosed.closure_eq.symm.trans hDense.closure_eq
  have hCover (y : Y) : ∃ i z, a i z = y := by
    have hy : y ∈ Set.range f := by rw [hTop]; exact Set.mem_univ y
    rw [hRange, Set.mem_iUnion] at hy
    exact hy
  exact ⟨isoOfCompatibleChartCovers U a hSource hTarget hCover, hOver,
    chart_comp_isoOfCompatibleChartCovers U a hSource hTarget hCover⟩

end Covers

section DenseCheck

private theorem pullback_comp_eq_of_commonDominantPoint {Z₁ Z₂ : Scheme.{u}} [IsReduced X]
    (s₁ : Z₁ ⟶ X) (s₂ : Z₂ ⟶ X) [IsOpenImmersion s₁] [IsOpenImmersion s₂]
    (a₁ : Z₁ ⟶ Y) (a₂ : Z₂ ⟶ Y) (p : X ⟶ B) (q : Y ⟶ B) [IsSeparated q]
    (h₁ : a₁ ≫ q = s₁ ≫ p) (h₂ : a₂ ≫ q = s₂ ≫ p)
    (x : W ⟶ X) [IsDominant x] (w₁ : W ⟶ Z₁) (w₂ : W ⟶ Z₂)
    (hx₁ : w₁ ≫ s₁ = x) (hx₂ : w₂ ≫ s₂ = x) (hy : w₁ ≫ a₁ = w₂ ≫ a₂) :
    pullback.fst s₁ s₂ ≫ a₁ = pullback.snd _ _ ≫ a₂ := by
  let l := pullback.lift w₁ w₂ (hx₁.trans hx₂.symm)
  let r := pullback.fst s₁ s₂ ≫ s₁
  have hfst : l ≫ pullback.fst s₁ s₂ = w₁ := pullback.lift_fst _ _ _
  have hsnd : l ≫ pullback.snd s₁ s₂ = w₂ := pullback.lift_snd _ _ _
  have h : l ≫ r = x := by
    change l ≫ pullback.fst s₁ s₂ ≫ s₁ = x
    rw [← Category.assoc, hfst, hx₁]
  let hReduced : IsReduced (pullback s₁ s₂) := isReduced_of_isOpenImmersion r
  let hDom : IsDominant (l ≫ r) := h.symm ▸ ‹IsDominant x›
  let hLift : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l r
  refine ext_of_isDominant_of_isSeparated q ?_ l ?_
  · rw [Category.assoc, Category.assoc, h₁, h₂]
    exact pullback.condition_assoc _
  · rw [← Category.assoc, hfst, ← Category.assoc, hsnd]
    exact hy

/-- A common dominant scheme point provides the two compatibility checks.
For integral schemes one can use a common point with values in the generic residue field. -/
theorem exists_isoOfProperChartMaps_of_commonDominantPoint
    [IsIntegral X] [IsIntegral Y] [∀ i, IsOpenImmersion (a i)]
    (p : X ⟶ B) (q : Y ⟶ B) [IsProper p] [IsSeparated q]
    (hBase : ∀ i, a i ≫ q = U.f i ≫ p)
    (x : W ⟶ X) (y : W ⟶ Y) [IsDominant x] [IsDominant y] (w : ∀ i, W ⟶ U.X i)
    (hx : ∀ i, w i ≫ U.f i = x) (hy : ∀ i, w i ≫ a i = y) :
    ∃ e : X ≅ Y, e.hom ≫ q = p ∧ ∀ i, U.f i ≫ e.hom = a i :=
  exists_isoOfProperChartMaps U a
    (fun i j ↦ pullback_comp_eq_of_commonDominantPoint (U.f i) (U.f j) (a i) (a j) p q
      (hBase i) (hBase j) x (w i) (w j) (hx i) (hx j) ((hy i).trans (hy j).symm))
    (fun i j ↦ pullback_comp_eq_of_commonDominantPoint (a i) (a j) (U.f i) (U.f j) q p
      (hBase i).symm (hBase j).symm y (w i) (w j) (hy i) (hy j) ((hx i).trans (hx j).symm)) p q hBase

end DenseCheck

end QtSelection.Geometry.Blowup
