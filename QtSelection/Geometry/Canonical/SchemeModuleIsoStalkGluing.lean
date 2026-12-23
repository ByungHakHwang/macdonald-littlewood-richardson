import QtSelection.Geometry.Canonical.SchemeModuleNativeStalkOpenRestriction

/-!
# Gluing native module isomorphisms on their ambient stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u v

variable {X : Scheme.{u}} {M N : X.Modules}

local instance (U : X.Opens) (y : U) :
    RingHomInvPair (schemeOpenImmersionStalkRingEquiv U.ι y).symm.toRingHom
      (schemeOpenImmersionStalkRingEquiv U.ι y).toRingHom :=
  RingHomInvPair.of_ringEquiv (schemeOpenImmersionStalkRingEquiv U.ι y).symm

local instance (U : X.Opens) (y : U) :
    RingHomInvPair (schemeOpenImmersionStalkRingEquiv U.ι y).toRingHom
      (schemeOpenImmersionStalkRingEquiv U.ι y).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (schemeOpenImmersionStalkRingEquiv U.ι y)

private theorem inclusion_mem_image (U : X.Opens) (V : (U : Scheme.{u}).Opens)
    (y : U) (hy : y ∈ V) : U.ι y ∈ U.ι ''ᵁ V := ⟨y, hy, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A local morphism on an open gives a map of the original ambient stalks. -/
def moduleMorphismOnStalk (U : X.Opens) (f : M.restrict U.ι ⟶ N.restrict U.ι)
    {x : X} (hx : x ∈ U) : schemeModuleStalk M x → schemeModuleStalk N x := by
  let y : U := ⟨x, hx⟩
  let m := schemeModuleRestrictStalkEquiv U.ι M y
  let n := schemeModuleRestrictStalkEquiv U.ι N y
  exact fun z ↦ n (schemeModuleStalkMap y f (m.toEquiv.symm z))

set_option backward.isDefEq.respectTransparency false in
private theorem moduleMorphismOnStalk_germ_image (U : X.Opens)
    (f : M.restrict U.ι ⟶ N.restrict U.ι) (V : (U : Scheme.{u}).Opens) (y : U) (hy : y ∈ V)
    (hV : U.ι ''ᵁ V ≤ U) (a : Γ(M.restrict U.ι, V)) :
    moduleMorphismOnStalk U f y.property
        (schemeModuleStalkGerm M (U.ι y) (U.ι ''ᵁ V) (inclusion_mem_image U V y hy) a) =
      schemeModuleStalkGerm N (U.ι y) (U.ι ''ᵁ V) (inclusion_mem_image U V y hy)
        (moduleMorphismOnOpen U f hV a) := by
  let m := schemeModuleRestrictStalkEquiv U.ι M y
  let n := schemeModuleRestrictStalkEquiv U.ι N y
  let w := schemeModuleStalkGerm (M.restrict U.ι) y V hy a
  have hm := schemeModuleRestrictStalkEquiv_germ U.ι M y V hy a
  have hn := schemeModuleRestrictStalkEquiv_germ U.ι N y V hy (f.app V a)
  change n (schemeModuleStalkMap y f (m.toEquiv.symm _)) = _
  rw [← hm]
  change n (schemeModuleStalkMap y f (m.toEquiv.symm (m.toEquiv w))) = _
  rw [Equiv.symm_apply_apply]
  change n (schemeModuleStalkMap y f ((M.restrict U.ι).presheaf.germ V y hy a)) = _
  rw [schemeModuleStalkMap_germ]
  exact hn.trans (congrArg (schemeModuleStalkGerm N (U.ι y) (U.ι ''ᵁ V)
    (inclusion_mem_image U V y hy)) (moduleMorphismOnOpen_image U V f hV a).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating on a germ commutes with evaluating the local morphism on its section. -/
theorem moduleMorphismOnStalk_germ (U : X.Opens) (f : M.restrict U.ι ⟶ N.restrict U.ι)
    {W : X.Opens} (hW : W ≤ U) (x : X) (hx : x ∈ W) (a : Γ(M, W)) :
    moduleMorphismOnStalk U f (hW hx) (schemeModuleStalkGerm M x W hx a) =
      schemeModuleStalkGerm N x W hx (moduleMorphismOnOpen U f hW a) := by
  let V := U.ι ⁻¹ᵁ W
  have e : U.ι ''ᵁ V = W := by
    ext z
    change (∃ y : U, U.ι y ∈ W ∧ U.ι y = z) ↔ z ∈ W
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hW hz⟩, hz, rfl⟩
  let P (Z : X.Opens) : Prop := ∀ (h : Z ≤ U) (z : X) (hz : z ∈ Z) (m : Γ(M, Z)),
    moduleMorphismOnStalk U f (h hz) (schemeModuleStalkGerm M z Z hz m) =
      schemeModuleStalkGerm N z Z hz (moduleMorphismOnOpen U f h m)
  have hf : P (U.ι ''ᵁ V) := by
    intro h z hz m
    change ∃ y : U, y ∈ V ∧ U.ι y = z at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact moduleMorphismOnStalk_germ_image U f V y hy h m
  exact (show P W from e ▸ hf) hW x hx a

set_option backward.isDefEq.respectTransparency false in
/-- If all local isomorphisms agree on the original stalks of a cover, they
glue to an isomorphism of the original native scheme modules. -/
def moduleIsoGluingOfStalks {ι : Type v} (U : ι → X.Opens) (hcover : (⨆ i, U i) = ⊤)
    (e : ∀ i, M.restrict (U i).ι ≅ N.restrict (U i).ι)
    (he : ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (z : schemeModuleStalk M x),
      moduleMorphismOnStalk (U i) (e i).hom hi z = moduleMorphismOnStalk (U j) (e j).hom hj z) :
    M ≅ N := by
  refine moduleIsoGluing U hcover e ?_
  intro i j W hi hj a
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf X.ringCatSheaf).obj N) W
  intro x hx
  change schemeModuleStalkGerm N x W hx (moduleMorphismOnOpen (U i) (e i).hom hi a) =
    schemeModuleStalkGerm N x W hx (moduleMorphismOnOpen (U j) (e j).hom hj a)
  rw [← moduleMorphismOnStalk_germ (U i) (e i).hom hi x hx a,
    ← moduleMorphismOnStalk_germ (U j) (e j).hom hj x hx a]
  exact he i j x (hi hx) (hj hx) _

end QtSelection.Geometry.Canonical
