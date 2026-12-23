import QtSelection.Geometry.Character.GraphClosureGlobalSignChartQuotient
import QtSelection.Geometry.Punctual.GraphMatchingSurjection

/-!
# The graph closure ideal on the open image of an affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open QtSelection.Geometry.MonomialChart.Atlas

namespace QtSelection.Geometry.Character

open MonomialChart.Representable

universe u

private theorem graphAmbientChartSectionIso_hom_of_imageTop {X : Scheme.{u}}
    {R : Type u} [CommRing R] (c : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion c]
    (h : c ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) = c.opensRange) :
    (graphAmbientChartSectionIso c).hom =
      (X.presheaf.map (eqToHom h).op ≫ (c.appIso ⊤).hom) ≫
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom := by
  rw [graphAmbientChartSectionIso_hom, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]

private theorem mem_ideal_of_imageTop_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    {V W : X.Opens} (hV : IsAffineOpen V) (h : V = W) (r : Γ(X, W)) :
    (X.presheaf.map (eqToHom h).op) r ∈ I.ideal ⟨V, hV⟩ ↔
      r ∈ RingHom.ker (I.subschemeι.app W).hom := by
  subst W
  rw [I.ker_subschemeι_app ⟨V, hV⟩]
  rw [eqToHom_refl, op_id]
  have h₀ : X.presheaf.map (𝟙 (op V)) = 𝟙 Γ(X, V) := X.presheaf.map_id _
  rw [h₀, CommRingCat.id_apply]

set_option quotPrecheck false
set_option hygiene false
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "g" => globalUnionGraphMap K hn hm h
local notation "X" => unionGraphAmbient K hn hm h
set_option hygiene true

variable (K : Type u) [Field K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The chart graph ideal is the kernel of the actual closed inclusion on the
open image, under the chart's identification of its ring of sections. -/
theorem graphClosureChartIdeal_mem_iff_global_kernel (hc : IsOpenImmersion c)
    (r : Γ(X, (c).opensRange)) :
    letI := hc
    (graphAmbientChartSectionIso c).commRingCatIsoToRingEquiv r ∈
      graphClosureChartIdeal K D E L R hn hm h ↔
      r ∈ RingHom.ker (((g).imageι).app (c).opensRange).hom := by
  let := hc
  let U₀ : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let I := (g).ker
  let V : (X).Opens := (c) ''ᵁ U₀.1
  let hV : IsAffineOpen V := U₀.2.image_of_isOpenImmersion c
  let hVU : V = (c).opensRange := (c).image_top_eq_opensRange
  let r₀ : Γ(X, V) := (X).presheaf.map (eqToHom hVU).op r
  let e := (c).appIso U₀.1
  let b := Scheme.ΓSpecIso (CommRingCat.of R)
  have he : (graphAmbientChartSectionIso c).hom r = b.hom (e.hom r₀) := by
    have hE := graphAmbientChartSectionIso_hom_of_imageTop c hVU
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hE) r
  have h₁ : b.inv (b.hom (e.hom r₀)) = e.hom r₀ := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  have h₂ : e.inv (e.hom r₀) = r₀ := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  change (graphAmbientChartSectionIso c).hom r ∈
      ((I.comap c).ideal U₀).comap b.inv.hom ↔
    r ∈ RingHom.ker (I.subschemeι.app (c).opensRange).hom
  rw [Ideal.mem_comap, he, h₁, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Ideal.mem_comap]
  change e.inv (e.hom r₀) ∈ I.ideal ⟨V, hV⟩ ↔
    r ∈ RingHom.ker (I.subschemeι.app (c).opensRange).hom
  rw [h₂]
  exact mem_ideal_of_imageTop_eq I hV hVU r

end QtSelection.Geometry.Character
