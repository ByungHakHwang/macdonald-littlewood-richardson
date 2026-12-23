import QtSelection.Geometry.Character.GraphClosureEmptyInputSignScale

/-!
# Pullback of functions under a symmetry of a matching chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

variable {X S Y : Scheme.{u}} {c : S ⟶ X} [IsOpenImmersion c] {p : Y ⟶ X}
  {T : Type u} [CommRing T] {q : Spec (CommRingCat.of T) ⟶ S} {g : Spec (CommRingCat.of T) ⟶ Y}

/-- A commuting lift of a chart self-map preserves the ambient chart open. -/
theorem graphChart_range_le_preimage (f : X ⟶ X) (s : S ⟶ S) (hs : s ≫ c = c ≫ f) :
    c.opensRange ≤ f ⁻¹ᵁ c.opensRange := by
  intro x hx
  obtain ⟨z, rfl⟩ : x ∈ Set.range c := hx
  exact ⟨s z, congrArg (fun h : S ⟶ X ↦ h z) hs⟩

/-- A self-map preserving the range of the Cartesian chart acts on its
structure sections by the coordinate-ring map of its affine lift. -/
theorem graphChartSectionIso_appLE_of_commuting (H : IsPullback q g c p) (f : Y ⟶ Y) (k : T →+* T)
    (hk : Spec.map (CommRingCat.ofHom k) ≫ g = g ≫ f)
    (hf : (p ⁻¹ᵁ c.opensRange) ≤ f ⁻¹ᵁ (p ⁻¹ᵁ c.opensRange))
    (x : Γ(Y, p ⁻¹ᵁ c.opensRange)) :
    (graphChartSectionIso H).hom (f.appLE _ _ hf x) = k ((graphChartSectionIso H).hom x) := by
  let V := p ⁻¹ᵁ c.opensRange
  let m := Spec.map (CommRingCat.ofHom k)
  have hg : (⊤ : (Spec (CommRingCat.of T)).Opens) ≤ g ⁻¹ᵁ V := by
    change ⊤ ≤ (g ≫ p) ⁻¹ᵁ c.opensRange
    rw [← H.w, Scheme.Hom.comp_preimage, c.preimage_opensRange, q.preimage_top]
  have he : f.appLE V V hf ≫ g.appLE V ⊤ hg = g.appLE V ⊤ hg ≫ m.appTop := by
    have ht : (⊤ : (Spec (CommRingCat.of T)).Opens) ≤ m ⁻¹ᵁ ⊤ := by simp
    have hTop : m.appTop = m.appLE ⊤ ⊤ ht := by simp [Scheme.Hom.appLE]
    rw [hTop, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_map hk.symm V ⊤ _ _
  have hSpec : m.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of T)).hom ≫ CommRingCat.ofHom k :=
    Scheme.ΓSpecIso_naturality (CommRingCat.ofHom k)
  have hIso : f.appLE V V hf ≫ (graphChartSectionIso H).hom =
      (graphChartSectionIso H).hom ≫ CommRingCat.ofHom k := by
    change f.appLE V V hf ≫ (g.appLE V ⊤ hg ≫ (Scheme.ΓSpecIso _).hom) =
      (g.appLE V ⊤ hg ≫ (Scheme.ΓSpecIso _).hom) ≫ CommRingCat.ofHom k
    simpa only [Category.assoc, hSpec] using
      congrArg (fun v ↦ v ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom) he
  exact congrArg (fun v : Γ(Y, V) ⟶ CommRingCat.of T ↦ v x) hIso

theorem graphAmbientChartSectionIso_appLE_of_commuting {R : Type u} [CommRing R]
    {c : Spec (CommRingCat.of R) ⟶ X} [IsOpenImmersion c] (f : X ⟶ X) (k : R →+* R)
    (hk : Spec.map (CommRingCat.ofHom k) ≫ c = c ≫ f) (hOpen : c.opensRange ≤ f ⁻¹ᵁ c.opensRange)
    (r : Γ(X, c.opensRange)) :
    (graphAmbientChartSectionIso c).hom (f.appLE _ _ hOpen r) = k ((graphAmbientChartSectionIso c).hom r) := by
  exact graphChartSectionIso_appLE_of_commuting (IsPullback.of_id_fst (f := c)) f k hk hOpen r

end QtSelection.Geometry.Character

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ}
  (D L : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (a b : Kˣ) (σ : R →+* R)
  {hD : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom}
  {hL : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom}
  [IsOpenImmersion (emptyInputHilbertChart K D L R hn)]

local notation "c" => emptyInputHilbertChart K D L R hn
local notation "V" => (c).opensRange
local notation "Y" => emptyInputOrderedMatching K hn
local notation "p" => emptyInputOrderedMatchingToAmbient K hn
private abbrev Permutations (_ : Type u) (n : ℕ) := Equiv.Perm (OrderedLabel.{u} n)

end QtSelection.Geometry.Character
