import QtSelection.Geometry.Character.GraphClosureGlobalSign
import QtSelection.Geometry.Punctual.OrderedTripleHilbertChart

/-!
# The native graph restriction on the ordered affine charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Character

universe u

set_option backward.isDefEq.respectTransparency false

section SectionTransport

variable {X S Y : Scheme.{u}} {c : S ⟶ X} [IsOpenImmersion c] {p : Y ⟶ X}
  {T : Type u} [CommRing T] {q : Spec (CommRingCat.of T) ⟶ S}
  {g : Spec (CommRingCat.of T) ⟶ Y}

private theorem chartTopLE (H : IsPullback q g c p) :
    (⊤ : (Spec (CommRingCat.of T)).Opens) ≤ g ⁻¹ᵁ (p ⁻¹ᵁ c.opensRange) := by
  change ⊤ ≤ (g ≫ p) ⁻¹ᵁ c.opensRange
  rw [← H.w, Scheme.Hom.comp_preimage, c.preimage_opensRange, q.preimage_top]

private theorem chartSection_isIso (H : IsPullback q g c p) :
    IsIso (g.appLE (p ⁻¹ᵁ c.opensRange) ⊤ (chartTopLE H)) := by
  let : IsOpenImmersion g := by
    rw [← H.isoPullback_hom_snd]
    infer_instance
  have hr : g.opensRange = p ⁻¹ᵁ c.opensRange := by
    apply TopologicalSpace.Opens.ext
    change Set.range g = _
    exact (congrArg (fun k : Spec (CommRingCat.of T) ⟶ Y ↦ Set.range k) H.isoPullback_hom_snd.symm).trans
      (congrArg (fun W : Y.Opens ↦ (W : Set Y))
        ((Scheme.Hom.opensRange_comp_of_isIso H.isoPullback.hom (pullback.snd c p)).trans
          (Scheme.Hom.opensRange_pullbackSnd c p)))
  let : IsIso (g.app (p ⁻¹ᵁ c.opensRange)) := g.isIso_app _ hr.ge
  have ht := top_unique (chartTopLE H)
  have hi : (homOfLE (chartTopLE H)).op = (eqToHom ht.symm).op := Subsingleton.elim _ _
  unfold Scheme.Hom.appLE
  rw [hi]
  infer_instance

/-- On the range of an open affine chart, a Cartesian affine source chart
identifies the actual structure sections with its coordinate ring. -/
def graphChartSectionIso (H : IsPullback q g c p) :
    Γ(Y, p ⁻¹ᵁ c.opensRange) ≅ CommRingCat.of T :=
  letI := chartSection_isIso H
  asIso (g.appLE (p ⁻¹ᵁ c.opensRange) ⊤ (chartTopLE H)) ≪≫ Scheme.ΓSpecIso _

end SectionTransport

section Naturality

variable {X S Y Z : Scheme.{u}} {c : S ⟶ X} [IsOpenImmersion c] {p : Y ⟶ X} {r : Z ⟶ X}
  {T U : Type u} [CommRing T] [CommRing U] {q : Spec (CommRingCat.of T) ⟶ S}
  {s : Spec (CommRingCat.of U) ⟶ S} {g : Spec (CommRingCat.of T) ⟶ Y}
  {d : Spec (CommRingCat.of U) ⟶ Z}

theorem appLE_congr_map {Y' Z' : Scheme.{u}} {a b : Y' ⟶ Z'} (e : a = b)
    (V : Z'.Opens) (W : Y'.Opens) (h : W ≤ a ⁻¹ᵁ V) (h' : W ≤ b ⁻¹ᵁ V) :
    a.appLE V W h = b.appLE V W h' := by
  subst b
  rfl

/-- The section comparison sends the actual direct-image pullback of functions
to the coordinate-ring map between the affine source charts. -/
theorem graphChartSectionIso_mapOver (H : IsPullback q g c p) (H' : IsPullback s d c r)
    (f : Z ⟶ Y) (hf : f ≫ p = r) (k : T →+* U)
    (hk : Spec.map (CommRingCat.ofHom k) ≫ g = d ≫ f)
    (x : Γ(Y, p ⁻¹ᵁ c.opensRange)) :
    (graphChartSectionIso H').hom ((structurePushforwardMapOver f hf).app c.opensRange x) =
      k ((graphChartSectionIso H).hom x) := by
  let V := p ⁻¹ᵁ c.opensRange
  let W := r ⁻¹ᵁ c.opensRange
  let m := Spec.map (CommRingCat.ofHom k)
  have hf' : W ≤ f ⁻¹ᵁ V := by
    change r ⁻¹ᵁ c.opensRange ≤ (f ≫ p) ⁻¹ᵁ c.opensRange
    rw [hf]
  have he : f.appLE V W hf' ≫ d.appLE W ⊤ (chartTopLE H') =
      g.appLE V ⊤ (chartTopLE H) ≫ m.appTop := by
    have ht : (⊤ : (Spec (CommRingCat.of U)).Opens) ≤ m ⁻¹ᵁ ⊤ := by simp
    have ha : m.appTop = m.appLE ⊤ ⊤ ht := by simp [Scheme.Hom.appLE]
    rw [ha, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_map hk.symm V ⊤ _ _
  have he' : f.appLE V W hf' ≫ (graphChartSectionIso H').hom =
      (graphChartSectionIso H).hom ≫ CommRingCat.ofHom k := by
    change f.appLE V W hf' ≫ (d.appLE W ⊤ (chartTopLE H') ≫ (Scheme.ΓSpecIso _).hom) =
      (g.appLE V ⊤ (chartTopLE H) ≫ (Scheme.ΓSpecIso _).hom) ≫ CommRingCat.ofHom k
    have hspec : m.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of U)).hom =
        (Scheme.ΓSpecIso (CommRingCat.of T)).hom ≫ CommRingCat.ofHom k :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom k)
    simpa only [Category.assoc, hspec] using congrArg (fun b ↦ b ≫ (Scheme.ΓSpecIso (CommRingCat.of U)).hom) he
  rw [structurePushforwardMapOver_app]
  exact congrArg (fun b : Γ(Y, V) ⟶ CommRingCat.of U ↦ b x) he'

set_option quotPrecheck false in
local notation "D[" f "," W "]" => (Scheme.Modules.pushforward f).obj (SheafOfModules.unit (Scheme.ringCatSheaf W))

/-- The preceding naturality, for any names `e`, `e'`, `φ` and `κ` of the two section
comparisons, the pullback of functions and the coordinate-ring map. -/
theorem graphChartSections_mapOver (H : IsPullback q g c p) (H' : IsPullback s d c r)
    (f : Z ⟶ Y) (hf : f ≫ p = r) (k : T →+* U)
    (hk : Spec.map (CommRingCat.ofHom k) ≫ g = d ≫ f)
    {φ : D[p, Y] ⟶ D[r, Z]} (hφ : φ = structurePushforwardMapOver f hf)
    {e : Γ(D[p, Y], c.opensRange) → T} (he : ∀ x, e x = (graphChartSectionIso H).hom x)
    {e' : Γ(D[r, Z], c.opensRange) → U} (he' : ∀ x, e' x = (graphChartSectionIso H').hom x)
    {κ : T → U} (hκ : ∀ t, κ t = k t) (x : Γ(D[p, Y], c.opensRange)) :
    e' (φ.app c.opensRange x) = κ (e x) := by
  subst hφ
  rw [he', hκ, he]
  exact graphChartSectionIso_mapOver H H' f hf k hk x

end Naturality

section BaseScalars

variable {X Y : Scheme.{u}} {R T : Type u} [CommRing R] [CommRing T]
  (c : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion c]

/-- The coordinate ring of the ambient affine chart, identified with the
actual sections on its open image. -/
def graphAmbientChartSectionIso : Γ(X, c.opensRange) ≅ CommRingCat.of R :=
  graphChartSectionIso (IsPullback.of_id_fst (f := c))

theorem graphAmbientChartSectionIso_hom :
    (graphAmbientChartSectionIso c).hom =
      c.appLE c.opensRange ⊤ (c.preimage_opensRange).ge ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom :=
  rfl

variable {p : Y ⟶ X} {g : Spec (CommRingCat.of T) ⟶ Y} [Algebra R T]

/-- The genuine structure-ring map into the coefficient chart is the
specified scalar homomorphism. -/
theorem graphChartSectionIso_base (H : IsPullback (Spec.algebraMap R T) g c p)
    (x : Γ(X, c.opensRange)) :
    (graphChartSectionIso H).hom (p.app c.opensRange x) =
      algebraMap R T ((graphAmbientChartSectionIso c).hom x) := by
  have he := graphChartSectionIso_mapOver (IsPullback.of_id_fst (f := c)) H p (Category.comp_id p)
    (algebraMap R T) H.w x
  rw [structurePushforwardMapOver_app] at he
  change (graphChartSectionIso H).hom (p.appLE c.opensRange (p ⁻¹ᵁ c.opensRange) le_rfl x) =
      algebraMap R T ((graphAmbientChartSectionIso c).hom x) at he
  simpa only [Scheme.Hom.appLE_eq_app] using he

/-- The sections over the ambient chart, as its coordinate ring. -/
abbrev graphAmbientCoefficientEquiv : Γ(X, c.opensRange) ≃+* R :=
  (graphAmbientChartSectionIso c).commRingCatIsoToRingEquiv

theorem graphAmbientCoefficientEquiv_invPair :
    RingHomInvPair (graphAmbientCoefficientEquiv c).toRingHom (graphAmbientCoefficientEquiv c).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (graphAmbientCoefficientEquiv c)

theorem graphAmbientCoefficientEquiv_symm_invPair :
    RingHomInvPair (graphAmbientCoefficientEquiv c).symm.toRingHom (graphAmbientCoefficientEquiv c).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (graphAmbientCoefficientEquiv c)

attribute [local instance] graphAmbientCoefficientEquiv_invPair graphAmbientCoefficientEquiv_symm_invPair

/-- The section comparison of a Cartesian affine chart, semilinear over the
coordinate ring of the ambient chart. -/
def graphChartSectionsSemilinearEquiv (H : IsPullback (Spec.algebraMap R T) g c p) :
    Γ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf), c.opensRange)
      ≃ₛₗ[(graphAmbientCoefficientEquiv c).toRingHom] T where
  toAddEquiv := (graphChartSectionIso H).commRingCatIsoToRingEquiv.toAddEquiv
  map_smul' r x := by
    let s : Γ(Y, p ⁻¹ᵁ c.opensRange) := x
    change (graphChartSectionIso H).hom (p.app c.opensRange r * s) =
      graphAmbientCoefficientEquiv c r • (graphChartSectionIso H).hom s
    rw [map_mul, graphChartSectionIso_base]
    exact (Algebra.smul_def (graphAmbientCoefficientEquiv c r)
      (show T from (graphChartSectionIso H).hom s)).symm

end BaseScalars

section HilbertChart

open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B

attribute [local instance] QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputCommRing
  QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputAlgebra


local notation "J" => orderedChartMatchingIdeal K D E L R
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "p" => isospectralPairToHilbert K hn hm
local notation "v" => pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)
local notation "forgetIn" => orderedGraphInputsToAmbient K hn hm h
local notation "forgetMatch" => orderedUnionTripleToAmbient K hn hm h
local notation "aIn" => affineOrderedInputPair K D E R hn hm
local notation "baseIn" => Spec.algebraMap R U
local notation "baseMatch" => Spec.algebraMap R (U ⧸ J)
local notation "q" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))

omit [Algebra ℚ K] in
private theorem hilbertChartTriple_to_inputPair : c ≫ (v) = hilbertChartInputPair K D E R hn hm :=
  pullback.lift_fst _ _ _

/-- The affine ordered input tensor over the full ambient Hilbert chart. -/
def graphOrderedInputChart : Spec (CommRingCat.of U) ⟶ orderedGraphInputsOverAmbient K hn hm h :=
  pullback.lift (aIn) ((baseIn) ≫ c) (by
    rw [Category.assoc, hilbertChartTriple_to_inputPair]
    exact (affineOrderedInputPair_isPullback K D E R hn hm).w.symm)

@[reassoc]
theorem graphOrderedInputChart_toInput :
    graphOrderedInputChart K D E L R hn hm h ≫ pullback.fst (p) (v) = aIn :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem graphOrderedInputChart_toAmbient :
    graphOrderedInputChart K D E L R hn hm h ≫ forgetIn = (baseIn) ≫ c :=
  pullback.lift_snd _ _ _

/-- This is the actual base change of the ordered-input projection. -/
theorem graphOrderedInputChart_isPullback :
    IsPullback (baseIn) (graphOrderedInputChart K D E L R hn hm h) c (forgetIn) := by
  have H : IsPullback (baseIn) (graphOrderedInputChart K D E L R hn hm h ≫ pullback.fst (p) (v)) (c ≫ v) p := by
    rw [graphOrderedInputChart_toInput, hilbertChartTriple_to_inputPair]
    exact affineOrderedInputPair_isPullback K D E R hn hm
  exact H.of_bot (graphOrderedInputChart_toAmbient K D E L R hn hm h).symm
    (IsPullback.of_hasPullback (p) (v)).flip

/-- The matching quotient chart in the actual ordered triple. -/
def graphOrderedMatchingChart : Spec (CommRingCat.of (U ⧸ J)) ⟶ orderedUnionTriple K hn hm h :=
  (orderedUnionTripleOverHilbertChartMatchingSpecIso K D E L R hn hm h).inv ≫
    pullback.snd c (forgetMatch)

/-- This matching quotient is the actual base change of the matching projection. -/
theorem graphOrderedMatchingChart_isPullback :
    IsPullback (baseMatch) (graphOrderedMatchingChart K D E L R hn hm h) c (forgetMatch) := by
  let e := orderedUnionTripleOverHilbertChartMatchingSpecIso K D E L R hn hm h
  have he : e.inv ≫ pullback.fst c (forgetMatch) = baseMatch :=
    orderedUnionTripleOverHilbertChartMatchingSpecIso_inv_fst K D E L R hn hm h
  refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm he rfl
  rw [← he, graphOrderedMatchingChart, Category.assoc, Category.assoc, pullback.condition]

/-- The actual map from matching triples to ordered inputs restricts to
`Spec` of the matching quotient map. -/
theorem graphOrderedMatchingChart_quotient_square :
    q ≫ graphOrderedInputChart K D E L R hn hm h =
      graphOrderedMatchingChart K D E L R hn hm h ≫ orderedUnionTripleToInputsOverAmbient K hn hm h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, graphOrderedInputChart_toInput, orderedUnionTripleToInputsOverAmbient,
      pullback.lift_fst, graphOrderedMatchingChart]
    simpa only [Category.assoc] using
      (orderedUnionTripleOverHilbertChartMatchingSpecIso_inv_snd_toInput K D E L R hn hm h).symm
  · have hscalar : q ≫ (baseIn) = baseMatch := by
      change Spec.map (CommRingCat.ofHom (algebraMap U (U ⧸ J))) ≫ (baseIn) = baseMatch
      simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    change (q ≫ graphOrderedInputChart K D E L R hn hm h) ≫ forgetIn =
      (graphOrderedMatchingChart K D E L R hn hm h ≫ _) ≫ forgetIn
    rw [Category.assoc, graphOrderedInputChart_toAmbient, Category.assoc,
      orderedUnionTripleToInputsOverAmbient_toAmbient, ← Category.assoc, hscalar]
    exact (graphOrderedMatchingChart_isPullback K D E L R hn hm h).w

variable [IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)]

/-- The original ordered-input sections on the affine ambient chart are
the ordered input tensor algebra. -/
def graphOrderedInputChartSectionsEquiv :
    Γ(orderedGraphInputsOverAmbient K hn hm h, (forgetIn) ⁻¹ᵁ (c).opensRange) ≃+* U :=
  (graphChartSectionIso (graphOrderedInputChart_isPullback K D E L R hn hm h)).commRingCatIsoToRingEquiv

/-- The original matching sections on the affine ambient chart are the
quotient of the ordered input tensor algebra by the matching equations. -/
def graphOrderedMatchingChartSectionsEquiv :
    Γ(orderedUnionTriple K hn hm h, (forgetMatch) ⁻¹ᵁ (c).opensRange) ≃+* (U ⧸ J) :=
  (graphChartSectionIso (graphOrderedMatchingChart_isPullback K D E L R hn hm h)).commRingCatIsoToRingEquiv

/-- The restriction of ordered functions on the native affine chart is
literally the quotient by the matching ideal. -/
theorem graphOrderedModuleRestriction_chart_quotient
    (x : Γ(orderedGraphInputsOverAmbient K hn hm h, (forgetIn) ⁻¹ᵁ (c).opensRange)) :
    graphOrderedMatchingChartSectionsEquiv K D E L R hn hm h
      ((graphOrderedModuleRestriction K hn hm h).app (c).opensRange x) =
    Ideal.Quotient.mk J (graphOrderedInputChartSectionsEquiv K D E L R hn hm h x) :=
  graphChartSections_mapOver (graphOrderedInputChart_isPullback K D E L R hn hm h)
    (graphOrderedMatchingChart_isPullback K D E L R hn hm h)
    (orderedUnionTripleToInputsOverAmbient K hn hm h)
    (orderedUnionTripleToInputsOverAmbient_toAmbient K hn hm h) (Ideal.Quotient.mk J)
    (graphOrderedMatchingChart_quotient_square K D E L R hn hm h) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x

end HilbertChart

end QtSelection.Geometry.Character
