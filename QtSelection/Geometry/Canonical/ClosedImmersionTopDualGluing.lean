import QtSelection.Geometry.Canonical.ClosedImmersionAffineTopDualGerm
import QtSelection.Geometry.Canonical.ClosedImmersionAffineTopDualNaturality
import QtSelection.Geometry.Canonical.ModuleIsoGluingAffineGermsNaturality

/-!
# The global top dual comparison for a regular closed immersion
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
open Opposite TopologicalSpace QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option maxRecDepth 5500

section Concentration

variable {Y : Scheme.{u}} (K : CochainComplex Y.Modules ℤ) (d : ℤ)
  [K.IsStrictlyLE d] [K.IsGE 0] [K.IsLE 0]

private theorem affineOpenResolution_concentration {U : Y.Opens} (hU : IsAffineOpen U)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent) :
    let L := ((schemeModuleSectionsOnOpen U).mapHomologicalComplex (.up ℤ)).obj K
    CochainComplex.IsStrictlyLE L d ∧ CochainComplex.IsGE L 0 ∧ CochainComplex.IsLE L 0 := by
  let G := schemeModuleSectionsOnOpen U
  let L : CochainComplex (ModuleCat.{u} Γ(Y, U)) ℤ := (G.mapHomologicalComplex (.up ℤ)).obj K
  refine ⟨(isStrictlyLE_iff L d).mpr (fun j hj ↦ G.map_isZero (K.isZero_of_isStrictlyLE d j hj)), ?_, ?_⟩
  · exact (isGE_iff L 0).mpr fun j hj ↦ (exactAt_iff_isZero_homology L j).mpr
      ((G.map_isZero (K.isZero_of_isGE 0 j hj)).of_iso (schemeModuleAffineOpenSectionsHomologyIso hU K j hK))
  · exact (isLE_iff L 0).mpr fun j hj ↦ (exactAt_iff_isZero_homology L j).mpr
      ((G.map_isZero (K.isZero_of_isLE 0 j hj)).of_iso (schemeModuleAffineOpenSectionsHomologyIso hU K j hK))

private theorem nativeStalkResolution_concentration (x : Y) :
    let L := ((schemeModuleStalkFunctor Y x).mapHomologicalComplex (.up ℤ)).obj K
    CochainComplex.IsStrictlyLE L d ∧ CochainComplex.IsGE L 0 ∧ CochainComplex.IsLE L 0 := by
  let F := schemeModuleStalkFunctor Y x
  let L : CochainComplex (ModuleCat.{u} (Y.presheaf.stalk x)) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj K
  refine ⟨(isStrictlyLE_iff L d).mpr (fun j hj ↦ F.map_isZero (K.isZero_of_isStrictlyLE d j hj)), ?_, ?_⟩
  · exact (isGE_iff L 0).mpr fun j hj ↦ (exactAt_iff_isZero_homology L j).mpr
      ((F.map_isZero (K.isZero_of_isGE 0 j hj)).of_iso ((K.sc j).mapHomologyIso F))
  · exact (isLE_iff L 0).mpr fun j hj ↦ (exactAt_iff_isZero_homology L j).mpr
      ((F.map_isZero (K.isZero_of_isLE 0 j hj)).of_iso ((K.sc j).mapHomologyIso F))

end Concentration

private theorem sections_subsingleton_of_stalk_isZero {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens)
    (h : ∀ x ∈ U, IsZero (schemeModuleStalk M x)) : Subsingleton Γ(M, U) := by
  constructor
  intro a b
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf Y.ringCatSheaf).obj M) U
  intro x hx
  let _ : Subsingleton (schemeModuleStalk M x) := ModuleCat.subsingleton_of_isZero (h x hx)
  exact Subsingleton.elim (schemeModuleStalkGerm M x U hx a) (schemeModuleStalkGerm M x U hx b)

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (f : Y ⟶ Spec (CommRingCat.of κ)) (M : X.Modules) [M.IsQuasicoherent] (k s : ℕ)
  (K : CochainComplex Y.Modules ℤ)

local notation "W" => relativeExteriorCotangentSheaf κ f (k + 1 + s)
local notation "Q" => relativeExteriorCotangentSheaf κ (i ≫ f) s
local notation "Push" => Scheme.Modules.pushforward i
local notation "D" => schemeModuleReflectedInternalHom K (W)
local notation "H" => (D).homology ((k + 1 : ℕ) : ℤ)
local notation "J" => (Push).obj (schemeModuleInternalHom M (Q))

/-- The canonical comparison on a cover of a regular closed immersion
glues to an isomorphism of the literal top dual cohomology sheaf.
It carries every compatible chain lift to precomposition on the closed
direct image of the coefficient dual with determinant values. -/
theorem exists_closedImmersionTopDualIso (d : ℤ) [K.IsStrictlyLE d] [K.IsGE 0] [K.IsLE 0]
    [(W).IsQuasicoherent] [(J).IsQuasicoherent]
    (e : K.homology 0 ≅ (Push).obj M)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent) (hD : ∀ j : ℤ, ((D).X j).IsQuasicoherent)
    (hProjective : ∀ (x : Y) (n : ℤ), Projective (schemeModuleStalk (K.X n) x))
    (hEval : ∀ (x : Y) (n : ℤ), Function.Bijective (schemeModuleInternalHomStalkEval (K.X n) (W) x))
    (hTarget : ∀ y : X, Function.Bijective (schemeModuleInternalHomStalkEval M (Q) y))
    (hOff : ∀ x ∉ Set.range i, IsZero (schemeModuleStalk (H) x))
    (hChart : ∀ y : X, ∃ U : Y.Opens, i y ∈ U ∧ Nonempty (ClosedImmersionAffineTopDualData κ i f M U k s) ∧
      (∀ n : ℤ, Module.Finite Γ(Y, U) Γ(K.X n, U)) ∧ (∀ n : ℤ, Module.Projective Γ(Y, U) Γ(K.X n, U))) :
    ∃ E : (H) ≅ (J), ∀ (g : K ⟶ K) (φ : M ⟶ M),
      homologyMap g 0 ≫ e.hom = e.hom ≫ (Push).map φ →
      homologyMap (schemeModuleReflectedInternalHomMap g (W)) ((k + 1 : ℕ) : ℤ) ≫ E.hom =
        E.hom ≫ (Push).map (schemeModuleInternalHomPrecomp (N := Q) φ) := by
  classical
  let _ : (H).IsQuasicoherent := schemeComplexHomology_isQuasicoherent _ _ hD
  choose U hMem hData hFin hProj using hChart
  let a (y : X) := (hData y).some
  let Off : Y.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hOut (x : Off) : ∃ V : Y.Opens, IsAffineOpen V ∧ x.1 ∈ V ∧ V ≤ Off := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVO⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open x.property Off.isOpen
    exact ⟨V, hV, hxV, hVO⟩
  choose V hV hMV hLe using hOut
  let C : X ⊕ Off → Y.Opens := Sum.elim U V
  let hAff : ∀ j, IsAffineOpen (C j) := fun j ↦ Sum.rec (fun y ↦ (a y).affine) hV j
  have hCover : (⨆ j, C j) = ⊤ := by
    apply top_unique
    intro x _
    apply Opens.mem_iSup.mpr
    by_cases hx : x ∈ Set.range i
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨Sum.inl y, hMem y⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, hMV ⟨x, hx⟩⟩
  have hOffJ (x : Y) (hx : x ∉ Set.range i) : IsZero (schemeModuleStalk (J) x) :=
    closedImmersionModulePushforwardStalk_isZero i _ x hx
  let Ksec (y : X) : CochainComplex (ModuleCat.{u} Γ(Y, U y)) ℤ :=
    ((schemeModuleSectionsOnOpen (U y)).mapHomologicalComplex (.up ℤ)).obj K
  let Psec (y : X) (n : ℤ) : Projective ((Ksec y).X n) := by
    let _ : Module.Projective Γ(Y, U y) ((Ksec y).X n) := hProj y n
    exact ((Ksec y).X n).projective_of_categoryTheory_projective
  let E₀ (y : X) : Γ(H, U y) ≃ₗ[Γ(Y, U y)] Γ(J, U y) := by
    let h := affineOpenResolution_concentration K d (a y).affine hK
    let _ : (Ksec y).IsStrictlyLE d := h.1
    let _ : (Ksec y).IsGE 0 := h.2.1
    let _ : (Ksec y).IsLE 0 := h.2.2
    let _ (n : ℤ) : Projective ((Ksec y).X n) := Psec y n
    exact (a y).sectionsEquiv K d e hK hD
  let Eoff (y : Off) : Γ(H, V y) ≃ₗ[Γ(Y, V y)] Γ(J, V y) := by
    let _ : Subsingleton Γ(H, V y) := sections_subsingleton_of_stalk_isZero (H) (V y) fun x hx ↦ hOff x (hLe y hx)
    let _ : Subsingleton Γ(J, V y) := sections_subsingleton_of_stalk_isZero (J) (V y) fun x hx ↦ hOffJ x (hLe y hx)
    exact LinearEquiv.ofSubsingleton _ _
  let E (j : X ⊕ Off) : ModuleCat.of Γ(Y, C j) Γ(H, C j) ≅ ModuleCat.of Γ(Y, C j) Γ(J, C j) :=
    Sum.rec (fun y ↦ (E₀ y).toModuleIso) (fun y ↦ (Eoff y).toModuleIso) j
  let Kstk (x : Y) : CochainComplex (ModuleCat.{u} (Y.presheaf.stalk x)) ℤ :=
    ((schemeModuleStalkFunctor Y x).mapHomologicalComplex (.up ℤ)).obj K
  let S (y : X) : schemeModuleStalk (H) (i y) ≃ₗ[Y.presheaf.stalk (i y)] schemeModuleStalk (J) (i y) := by
    let h := nativeStalkResolution_concentration K d (i y)
    let _ : (Kstk (i y)).IsStrictlyLE d := h.1
    let _ : (Kstk (i y)).IsGE 0 := h.2.1
    let _ : (Kstk (i y)).IsLE 0 := h.2.2
    let _ (n : ℤ) : Projective (schemeModuleStalk (K.X n) (i y)) := hProjective (i y) n
    let _ : Fact (i y ∈ U y) := ⟨hMem y⟩
    exact ((a y).atPoint y).stalkEquiv K d e (hEval (i y)) (hTarget y)
  let T (x : Y) : schemeModuleStalk (H) x →ₗ[Y.presheaf.stalk x] schemeModuleStalk (J) x :=
    if h : x ∈ Set.range i then h.choose_spec ▸ (S h.choose).toLinearMap else 0
  have hT (y : X) : T (i y) = (S y).toLinearMap := by
    let h : i y ∈ Set.range i := ⟨y, rfl⟩
    have hp (z : X) (hz : i z = i y) : (hz ▸ (S z).toLinearMap) = (S y).toLinearMap := by
      have hzy : z = y := i.isClosedEmbedding.injective hz
      subst z
      rfl
    change (if h : i y ∈ Set.range i then h.choose_spec ▸ (S h.choose).toLinearMap else 0) = _
    rw [dite_eq_left h]
    exact hp h.choose h.choose_spec
  have hTE (j : X ⊕ Off) (x : Y) (hx : x ∈ C j) (m : Γ(H, C j)) :
      T x (schemeModuleStalkGerm (H) x (C j) hx m) = schemeModuleStalkGerm (J) x (C j) hx ((E j).hom m) := by
    by_cases h : x ∈ Set.range i
    · obtain ⟨y, rfl⟩ := h
      cases j with
      | inr z => exact False.elim ((hLe z hx) ⟨y, rfl⟩)
      | inl z =>
        let hs := nativeStalkResolution_concentration K d (i y)
        let _ : (Kstk (i y)).IsStrictlyLE d := hs.1
        let _ : (Kstk (i y)).IsGE 0 := hs.2.1
        let _ : (Kstk (i y)).IsLE 0 := hs.2.2
        let _ (n : ℤ) : Projective (schemeModuleStalk (K.X n) (i y)) := hProjective (i y) n
        let _ : Fact (i y ∈ U z) := ⟨hx⟩
        let _ : Fact (i y ∈ U y) := ⟨hMem y⟩
        let h := affineOpenResolution_concentration K d (a z).affine hK
        let _ : (Ksec z).IsStrictlyLE d := h.1
        let _ : (Ksec z).IsGE 0 := h.2.1
        let _ : (Ksec z).IsLE 0 := h.2.2
        let _ (n : ℤ) : Module.Finite Γ(Y, U z) ((Ksec z).X n) := hFin z n
        let _ (n : ℤ) : Module.Projective Γ(Y, U z) ((Ksec z).X n) := hProj z n
        let _ (n : ℤ) : Projective ((Ksec z).X n) := Psec z n
        rw [hT y]
        have hEq := ((a y).atPoint y).stalkEquiv_eq ((a z).atPoint y) K d e (hEval (i y)) (hTarget y)
        have hG := (a z).sectionsEquiv_germ y K d e hK hD (hEval (i y)) (hTarget y) m
        exact (congrArg (fun l ↦ l (schemeModuleStalkGerm (H) (i y) (U z) hx m)) hEq).trans hG
    · let _ : Subsingleton (schemeModuleStalk (J) x) := ModuleCat.subsingleton_of_isZero (hOffJ x h)
      exact Subsingleton.elim _ _
  refine ⟨moduleIsoGluingOfAffineGerms C hAff hCover E T hTE, ?_⟩
  intro g φ hg
  apply moduleIsoGluingOfAffineGerms_naturality
  intro j m
  cases j with
  | inr y =>
    have hSub : Subsingleton Γ(J, V y) := sections_subsingleton_of_stalk_isZero (J) (V y) fun x hx ↦ hOffJ x (hLe y hx)
    exact hSub.elim _ _
  | inl y =>
    let h := affineOpenResolution_concentration K d (a y).affine hK
    let _ : (Ksec y).IsStrictlyLE d := h.1
    let _ : (Ksec y).IsGE 0 := h.2.1
    let _ : (Ksec y).IsLE 0 := h.2.2
    let _ (n : ℤ) : Projective ((Ksec y).X n) := Psec y n
    exact (a y).sectionsEquiv_precomp K d e hK hD g φ hg m

end QtSelection.Geometry.Canonical
