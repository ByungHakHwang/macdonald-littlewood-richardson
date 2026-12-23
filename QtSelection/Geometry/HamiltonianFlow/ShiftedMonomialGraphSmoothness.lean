import QtSelection.Geometry.Column.UnionMonomialTranspose
import QtSelection.Geometry.HamiltonianFlow.PositiveHilbertUnionGraph
import QtSelection.Geometry.HamiltonianFlow.SeparatedRowGraphSmoothness
import QtSelection.Geometry.HamiltonianFlow.TranslatedRowFamily
import QtSelection.LR.Horn.IndexSets.Elementary

/-!
# Smooth graph factors at a horizontal centre
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas Replication RowPolynomials
open QuadraticChart (PlaneVar)

set_option backward.isDefEq.respectTransparency false

private theorem smoothLocus_eq_of_eq {X Y : Scheme.{0}} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

private theorem exists_smoothPoint_of_iso {P X Y A B S : Scheme.{0}}
    (e : X ≅ Y) (b : A ≅ B) (f : X ⟶ S) (g : Y ⟶ S)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g]
    (a : X ⟶ A) (c : Y ⟶ B)
    (hBase : e.hom ≫ g = f) (hAmbient : e.hom ≫ c = a ≫ b.hom)
    (p : P ⟶ Y) (x : P) (t : P ⟶ A)
    (hs : p x ∈ g.smoothLocus) (hp : p ≫ c = t ≫ b.hom) :
    ∃ q : P ⟶ X, q x ∈ f.smoothLocus ∧ q ≫ a = t := by
  let q := p ≫ e.inv
  have hq : q ≫ e.hom = p := by simp [q, Category.assoc]
  have hOpen : e.hom ⁻¹ᵁ g.smoothLocus = f.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq]
    exact smoothLocus_eq_of_eq hBase
  refine ⟨q, ?_, ?_⟩
  · rw [← hOpen]
    change (q ≫ e.hom) x ∈ g.smoothLocus
    rwa [hq]
  · apply (cancel_mono b.hom).mp
    rw [Category.assoc, ← hAmbient, ← Category.assoc, hq, hp]

private theorem smooth_of_comp_iso {P X Y A B S : Scheme.{0}} (e : X ≅ Y)
    (f : X ⟶ S) (g : Y ⟶ S) [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g]
    (a : X ⟶ A) (b : A ⟶ B) (c : Y ⟶ B) [Mono c]
    (hBase : e.hom ≫ g = f) (hAmbient : e.hom ≫ c = a ≫ b)
    (p : P ⟶ X) (t : P ⟶ Y) (x : P)
    (hs : p x ∈ f.smoothLocus) (hp : (p ≫ a) ≫ b = t ≫ c) :
    t x ∈ g.smoothLocus := by
  have hpt : p ≫ e.hom = t := (cancel_mono c).mp (by
    rw [Category.assoc, hAmbient, ← Category.assoc, hp])
  have hOpen : e.hom ⁻¹ᵁ g.smoothLocus = f.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq]
    exact smoothLocus_eq_of_eq hBase
  rw [← hpt]
  change p x ∈ e.hom ⁻¹ᵁ g.smoothLocus
  rwa [hOpen]

private abbrev shiftedFamily (a : ℂ) (μ : YoungDiagram) {n : ℕ} (h : μ.card = n) :
    AffineFamily PlaneVar ℂ n :=
  (atCentre ℂ a μ).namedFamily ((length_atCentre ℂ a μ).trans h)

private theorem namedDiagramFamily_shifted (a : ℂ) (μ : YoungDiagram) {n : ℕ} (h : μ.card = n) :
    (h ▸ namedDiagramAffineFamily ℂ μ : AffineFamily PlaneVar ℂ n).coordinateChange
      (PolynomialCoordinateChange.extend (algebraMap ℂ ℂ) (planeTranslation (a, 0))) =
      shiftedFamily a μ h := by
  subst n
  simpa only [Algebra.algebraMap_self, PolynomialCoordinateChange.extend_id] using
    namedDiagramAffineFamily_coordinateChange_horizontalTranslation ℂ a μ

/-- The all-length affine triple agrees with the Ferrers triple at positive lengths. -/
theorem hilbertFamilyTriple_comp_compare_ambient {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar ℂ n) (G : AffineFamily PlaneVar ℂ m)
    (H : AffineFamily PlaneVar ℂ (n + m)) :
    hilbertFamilyTriple ℂ F G H ≫
        eqToHom (hilbertTriple_eq_unionGraphAmbient ℂ hn hm (Nat.add_pos_left hn m)) =
      familyTripleToFerrers (S := ℂ) hn hm F G H := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m =>
      change hilbertFamilyTriple ℂ F G H ≫ 𝟙 _ = _
      rw [Category.comp_id]
      apply Limits.pullback.hom_ext
      · calc
          _ = hilbertFamilyPair ℂ F G := hilbertFamilyTriple_fst ℂ F G H
          _ = familyPairToFerrers hn hm F G := by
            apply Limits.pullback.hom_ext
            · exact (hilbertFamilyPair_fst ℂ F G).trans (familyPairToFerrers_fst hn hm F G).symm
            · exact (hilbertFamilyPair_snd ℂ F G).trans (familyPairToFerrers_snd hn hm F G).symm
          _ = _ := (familyTripleToFerrers_fst hn hm F G H).symm
      · exact (hilbertFamilyTriple_snd ℂ F G H).trans (familyTripleToFerrers_snd hn hm F G H).symm

private theorem globalGraphMonomialPoint_horizontalTranslation {n m : ℕ} (a : ℂ)
    (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m) :
    globalGraphMonomialPoint ℂ D hn hm h ≫ coordinateChangeUnionAmbient hn hm (planeTranslation (a, 0)) =
      familyTripleToFerrers (S := ℂ) hn hm
        (shiftedFamily a (D .left) h.1) (shiftedFamily a (D .right) h.2.1)
        (shiftedFamily a (D .output) h.2.2) := by
  rw [globalGraphMonomialPoint, coordinateChangeUnionAmbient_apply, namedDiagramFamily_shifted,
    namedDiagramFamily_shifted, namedDiagramFamily_shifted]

private theorem exists_smooth_allLengthPoint_of_global {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar ℂ n) (G : AffineFamily PlaneVar ℂ m)
    (H : AffineFamily PlaneVar ℂ (n + m))
    (p : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hn hm (Nat.add_pos_left hn m))
    (hp : p ≫ (globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)).imageι =
      familyTripleToFerrers (S := ℂ) hn hm F G H)
    (hs : p (default : PrimeSpectrum ℂ) ∈
      (globalUnionGraphClosureToBase ℂ hn hm (Nat.add_pos_left hn m)).smoothLocus) :
    ∃ q : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ n m).image,
      q (default : PrimeSpectrum ℂ) ∈ (hilbertUnionGraphClosureToBase ℂ n m).smoothLocus ∧
      q ≫ (hilbertUnionGraphMap ℂ n m).imageι = hilbertFamilyTriple ℂ F G H := by
  let hsum := Nat.add_pos_left hn m
  exact exists_smoothPoint_of_iso
    (eqToIso (hilbertUnionGraphClosure_eq_global ℂ hn hm hsum))
    (eqToIso (hilbertTriple_eq_unionGraphAmbient ℂ hn hm hsum))
    (hilbertUnionGraphClosureToBase ℂ n m) (globalUnionGraphClosureToBase ℂ hn hm hsum)
    (hilbertUnionGraphMap ℂ n m).imageι (globalUnionGraphMap ℂ hn hm hsum).imageι
    (hilbertUnionGraphClosure_compare_base ℂ hn hm hsum)
    (hilbertUnionGraphClosure_compare_ambient ℂ hn hm hsum)
    p (default : PrimeSpectrum ℂ) (hilbertFamilyTriple ℂ F G H) hs
    (hp.trans (hilbertFamilyTriple_comp_compare_ambient hn hm F G H).symm)

private theorem shifted_monomialGraphPoint_factors {n m : ℕ} (a : ℂ)
    (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)
    (p : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hn hm (Nat.add_pos_left hn m))
    (hp : p ≫ (globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)).imageι =
      globalGraphMonomialPoint ℂ D hn hm h) :
    (p ≫ coordinateChangeUnionClosure hn hm (planeTranslation (a, (0 : ℂ)))) ≫
        (globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)).imageι =
      familyTripleToFerrers (S := ℂ) hn hm (shiftedFamily a (D .left) h.1)
        (shiftedFamily a (D .right) h.2.1) (shiftedFamily a (D .output) h.2.2) := by
  rw [Category.assoc, coordinateChangeUnionClosure_imageι, ← Category.assoc, hp]
  exact globalGraphMonomialPoint_horizontalTranslation a D hn hm h

private theorem exists_smooth_shifted_of_positive {n m : ℕ} (a : ℂ)
    (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)
    (p : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hn hm (Nat.add_pos_left hn m))
    (hp : p ≫ (globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)).imageι =
      globalGraphMonomialPoint ℂ D hn hm h)
    (hs : p (default : PrimeSpectrum ℂ) ∈
      (globalUnionGraphClosureToBase ℂ hn hm (Nat.add_pos_left hn m)).smoothLocus) :
    ∃ p : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ n m).image,
      p (default : PrimeSpectrum ℂ) ∈ (hilbertUnionGraphClosureToBase ℂ n m).smoothLocus ∧
      p ≫ (hilbertUnionGraphMap ℂ n m).imageι =
        hilbertFamilyTriple ℂ (shiftedFamily a (D .left) h.1) (shiftedFamily a (D .right) h.2.1)
          (shiftedFamily a (D .output) h.2.2) := by
  let e := planeTranslation (a, (0 : ℂ))
  let z := p ≫ coordinateChangeUnionClosure hn hm e
  have hTranslated : z ≫ (globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)).imageι =
      familyTripleToFerrers (S := ℂ) hn hm (shiftedFamily a (D .left) h.1)
        (shiftedFamily a (D .right) h.2.1) (shiftedFamily a (D .output) h.2.2) :=
    shifted_monomialGraphPoint_factors a D hn hm h p hp
  have hz : z (default : PrimeSpectrum ℂ) ∈
      (globalUnionGraphClosureToBase ℂ hn hm (Nat.add_pos_left hn m)).smoothLocus := by
    change (p ≫ coordinateChangeUnionClosure hn hm e) (default : PrimeSpectrum ℂ) ∈
      (globalUnionGraphClosureToBase ℂ hn hm (Nat.add_pos_left hn m)).smoothLocus
    rw [Scheme.Hom.comp_apply]
    exact (coordinateChangeUnionClosure_mem_smoothLocus hn hm e (p (default : PrimeSpectrum ℂ))).mpr hs
  exact exists_smooth_allLengthPoint_of_global hn hm
    (shiftedFamily a (D .left) h.1) (shiftedFamily a (D .right) h.2.1)
    (shiftedFamily a (D .output) h.2.2) z hTranslated hz

/-- A translated local LR-positive triple lies in the smooth locus of the
all-length graph closure if its positive-input monomial point is smooth.
An empty input is handled by the smooth graph of the identity. -/
theorem exists_smooth_shiftedMonomialGraphPoint (T : DiagramTriple) (a : ℂ)
    (h : T.output.card = T.left.card + T.right.card)
    (hPos : 0 < LR.coefficient T.left T.right T.output)
    (hSmooth : ∀ hL hR, MonomialGraphSmooth T hL hR h) :
    ∃ p : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image,
      p (default : PrimeSpectrum ℂ) ∈
        (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card).smoothLocus ∧
      ∀ i, p ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι ≫
        tripleProjection (hilbertFactors ℂ (unionGraphLengths T.left.card T.right.card)) i =
        familyToHilbert ℂ (shiftedGraphFamilies T a h i) := by
  let F := shiftedFamily a T.left rfl
  let G := shiftedFamily a T.right rfl
  let H := shiftedFamily a T.output h
  suffices ∃ p : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image,
      p (default : PrimeSpectrum ℂ) ∈
        (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card).smoothLocus ∧
      p ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι = hilbertFamilyTriple ℂ F G H by
    obtain ⟨p, hs, hp⟩ := this
    refine ⟨p, hs, fun i ↦ ?_⟩
    rw [← Category.assoc p, hp, hilbertFamilyTriple_comp_projection]
  by_cases he : T.left.card = 0 ∨ T.right.card = 0
  · have emptyIdeal {n : ℕ} (P : AffineFamily PlaneVar ℂ n) (hn : n = 0) : P.ideal = ⊤ := by
      subst n
      exact P.ideal_eq_top_of_length_zero
    have hi : IsCoprime F.ideal G.ideal ∧ H.ideal = F.ideal ⊓ G.ideal := by
      rcases he with hL | hR
      · have hF := emptyIdeal F hL
        have hDiag := eq_bot_of_card_eq_zero hL
        rw [hDiag, LR.coefficient_bot_left] at hPos
        have hO : T.output = T.right := by by_contra hh; simp [hh] at hPos
        refine ⟨Ideal.isCoprime_iff_sup_eq.mpr (by rw [hF, top_sup_eq]), ?_⟩
        rw [hF, top_inf_eq]
        exact congrArg (fun μ ↦ (atCentre ℂ a μ).namedIdeal) hO
      · have hG := emptyIdeal G hR
        have hDiag := eq_bot_of_card_eq_zero hR
        rw [hDiag, LR.coefficient_bot_right] at hPos
        have hO : T.output = T.left := by by_contra hh; simp [hh] at hPos
        refine ⟨Ideal.isCoprime_iff_sup_eq.mpr (by rw [hG, sup_top_eq]), ?_⟩
        rw [hG, inf_top_eq]
        exact congrArg (fun μ ↦ (atCentre ℂ a μ).namedIdeal) hO
    obtain ⟨p, hp⟩ := (hilbertUnionGraph_factor_iff ℂ F G H).mpr hi
    refine ⟨p ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).toImage, ?_, ?_⟩
    · let : Smooth (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card) :=
        smooth_hilbertUnionGraph_of_empty ℂ _ _ he
      rw [Scheme.Hom.smoothLocus_eq_top]
      trivial
    · rw [Category.assoc, Scheme.Hom.toImage_imageι, hp]
  · have hL : 0 < T.left.card := Nat.pos_of_ne_zero (fun h ↦ he (Or.inl h))
    have hR : 0 < T.right.card := Nat.pos_of_ne_zero (fun h ↦ he (Or.inr h))
    obtain ⟨p, hp, hs⟩ := hSmooth hL hR
    exact exists_smooth_shifted_of_positive a T.diagram hL hR ⟨rfl, rfl, h⟩ p hp hs

namespace SeparatedRowTriple

variable {T : DiagramTriple} (S : SeparatedRowTriple T)

/-- Any point of the positive-length graph represented by the separated
rows is smooth when all corresponding local monomial points are smooth. -/
theorem smooth_graphPoint_of_local (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card)
    (hLocal : ∀ a ∈ S.centres, ∀ hLa hRa, MonomialGraphSmooth (S.localTriple a) hLa hRa (S.localSizes a))
    (z : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hL hR
      (Nat.add_pos_left hL T.right.card))
    (hz : z ≫ (globalUnionGraphMap ℂ hL hR (Nat.add_pos_left hL T.right.card)).imageι =
      familyTripleToFerrers (S := ℂ) hL hR (S.left.namedFamily S.lengthLeft)
        (S.right.namedFamily S.lengthRight) (S.output.namedFamily (S.lengthOutput.trans h))) :
    z (default : PrimeSpectrum ℂ) ∈
      (globalUnionGraphClosureToBase ℂ hL hR (Nat.add_pos_left hL T.right.card)).smoothLocus := by
  obtain ⟨p, hpSmooth, hp⟩ := S.exists_smooth_graphPoint_of_shiftedFactors h
    (fun a ha ↦ exists_smooth_shiftedMonomialGraphPoint (S.localTriple a) a
      (S.localSizes a) (S.localPositive a ha) (hLocal a ha))
  let hsum := Nat.add_pos_left hL T.right.card
  let i := eqToIso (hilbertUnionGraphClosure_eq_global ℂ hL hR hsum)
  let b := eqToHom (hilbertTriple_eq_unionGraphAmbient ℂ hL hR hsum)
  let a := (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι
  let c := (globalUnionGraphMap ℂ hL hR hsum).imageι
  have hComp : (p ≫ a) ≫ b = z ≫ c :=
    (congrArg (· ≫ b) hp).trans ((hilbertFamilyTriple_comp_compare_ambient hL hR _ _ _).trans hz.symm)
  exact smooth_of_comp_iso i (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card)
    (globalUnionGraphClosureToBase ℂ hL hR hsum) a b c
    (hilbertUnionGraphClosure_compare_base ℂ hL hR hsum)
    (hilbertUnionGraphClosure_compare_ambient ℂ hL hR hsum)
    p z (default : PrimeSpectrum ℂ) hpSmooth hComp

end SeparatedRowTriple

end QtSelection.Geometry.HamiltonianFlow
