import QtSelection.Geometry.Canonical.AffineBaseSectionsTower
import QtSelection.Geometry.Canonical.AffineOpenSectionSmoothRestriction
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjective
import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle

/-!
# Formally smooth affine neighborhoods of the localized Haiman immersion

The ambient projective sections are smooth over the localized coefficient
ring. On the source, the Ferrers pullback isomorphism transports localizations
of affine opens of the smooth ordinary nested Hilbert scheme. A single
ambient affine refinement works for both section rings.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open MvPolynomial Opposite TopologicalSpace

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

/-- A smooth ring homomorphism stays formally smooth and essentially of finite type after
restriction to a base ring with these two properties. -/
private theorem formallySmooth_essFiniteType_of_comp {S R₀ R : Type u} [CommRing S] [CommRing R₀]
    [CommRing R] [Algebra S R₀] [Algebra.FormallySmooth S R₀] [Algebra.EssFiniteType S R₀]
    {f : R₀ →+* R} (hf : f.Smooth) {a : S →+* R} (ha : a = f.comp (algebraMap S R₀)) :
    a.FormallySmooth ∧ a.EssFiniteType := by
  subst ha
  algebraize [f, f.comp (algebraMap S R₀)]
  let _ : Algebra.FormallySmooth R₀ R := hf.formallySmooth.toAlgebra
  let _ : Algebra.FinitePresentation R₀ R := hf.finitePresentation
  exact ⟨Algebra.FormallySmooth.comp S R₀ R, Algebra.EssFiniteType.comp S R₀ R⟩

/-- An open neighborhood in the source of an immersion contains the inverse image of an affine open
that lies in a member of a given cover of the target. -/
private theorem exists_isAffineOpen_le_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsPreimmersion f] {ι : Type*} {c : ι → Y.Opens} (hc : ⨆ j, c j = ⊤) {x : X} {V : X.Opens}
    (hx : x ∈ V) : ∃ (j : ι) (U : Y.Opens),
      f x ∈ U ∧ IsAffineOpen U ∧ U ≤ c j ∧ f ⁻¹ᵁ U ≤ V := by
  obtain ⟨s, hs, hPre⟩ := f.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
  have hxs : x ∈ f ⁻¹' s := hPre ▸ hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hc ▸ trivial : f x ∈ ⨆ j, c j)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUs⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show f x ∈ s ∩ c j from ⟨hxs, hj⟩) (hs.inter (c j).isOpen)
  exact ⟨j, U, hxU, hU, fun _ hy ↦ (hUs hy).2, fun _ hy ↦ hPre.le (hUs hy).1⟩

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1))
  (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "T" => Localization.AtPrime p
local notation "G" => ferrersLargerUniversalFamily K E
local notation "r" => Spec.algebraMap A T
local notation "p₂" => nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1)
local notation "z" => (r) ≫ ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "N" => haimanFerrersOrdinary K E T
local notation "P" => projectiveSpace T (k + 1)
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "β" => pullback.snd (z) p₂
local notation "π₀" => nestedHilbertToBase K (k + 1) ((k + 1) + 1)
local notation "πT" => projectiveSpaceToSpec T (k + 1)
local notation "π" => (πT) ≫ Spec.algebraMap K T

/-- The absolute structural map on every ambient affine open is formally
smooth and essentially of finite type over the original field. -/
theorem haimanFerrersProjectiveAmbientAffineFormalSmooth (U : (P).Opens) (hU : IsAffineOpen U) :
    ((affineBaseSections K (π)).app (op U)).hom.FormallySmooth ∧
      ((affineBaseSections K (π)).app (op U)).hom.EssFiniteType := by
  let _ : Algebra.FormallySmooth A T := Algebra.FormallySmooth.of_isLocalization p.primeCompl
  let _ : Algebra.FormallySmooth K T := Algebra.FormallySmooth.comp K A T
  let _ : Algebra.EssFiniteType A T := Algebra.EssFiniteType.of_isLocalization T p.primeCompl
  let _ : Algebra.EssFiniteType K T := Algebra.EssFiniteType.comp K A T
  let _ : Smooth (πT) := by
    let I := ULift.{u} (Fin ((k + 1) + 1))
    let v : I ≃ Fin ((k + 1) + 1) := Equiv.ulift
    let e := AffineFamily.polynomialProjectiveReindex T v
    let f := polynomialProjectiveToBase (K := T) (ι := I)
    let _ : Smooth f := polynomialProjectiveToBase_smooth T (ι := I)
    have h : e.hom ≫ (πT) = f := AffineFamily.polynomialProjectiveReindex_hom_overBase T v
    have he : e.inv ≫ f = (πT) :=
      (congrArg (e.inv ≫ ·) h.symm).trans (e.inv_hom_id_assoc _)
    rw [← he]
    infer_instance
  exact formallySmooth_essFiniteType_of_comp (S := K) (R₀ := T)
    (affineBaseSections_smooth_of_smooth T (πT) hU)
    (congrArg CommRingCat.Hom.hom (affineBaseSections_comp_algebraMap K T (πT) (op U)))

omit [Algebra ℚ K] in
theorem haimanFerrersAffine_absoluteStructure : (i) ≫ (π) = (β) ≫ (π₀) := by
  calc
    (i) ≫ (π) = ((i) ≫ (πT)) ≫ Spec.algebraMap K T := (Category.assoc _ _ _).symm
    _ = pullback.fst (z) p₂ ≫ Spec.algebraMap K T :=
      congrArg (· ≫ Spec.algebraMap K T) (haimanFerrersOrdinaryToProjective_comp_toBase K E T)
    _ = (β) ≫ (π₀) := (haimanFerrersOrdinaryToNested_overBase K E T).symm

/-- Every point of the actual ordinary source has an affine neighborhood
with formally smooth absolute sections. -/
theorem haimanFerrersOrdinary_exists_affineFormalSmooth (x : N) :
    ∃ V : (N).Opens, x ∈ V ∧ IsAffineOpen V ∧
      ((affineBaseSections K ((i) ≫ (π))).app (op V)).hom.FormallySmooth := by
  let C := fixedLargerNested K A G
  let a := fixedLargerNestedToBase K A G
  let l := fixedLargerNestedToNested K A G
  let e := haimanFerrersOrdinaryIso K E T
  let m := pullback.snd (r) a
  let f := l ≫ (π₀)
  let _ : Smooth f := inferInstanceAs (Smooth (l ≫ (π₀)))
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, _⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open
    (show m (e.hom x) ∈ (⊤ : C.Opens) from trivial) isOpen_univ
  let V₀ := m ⁻¹ᵁ W
  let V := e.hom ⁻¹ᵁ V₀
  let _ : IsAffineHom m := MorphismProperty.pullback_snd (r) a
    (inferInstanceAs (IsAffineHom (r)))
  have hV₀ : IsAffineOpen V₀ := hW.preimage m
  have hV : IsAffineOpen V := hV₀.preimage e.hom
  have hs : ((affineBaseSections K (m ≫ f)).app (op V₀)).hom.FormallySmooth :=
    pullbackLocalization_affineBaseSections_formallySmooth_of_smooth a p.primeCompl f hW
  have hs' : ((affineBaseSections K (e.hom ≫ (m ≫ f))).app (op V)).hom.FormallySmooth :=
    affineBaseSections_formallySmooth_of_isIso_inverseImage K e.hom (m ≫ f) V₀ hs
  have he : e.hom ≫ (m ≫ l) = (β) := haimanFerrersOrdinaryIso_hom_toNested K E T
  have hGround : e.hom ≫ (m ≫ f) = (i) ≫ (π) := by
    calc
      _ = (e.hom ≫ (m ≫ l)) ≫ (π₀) := by simp only [f, Category.assoc]
      _ = (β) ≫ (π₀) := congrArg (· ≫ (π₀)) he
      _ = _ := (haimanFerrersAffine_absoluteStructure K E p).symm
  exact ⟨V, hxW, hV, (congrArg (fun t ↦ ((affineBaseSections K t).app (op V)).hom.FormallySmooth)
    hGround).mp hs'⟩

/-- Every source point admits a common affine neighborhood in a standard
twisting chart, with formally smooth absolute section maps on both the
ambient open and its inverse image. -/
theorem haimanFerrersProjective_exists_affineFormalSmooth (x : N) :
    ∃ (j : ULift.{u} (Fin ((k + 1) + 1))) (U : (P).Opens),
      (i) x ∈ U ∧ IsAffineOpen U ∧ U ≤ twistingCover T (k + 1) j ∧
      ((affineBaseSections K (π)).app (op U)).hom.FormallySmooth ∧
      ((affineBaseSections K (π)).app (op U)).hom.EssFiniteType ∧
      ((affineBaseSections K ((i) ≫ (π))).app (op ((i) ⁻¹ᵁ U))).hom.FormallySmooth := by
  refine (haimanFerrersOrdinary_exists_affineFormalSmooth K E p x).elim fun V ⟨hxV, hV, hsV⟩ ↦ ?_
  refine (exists_isAffineOpen_le_of_isPreimmersion (i) (iSup_twistingCover T (k + 1)) hxV).imp
    fun j ↦ Exists.imp fun U h ↦ ?_
  have hAmb := haimanFerrersProjectiveAmbientAffineFormalSmooth K E p U h.2.1
  exact ⟨h.1, h.2.1, h.2.2.1, hAmb.1, hAmb.2,
    affineBaseSections_formallySmooth_of_le K ((i) ≫ (π)) hV (h.2.1.preimage (i)) h.2.2.2 hsV⟩

end QtSelection.Geometry.Character
