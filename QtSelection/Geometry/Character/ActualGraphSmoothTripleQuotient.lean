import QtSelection.Geometry.Character.ActualGraphTripleChartQuotient
import QtSelection.Geometry.Character.SmoothQuotientNeighborhood
import QtSelection.Geometry.MonomialChart.Atlas.Smooth
import QtSelection.Geometry.SpecSmoothLocalization

/-!
# 𝒜 simultaneous smooth quotient in the specified triple chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "𝒜" => TripleChartRing K D E F
local notation "X" => globalUnionGraphClosure K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "c" => chartTripleInclusion K D E F hn hm h
local notation "πY" => pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h) ≫ ferrersToBase K h
local notation "πX" => globalUnionGraphClosureToBase K hn hm h

set_option maxHeartbeats 2000000 in
/-- The actual graph and ambient chart restrict to simultaneous principal
opens at a smooth rational point. The graph algebra is standard smooth,
the ambient algebra is smooth, and the original immersion is the resulting
surjective localization map. -/
theorem exists_actualGraphSmoothTripleQuotient
    (z : Spec (CommRingCat.of K) ⟶ X) (v : 𝒜 →ₐ[K] K)
    (hFactor : Spec.map (CommRingCat.ofHom v.toRingHom) ≫ c = z ≫ j)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (πX).smoothLocus) :
    ∃ (I : Ideal 𝒜) (s : 𝒜),
      let T := Localization.Away s
      let R := Localization.Away (Ideal.Quotient.mk I s)
      let p : 𝒜 →ₐ[K] T := IsScalarTower.toAlgHom K 𝒜 T
      let q : T →ₐ[K] R := quotientAway (Ideal.Quotient.mkₐ K I) s
      ∃ (b : Spec (CommRingCat.of R) ⟶ X) (e : R →ₐ[K] K),
        Algebra.FormallySmooth K T ∧ Algebra.IsStandardSmooth K R ∧
        IsOpenImmersion b ∧ Function.Surjective q ∧
        IsOpenImmersion (Spec.map (CommRingCat.ofHom p.toRingHom)) ∧
        b ≫ (πX) = Spec.algebraMap K R ∧
        b ≫ j = Spec.map (CommRingCat.ofHom (q.comp p).toRingHom) ≫ c ∧
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b = z ∧
        e.comp (q.comp p) = v := by
  obtain ⟨I, b₀, hb₀Open, hComm, hb₀Base, hLift⟩ :=
    exists_graphTripleChartQuotient K D E F hn hm h
  let : IsOpenImmersion b₀ := hb₀Open
  let f := Ideal.Quotient.mkₐ K I
  let B := 𝒜 ⧸ I
  let vSpec := Spec.map (CommRingCat.ofHom v.toRingHom)
  obtain ⟨w, hw, hwq⟩ := hLift z vSpec hFactor
  have hwBase : w ≫ Spec.algebraMap K B = Spec.algebraMap K K := by
    rw [← hb₀Base, ← Category.assoc, hw]
    change z ≫ j ≫ (πY) = _
    rw [← Category.assoc, ← hFactor, Category.assoc, chartTripleInclusion_over_base]
    exact spec_algHom_comp_algebraMap v
  let E := Spec.homEquivAlgHom (R := K) (A := B) (B := K)
  let e₀ : B →ₐ[K] K := E ⟨w, hwBase⟩
  have he₀ : Spec.map (CommRingCat.ofHom e₀.toRingHom) = w :=
    congrArg Subtype.val (E.symm_apply_apply ⟨w, hwBase⟩)
  have hev : e₀.comp f = v := by
    apply AlgHom.ext
    intro x
    have hSpec : Spec.map (CommRingCat.ofHom (e₀.comp f).toRingHom) = vSpec := by
      rw [← hwq, ← he₀, ← Spec.map_comp]
      rfl
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec)) x
  let : (RingHom.ker e₀.toRingHom).IsPrime := RingHom.ker_isPrime e₀.toRingHom
  let prime : PrimeSpectrum B := ⟨RingHom.ker e₀.toRingHom, inferInstance⟩
  have hpoint : w (default : PrimeSpectrum K) = prime := by
    rw [← he₀]
    apply PrimeSpectrum.ext
    change Ideal.comap e₀.toRingHom (default : PrimeSpectrum K).asIdeal = _
    rw [show (default : PrimeSpectrum K) = ⊥ from Subsingleton.elim _ _]
    exact (RingHom.ker_eq_comap_bot e₀.toRingHom).symm
  have hprime : ((Spec.algebraMap K B).stalkMap prime).hom.FormallySmooth := by
    rw [← hb₀Base]
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    change b₀ prime ∈ (πX).smoothLocus
    rw [← hpoint, ← Scheme.Hom.comp_apply, hw]
    exact hSmooth
  have hAt : Algebra.IsSmoothAt K (RingHom.ker e₀.toRingHom) :=
    (formallySmooth_spec_algebraMap_stalkMap_iff prime).mp hprime
  let : LocallyOfFiniteType (Spec.algebraMap K B) :=
    hb₀Base ▸ inferInstanceAs (LocallyOfFiniteType (b₀ ≫ (πX)))
  let : Algebra.FiniteType K B := locallyOfFiniteType_spec_algebraMap_iff.mp inferInstance
  let : Algebra.FinitePresentation K B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨s, hs, hStd⟩ := exists_standardSmooth_quotientAway f
    Ideal.Quotient.mk_surjective e₀ hAt
  let T := Localization.Away s
  let R := Localization.Away (f s)
  let p : 𝒜 →ₐ[K] T := IsScalarTower.toAlgHom K 𝒜 T
  let q : T →ₐ[K] R := quotientAway f s
  let b₁ := Spec.algebraMap B R
  let b := b₁ ≫ b₀
  let e := rationalPointAway e₀ hs
  have bOpen : IsOpenImmersion b := by
    let : IsOpenImmersion b₁ := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of B) (f s)
    infer_instance
  have hpOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom p.toRingHom)) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of 𝒜) s
  let ambient := Spec.map (CommRingCat.ofHom p.toRingHom) ≫ c
  let : Smooth (πY) := inferInstance
  have haBase : ambient ≫ (πY) = Spec.algebraMap K T := by
    change Spec.algebraMap 𝒜 T ≫ c ≫ (πY) = _
    rw [chartTripleInclusion_over_base]
    exact spec_algebraMap_comp K 𝒜 T
  let : Smooth (Spec.algebraMap K T) := haBase ▸ inferInstanceAs (Smooth (ambient ≫ (πY)))
  have hSmoothT : Algebra.FormallySmooth K T := by
    have hsmooth := (HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap K T))).mp
      (inferInstanceAs (Smooth (Spec.algebraMap K T)))
    exact (RingHom.smooth_algebraMap.mp hsmooth).formallySmooth
  refine ⟨I, s, b, e, hSmoothT, hStd, bOpen, quotientAway_surjective f s Ideal.Quotient.mk_surjective,
    hpOpen, ?_, ?_, ?_, ?_⟩
  · change (b₁ ≫ b₀) ≫ (πX) = _
    rw [Category.assoc, hb₀Base]
    exact spec_algebraMap_comp K B R
  · change (b₁ ≫ b₀) ≫ j = _
    rw [Category.assoc, ← hComm, ← Category.assoc, ← Spec.map_comp]
    apply congrArg (· ≫ c)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (quotientAway_algebraMap f s x).symm
  · change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b₁ ≫ b₀ = z
    rw [← Category.assoc, ← hw, ← he₀]
    apply congrArg (· ≫ b₀)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact rationalPointAway_algebraMap e₀ hs x
  · apply AlgHom.ext
    intro x
    change e (quotientAway f s (algebraMap 𝒜 T x)) = v x
    rw [quotientAway_algebraMap, rationalPointAway_algebraMap, ← hev]
    rfl

end QtSelection.Geometry.MonomialChart.Atlas
