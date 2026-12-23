import QtSelection.Geometry.Punctual.GraphPrincipalKernel
import QtSelection.Geometry.Punctual.DisjointSignSectionDensity

/-!
# The graph closure ideal from framed sign coefficients
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart AffineFamily

universe u v

set_option quotPrecheck false

set_option hygiene false
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily (IsScalarTower.toAlgHom K E₀ R) (by simp) : AffineFamily PlaneVar R m)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "P" => pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)
local notation "graph" => globalUnionGraphMap K hn hm h
local notation "ρ" => orderedUnionTripleToAmbient K hn hm h
local notation "Z" => orderedUnionTriple K hn hm h
local notation "Y" => disjointPairOpen K hn hm
local notation "B₀" => {s : R | (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) ⊆ disjointLocus F G}
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "Match" => U ⧸ I
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))

variable (R : Type u) [CommRing R] [Algebra K R]

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance localizedSignGraphInputRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

local instance localizedSignGraphInputAlgebra : Algebra R (A ⊗[R] B) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

private def orderedMatchingChartToUnionTriple : Spec (CommRingCat.of Match) ⟶ Z :=
  (orderedUnionTripleOverHilbertChartMatchingSpecIso K D E L R hn hm h).inv ≫ pullback.snd c ρ

omit [IsAlgClosed K] in
private theorem orderedMatchingChartToUnionTriple_isOpenImmersion (cOpen : IsOpenImmersion c) :
    IsOpenImmersion (orderedMatchingChartToUnionTriple K D E L R hn hm h) := by
  have : IsOpenImmersion (pullback.snd c ρ) := MorphismProperty.pullback_snd _ _ cOpen
  unfold orderedMatchingChartToUnionTriple
  infer_instance

omit [IsAlgClosed K] in
private theorem orderedMatchingChartToUnionTriple_disjoint {q : PrimeSpectrum Match}
    (hq : orderedMatchingChartToUnionTriple K D E L R hn hm h q ∈
      orderedUnionTripleDisjointInputOpen K hn hm h) :
    Spec.algebraMap R Match q ∈ disjointOpen F G := by
  have hMap : orderedMatchingChartToUnionTriple K D E L R hn hm h ≫ ρ = Spec.algebraMap R Match ≫ c := by
    rw [orderedMatchingChartToUnionTriple, Category.assoc, ← pullback.condition,
      ← Category.assoc, orderedUnionTripleOverHilbertChartMatchingSpecIso_inv_fst]
    rfl
  rw [← hilbertChartTriple_preimage_disjointPairOpen K D E L R hn hm h]
  change (Spec.algebraMap R Match ≫ c ≫ P) q ∈ Y
  rw [← Category.assoc, ← hMap, Category.assoc]
  exact hq

section Density

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

private theorem spec_algebraMap_mem_basicOpen_iff {S T : Type u} [CommRing S] [CommRing T]
    [Algebra S T] (q : PrimeSpectrum T) (s : S) :
    Spec.algebraMap S T q ∈ PrimeSpectrum.basicOpen s ↔ algebraMap S T s ∉ q.asIdeal := Iff.rfl

private theorem projected_mem_of_disjoint_principal_mem
    (cOpen : IsOpenImmersion c)
    (p : U →ₗ[R] R) {ℓ : U} (hℓ : p ℓ = 1) (hStable : ∀ a ∈ I, p a • ℓ ∈ I)
    (r : R) (hr : ∀ s ∈ B₀, algebraMap R (Localization.Away s) r ∈
      (SignIdeal.projectedIdeal (R := R) («A» := U) p I).map (algebraMap R (Localization.Away s))) :
    r ∈ SignIdeal.projectedIdeal (R := R) («A» := U) p I := by
  let J := SignIdeal.projectedIdeal (R := R) («A» := U) p I
  let f : R →+* Match := algebraMap R Match
  let w : Match := Ideal.Quotient.mk I ℓ
  have hAnn (a : R) : a ∈ J ↔ f a * w = 0 := by
    change a ∈ SignIdeal.projectedIdeal (R := R) («A» := U) p I ↔
      algebraMap R Match a * Ideal.Quotient.mk I ℓ = 0
    have hEq : algebraMap R Match a * Ideal.Quotient.mk I ℓ =
        Ideal.Quotient.mk I (a • ℓ) := by
      let q : U →ₐ[R] Match := Ideal.Quotient.mkₐ R I
      change algebraMap R Match a * q ℓ = q (a • ℓ)
      exact (Algebra.smul_def a (q ℓ)).symm.trans (map_smul q a ℓ).symm
    rw [hEq, Ideal.Quotient.eq_zero_iff_mem]
    exact @SignIdeal.mem_projectedIdeal_iff_smul_mem R U ‹CommRing R›
      (localizedSignGraphInputRing K D E R) (localizedSignGraphInputAlgebra K D E R)
      p I ℓ hℓ hStable a
  apply (hAnn r).mpr
  let j := orderedMatchingChartToUnionTriple K D E L R hn hm h
  let : IsOpenImmersion j := orderedMatchingChartToUnionTriple_isOpenImmersion K D E L R hn hm h cOpen
  refine orderedUnionTriple_affine_product_eq_zero_of_disjointLocalizations K hn hm h j f w J (fun a ha ↦ (hAnn a).mp ha) r ?_
  intro q hDisjoint
  have hBase := orderedMatchingChartToUnionTriple_disjoint K D E L R hn hm h hDisjoint
  obtain ⟨s, hs, hsq⟩ := exists_disjointBasicOpen_mem K D E R hBase
  have hSq := (spec_algebraMap_mem_basicOpen_iff (S := R) (T := Match) q s).mp hsq
  exact ⟨s, hSq, hr s hs⟩

/-- A normalized stable sign frame and agreement on the disjoint principal
opens give equality with the actual graph closure ideal. -/
theorem graphClosure_chart_ideal_eq_projectedMatchingIdeal_of_disjointLocalizations
    (cOpen : IsOpenImmersion c) {p : U →ₗ[R] R}
    {ℓ : U} (hℓ : p ℓ = 1) (hStable : ∀ a ∈ I, p a • ℓ ∈ I)
    (hLocal : ∀ s : DisjointBasic F G,
      (graph).ker.comap (principalMap s.val ≫ c) =
        Scheme.IdealSheafData.ofIdealTop
          (((SignIdeal.projectedIdeal (R := R) («A» := U) p I).map
            (algebraMap R (Localization.Away s.val))).map
            (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s.val))).inv.hom)) :
    ((graph).ker.comap c).ideal ⟨⊤, isAffineOpen_top _⟩ =
      (SignIdeal.projectedIdeal (R := R) («A» := U) p I).map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
  let a := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  ext x
  obtain ⟨r, rfl⟩ := a.surjective x
  let J := SignIdeal.projectedIdeal (R := R) («A» := U) p I
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv r ∈ _ ↔ a r ∈ J.map a.toRingHom
  refine (graphClosure_chart_ideal_mem_iff_disjointLocalizations K D E L R hn hm h cOpen J hLocal r).trans
    (Iff.trans ?_ (mem_map_ringEquiv_iff a J r).symm)
  refine ⟨projected_mem_of_disjoint_principal_mem K D E L R hn hm h cOpen p hℓ hStable r, ?_⟩
  intro hr s hs
  exact Ideal.mem_map_of_mem _ hr

end Density

end QtSelection.Geometry.MonomialChart.Atlas
