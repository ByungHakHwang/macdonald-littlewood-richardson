import QtSelection.Geometry.Character.ChartFiberAllocationGeometry
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FixedFiberAllocationRelabel

/-!
# Relabelling the affine allocation ranges of the actual chart fibre
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

private theorem preimage_eq_of_chartOpenComparison {R : Type u} [CommRing R]
    {X : Scheme.{u}} {I : Type u} (e : Spec (CommRingCat.of R) ≅ X)
    (f : R →+* R) (r : X ⟶ X) (W : I → X.Opens) (B : I → Set (PrimeSpectrum R))
    (hb : ∀ s p, p ∈ B s ↔ e.hom p ∈ W s)
    (h : Spec.map (CommRingCat.ofHom f) ≫ e.hom = e.hom ≫ r)
    (s t : I) (he : r ⁻¹ᵁ W s = W t) : (PrimeSpectrum.comap f) ⁻¹' B s = B t := by
  apply Set.ext
  intro p
  have hNat : e.hom (PrimeSpectrum.comap f p) = r (e.hom p) :=
    congrArg (fun v : Spec (CommRingCat.of R) ⟶ X ↦ v p) h
  have hOpen : r (e.hom p) ∈ W s ↔ e.hom p ∈ W t :=
    (congrArg (fun V : X.Opens ↦ e.hom p ∈ V) he).to_iff
  exact (hb s _).trans (((congrArg (· ∈ W s) hNat).to_iff.trans hOpen).trans (hb t p).symm)

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
variable (a b : Plane (R := K)) (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (J : FerrersIndex.{u} (n + m))
variable [Algebra (CoordinateRing K (ferrersWords D)) K] [Algebra (CoordinateRing K (ferrersWords E)) K]
  [Algebra (CoordinateRing K (ferrersWords J)) K]
variable (hD : Spec.algebraMap (CoordinateRing K (ferrersWords D)) K ≫ ferrersChartInclusion K hn D =
      familyToFerrers (S := K) hn F)
    (hE : Spec.algebraMap (CoordinateRing K (ferrersWords E)) K ≫ ferrersChartInclusion K hm E =
      familyToFerrers (S := K) hm G)
    (hJ : Spec.algebraMap (CoordinateRing K (ferrersWords J)) K ≫ ferrersChartInclusion K h J =
      familyToFerrers (S := K) h (F.disjointUnion G hC))

private abbrev labelsAt (_ : Type u) (n m : ℕ) := OrderedLabel.{u} (n + m)

local notation "Labels" => labelsAt K n m
local notation "I" => LabelAllocation Labels n
local notation "P" => F.disjointUnion G hC
local notation "f₀" => chartFiberCanonicalBlockHom K hn hm h F G hC a b ha hb hab D E J hD hE hJ
local notation "allocRange" => orderedChartFiberAllocationRange K K D E J f₀
local notation "actualOpen" => isospectralUnionFiberAllocationOpen K h F G hC a b

/-- Preimages under actual fibre relabelling permute the affine allocation ranges. -/
theorem orderedChartFiberCanonicalAllocationRange_relabel (g : Equiv.Perm Labels) (s : I) :
    (PrimeSpectrum.comap (orderedChartFiberRelabel K J K g).toRingHom) ⁻¹' allocRange s =
      allocRange (labelAllocationAction n g s) :=
  preimage_eq_of_chartOpenComparison (chartFiberIsoFamilyFiber K h J P hJ)
    (orderedChartFiberRelabel K J K g).toRingHom (isospectralFamilyFiberRelabelMap K h P g)
    actualOpen allocRange
    (mem_orderedChartFiberAllocationRange_iff_mem_actualOpen K hn hm h F G hC a b ha hb hab D E J hD hE hJ)
    (chartFiberIsoFamilyFiber_relabel K h J P hJ g)
    s (labelAllocationAction n g s) (isospectralUnionFiberAllocationOpen_relabel K hn hm h F G hC a b ha hb hab g s)

end QtSelection.Geometry.Character
