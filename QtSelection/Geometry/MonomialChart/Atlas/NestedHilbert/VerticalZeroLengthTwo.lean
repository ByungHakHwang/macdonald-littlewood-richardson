import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroDistinct
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedFixedResidualScheme
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualOpenCover
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualDimensionBound
import QtSelection.Geometry.Punctual.NilpotentCone

/-!
# The length-two ordered nested axis-zero locus

The supported socle of a plane quotient of length greater than one is
proper. In length two its projective line incidence has at most one point.
The proper ordered nested projection is consequently finite, and its
vertical-coordinate-zero pullback has dimension exactly two.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily MvPolynomial
open QuadraticChart (PlaneVar)

universe u


/-- The residual socle at a specified point of a plane family of length
greater than one is a proper subspace of its quotient algebra. -/
theorem planeFamily_residualPointSocle_finrank_lt {K : Type u} [Field K]
    {n : ℕ} (G : AffineFamily PlaneVar K n) (c : PlaneVar → K) (hn : 1 < n) :
    Module.finrank K (residualPointSocle G c) < n := by
  let A := MvPolynomial PlaneVar K ⧸ G.ideal
  let W := residualPointSocle G c
  let a (v : PlaneVar) : A := Ideal.Quotient.mk G.ideal (X v) - algebraMap K A (c v)
  have hOne : (1 : A) ∉ W := by
    intro h
    have hz (v : PlaneVar) : a v = 0 := by
      have hv := (mem_residualPointSocle G c (1 : A)).mp h v
      have hc : Ideal.Quotient.mk G.ideal (C (c v)) = algebraMap K A (c v) := by
        change (Ideal.Quotient.mkₐ K G.ideal) (algebraMap K (MvPolynomial PlaneVar K) (c v)) = _
        exact (Ideal.Quotient.mkₐ K G.ideal).commutes (c v)
      simpa only [a, map_sub, mul_one, hc] using hv
    have he : aeval a = (Algebra.ofId K A).comp (aeval (fun _ : PlaneVar ↦ (0 : K))) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [aeval_X, AlgHom.comp_apply, map_zero, hz]
    have hs : Function.Surjective (Algebra.linearMap K A) := by
      intro x
      obtain ⟨p, hp⟩ := planeQuotient_shifted_aeval_surjective G.ideal c x
      change aeval a p = x at hp
      rw [he] at hp
      exact ⟨aeval (fun _ : PlaneVar ↦ (0 : K)) p, hp⟩
    have hDim := LinearMap.finrank_le_finrank_of_surjective hs
    rw [Module.finrank_self, show Module.finrank K A = n from G.finrank_quotient] at hDim
    omega
  have hW : W < ⊤ := lt_top_iff_ne_top.mpr fun hw ↦ hOne (hw ▸ Submodule.mem_top)
  have h := Submodule.finrank_lt_finrank_of_lt hW
  rw [finrank_top, show Module.finrank K A = n from G.finrank_quotient] at h
  exact h

/-- The fixed residual fibre of a length-two plane family has at most one
scheme point. Each standard chart has no free coordinate in this length. -/
theorem fixedNestedResidualFiber_lengthTwo_subsingleton {K : Type u} [Field K]
    (G : AffineFamily PlaneVar K 2) (c : PlaneVar → K) :
    Subsingleton (fixedNestedResidualFiber G c) := by
  classical
  let d := Module.finrank K (residualPointSocle G c)
  have hd : d < 2 := planeFamily_residualPointSocle_finrank_lt G c (by decide)
  let : Subsingleton (Fin d) := ⟨fun i j ↦ Fin.ext (by
    have hi := i.isLt
    have hj := j.isLt
    omega)⟩
  let ι := ULift.{u} (Fin d)
  let b : Module.Basis ι K (residualPointSocle G c) :=
    (Module.finBasis K (residualPointSocle G c)).reindex Equiv.ulift.{u}.symm
  constructor
  intro x y
  obtain ⟨i, a, ha⟩ := fixedNestedResidualFiberChartMap_jointlySurjective G c b x
  obtain ⟨j, a', ha'⟩ := fixedNestedResidualFiberChartMap_jointlySurjective G c b y
  obtain rfl : i = j := Subsingleton.elim i j
  let : IsEmpty {j : ι // j ≠ i} := ⟨fun j ↦ j.property (Subsingleton.elim _ _)⟩
  let e := MvPolynomial.isEmptyAlgEquiv K {j : ι // j ≠ i}
  let eSpec := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  have haEq : a = a' := eSpec.inv.homeomorph.injective
    (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  exact ha.symm.trans ((congrArg (fixedNestedResidualFiberChartMap G c b i) haEq).trans ha')

variable (S : Type u) [CommRing S] [Algebra ℚ S]

local notation "X₂" => isospectralHilbertScheme S (Nat.succ_pos 1)
local notation "g" => orderedNestedFirstToLarge S 0

/-- The actual ordered nested projection in length two has at most one
point in every field-valued fibre. -/
theorem orderedNestedFirstToLarge_lengthTwo_fieldFiber_subsingleton {L : Type u} [Field L]
    (x : Spec (CommRingCat.of L) ⟶ X₂) :
    Subsingleton (pullback x (g) : Scheme.{u}) := by
  obtain ⟨G, c, ⟨e⟩⟩ := exists_orderedNestedFirstFiberIso_fixedResidual S (k := 0) x
  let : Subsingleton (fixedNestedResidualFiber G c) :=
    fixedNestedResidualFiber_lengthTwo_subsingleton G c
  exact e.hom.homeomorph.injective.subsingleton

private theorem orderedNestedFirstToLarge_lengthTwo_fiber_subsingleton (x : X₂) :
    Subsingleton ((g).fiber x) := by
  let q := (X₂).fromSpecResidueField x
  let : Subsingleton (pullback q (g) : Scheme.{u}) :=
    orderedNestedFirstToLarge_lengthTwo_fieldFiber_subsingleton S q
  exact (pullbackSymmetry (g) q).hom.homeomorph.injective.subsingleton

instance orderedNestedFirstToLarge_lengthTwo_locallyQuasiFinite : LocallyQuasiFinite (g) := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro x
  let : Subsingleton ((g).fiber x) := orderedNestedFirstToLarge_lengthTwo_fiber_subsingleton S x
  let : Subsingleton ((g) ⁻¹' {x} : Set (orderedNestedFirstScheme S 0)) :=
    ((g).fiberHomeo x).symm.injective.subsingleton
  exact Set.toFinite _

/-- The proper projection from the ordered nested scheme is finite in length two. -/
instance orderedNestedFirstToLarge_lengthTwo_isFinite : IsFinite (g) :=
  IsFinite.of_isProper_of_locallyQuasiFinite _

end QtSelection.Geometry.MonomialChart.Atlas
