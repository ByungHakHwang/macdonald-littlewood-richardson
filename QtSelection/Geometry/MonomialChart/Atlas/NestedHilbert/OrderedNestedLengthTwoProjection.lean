import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FiniteClosedFibers
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedDistinct
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualFiberProjection
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroLengthTwo
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Integral

/-!
# The ordered nested projection in larger length two
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open AffineFamily

universe u


/-- A nonempty residual fibre with a one-dimensional socle is its own
coefficient-field point. -/
theorem fixedNestedResidualFiberToBase_isIso_of_finrank_le_one {K : Type u} [Field K] {n : ℕ}
    (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)
    [Nonempty (fixedNestedResidualFiber G c)]
    (h : Module.finrank K (residualPointSocle G c) ≤ 1) :
    IsIso (fixedNestedResidualFiberToBase G c) := by
  classical
  let d := Module.finrank K (residualPointSocle G c)
  have hd : d ≤ 1 := h
  let ι := ULift.{u} (Fin d)
  let hι : Subsingleton ι := ⟨fun i j ↦ by
    have hi := i.down.isLt
    have hj := j.down.isLt
    exact ULift.ext (Fin.ext (by omega))⟩
  let b : Module.Basis ι K (residualPointSocle G c) :=
    (Module.finBasis K (residualPointSocle G c)).reindex Equiv.ulift.{u}.symm
  obtain ⟨i, _, _⟩ := fixedNestedResidualFiberChartMap_jointlySurjective G c b
    (Classical.choice (inferInstance : Nonempty (fixedNestedResidualFiber G c)))
  let T := {j : ι // j ≠ i}
  let hEmpty : IsEmpty T := ⟨fun j ↦ j.property (Subsingleton.elim _ _)⟩
  let f := fixedNestedResidualFiberChartMap G c b i
  have hf : IsIso f := by
    apply (isIso_iff_isOpenImmersion_and_surjective f).mpr
    refine ⟨inferInstanceAs (IsOpenImmersion (fixedNestedResidualFiberChartMap G c b i)), ⟨?_⟩⟩
    intro x
    obtain ⟨j, p, hp⟩ := fixedNestedResidualFiberChartMap_jointlySurjective G c b x
    obtain rfl : j = i := Subsingleton.elim _ _
    exact ⟨p, hp⟩
  let hF : IsIso f := hf
  have hComp : IsIso (f ≫ fixedNestedResidualFiberToBase G c) := by
    rw [fixedNestedResidualFiberChartMap_overBase]
    let e := MvPolynomial.isEmptyAlgEquiv K T
    have he : CommRingCat.ofHom (algebraMap K (MvPolynomial T K)) =
        e.symm.toRingEquiv.toCommRingCatIso.hom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact (MvPolynomial.isEmptyAlgEquiv_symm_apply (σ := T) K x).symm
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial T K))))
    rw [he]
    infer_instance
  let hπ : IsIso (f ≫ fixedNestedResidualFiberToBase G c) := hComp
  exact IsIso.of_isIso_comp_left f (fixedNestedResidualFiberToBase G c)

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

local notation "h₂" => Nat.succ_pos 1
local notation "g" => orderedNestedFirstToLarge K 0

/-- Every larger ordered family lies in the image of the proper ordered
nested projection, since the image contains the dense distinct locus. -/
theorem orderedNestedFirstToLarge_surjective (k : ℕ) :
    Surjective (orderedNestedFirstToLarge K k) := by
  let h := Nat.succ_pos (k + 1)
  let f := orderedNestedFirstToLarge K k
  have hDense : Dense (Set.range f) := (isospectralDistinctOpen_dense K h).mono (by
    intro x hx
    let j := isospectralDistinctIso K h
    let p : (isospectralDistinctOpen K h : Scheme) := ⟨x, hx⟩
    let y := j.hom p
    refine ⟨orderedNestedDistinctSection K k y, ?_⟩
    rw [← Scheme.Hom.comp_apply, orderedNestedDistinctSection_toLarge, Scheme.Hom.comp_apply]
    change (isospectralDistinctOpen K h).ι (j.inv (j.hom p)) = x
    have hp : j.inv (j.hom p) = p := by
      change (j.hom ≫ j.inv) p = p
      rw [Iso.hom_inv_id]
      rfl
    rw [hp]
    rfl)
  refine ⟨?_⟩
  exact Set.range_eq_univ.mp (by
    rw [← f.isClosedMap.isClosed_range.closure_eq, hDense.closure_eq])

/-- A length-two subscheme and its final ordered point determine a unique
ordered nested flag scheme-theoretically. -/
theorem orderedNestedFirstToLarge_lengthTwo_isIso : IsIso g := by
  let hSurj : Surjective g := orderedNestedFirstToLarge_surjective K 0
  let hClosed : IsClosedImmersion g := by
    apply QtSelection.Geometry.isClosedImmersion_of_finite_of_fieldFibers
    intro L _ x
    let a : Algebra K L := affinePointAlgebra (x ≫ isospectralToBase K h₂)
    have hx : x ≫ isospectralToBase K h₂ = Spec.algebraMap K L :=
      (affinePointAlgebra_map (x ≫ isospectralToBase K h₂)).symm
    obtain ⟨G, c, h⟩ := exists_fixedNestedResidualTarget_of_isospectralPoint K 1 x hx
    let e := orderedNestedFirstFiberIso_fixedResidual K 0 x G c h
    have hProjection := orderedNestedFirstFiberIso_fixedResidual_hom_comp_toBase K 0 x G c h
    let hFibre : Surjective (pullback.fst x g) := inferInstance
    let x₀ : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
    obtain ⟨y, _⟩ := (pullback.fst x g).surjective x₀
    let hNonempty : Nonempty (fixedNestedResidualFiber G c) := ⟨e.hom y⟩
    have hRank : Module.finrank L (residualPointSocle G c) < 2 :=
      planeFamily_residualPointSocle_finrank_lt G c (by decide)
    let hIso : IsIso (fixedNestedResidualFiberToBase G c) :=
      fixedNestedResidualFiberToBase_isIso_of_finrank_le_one G c (Nat.le_of_lt_succ hRank)
    rw [← hProjection]
    infer_instance
  exact isIso_of_isClosedImmersion_of_surjective _

end QtSelection.Geometry.MonomialChart.Atlas
