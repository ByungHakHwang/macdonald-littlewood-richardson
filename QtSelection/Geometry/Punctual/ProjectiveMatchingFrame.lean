import QtSelection.Geometry.Character.HaimanPairingOfFlat
import QtSelection.Geometry.Punctual.OrderedChartSignFrame
import QtSelection.Geometry.Punctual.ProjectiveTensorSignPairing

/-!
# Perfect normalized sign frames for the ordered matching chart
-/

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Character Column

universe u


variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "I" => orderedChartMatchingIdeal K D E L R

local instance projectiveMatchingFrameInputRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

local notation "U" => A ⊗[R] B

section Projectivity

omit [IsAlgClosed K] [Algebra K R] in
/-- Haiman flatness makes the finite ordered Ferrers chart algebra projective
after any change of coefficients. -/
theorem orderedChartFiberRing_projective_of_flat_of_socle
    (hn : 0 < n) [Flat (isospectralToHilbert K hn)] : Module.Projective R A := by
  let : Module.Flat (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) :=
    reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  let : Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) :=
    reducedOrderedChartRing_finite K D hn
  let : Algebra.FiniteType K (CoordinateRing K (ferrersWords D)) :=
    Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing (CoordinateRing K (ferrersWords D)) :=
    Algebra.FiniteType.isNoetherianRing K _
  let : Module.FinitePresentation (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) :=
    Module.finitePresentation_of_finite _ _
  let : Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) :=
    Module.Flat.projective_of_finitePresentation
  exact Module.Projective.tensorProduct

end Projectivity

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)

variable (hn : 0 < n) (hm : 0 < m)
variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]

omit [Algebra K R] in
/-- The tensor of the two determinant functionals is perfect over every
coefficient algebra under the flatness and punctual socle hypotheses. -/
theorem orderedChartMatching_tensorAlternates_isPerfect
    (hSocle : punctualOrderedFiberSocleOne K)
    {a : reducedOrderedChartRing K D →ₗ[D₀] D₀} {b : reducedOrderedChartRing K E →ₗ[E₀] E₀}
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E) :
    SignIdeal.IsPerfect (R := R) («A» := U)
      (SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)) := by
  obtain ⟨a', ⟨ha', hpa⟩, _⟩ :=
    reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_flat_of_socle K D hn hSocle R
  obtain ⟨b', ⟨hb', hpb⟩, _⟩ :=
    reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_flat_of_socle K E hm hSocle R
  have haa : a = a' := by
    apply LinearMap.ext
    intro x
    obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective K D hn x
    exact DFunLike.congr_fun (ha.trans ha'.symm) q
  have hbb : b = b' := by
    apply LinearMap.ext
    intro x
    obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective K E hm x
    exact DFunLike.congr_fun (hb.trans hb'.symm) q
  rw [haa, hbb]
  let : Module.Finite R A := orderedChartFiberRing_finite K D R hn
  let : Module.Projective R A := orderedChartFiberRing_projective_of_flat_of_socle K D R hn
  exact SignIdeal.isPerfect_tensorProjection_of_finiteProjective
    (splittingProductPairing_isPerfect _ hpa.surjective)
    (splittingProductPairing_isPerfect _ hpb.surjective)

/-- The actual determinant functionals give a perfect normalized stable
matching frame over an arbitrary coefficient algebra. -/
theorem orderedChartMatching_exists_projectiveNormalizedSignFrame
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ (a : reducedOrderedChartRing K D →ₗ[D₀] D₀) (b : reducedOrderedChartRing K E →ₗ[E₀] E₀),
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
      b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E ∧
      let p := SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
      SignIdeal.IsPerfect (R := R) («A» := U) p ∧
        ∃ ℓ : U, p ℓ = 1 ∧ ∀ z ∈ I, p z • ℓ ∈ I := by
  obtain ⟨a, ⟨ha, _⟩, _⟩ := reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K D hn hSocle
  obtain ⟨b, ⟨hb, _⟩, _⟩ := reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K E hm hSocle
  exact ⟨a, b, ha, hb, orderedChartMatching_tensorAlternates_isPerfect K D E R hn hm hSocle ha hb,
    orderedChartMatching_exists_normalizedSignFrame K D hn R E L hm a b ha hb⟩

end QtSelection.Geometry.MonomialChart.Atlas
