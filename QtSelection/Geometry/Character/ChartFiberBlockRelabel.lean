import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberRelabel

/-!
# Relabelling on a fixed block factorization

The ordered coordinates generate the actual chart fibre. A block
factorization with the expected images of these coordinates therefore
intertwines any blockwise permutation with the two factor permutations.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable MvPolynomial

universe u

variable (S : Type u) [CommRing S] (K : Type u) [CommRing K]
variable {n m r : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} r)
variable [Algebra (CoordinateRing S (ferrersWords D)) K]
  [Algebra (CoordinateRing S (ferrersWords E)) K] [Algebra (CoordinateRing S (ferrersWords F)) K]

local notation "A" => orderedChartFiberRing S D K
local notation "B" => orderedChartFiberRing S E K
local notation "C" => orderedChartFiberRing S F K
local notation "coord₁" => orderedChartFiberCoordinate S D K
local notation "coord₂" => orderedChartFiberCoordinate S E K
local notation "coord" => orderedChartFiberCoordinate S F K

/-- The two block-coordinate formulas force equivariance under the stabilizer
of the two label blocks. -/
theorem orderedChartFiberBlockHom_relabel
    (e : OrderedLabel.{u} n ⊕ OrderedLabel.{u} m ≃ OrderedLabel.{u} r)
    (f : C →ₐ[K] A ⊗[K] B)
    (h₁ : ∀ i b, f (coord (e (Sum.inl i), b)) = coord₁ (i, b) ⊗ₜ[K] (1 : B))
    (h₂ : ∀ j b, f (coord (e (Sum.inr j), b)) = (1 : A) ⊗ₜ[K] coord₂ (j, b))
    (σ₁ : Equiv.Perm (OrderedLabel.{u} n)) (σ₂ : Equiv.Perm (OrderedLabel.{u} m))
    (σ : Equiv.Perm (OrderedLabel.{u} r))
    (hσ₁ : ∀ i, σ (e (Sum.inl i)) = e (Sum.inl (σ₁ i)))
    (hσ₂ : ∀ j, σ (e (Sum.inr j)) = e (Sum.inr (σ₂ j))) :
    f.comp (orderedChartFiberRelabel S F K σ) =
      (Algebra.TensorProduct.map (orderedChartFiberRelabel S D K σ₁)
        (orderedChartFiberRelabel S E K σ₂)).comp f := by
  let g := f.comp (orderedChartFiberRelabel S F K σ)
  let k := (Algebra.TensorProduct.map (orderedChartFiberRelabel S D K σ₁)
    (orderedChartFiberRelabel S E K σ₂)).comp f
  suffices h : g.comp (orderedChartFiberEval S F K) = k.comp (orderedChartFiberEval S F K) by
    apply AlgHom.ext
    intro x
    obtain ⟨q, rfl⟩ := orderedChartFiberEval_surjective S F K x
    exact DFunLike.congr_fun h q
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  simp only [AlgHom.comp_apply, orderedChartFiberEval, aeval_X]
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · simp only [g, k, AlgHom.comp_apply, orderedChartFiberRelabel_coordinate, hσ₁, h₁,
      Algebra.TensorProduct.map_tmul, map_one]
  · simp only [g, k, AlgHom.comp_apply, orderedChartFiberRelabel_coordinate, hσ₂, h₂,
      Algebra.TensorProduct.map_tmul, map_one]

end QtSelection.Geometry.Character
