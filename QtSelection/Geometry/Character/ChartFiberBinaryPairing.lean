import QtSelection.Geometry.Character.ChartFiberAllocationProduct
import QtSelection.Geometry.Character.ChartFiberBlockRelabel
import QtSelection.Geometry.Character.ChartFiberSignedAlternate
import QtSelection.Geometry.Character.OrderedLabelAllocationStabilizer
import QtSelection.Geometry.Character.TensorOrbitPairing
import QtSelection.Geometry.ClopenComponentAction

/-!
# Binary transfer of perfect determinant pairings

Project the full signed orbit of a vector supported on one allocation to
that allocation. Its moving terms vanish, and the stabilizer terms give
the tensor product of the two input signed orbit identities. This compares
the actual output functional to the perfect tensor product functional.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MonomialChart.Representable

universe u

private def signScalar (K : Type*) [Ring K] {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) : K := (Equiv.Perm.sign g : ℤ)

variable (S : Type u) [CommRing S] (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
variable [Algebra (CoordinateRing S (ferrersWords D)) K]
  [Algebra (CoordinateRing S (ferrersWords E)) K] [Algebra (CoordinateRing S (ferrersWords F)) K]

private theorem signedOrbit_cast (L : Type u) [CommRing L] {r : ℕ} (J : FerrersIndex.{u} r)
    [Algebra (CoordinateRing L (ferrersWords J)) K] (h : 0 < r)
    (τ : reducedOrderedChartRing L J →ₗ[CoordinateRing L (ferrersWords J)] CoordinateRing L (ferrersWords J))
    (hτ : τ.comp (orderedChartTautologicalQuotientAlgHom L J h).toLinearMap = orderedChartAlternate L J)
    (x : orderedChartFiberRing L J K) :
    (∑ σ : Equiv.Perm (OrderedLabel.{u} r), signScalar K σ • orderedChartFiberLabelRepresentation L J K h σ x) =
      orderedChartFiberAlternate L J K τ x • orderedChartFiberVandermonde L J K h := by
  rw [← orderedChartFiber_signedOrbit_eq_alternate_smul L J K h τ hτ x]
  apply Finset.sum_congr rfl
  intro σ _
  exact Int.cast_smul_eq_zsmul K (Equiv.Perm.sign σ : ℤ)
    (orderedChartFiberLabelRepresentation L J K h σ x)

private abbrev allocationsAt (_ : Type u) (n m : ℕ) := LabelAllocation (OrderedLabel.{u} (n + m)) n

local notation "A" => orderedChartFiberRing S D K
local notation "B" => orderedChartFiberRing S E K
local notation "C" => orderedChartFiberRing S F K
local notation "T" => A ⊗[K] B
local notation "I" => allocationsAt K n m
local notation "Chart₁" => CoordinateRing S (ferrersWords D)
local notation "Chart₂" => CoordinateRing S (ferrersWords E)
local notation "Chart₀" => CoordinateRing S (ferrersWords F)
local notation "R₁" => reducedOrderedChartRing S D
local notation "R₂" => reducedOrderedChartRing S E
local notation "R₀" => reducedOrderedChartRing S F
local notation "coord₁" => orderedChartFiberCoordinate S D K
local notation "coord₂" => orderedChartFiberCoordinate S E K
local notation "coord" => orderedChartFiberCoordinate S F K

/-- Perfect pairings on the two fixed input chart fibres give a perfect
pairing on the output, once the affine allocation cover is identified. -/
theorem orderedChartFiberAlternate_pairing_bijective_of_binary_allocation [CharZero K]
    (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    (τ₁ : R₁ →ₗ[Chart₁] Chart₁) (τ₂ : R₂ →ₗ[Chart₂] Chart₂) (τ₀ : R₀ →ₗ[Chart₀] Chart₀)
    (hτ₁ : τ₁.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D)
    (hτ₂ : τ₂.comp (orderedChartTautologicalQuotientAlgHom S E hm).toLinearMap = orderedChartAlternate S E)
    (hτ₀ : τ₀.comp (orderedChartTautologicalQuotientAlgHom S F h).toLinearMap = orderedChartAlternate S F)
    (hV₁ : Function.Injective (fun r : Chart₁ ↦ r • reducedOrderedChartVandermonde S D hn))
    (hV₂ : Function.Injective (fun r : Chart₂ ↦ r • reducedOrderedChartVandermonde S E hm))
    (hPerfect₁ : Function.Bijective (splittingProductPairing (orderedChartFiberAlternate S D K τ₁)))
    (hPerfect₂ : Function.Bijective (splittingProductPairing (orderedChartFiberAlternate S E K τ₂)))
    (f₀ : C →ₐ[K] T)
    (h₁ : ∀ (i : OrderedLabel.{u} n) (b : Bool),
      f₀ (coord (orderedLabelConsecutiveEquiv n m (Sum.inl i), b)) = coord₁ (i, b) ⊗ₜ[K] (1 : B))
    (h₂ : ∀ (j : OrderedLabel.{u} m) (b : Bool),
      f₀ (coord (orderedLabelConsecutiveEquiv n m (Sum.inr j), b)) = (1 : A) ⊗ₜ[K] coord₂ (j, b))
    (hOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := C) (S := T) f₀.toRingHom)))
    (hDisjoint : Pairwise fun i j : I ↦ Disjoint (orderedChartFiberAllocationRange S K D E F f₀ i)
      (orderedChartFiberAllocationRange S K D E F f₀ j))
    (hCover : ∀ p : PrimeSpectrum C, ∃ i : I, p ∈ orderedChartFiberAllocationRange S K D E F f₀ i)
    (hMove : ∀ (σ : Equiv.Perm (OrderedLabel.{u} (n + m))) (i : I),
      PrimeSpectrum.comap (orderedChartFiberRelabel S F K σ).toRingHom ⁻¹'
        (orderedChartFiberAllocationRange S K D E F f₀ i) =
      orderedChartFiberAllocationRange S K D E F f₀ (labelAllocationAction n σ i)) :
    Function.Bijective (splittingProductPairing (orderedChartFiberAlternate S F K τ₀)) := by
  classical
  let : FiniteDimensional K A := orderedChartFiberRing_finite S D K hn
  let : FiniteDimensional K B := orderedChartFiberRing_finite S E K hm
  let e := orderedChartFiberAllocationProduct S K D E F f₀ h hOpen hDisjoint hCover
  let β₀ := orderedChartFiberAlternate S F K τ₀
  let β₁ := orderedChartFiberAlternate S D K τ₁
  let β₂ := orderedChartFiberAlternate S E K τ₂
  let δ₀ := orderedChartFiberVandermonde S F K h
  let δ₁ := orderedChartFiberVandermonde S D K hn
  let δ₂ := orderedChartFiberVandermonde S E K hm
  let δ := δ₁ ⊗ₜ[K] δ₂
  let η : T →ₗ[K] K := tensorProductFunctional β₁ β₂
  have hηδ : η δ ≠ 0 := by
    change tensorProductFunctional β₁ β₂ (δ₁ ⊗ₜ[K] δ₂) ≠ 0
    rw [tensorProductFunctional_tmul]
    exact mul_ne_zero
      (by rw [show β₁ δ₁ = (n.factorial : K) from orderedChartFiberAlternate_vandermonde S D K hn τ₁ hτ₁ hV₁];
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (by rw [show β₂ δ₂ = (m.factorial : K) from orderedChartFiberAlternate_vandermonde S E K hm τ₂ hτ₂ hV₂];
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hδ : δ ≠ 0 := fun hz ↦ hηδ (by rw [hz, map_zero])
  apply splittingProductPairing_bijective_of_components («A» := C) (ι := I) («B» := fun _ : I ↦ T) e β₀
  intro i
  let f := orderedChartFiberAllocationHom S K D E F f₀ i
  let ℓ := productComponentFunctional («A» := C) (ι := I) («B» := fun _ : I ↦ T) e β₀ i
  apply splittingProductPairing_bijective_of_smul_eq ℓ η (f δ₀) δ δ hδ hηδ _
    (splittingProductPairing_bijective_tensorProduct β₁ β₂ hPerfect₁ hPerfect₂)
  intro z
  let x := e.symm (Pi.single i z)
  let L := orderedLabelAllocationStabilizerEquiv i
  have hx : f x = z := by
    change e (e.symm (Pi.single i z)) i = z
    rw [e.apply_symm_apply, Pi.single_eq_same]
  have hOrbit : (∑ σ : Equiv.Perm (OrderedLabel.{u} (n + m)),
      signScalar K σ • f (orderedChartFiberRelabel S F K σ x)) = ℓ z • f δ₀ := by
    have ho := congrArg f.toLinearMap (signedOrbit_cast K S F h τ₀ hτ₀ x)
    change f (∑ σ : Equiv.Perm (OrderedLabel.{u} (n + m)),
      signScalar K σ • orderedChartFiberRelabel S F K σ x) = f (β₀ x • δ₀) at ho
    simp only [map_sum, map_smul] at ho
    exact ho
  rw [← hOrbit]
  calc
    _ = ∑ σ : OrderedLabelAllocationStabilizer i,
        signScalar K σ.val • f (orderedChartFiberRelabel S F K σ.val x) := by
      rw [← Finset.sum_subtype (p := fun σ : Equiv.Perm (OrderedLabel.{u} (n + m)) ↦
        labelAllocationAction n σ i = i) (Finset.univ.filter fun σ ↦ labelAllocationAction n σ i = i)
        (by simp) (fun σ ↦ signScalar K σ • f (orderedChartFiberRelabel S F K σ x)), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hσ : labelAllocationAction n σ i = i
      · rw [ite_eq_left hσ]
      · rw [ite_eq_right hσ]
        have hz := fun hP ↦ productEquiv_component_eq_zero_of_preimage («A» := C) («I» := I) («B» := fun _ : I ↦ T) e
          (orderedChartFiberRelabel S F K σ) i (labelAllocationAction n σ i) i hP (fun he ↦ hσ he.symm) z
        replace hz : f (orderedChartFiberRelabel S F K σ x) = 0 := hz (hMove σ i)
        rw [hz, smul_zero]
    _ = ∑ p : Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m),
        (signScalar K p.1 * signScalar K p.2) • TensorProduct.map
          (orderedChartFiberLabelRepresentation S D K hn p.1)
          (orderedChartFiberLabelRepresentation S E K hm p.2) z := by
      apply Fintype.sum_equiv L
      intro σ
      let s₁ := orderedLabelAllocationFirstPerm i σ.val σ.property
      let s₂ := orderedLabelAllocationSecondPerm i σ.val σ.property
      have hh := congrArg (fun q : C →ₐ[K] T ↦ q x)
        (orderedChartFiberBlockHom_relabel S K D E F (orderedLabelAllocationEquiv i) f
          (orderedChartFiberAllocationHom_coord_first S K D E F f₀ h₁ i)
          (orderedChartFiberAllocationHom_coord_second S K D E F f₀ h₂ i) s₁ s₂ σ.val
          (orderedLabelAllocationEquiv_firstPerm i σ.val σ.property)
          (orderedLabelAllocationEquiv_secondPerm i σ.val σ.property))
      simp only [AlgHom.comp_apply, hx] at hh
      have hSign : signScalar K σ.val = signScalar K s₁ * signScalar K s₂ := by
        unfold signScalar
        rw [orderedLabelAllocationStabilizer_sign, Units.val_mul, Int.cast_mul]
        rfl
      rw [hh, hSign]
      rfl
    _ = η z • δ := tensorOrbit_eq_tensorProductFunctional_smul
      (orderedChartFiberLabelRepresentation S D K hn) (orderedChartFiberLabelRepresentation S E K hm)
      (signScalar K) (signScalar K) β₁ β₂ δ₁ δ₂
      (signedOrbit_cast K S D hn τ₁ hτ₁) (signedOrbit_cast K S E hm τ₂ hτ₂) z

end QtSelection.Geometry.Character
