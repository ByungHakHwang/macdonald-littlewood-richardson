import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiberBlockSelector
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedOpen

/-!
# The ordered open for a prescribed pair of support blocks

At a fixed union of two comaximal plane families, the two complementary
selectors determine which labels belong to each block.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart MvPolynomial

universe u

variable (K : Type u) [CommRing K]

/-- A plane polynomial tested at one ordered label. -/
def orderedBlockSelector {r : ℕ} (i : OrderedLabel.{u} r) (s : Plane (R := K)) :
    OrderedCoordinateRing K r :=
  rename (fun | PlaneVar.x => (i, false) | PlaneVar.y => (i, true)) s

/-- First labels lie where the second ideal's selector is nonzero, and
second labels lie where the first ideal's selector is nonzero. -/
def orderedBlockSelectorOpen (n m : ℕ) (a b : Plane (R := K)) : (orderedPointSpace K (n + m)).Opens :=
  orderedBlocksSeparatedOpen K n m ⊓
    (⨅ i : OrderedLabel.{u} n, PrimeSpectrum.basicOpen (orderedBlockSelector K
      (⟨Fin.castAdd m i.down⟩ : OrderedLabel.{u} (n + m)) b)) ⊓
    (⨅ j : OrderedLabel.{u} m, PrimeSpectrum.basicOpen (orderedBlockSelector K
      (⟨Fin.natAdd n j.down⟩ : OrderedLabel.{u} (n + m)) a))

theorem orderedBlockSelectorOpen_le_separated (n m : ℕ) (a b : Plane (R := K)) :
    orderedBlockSelectorOpen K n m a b ≤ orderedBlocksSeparatedOpen K n m :=
  inf_le_left.trans inf_le_left

variable {L : Type u} [Field L] [Algebra K L]

theorem orderedPointEval_orderedBlockSelector {r : ℕ} (p : OrderedLabel.{u} r → L × L)
    (i : OrderedLabel.{u} r) (s : Plane (R := K)) :
    orderedPointEval K p (orderedBlockSelector K i s) =
      blockSelectorEval (p i) (MvPolynomial.map (algebraMap K L) s) := by
  suffices h : (orderedPointEval K p).toRingHom.comp
      (rename (R := K) (fun | PlaneVar.x => (i, false) | PlaneVar.y => (i, true))).toRingHom =
      (blockSelectorEval (p i)).comp (MvPolynomial.map (algebraMap K L)) from
    congrArg (fun g : Plane (R := K) →+* L ↦ g s) h
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [orderedPointEval, blockSelectorEval]
  · intro v
    cases v <;> simp [orderedPointEval, blockSelectorEval]

/-- The selector open tests the specified nonvanishing conditions on the
ordered geometric labels of each of the two blocks. -/
theorem orderedPointOf_mem_orderedBlockSelectorOpen_iff {n m : ℕ}
    (a b : Plane (R := K)) (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L) :
    orderedPointOf K (orderedAppend p q) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L) ∈
      orderedBlockSelectorOpen K n m a b ↔
    (∀ i j, p i ≠ q j) ∧
      (∀ i, blockSelectorEval (p i) (MvPolynomial.map (algebraMap K L) b) ≠ 0) ∧
      (∀ j, blockSelectorEval (q j) (MvPolynomial.map (algebraMap K L) a) ≠ 0) := by
  let z : PrimeSpectrum (OrderedCoordinateRing K (n + m)) := orderedPointOf K (orderedAppend p q) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L)
  have hEval (i : OrderedLabel.{u} (n + m)) (s : Plane (R := K)) :
      z ∈ PrimeSpectrum.basicOpen (orderedBlockSelector K i s) ↔
        blockSelectorEval (orderedAppend p q i) (MvPolynomial.map (algebraMap K L) s) ≠ 0 := by
    rw [PrimeSpectrum.mem_basicOpen]
    change orderedPointEval K (orderedAppend p q) (orderedBlockSelector K i s) ∉ (⊥ : Ideal L) ↔ _
    rw [Ideal.mem_bot, orderedPointEval_orderedBlockSelector]
  rw [orderedBlockSelectorOpen, TopologicalSpace.Opens.mem_inf, TopologicalSpace.Opens.mem_inf,
    orderedPointOf_mem_orderedBlocksSeparatedOpen_iff, and_assoc]
  apply and_congr_right
  intro _
  change (z ∈ (↑(⨅ i : OrderedLabel.{u} n, PrimeSpectrum.basicOpen (orderedBlockSelector K
    (⟨Fin.castAdd m i.down⟩ : OrderedLabel.{u} (n + m)) b)) : Set (PrimeSpectrum _)) ∧
    z ∈ (↑(⨅ j : OrderedLabel.{u} m, PrimeSpectrum.basicOpen (orderedBlockSelector K
    (⟨Fin.natAdd n j.down⟩ : OrderedLabel.{u} (n + m)) a)) : Set (PrimeSpectrum _))) ↔ _
  simp only [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  apply and_congr
  · apply forall_congr'
    intro i
    change z ∈ PrimeSpectrum.basicOpen (orderedBlockSelector K ⟨Fin.castAdd m i.down⟩ b) ↔ _
    rw [hEval, orderedAppend_castAdd]
  · apply forall_congr'
    intro j
    change z ∈ PrimeSpectrum.basicOpen (orderedBlockSelector K ⟨Fin.natAdd n j.down⟩ a) ↔ _
    rw [hEval, orderedAppend_natAdd]

end QtSelection.Geometry.MonomialChart.Atlas
