import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FieldBlocks
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.DisjointField

/-!
# Detecting the prescribed ordered block of a fixed union

Each block is selected by a polynomial vanishing on the other component.
The corresponding nonvanishing conditions on the labels identify the two
embedded component families.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open CycleForm QuadraticChart MvPolynomial

universe u

variable {L : Type u} [Field L] [IsAlgClosed L] [Algebra ℚ L]

/-- Evaluate a polynomial at an ordered plane point. -/
def blockSelectorEval (z : L × L) : Plane (R := L) →+* L :=
  eval (fun | PlaneVar.x => z.1 | PlaneVar.y => z.2)

theorem exists_orderedPointForm_of_planeFamily {r : ℕ} (hr : 0 < r) (F : AffineFamily PlaneVar L r) :
    ∃ p : OrderedLabel.{u} r → L × L, planeFamilyForm F = orderedPointForm p := by
  obtain ⟨p, hp⟩ := exists_orderedCoefficientLift L hr (familyToFerrers (S := L) hr F)
    (familyToFerrers_over_base hr F)
  exact ⟨p, (hasIsospectralLift_family_iff L hr F p).mp
    ((hasIsospectralLift_iff_hasOrderedCoefficientLift L hr _ p).mpr hp)⟩

omit [Algebra ℚ L] in
theorem blockSelectorEval_eq_zero_of_familyForm {r : ℕ} (F : AffineFamily PlaneVar L r)
    (p : OrderedLabel.{u} r → L × L) (hp : planeFamilyForm F = orderedPointForm p)
    {f : Plane (R := L)} (hf : f ∈ F.ideal) (i : OrderedLabel.{u} r) : blockSelectorEval (p i) f = 0 := by
  let B := Module.finBasis L (Plane (R := L) ⧸ F.ideal)
  exact eval_eq_zero_of_mem_cyclePolynomial F.ideal B hp
    (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩) hf

omit [Algebra ℚ L] in
private theorem comaximal_of_selector {n m : ℕ} (F : AffineFamily PlaneVar L n)
    (G : AffineFamily PlaneVar L m) (p : OrderedLabel.{u} n → L × L)
    (q : OrderedLabel.{u} m → L × L) (hp : planeFamilyForm F = orderedPointForm p)
    (hq : planeFamilyForm G = orderedPointForm q) {s : Plane (R := L)} (hs : s ∈ G.ideal)
    (hsep : ∀ i, blockSelectorEval (p i) s ≠ 0) : IsCoprime F.ideal G.ideal := by
  let B := Module.finBasis L (Plane (R := L) ⧸ F.ideal)
  let E := Module.finBasis L (Plane (R := L) ⧸ G.ideal)
  apply (MonomialChart.isCoprime_iff_disjoint_cycles F.ideal G.ideal B E hp hq).mpr
  apply (orderedCycle_disjoint_iff_crossSeparated p q).mpr
  intro i j he
  exact hsep i (he ▸ blockSelectorEval_eq_zero_of_familyForm G q hq hs j)

private theorem le_of_coprime_of_inf_le {A : Type*} [CommRing A] {I J I' : Ideal A}
    (h : IsCoprime I' J) (hInf : I ⊓ J ≤ I') : I ≤ I' := by
  intro x hx
  obtain ⟨u, hu, v, hv, hsum⟩ := h.exists
  have h₁ := I'.mul_mem_left x hu
  have h₂ : x * v ∈ I' := hInf ⟨I.mul_mem_right v hx, J.mul_mem_left x hv⟩
  simpa only [← mul_add, hsum, mul_one] using I'.add_mem h₁ h₂

/-- A separated output whose first labels avoid the second fixed component and
whose second labels avoid the first has the prescribed two input families. -/
theorem eq_familyPair_of_disjointUnion_eq_of_selector {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (F F' : AffineFamily PlaneVar L n) (G G' : AffineFamily PlaneVar L m)
    (h : IsCoprime F.ideal G.ideal) (h' : IsCoprime F'.ideal G'.ideal)
    (hUnion : F.disjointUnion G h = F'.disjointUnion G' h')
    (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L)
    (hp : planeFamilyForm F' = orderedPointForm p) (hq : planeFamilyForm G' = orderedPointForm q)
    {a b : Plane (R := L)} (ha : a ∈ F.ideal) (hb : b ∈ G.ideal)
    (hs₁ : ∀ i, blockSelectorEval (p i) b ≠ 0) (hs₂ : ∀ j, blockSelectorEval (q j) a ≠ 0) :
    F = F' ∧ G = G' := by
  obtain ⟨p₀, hp₀⟩ := exists_orderedPointForm_of_planeFamily hn F
  obtain ⟨q₀, hq₀⟩ := exists_orderedPointForm_of_planeFamily hm G
  have h₁ := comaximal_of_selector F' G p q₀ hp hq₀ hb hs₁
  have h₂ := comaximal_of_selector G' F q p₀ hq hp₀ ha hs₂
  have hI : F.ideal ⊓ G.ideal = F'.ideal ⊓ G'.ideal := congrArg AffineFamily.ideal hUnion
  have hF : F.ideal = F'.ideal := le_antisymm
    (le_of_coprime_of_inf_le h₁ (hI.trans_le inf_le_left))
    (le_of_coprime_of_inf_le h₂.symm (hI.ge.trans inf_le_left))
  have hG : G.ideal = G'.ideal := le_antisymm
    (le_of_coprime_of_inf_le h₂ (by rw [inf_comm, hI]; exact inf_le_right))
    (le_of_coprime_of_inf_le h₁.symm (by rw [inf_comm, ← hI]; exact inf_le_right))
  exact ⟨AffineFamily.ext hF, AffineFamily.ext hG⟩

end QtSelection.Geometry.MonomialChart.Atlas
