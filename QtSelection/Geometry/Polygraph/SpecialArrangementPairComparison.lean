import QtSelection.Algebra.LocalIdealDetection
import QtSelection.Geometry.Polygraph.SpecialArrangementSeparatedComparisons

/-!
# Special elimination on an open with one possible original collision

The comparison on a vertical open can be tested at primes of the old
polygraph. The unique-assignment theorem handles primes where the two
original points remain distinct.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [LinearOrder ι]

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "diff" i:max j:max b:max =>
  originalCoordinates K ι κ (X (i, b) - X (j, b))

omit [Fintype ι] [Fintype κ] [LinearOrder ι] in
private theorem algebraMap_verticalDifference (i j : ι) :
    algebraMap V A (X i - X j) = diff i j true := by
  change originalCoordinates K ι κ (rename (fun i : ι ↦ (i, true)) (X i - X j)) = _
  rw [map_sub, rename_X, rename_X]

variable (l r : ι)

local notation "denom" => verticalOpenDenominator K ι (some (l, r))
local notation "D" => Submonoid.powers denom

omit [Fintype κ] in
private theorem orderedNonOmittedDifference_not_mem
    (P : Ideal A) (hP : Disjoint (P : Set A) (Algebra.algebraMapSubmonoid A D : Set A))
    {u v : ι} (hlt : u < v) (hPair : (u, v) ≠ (l, r)) : diff u v true ∉ P := by
  classical
  have hDenom : algebraMap V A denom ∉ P := by
    intro hm
    exact Set.disjoint_left.mp hP hm (Submonoid.mem_map.mpr ⟨denom, ⟨1, pow_one _⟩, rfl⟩)
  let pairs : Finset (ι × ι) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ some p ≠ some (l, r)
  let δ (p : ι × ι) : V := X p.1 - X p.2
  have hMem : (u, v) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, fun h ↦ hPair (Option.some.inj h)⟩
  have hd : δ (u, v) ∣ denom := Finset.dvd_prod_of_mem δ hMem
  obtain ⟨s, hs⟩ := hd
  intro hdiff
  apply hDenom
  rw [hs, map_mul]
  exact P.mul_mem_right _ ((algebraMap_verticalDifference K ι κ u v).symm ▸ hdiff)

omit [Fintype κ] in
private theorem outsidePairDifference_not_mem
    (P : Ideal A) (hP : Disjoint (P : Set A) (Algebra.algebraMapSubmonoid A D : Set A))
    {i j : ι} (hij : i ≠ j)
    (hne : ¬ ((i = l ∧ j = r) ∨ (i = r ∧ j = l))) : diff i j true ∉ P := by
  have hOrdered {u v : ι} (hlt : u < v) (hp : (u, v) ≠ (l, r)) : diff u v true ∉ P :=
    orderedNonOmittedDifference_not_mem K ι κ l r P hP hlt hp
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hOrdered hlt (fun eq ↦ hne (Or.inl ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩))
  · intro hm
    apply hOrdered hgt (fun eq ↦ hne (Or.inr ⟨congrArg Prod.snd eq, congrArg Prod.fst eq⟩))
    rw [← neg_sub (X (i, true)), map_neg]
    exact P.neg_mem hm

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- On a single-pair vertical open, only primes where that pair actually
coincides require a comparison beyond the unique-assignment case. -/
theorem specialArrangementEliminationComparison_some_of_atPrime_eq
    (original : Finset ι) (added : Finset κ)
    (hCollision : ∀ (P : Ideal A) [P.IsPrime], l < r →
      (∀ ⦃i j : ι⦄, i ≠ j → ¬ ((i = l ∧ j = r) ∨ (i = r ∧ j = l)) → diff i j true ∉ P) →
      diff l r false ∈ P → diff l r true ∈ P → ∀ d : ℕ,
      (partialEliminationIdeal (specialArrangementIdeal K ι κ original added) (d + 1)).map
          (algebraMap A (Localization.AtPrime P)) =
        (arrangementIdeal K ι κ (d + 1) original added).map (algebraMap A (Localization.AtPrime P))) :
    specialArrangementEliminationComparison K ι κ original added (Localization.Away denom) := by
  let T := Localization.Away denom
  let : Module.Flat V T := IsLocalization.flat T D
  apply polynomialEliminationScalarComparison_of_flat V A T
  intro d
  let U := T ⊗[V] A
  let : IsLocalization (Algebra.algebraMapSubmonoid A D) U := IsLocalization.tensorRight T D
  refine QtSelection.Algebra.map_ideal_eq_of_atPrime_eq (Algebra.algebraMapSubmonoid A D) U _ _ ?_
  intro P _ hP
  have hOut : ∀ ⦃i j : ι⦄, i ≠ j →
      ¬ ((i = l ∧ j = r) ∨ (i = r ∧ j = l)) → diff i j true ∉ P :=
    fun _ _ hne hPair ↦ outsidePairDifference_not_mem K ι κ l r P hP hne hPair
  by_cases h : l < r ∧ diff l r false ∈ P ∧ diff l r true ∈ P
  · exact hCollision P h.1 hOut h.2.1 h.2.2 d
  · refine specialArrangement_partialEliminationIdeal_atPrime_eq_of_distinctOriginal K ι κ P ?_ _ original added
    intro i j hij
    by_cases hp : (i = l ∧ j = r) ∨ (i = r ∧ j = l)
    · have hKnown : ∃ b : Bool, diff l r b ∉ P := by
        by_cases hlr : l < r
        · by_cases hx : diff l r false ∈ P
          · exact ⟨true, fun hy ↦ h ⟨hlr, hx, hy⟩⟩
          · exact ⟨false, hx⟩
        · refine ⟨true, ?_⟩
          have hne : l ≠ r := by
            rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · exact fun he ↦ hij (hi.trans (he.trans hj.symm))
            · exact fun he ↦ hij (hi.trans (he.symm.trans hj.symm))
          have hgt := lt_of_le_of_ne (le_of_not_gt hlr) hne.symm
          have ht := orderedNonOmittedDifference_not_mem K ι κ l r P hP hgt
            (fun he ↦ hne (congrArg Prod.snd he))
          intro hz
          apply ht
          rw [← neg_sub (X (l, true)), map_neg]
          exact P.neg_mem hz
      obtain ⟨b, hb⟩ := hKnown
      rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact ⟨b, by simpa only [hi, hj] using hb⟩
      · refine ⟨b, fun hm ↦ hb ?_⟩
        rw [hi, hj] at hm
        rw [← neg_sub (X (r, b)), map_neg]
        exact P.neg_mem hm
    · exact ⟨true, hOut hij hp⟩

end QtSelection.Geometry.Polygraph
