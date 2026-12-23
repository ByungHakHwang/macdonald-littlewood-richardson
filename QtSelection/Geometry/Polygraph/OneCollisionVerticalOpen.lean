import QtSelection.Geometry.Polygraph.OneCollisionRadical
import QtSelection.Geometry.Polygraph.VerticalOrderedLocalization
import QtSelection.Geometry.Polygraph.VerticalPrimeOpen

/-!
# One-collision opens for vertical localization

A height-one test on the polynomial ring of original vertical coordinates
can always use a principal open separating all but one pair of labels.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι : Type*) [Fintype ι] [LinearOrder ι]

local notation "V" => VerticalRing K ι
local notation "B" => OrderedRing K ι

/-- At the zero polynomial and every prime polynomial, a chosen one-collision
open has no denominator divisible by that polynomial. -/
theorem exists_oneCollision_verticalOpen_not_dvd
    (hPair : ∃ l r : ι, l < r) {p : V} (hp : p = 0 ∨ Prime p) :
    ∃ (l r : ι) (_ : l < r),
      ∀ v ∈ Submonoid.powers (verticalOpenDenominator K ι (some (l, r))), ¬ p ∣ v := by
  classical
  obtain ⟨l, r, hlr, h⟩ : ∃ (l r : ι) (_ : l < r),
      ¬ p ∣ verticalOpenDenominator K ι (some (l, r)) := by
    rcases hp with rfl | hp
    · obtain ⟨l, r, hlr⟩ := hPair
      refine ⟨l, r, hlr, ?_⟩
      rw [zero_dvd_iff]
      exact Finset.prod_ne_zero_iff.mpr fun q hq ↦
        sub_ne_zero.mpr (X_injective.ne ((Finset.mem_filter.mp hq).2.1.ne))
    · by_cases h : ∃ q : ι × ι, q.1 < q.2 ∧ p ∣ (X q.1 - X q.2 : V)
      · obtain ⟨q, hq, hqd⟩ := h
        refine ⟨q.1, q.2, hq, hp.not_dvd_finsetProd fun a ha hda ↦ ?_⟩
        have ha' := (Finset.mem_filter.mp ha).2
        exact ha'.2 (congrArg some (verticalDifference_pair_eq_of_prime_dvd K hp hq ha'.1 hqd hda).symm)
      · obtain ⟨l, r, hlr⟩ := hPair
        exact ⟨l, r, hlr, hp.not_dvd_finsetProd fun a ha hda ↦
          h ⟨a, (Finset.mem_filter.mp ha).2.1, hda⟩⟩
  refine ⟨l, r, hlr, ?_⟩
  rintro v ⟨d, rfl⟩
  rcases hp with rfl | hp
  · rw [zero_dvd_iff] at h ⊢
    exact pow_ne_zero _ h
  · exact fun hd ↦ h (hp.dvd_of_dvd_pow hd)

variable {ι}
variable (l r : ι) (hlr : l < r)

local notation "z" => verticalOpenDenominator K ι (some (l, r))
local notation "D" => orderedVerticalSubmonoid K ι (Submonoid.powers z)

omit [Fintype ι] in
private theorem splitOriginalPair_same_group :
    (oneActiveGrouping {j : ι // j ≠ l ∧ j ≠ r} (Fin 2) ∘ splitOriginalPair l r hlr.ne) l =
      (oneActiveGrouping {j : ι // j ≠ l ∧ j ≠ r} (Fin 2) ∘ splitOriginalPair l r hlr.ne) r := by
  simp [oneActiveGrouping]

/-- On the ordered localization over a one-collision open, labels belonging
to different groups have invertible vertical differences. -/
theorem splitOriginalPair_verticalGroupsSeparated_onOpen
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization D S] :
    ∀ ⦃i j : ι⦄,
      (oneActiveGrouping {a : ι // a ≠ l ∧ a ≠ r} (Fin 2) ∘ splitOriginalPair l r hlr.ne) i ≠
        (oneActiveGrouping {a : ι // a ≠ l ∧ a ≠ r} (Fin 2) ∘ splitOriginalPair l r hlr.ne) j →
      IsUnit (algebraMap B S (X (i, true) - X (j, true))) := by
  intro i j hGroup
  have hij : i ≠ j := fun h ↦ hGroup (congrArg _ h)
  let ρ : V →ₐ[K] B := rename (fun a ↦ (a, true))
  have hUnit {u v : ι} (hOrder : u < v) (hPair : (u, v) ≠ (l, r)) :
      IsUnit (algebraMap B S (X (u, true) - X (v, true))) := by
    let U : Finset (ι × ι) := Finset.univ.filter fun w ↦ w.1 < w.2 ∧ some w ≠ some (l, r)
    let δ (w : ι × ι) : V := X w.1 - X w.2
    have hm : (u, v) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOrder, by simpa using hPair⟩
    have hz : ρ z ∈ D := ⟨z, ⟨1, pow_one _⟩, rfl⟩
    have hDiv : (X (u, true) - X (v, true) : B) ∣ ρ z := by
      have he : ρ (δ (u, v)) = X (u, true) - X (v, true) := by
        simp only [δ, ρ, map_sub, rename_X]
      rw [← he]
      exact map_dvd ρ.toRingHom (show δ (u, v) ∣ z from Finset.dvd_prod_of_mem δ hm)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap B S) hDiv) (IsLocalization.map_units S ⟨_, hz⟩)
  rcases lt_or_gt_of_ne hij with h | h
  · refine hUnit h fun he ↦ ?_
    obtain ⟨hi, hj⟩ := Prod.mk.inj he
    exact hGroup (by rw [hi, hj]; exact splitOriginalPair_same_group l r hlr)
  · rw [← neg_sub, map_neg]
    apply IsUnit.neg
    refine hUnit h fun he ↦ ?_
    obtain ⟨hj, hi⟩ := Prod.mk.inj he
    exact hGroup (by rw [hi, hj]; exact (splitOriginalPair_same_group l r hlr).symm)

end QtSelection.Geometry.Polygraph
