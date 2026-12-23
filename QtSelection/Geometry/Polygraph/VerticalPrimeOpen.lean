import QtSelection.Geometry.Polygraph.CoordinateAxes
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Height-one tests for the vertical configuration
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] {ι : Type*}

local notation "V" => VerticalRing K ι

/-- A difference of distinct original vertical coordinates is a prime polynomial. -/
theorem verticalDifference_prime {i j : ι} (hij : i ≠ j) : Prime (X i - X j : V) := by
  classical
  have hcoeff : (X i - X j : V).coeff (Finsupp.single i 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_X, ite_eq_right (by
      intro h
      have h' : Finsupp.single j (1 : ℕ) = Finsupp.single i 1 := h
      exact hij ((Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0)) h').symm), sub_zero]
  have hle : (X i - X j : V).totalDegree ≤ 1 := by simpa only [totalDegree_X, max_self] using
    (totalDegree_sub (X i : V) (X j))
  have hne : (X i - X j : V).totalDegree ≠ 0 := by
    intro h
    have hc := (totalDegree_eq_zero_iff_eq_C.mp h)
    have hzero : Finsupp.single i (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    rw [hc, coeff_C_of_ne_zero hzero] at hcoeff
    exact zero_ne_one hcoeff
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine irreducible_of_totalDegree_eq_one (by omega) ?_
  intro x hx
  apply isUnit_iff_dvd_one.mpr
  rw [← hcoeff]
  exact hx (Finsupp.single i 1)

/-- Two nonzero vertical differences can divide each other only when their original
label pairs are the same. -/
theorem verticalDifference_samePair_of_dvd {i j a b : ι} (hij : i ≠ j) (hab : a ≠ b)
    (hd : (X i - X j : V) ∣ X a - X b) : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  classical
  let f : ι → ι := fun k ↦ if k = j then i else k
  have hfi : f i = i := ite_eq_right hij
  have hfj : f j = i := ite_eq_left rfl
  have h := map_dvd (rename (R := K) f).toRingHom hd
  change rename f (X i - X j : V) ∣ rename f (X a - X b : V) at h
  rw [map_sub, map_sub, rename_X, rename_X, rename_X, rename_X,
    hfi, hfj, sub_self, zero_dvd_iff] at h
  have hf : f a = f b := X_injective (sub_eq_zero.mp h)
  by_cases ha : a = j
  · have hb : b ≠ j := fun hbj ↦ hab (ha.trans hbj.symm)
    exact Or.inr ⟨ha, by simpa only [f, ite_eq_left ha, ite_eq_right hb] using hf.symm⟩
  · by_cases hb : b = j
    · exact Or.inl ⟨by simpa only [f, ite_eq_right ha, ite_eq_left hb] using hf, hb⟩
    · exact (hab (by simpa only [f, ite_eq_right ha, ite_eq_right hb] using hf)).elim

/-- Over a principal prime localization, at most one ordered vertical collision is possible. -/
theorem verticalDifference_pair_eq_of_prime_dvd {p : V} (hp : Prime p)
    [LinearOrder ι] {i j a b : ι} (hij : i < j) (hab : a < b)
    (hleft : p ∣ (X i - X j : V)) (hright : p ∣ (X a - X b : V)) :
    (i, j) = (a, b) := by
  have h := hp.associated_of_dvd (verticalDifference_prime K hij.ne) hleft
  rcases verticalDifference_samePair_of_dvd K hij.ne hab.ne (h.dvd_dvd.2.trans hright) with he | he
  · exact Prod.ext he.1.symm he.2.symm
  · rcases he with ⟨rfl, rfl⟩
    exact (hij.asymm hab).elim

variable (ι) [Fintype ι] [LinearOrder ι]

/-- In the vertical opening indexed by an optional collision, every other
coordinate difference is inverted. -/
def verticalOpenDenominator (omitPair : Option (ι × ι)) : V :=
  ∏ q ∈ Finset.univ.filter (fun q : ι × ι ↦ q.1 < q.2 ∧ some q ≠ omitPair),
    (X q.1 - X q.2)

theorem exists_verticalOpenDenominator_not_dvd {p : V} (hp : Prime p) :
    ∃ omitPair, ¬ p ∣ verticalOpenDenominator K ι omitPair := by
  classical
  by_cases h : ∃ q : ι × ι, q.1 < q.2 ∧ p ∣ (X q.1 - X q.2 : V)
  · obtain ⟨q, hq, hqd⟩ := h
    refine ⟨some q, hp.not_dvd_finsetProd (fun a ha hda ↦ ?_)⟩
    have ha' := (Finset.mem_filter.mp ha).2
    exact ha'.2 (congrArg some (verticalDifference_pair_eq_of_prime_dvd K hp hq ha'.1 hqd hda).symm)
  · refine ⟨none, hp.not_dvd_finsetProd (fun a ha hda ↦ ?_)⟩
    exact h ⟨a, (Finset.mem_filter.mp ha).2.1, hda⟩

end QtSelection.Geometry.Polygraph
