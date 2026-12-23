module

public import QtSelection.Upstream.Stacks.PrincipalCechAcyclicity
public import Mathlib.Algebra.Module.LocalizedModule.Away

/-!
# Clearing denominators in principal Čech cocycles

A cocycle in the localization complex can be represented by numerators
satisfying the Čech relations with powers of the defining functions as
weights. If such weighted cocycles split, the fractions give a primitive
in the localization complex.
-/

@[expose] public section

noncomputable section

open Stacks.RingTheory.CechAcyclicity

namespace QtSelection.Geometry.Cohomology

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {n : ℕ} (g : Fin n → R)

/-- The weighted differential on tuples, before dividing the numerators by
powers of the products of the tuple entries. -/
def principalWeightedCechD (k p : ℕ) (a : (Fin (p + 1) → Fin n) → M)
    (t : Fin (p + 2) → Fin n) : M :=
  ∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ) * g (t j) ^ k) • a (t ∘ j.succAbove)

/-- The element inverted in the Čech term indexed by a tuple. -/
abbrev principalCechDenom {p : ℕ} (t : Fin p → Fin n) : R := 1 * tupleProd g t

private theorem den_split {p : ℕ} (t : Fin (p + 1) → Fin n) (j : Fin (p + 1)) :
    principalCechDenom g t = g (t j) * principalCechDenom g (t ∘ j.succAbove) := by
  simpa only [principalCechDenom, one_mul, Function.comp_def] using tupleProd_succAbove g t j

private theorem mk_weightedCechD (k p : ℕ) (a : (Fin (p + 1) → Fin n) → M)
    (s : CechTerm M g 1 p)
    (ha : ∀ t, LocalizedModule.mk (a t) (1 : Submonoid.powers (principalCechDenom g t)) = principalCechDenom g t ^ k • s t)
    (t : Fin (p + 2) → Fin n) :
    LocalizedModule.mk (principalWeightedCechD g k p a t) (1 : Submonoid.powers (principalCechDenom g t)) =
      principalCechDenom g t ^ k • cechD M g 1 p s t := by
  change LocalizedModule.mkLinearMap (Submonoid.powers (principalCechDenom g t)) M
    (principalWeightedCechD g k p a t) = _
  rw [principalWeightedCechD, map_sum, cechD_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  change (((-1 : R) ^ (j : ℕ) * g (t j) ^ k) •
    LocalizedModule.mk (a (t ∘ j.succAbove)) (1 : Submonoid.powers (principalCechDenom g t))) = _
  rw [← resAway_mk_one (dvd_face g 1 t j), ha (t ∘ j.succAbove), map_smul,
    smul_smul, smul_smul]
  congr 1
  have hpow : principalCechDenom g t ^ k =
      g (t j) ^ k * principalCechDenom g (t ∘ j.succAbove) ^ k :=
    (congrArg (fun x : R ↦ x ^ k) (den_split g t j)).trans (mul_pow _ _ _)
  rw [hpow]
  ac_rfl

private theorem weightedCechD_raise (k l p : ℕ) (a : (Fin (p + 1) → Fin n) → M)
    (t : Fin (p + 2) → Fin n) :
    principalWeightedCechD g (k + l) p (fun s ↦ principalCechDenom g s ^ l • a s) t =
      principalCechDenom g t ^ l • principalWeightedCechD g k p a t := by
  rw [principalWeightedCechD, principalWeightedCechD, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : principalCechDenom g t ^ l =
      g (t j) ^ l * principalCechDenom g (t ∘ j.succAbove) ^ l :=
    (congrArg (fun x : R ↦ x ^ l) (den_split g t j)).trans (mul_pow _ _ _)
  rw [smul_smul, smul_smul, pow_add, hpow]
  congr 1
  ac_rfl

private theorem exists_common_exponent {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    ∃ K, ∀ i, k i ≤ K :=
  ⟨Finset.univ.sup k, fun i ↦ Finset.le_sup (Finset.mem_univ i)⟩

private theorem raise_exponent {N : Type*} [AddCommGroup N] [Module R N]
    (x : R) (k l : ℕ) (h : k ≤ l) (z : N) :
    x ^ (l - k) • x ^ k • z = x ^ l • z := by
  rw [smul_smul, ← pow_add, Nat.sub_add_cancel h]

/-- After clearing and increasing the denominators of a principal Čech
cocycle, its numerators form a weighted cocycle over the original ring. -/
theorem exists_principalWeightedCechCocycle (p : ℕ) (s : CechTerm M g 1 (p + 1))
    (hs : cechD M g 1 (p + 1) s = 0) :
    ∃ (k : ℕ) (a : (Fin (p + 2) → Fin n) → M), 0 < k ∧
      (∀ t, LocalizedModule.mk (a t) (1 : Submonoid.powers (principalCechDenom g t)) = principalCechDenom g t ^ k • s t) ∧
      (∀ t, principalWeightedCechD g k (p + 1) a t = 0) := by
  classical
  choose k a ha using fun t : Fin (p + 2) → Fin n ↦
    IsLocalizedModule.Away.surj
      (LocalizedModule.mkLinearMap (Submonoid.powers (principalCechDenom g t)) M) (principalCechDenom g t) (s t)
  obtain ⟨K, hK⟩ := exists_common_exponent k
  let a₀ (t : Fin (p + 2) → Fin n) := principalCechDenom g t ^ (K - k t) • a t
  have ha₀ (t : Fin (p + 2) → Fin n) :
      LocalizedModule.mk (a₀ t) (1 : Submonoid.powers (principalCechDenom g t)) = principalCechDenom g t ^ K • s t := by
    change LocalizedModule.mkLinearMap (Submonoid.powers (principalCechDenom g t)) M (a₀ t) = _
    dsimp only [a₀]
    rw [map_smul, ← ha t, raise_exponent _ _ _ (hK t)]
  have hz (t : Fin (p + 3) → Fin n) :
      LocalizedModule.mkLinearMap (Submonoid.powers (principalCechDenom g t)) M
        (principalWeightedCechD g K (p + 1) a₀ t) =
      LocalizedModule.mkLinearMap (Submonoid.powers (principalCechDenom g t)) M 0 := by
    rw [map_zero]
    exact (mk_weightedCechD g K (p + 1) a₀ s ha₀ t).trans (by rw [hs, Pi.zero_apply, smul_zero])
  choose l hl using fun t : Fin (p + 3) → Fin n ↦
    IsLocalizedModule.Away.exists_of_eq (principalCechDenom g t) (hz t)
  obtain ⟨L₀, hL₀⟩ := exists_common_exponent l
  let L := L₀ + 1
  have hL (t : Fin (p + 3) → Fin n) : l t ≤ L := (hL₀ t).trans (Nat.le_succ _)
  let b (t : Fin (p + 2) → Fin n) := principalCechDenom g t ^ L • a₀ t
  refine ⟨K + L, b, by dsimp [L]; omega, ?_, ?_⟩
  · intro t
    change LocalizedModule.mkLinearMap (Submonoid.powers (principalCechDenom g t)) M (b t) = _
    dsimp only [b]
    rw [map_smul]
    change principalCechDenom g t ^ L •
      LocalizedModule.mk (a₀ t) (1 : Submonoid.powers (principalCechDenom g t)) = _
    rw [ha₀, smul_smul, ← pow_add, Nat.add_comm L K]
  · intro t
    dsimp only [b]
    rw [weightedCechD_raise, ← raise_exponent (principalCechDenom g t) (l t) L (hL t), hl t,
        smul_zero, smul_zero]

/-- If weighted tuple cocycles split over the coefficient ring for each
positive exponent, the principal Čech complex is exact in this degree. -/
theorem principalCechExact_of_weighted (p : ℕ)
    (h : ∀ k : ℕ, 0 < k → ∀ a : (Fin (p + 2) → Fin n) → M,
      (∀ t, principalWeightedCechD g k (p + 1) a t = 0) →
      ∃ b : (Fin (p + 1) → Fin n) → M, ∀ t, principalWeightedCechD g k p b t = a t)
    (s : CechTerm M g 1 (p + 1)) (hs : cechD M g 1 (p + 1) s = 0) :
    ∃ u : CechTerm M g 1 p, cechD M g 1 p u = s := by
  obtain ⟨k, a, hk, ha, hclosed⟩ := exists_principalWeightedCechCocycle g p s hs
  obtain ⟨b, hb⟩ := h k hk a hclosed
  let u : CechTerm M g 1 p :=
    fun t ↦ LocalizedModule.mk (b t) (Submonoid.pow (principalCechDenom g t) k)
  have hu (t : Fin (p + 1) → Fin n) :
      LocalizedModule.mk (b t) (1 : Submonoid.powers (principalCechDenom g t)) = principalCechDenom g t ^ k • u t := by
    change LocalizedModule.mk (b t) (1 : Submonoid.powers (principalCechDenom g t)) =
      principalCechDenom g t ^ k • LocalizedModule.mk (b t) (Submonoid.pow (principalCechDenom g t) k)
    rw [LocalizedModule.smul'_mk]
    exact (LocalizedModule.mk_cancel (Submonoid.pow (principalCechDenom g t) k) (b t)).symm
  refine ⟨u, funext fun t ↦ smul_pow_injective_of_dvd (dvd_refl (principalCechDenom g t)) k ?_⟩
  rw [← mk_weightedCechD g k p b u hu t, hb, ha]

end QtSelection.Geometry.Cohomology
