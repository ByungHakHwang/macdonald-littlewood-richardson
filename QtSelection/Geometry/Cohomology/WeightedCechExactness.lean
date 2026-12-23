module

public import QtSelection.Geometry.Cohomology.WeightedCechComplex
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Weighted Čech exactness from a regular sequence

The weight ideal annihilates augmented Čech cohomology by the insertion
identity. Quotienting by a regular scalar in that ideal lowers the degree
and the length of the available regular list by one.
-/

@[expose] public section

open scoped Pointwise
open RingTheory.Sequence Stacks.RingTheory.CechAcyclicity

namespace QtSelection.Geometry.Cohomology

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {n : ℕ} (w : Fin n → R)

private theorem weightedCechD_zero_cycle_smul_eq_zero
    (z : (Fin 0 → Fin n) → M) (hz : weightedCechD w 0 z = 0)
    {r : R} (hr : r ∈ Ideal.span (Set.range w)) : r • z = 0 := by
  let L := LinearMap.toSpanSingleton R ((Fin 0 → Fin n) → M) z
  suffices h : (Ideal.span (Set.range w) : Ideal R) ≤ L.ker from h hr
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change w i • z = 0
  funext t
  have hi := congrFun hz (Fin.cons i t)
  have ht : Fin.cons i t ∘ (0 : Fin 1).succAbove = t := by
    funext pos
    exact Fin.elim0 pos
  let u : Fin 1 → Fin n := Fin.cons i t
  change (∑ j : Fin 1, ((-1 : R) ^ (j : ℕ) * w (u j)) • z (u ∘ j.succAbove)) = 0 at hi
  rw [Fin.sum_univ_one] at hi
  change w i • z t = 0
  simpa only [u, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, ht] using hi

private theorem weightedCechD_mul_cycle_has_primitive (p : ℕ)
    (z : (Fin (p + 1) → Fin n) → M) (hz : weightedCechD w (p + 1) z = 0)
    {r : R} (hr : r ∈ Ideal.span (Set.range w)) :
    ∃ b, weightedCechD w p b = r • z := by
  let L := LinearMap.toSpanSingleton R ((Fin (p + 1) → Fin n) → M) z
  let P := weightedCechDLinear (M := M) w p
  suffices h : (Ideal.span (Set.range w) : Ideal R) ≤ P.range.comap L from h hr
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine ⟨fun t ↦ z (Fin.cons i t), funext fun t ↦ ?_⟩
  have hi := congrFun hz (Fin.cons i t)
  rw [weightedCechD_cons] at hi
  exact (sub_eq_zero.mp hi).symm

/-- Exactness in degree zero means zero kernel. In a positive degree the
preceding weighted differential must supply a primitive for every cycle. -/
def WeightedCechExactAt (p : ℕ) : Prop :=
  match p with
  | 0 => ∀ z : (Fin 0 → Fin n) → M, weightedCechD w 0 z = 0 → z = 0
  | p + 1 => ∀ z : (Fin (p + 1) → Fin n) → M, weightedCechD w (p + 1) z = 0 →
      ∃ b, weightedCechD w p b = z

/-- A weakly regular list contained in the weight ideal gives augmented
Čech exactness in every degree shorter than the list. -/
theorem weightedCechExactAt_of_regular (xs : List R) (hmem : ∀ x ∈ xs, x ∈ Ideal.span (Set.range w))
    (hreg : IsWeaklyRegular M xs) (p : ℕ) (hp : p < xs.length) :
    WeightedCechExactAt (M := M) w p := by
  classical
  induction xs generalizing M p with
  | nil => simp at hp
  | cons x xs ih =>
    obtain ⟨hxRegular, hxsRegular⟩ := (isWeaklyRegular_cons_iff M x xs).mp hreg
    have hx := hmem x List.mem_cons_self
    have hxs (y : R) (hy : y ∈ xs) := hmem y (List.mem_cons_of_mem x hy)
    cases p with
    | zero =>
      intro z hz
      have h := weightedCechD_zero_cycle_smul_eq_zero w z hz hx
      funext t
      apply hxRegular
      exact (congrFun h t).trans (smul_zero x).symm
    | succ p =>
      intro z hz
      obtain ⟨a, ha⟩ := weightedCechD_mul_cycle_has_primitive w p z hz hx
      let xm : Submodule R M := x • (⊤ : Submodule R M)
      let π := xm.mkQ
      have hkill (m : M) : π (x • m) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
      have hπ : weightedCechD w p (π ∘ a) = 0 := by
        funext t
        rw [← weightedCechD_map w, congrFun ha t]
        exact hkill (z t)
      have hp' : p < xs.length := by simpa using hp
      have hExact := ih hxs hxsRegular p hp'
      have hlift : ∃ b : (Fin p → Fin n) → M, weightedCechD w p b = weightedCechD w p a ∧
          π ∘ b = 0 := by
        cases p with
        | zero => exact ⟨a, rfl, hExact _ hπ⟩
        | succ q =>
          obtain ⟨c, hc⟩ := hExact _ hπ
          choose d hd using fun t ↦ xm.mkQ_surjective (c t)
          have hd' : π ∘ d = c := funext hd
          let b := a - weightedCechD w q d
          refine ⟨b, ?_, ?_⟩
          · change weightedCechDLinear w (q + 1) (a - weightedCechD w q d) = _
            rw [map_sub]
            change weightedCechD w (q + 1) a -
              weightedCechD w (q + 1) (weightedCechD w q d) = _
            rw [weightedCechD_squared, sub_zero]
          · funext t
            change π (a t - weightedCechD w q d t) = 0
            rw [map_sub, weightedCechD_map, hd', congrFun hc t]
            exact sub_self _
      obtain ⟨b, hb, hzero⟩ := hlift
      have hdiv (t : Fin p → Fin n) : ∃ c : M, x • c = b t := by
        have ht : b t ∈ xm := (Submodule.Quotient.mk_eq_zero xm).mp (congrFun hzero t)
        obtain ⟨c, _, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
        exact ⟨c, hc⟩
      choose c hc using hdiv
      have hbc : x • c = b := funext hc
      refine ⟨c, funext fun t ↦ hxRegular ?_⟩
      change (x • weightedCechD w p c) t = (x • z) t
      rw [← show weightedCechDLinear (M := M) w p (x • c) = x • weightedCechD w p c from
        (weightedCechDLinear (M := M) w p).map_smul x c, hbc]
      exact congrFun (hb.trans ha) t

/-- Clearing denominators transfers weighted exactness for every positive
common power to exactness of the principal Čech complex. -/
theorem principalCechExact_of_regularListPowers (p : ℕ)
    (h : ∀ k : ℕ, 0 < k → ∃ xs : List R, p + 2 < xs.length ∧
      IsWeaklyRegular M xs ∧
      ∀ x ∈ xs, x ∈ Ideal.span (Set.range fun i ↦ w i ^ k))
    (s : CechTerm M w 1 (p + 1)) (hs : cechD M w 1 (p + 1) s = 0) :
    ∃ b : CechTerm M w 1 p, cechD M w 1 p b = s := by
  refine principalCechExact_of_weighted w p (fun k hk a hclosed ↦ ?_) s hs
  obtain ⟨xs, hlen, hreg, hmem⟩ := h k hk
  have hExact :=
    weightedCechExactAt_of_regular (fun i ↦ w i ^ k) xs hmem hreg (p + 2) hlen
  obtain ⟨b, hb⟩ := hExact a (funext hclosed)
  exact ⟨b, congrFun hb⟩

end QtSelection.Geometry.Cohomology
