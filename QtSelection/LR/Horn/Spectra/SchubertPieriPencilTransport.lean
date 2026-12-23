import QtSelection.LR.Horn.Spectra.SchubertPieriCoordinateSpecialization
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Moving an ordinary member of the Pieri pencil to its coordinate hyperplane

A tail-preserving shear sends the moving special subspace to the
coordinate hyperplane obtained by deleting its last active pivot.
The same change of coordinates preserves every flag tail.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℂ

private def pieriRowShear (q : Fin n) (f : V n →ₗ[ℂ] ℂ) (hZero : f (Pi.single q 1) = 0) :
    V n ≃ₗ[ℂ] V n :=
  LinearEquiv.transvection hZero

private theorem pieriRowShear_mem_tail (q : Fin n) (f : V n →ₗ[ℂ] ℂ)
    (hZero : f (Pi.single q 1) = 0)
    (hTail : ∀ x ∈ pieriTail ℂ n (q.val+1), f x = 0) (a : ℕ) (x : V n) :
    pieriRowShear q f hZero x ∈ pieriTail ℂ n a ↔ x ∈ pieriTail ℂ n a := by
  have hIn (y : V n) (hy : y ∈ pieriTail ℂ n a) :
      f y • Pi.single q 1 ∈ pieriTail ℂ n a := by
    by_cases haq : a ≤ q.val
    · apply Submodule.smul_mem
      apply (mem_pieriTail ℂ).mpr
      intro i hi
      apply Pi.single_eq_of_ne
      intro h
      subst i
      exact (Nat.not_lt_of_ge haq) hi
    · have h := hTail y (pieriTail_antitone ℂ n (show q.val+1 ≤ a by omega) hy)
      rw [h,zero_smul]
      exact Submodule.zero_mem _
  constructor
  · intro hx
    have h := Submodule.sub_mem _ hx (hIn _ hx)
    change (x + f x • Pi.single q 1) - f (x + f x • Pi.single q 1) • Pi.single q 1 ∈ _ at h
    simpa only [map_add,map_smul,hZero,smul_zero,add_zero,add_sub_cancel_right] using h
  · intro hx
    exact Submodule.add_mem _ hx (hIn _ hx)

private theorem pieriRowShear_mem_support (q : Fin n) (f : V n →ₗ[ℂ] ℂ)
    (hZero : f (Pi.single q 1) = 0) (S : Finset (Fin n)) (hq : q ∈ S) (x : V n) :
    pieriRowShear q f hZero x ∈ flagCoordinateSubspace S ↔ x ∈ flagCoordinateSubspace S := by
  rw [mem_flagCoordinateSubspace,mem_flagCoordinateSubspace]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  have hne : i ≠ q := fun h ↦ hi (h.symm ▸ hq)
  change x i + f x * (Pi.single q 1 : V n) i = 0 ↔ x i = 0
  simp only [Pi.single_eq_of_ne hne,mul_zero,add_zero]

private def ambientPieriCovector (S : Finset (Fin n)) (l : ℕ) (t : ℂ) : V n →ₗ[ℂ] ℂ :=
  ∑ i : Fin S.card, (if i.val < l then t^i.val else 0) • LinearMap.proj (position S i)

private theorem ambientPieriCovector_apply (S : Finset (Fin n)) (l : ℕ) (t : ℂ) (x : V n) :
    ambientPieriCovector S l t x = ∑ i : Fin S.card, (if i.val < l then t^i.val else 0) * x (position S i) := by
  rw [ambientPieriCovector,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < l <;> simp [h]

private theorem mem_coordinatePieriSection_zeroCut (S : Finset (Fin n)) (l : ℕ) (t : ℂ) (x : V n) :
    x ∈ coordinatePieriSection S 0 l t ↔ x ∈ flagCoordinateSubspace S ∧ ambientPieriCovector S l t x = 0 := by
  have hEq (v : flagCoordinateSubspace S) :
      pieriPencilCovector ℂ 0 l t 1 (pieriCoordinateFrame S v) = ambientPieriCovector S l t v.val := by
    simp only [pieriPencilCovector_apply, ambientPieriCovector_apply, pieriCoordinateFrame_apply,
      Nat.zero_le,true_and,Nat.sub_zero,one_pow,mul_one]
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hCov := hv.2
    change pieriPencilCovector ℂ 0 l t 1 (pieriCoordinateFrame S v) = 0 at hCov
    rw [hEq] at hCov
    exact ⟨v.property,hCov⟩
  · rintro ⟨hS,hC⟩
    refine ⟨⟨x,hS⟩,⟨?_,?_⟩,rfl⟩
    · exact (mem_pieriTail ℂ).mpr fun _ h ↦ (Nat.not_lt_zero _ h).elim
    · change pieriPencilCovector ℂ 0 l t 1 (pieriCoordinateFrame S ⟨x,hS⟩) = 0
      exact (hEq ⟨x,hS⟩).trans hC

private theorem coordinateSupport_erase_iff (S : Finset (Fin n)) (q : Fin n) (x : V n) :
    x ∈ flagCoordinateSubspace (S.erase q) ↔ x ∈ flagCoordinateSubspace S ∧ x q = 0 := by
  simp only [mem_flagCoordinateSubspace]
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (fun he ↦ hi (Finset.mem_of_mem_erase he)),
      h q (by simp)⟩
  · rintro ⟨h,hq0⟩ i hi
    by_cases hiq : i = q
    · exact hiq ▸ hq0
    · exact h i (fun hS ↦ hi (Finset.mem_erase.mpr ⟨hiq,hS⟩))

/-- A nonzero affine pencil parameter gives all relative sections of the
corresponding coordinate hyperplane by the same tail-preserving
linear change of coordinates. -/
theorem exists_pieriPencil_tailPreserving_transport (S : Finset (Fin n)) (j : Fin S.card)
    {t : ℂ} (ht : t ≠ 0) :
    ∃ e : V n ≃ₗ[ℂ] V n,
      (∀ a x, e x ∈ pieriTail ℂ n a ↔ x ∈ pieriTail ℂ n a) ∧
      ∀ a x,
        x ∈ coordinatePieriSection S (pieriCoordinateCut S a) (j.val+1) t ↔
        e x ∈ flagCoordinateSubspace (S.erase (position S j)) ⊓ pieriTail ℂ n a := by
  let q := position S j
  let φ := ambientPieriCovector S (j.val+1) t
  let c := (t^j.val)⁻¹
  let f := c • φ - LinearMap.proj q
  have hPower : t^j.val ≠ 0 := pow_ne_zero _ ht
  have hEval : φ (Pi.single q 1) = t^j.val := by
    change ambientPieriCovector S (j.val+1) t (Pi.single q 1) = _
    rw [ambientPieriCovector_apply,Finset.sum_eq_single j]
    · simp [q]
    · intro k _ hk
      have hne : position S k ≠ q := (position S).injective.ne hk
      rw [Pi.single_eq_of_ne hne,mul_zero]
    · simp
  have hZero : f (Pi.single q 1) = 0 := by
    change c * φ (Pi.single q 1) - (Pi.single q 1 : V n) q = 0
    rw [hEval,Pi.single_eq_same,show c = (t^j.val)⁻¹ from rfl,inv_mul_cancel₀ hPower,sub_self]
  have hTail (x : V n) (hx : x ∈ pieriTail ℂ n (q.val+1)) : f x = 0 := by
    have hxq := (mem_pieriTail ℂ).mp hx q (Nat.lt_succ_self _)
    have hxφ : φ x = 0 := by
      change ambientPieriCovector S (j.val+1) t x = 0
      rw [ambientPieriCovector_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i.val < j.val+1
      · have hle : i ≤ j := Nat.lt_succ_iff.mp hi
        have hPos : (position S i).val ≤ q.val := (position S).monotone hle
        rw [ite_eq_left hi,(mem_pieriTail ℂ).mp hx (position S i) (Nat.lt_succ_of_le hPos),mul_zero]
      · rw [ite_eq_right hi,zero_mul]
    change c * φ x - x q = 0
    rw [hxφ,hxq,mul_zero,sub_zero]
  let e := pieriRowShear q f hZero
  have hTailEquiv := pieriRowShear_mem_tail q f hZero hTail
  have hSuppEquiv := pieriRowShear_mem_support q f hZero S (position_mem _ _)
  have hCoordinate (x : V n) : e x q = c * φ x := by
    change x q + (c * φ x - x q) * (Pi.single q 1 : V n) q = _
    rw [Pi.single_eq_same,mul_one]
    ring
  refine ⟨e,hTailEquiv,fun a x ↦ ?_⟩
  rw [coordinatePieriSection_eq_inf_of_ne_zero S a _ ht]
  change (x ∈ pieriTail ℂ n a ∧ x ∈ coordinatePieriSection S 0 (j.val+1) t) ↔
    e x ∈ flagCoordinateSubspace (S.erase q) ∧ e x ∈ pieriTail ℂ n a
  rw [mem_coordinatePieriSection_zeroCut,coordinateSupport_erase_iff S q,
    hTailEquiv,hSuppEquiv,hCoordinate,mul_eq_zero]
  constructor
  · rintro ⟨hT,hS,hZero⟩
    exact ⟨⟨hS,Or.inr hZero⟩,hT⟩
  · rintro ⟨⟨hS,hOr⟩,hT⟩
    exact ⟨hT,hS,hOr.resolve_left (inv_ne_zero hPower)⟩

end QtSelection.LR.Horn
