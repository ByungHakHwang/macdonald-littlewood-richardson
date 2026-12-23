import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# The hyperplane pencil in the geometric Pieri deformation

The pencil from Sottile's *Pieri's formula via explicit rational equivalence*
is expressed in dual coordinates. Its intersection with a coordinate tail
has a normalized equation that specializes to the next tail at zero. The
homogeneous coordinates `(u, v)` give the affine parameter at `v = 1` and
the distinguished hyperplane at `(1, 0)`.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable (K : Type*) [Field K] {n : ℕ}

/-- The coordinate tail obtained by deleting the first `i` coordinates. -/
def pieriTail (n i : ℕ) : Submodule K (Fin n → K) :=
  Submodule.pi {j : Fin n | j.val < i} (fun _ ↦ ⊥)

@[simp] theorem mem_pieriTail {i : ℕ} {x : Fin n → K} :
    x ∈ pieriTail K n i ↔ ∀ j : Fin n, j.val < i → x j = 0 := by
  simp [pieriTail, Submodule.mem_pi]

/-- A tail decreases as more coordinates are deleted. -/
theorem pieriTail_antitone (n : ℕ) : Antitone (pieriTail K n) := by
  intro i l hil x hx
  exact (mem_pieriTail K).mpr fun j hj ↦ (mem_pieriTail K).mp hx j (hj.trans_le hil)

/-- The normalized pencil covector on the `i`-th tail. Before dividing by
the common factor `u^i`, this is the restriction from the full space. -/
def pieriPencilCovector (i l : ℕ) (u v : K) : (Fin n → K) →ₗ[K] K :=
  ∑ j : Fin n, (if i ≤ j.val ∧ j.val < l then u^(j.val-i) * v^(l-1-j.val) else 0) •
    LinearMap.proj j

theorem pieriPencilCovector_apply (i l : ℕ) (u v : K) (x : Fin n → K) :
    pieriPencilCovector K i l u v x =
      ∑ j : Fin n, (if i ≤ j.val ∧ j.val < l then u^(j.val-i) * v^(l-1-j.val) else 0) * x j := by
  rw [pieriPencilCovector, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≤ j.val ∧ j.val < l <;> simp [h]

theorem pieriPencilCovector_single (i l : ℕ) (u v : K) (j : Fin n) :
    pieriPencilCovector K i l u v (Pi.single j 1) =
      if i ≤ j.val ∧ j.val < l then u^(j.val-i) * v^(l-1-j.val) else 0 := by
  classical
  rw [pieriPencilCovector_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The pencil section in the `i`-th tail, with its normalized equation
also defined at the special parameter. -/
def pieriPencilSection (n i l : ℕ) (u v : K) : Submodule K (Fin n → K) :=
  pieriTail K n i ⊓ LinearMap.ker (pieriPencilCovector K i l u v)

private theorem pow_mul_pieriPencilCovector_eq {i l : ℕ} (u v : K)
    {x : Fin n → K} (hx : x ∈ pieriTail K n i) :
    u^i * pieriPencilCovector K i l u v x = pieriPencilCovector K 0 l u v x := by
  rw [pieriPencilCovector_apply, pieriPencilCovector_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hl : j.val < l
  · by_cases hi : i ≤ j.val
    · rw [ite_eq_left ⟨hi, hl⟩, ite_eq_left ⟨Nat.zero_le _, hl⟩, Nat.sub_zero]
      calc
        _ = u^(i+(j.val-i)) * v^(l-1-j.val) * x j := by rw [pow_add]; ring
        _ = _ := by rw [Nat.add_sub_of_le hi]
    · rw [(mem_pieriTail K).mp hx j (Nat.lt_of_not_ge hi), mul_zero, mul_zero, mul_zero]
  · simp [hl]

/-- For nonzero first parameter the normalized section is exactly the
intersection with the original hyperplane. -/
theorem pieriPencilSection_eq_inf_of_ne_zero (i l : ℕ) {u : K} (v : K) (hu : u ≠ 0) :
    pieriPencilSection K n i l u v = pieriTail K n i ⊓ pieriPencilSection K n 0 l u v := by
  ext x
  change (x ∈ pieriTail K n i ∧ pieriPencilCovector K i l u v x = 0) ↔
    (x ∈ pieriTail K n i ∧ x ∈ pieriTail K n 0 ∧ pieriPencilCovector K 0 l u v x = 0)
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, (mem_pieriTail K).mpr fun j hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
    rw [← pow_mul_pieriPencilCovector_eq K u v hx, h, mul_zero]
  · rintro ⟨hx, _, h⟩
    have hm := (pow_mul_pieriPencilCovector_eq K u v hx).trans h
    exact ⟨hx, (mul_eq_zero.mp hm).resolve_left (pow_ne_zero i hu)⟩

private theorem pieriPencilCovector_zero_one {i l : ℕ} (hi : i < l) (hl : l ≤ n)
    (x : Fin n → K) : pieriPencilCovector K i l 0 1 x = x ⟨i, hi.trans_le hl⟩ := by
  let j : Fin n := ⟨i, hi.trans_le hl⟩
  rw [pieriPencilCovector_apply, Finset.sum_eq_single j]
  · simp [j, hi]
  · intro k _ hk
    by_cases h : i ≤ k.val ∧ k.val < l
    · have hne : k.val-i ≠ 0 := by
        have hn : k.val ≠ i := fun he ↦ hk (Fin.ext he)
        omega
      simp [h, hne]
    · simp [h]
  · simp

/-- At the special parameter the normalized equation on the `i`-th tail
deletes exactly one further coordinate. -/
theorem pieriPencilSection_zero_one {i l : ℕ} (hi : i < l) (hl : l ≤ n) :
    pieriPencilSection K n i l 0 1 = pieriTail K n (i+1) := by
  ext x
  change (x ∈ pieriTail K n i ∧ pieriPencilCovector K i l 0 1 x = 0) ↔ _
  rw [pieriPencilCovector_zero_one K hi hl]
  constructor
  · rintro ⟨hx, hZero⟩
    refine (mem_pieriTail K).mpr fun j hj ↦ ?_
    by_cases hji : j.val < i
    · exact (mem_pieriTail K).mp hx j hji
    · have he : j = ⟨i, hi.trans_le hl⟩ := by
        apply Fin.ext
        change j.val = i
        omega
      rwa [he]
  · intro hx
    exact ⟨pieriTail_antitone K n (Nat.le_succ i) hx,
      (mem_pieriTail K).mp hx ⟨i, hi.trans_le hl⟩ (Nat.lt_succ_self i)⟩

end QtSelection.LR.Horn
