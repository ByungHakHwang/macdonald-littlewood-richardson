import QtSelection.LR.Horn.Spectra.SchubertCoordinateSubspace
import QtSelection.LR.Horn.Spectra.SchubertFlagPosition

/-!
# Pivot coordinates of a Schubert cell

The largest nonzero coordinate of any vector in a plane occurs at a jump
of the plane's intersection ranks with the head flag. Restriction to
these pivot coordinates is an isomorphism, and its inverse has the
triangular support of a normalized Schubert cell basis.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

/-- The standard increasing coordinate flag. -/
def coordinateHead (n a : ℕ) : Submodule ℂ (Vectors n) :=
  flagCoordinateSubspace (spectralPrefix n a)

theorem monotone_coordinateHead (n : ℕ) : Monotone (coordinateHead n) :=
  fun _ _ h ↦ flagCoordinateSubspace_mono (fun i hi ↦
    (mem_spectralPrefix i).mpr (((mem_spectralPrefix i).mp hi).trans_le h))

theorem finrank_coordinateHead (a : ℕ) (ha : a ≤ n) :
    Module.finrank ℂ (coordinateHead n a) = a := by
  rw [coordinateHead, finrank_flagCoordinateSubspace, card_spectralPrefix ha]

theorem coordinateHead_eq_Iic (j : Fin n) :
    coordinateHead n (j.val+1) = flagCoordinateSubspace (Finset.Iic j) := by
  change flagCoordinateSubspace (spectralPrefix n (j.val+1)) = _
  apply congrArg flagCoordinateSubspace
  ext i
  rw [mem_spectralPrefix, Finset.mem_Iic]
  exact Nat.lt_succ_iff

theorem mem_flagPosition_of_highest_coordinate {W : Submodule ℂ (Vectors n)} {v : Vectors n}
    (hv : v ∈ W) (k : Fin n) (hk : v k ≠ 0) (hAbove : ∀ j > k, v j = 0) :
    k ∈ flagPosition W (coordinateHead n) := by
  apply (mem_flagPosition W (coordinateHead n) k).mpr
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (inf_le_inf_left W ((monotone_coordinateHead n) (Nat.le_succ _))) ?_
  intro hEq
  have hHigh : v ∈ W ⊓ coordinateHead n (k.val+1) := ⟨hv,
    (mem_flagCoordinateSubspace _ _).mpr (fun j hj ↦ hAbove j (by
      rw [mem_spectralPrefix] at hj
      exact Nat.lt_of_succ_le (Nat.le_of_not_gt hj)))⟩
  have hLow := (show v ∈ W ⊓ coordinateHead n k.val from hEq.symm ▸ hHigh).2
  exact hk ((mem_flagCoordinateSubspace _ _).mp hLow k (by simp [mem_spectralPrefix]))

private theorem exists_highest_coordinate_ne_zero {v : Vectors n} (hv : v ≠ 0) :
    ∃ k : Fin n, v k ≠ 0 ∧ ∀ j > k, v j = 0 := by
  classical
  let S := Finset.univ.filter fun k ↦ v k ≠ 0
  have hS : S.Nonempty := by
    by_contra hn
    apply hv
    funext k
    by_contra hk
    exact hn ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k := S.max' hS
  refine ⟨k, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun j hj ↦ ?_⟩
  by_contra hn
  exact hj.not_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hn⟩))

/-- Restrict a vector in a plane to the specified pivot coordinates. -/
def pivotRestriction (W : Submodule ℂ (Vectors n)) (S : Finset (Fin n)) : W →ₗ[ℂ] (S → ℂ) :=
  LinearMap.pi fun i : S ↦ (LinearMap.proj i.val).comp W.subtype

@[simp] theorem pivotRestriction_apply (W : Submodule ℂ (Vectors n)) (S : Finset (Fin n))
    (v : W) (i : S) : pivotRestriction W S v i = v.val i.val := rfl

theorem injective_pivotRestriction_of_flagPosition (W : Submodule ℂ (Vectors n)) (S : Finset (Fin n))
    (hS : flagPosition W (coordinateHead n) = S) : Function.Injective (pivotRestriction W S) := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hne
  have hxne : (x.val : Vectors n) ≠ 0 := fun h ↦ hne (Subtype.ext h)
  obtain ⟨k, hk, hAbove⟩ := exists_highest_coordinate_ne_zero hxne
  have hS' : k ∈ S := hS ▸ mem_flagPosition_of_highest_coordinate x.property k hk hAbove
  exact hk (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hS'⟩)

/-- At the actual head-flag positions, restriction to pivot coordinates
is a linear equivalence. -/
def pivotRestrictionEquiv (W : Submodule ℂ (Vectors n)) (S : Finset (Fin n))
    (hS : flagPosition W (coordinateHead n) = S) : W ≃ₗ[ℂ] (S → ℂ) :=
  LinearEquiv.ofBijective (pivotRestriction W S) <| by
    have hInj := injective_pivotRestriction_of_flagPosition W S hS
    refine ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hInj⟩
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ← hS]
    exact (card_flagPosition W (coordinateHead n) (Module.finrank_fin_fun ℂ)
      (monotone_coordinateHead n) finrank_coordinateHead).symm

/-- The inverse pivot map sends the `i`-th unit vector to a vector
supported at or below its pivot. -/
theorem pivotRestrictionEquiv_symm_single_above_eq_zero (W : Submodule ℂ (Vectors n))
    (S : Finset (Fin n)) (hS : flagPosition W (coordinateHead n) = S)
    (i : S) {j : Fin n} (hj : i.val < j) :
    ((pivotRestrictionEquiv W S hS).symm (Pi.single i (1 : ℂ))).val j = 0 := by
  let e := pivotRestrictionEquiv W S hS
  let x : S → ℂ := Pi.single i 1
  let v := e.symm x
  change v.val j = 0
  by_contra hn
  have hV : (v.val : Vectors n) ≠ 0 := fun h ↦ hn (congrFun h j)
  obtain ⟨k, hk, hAbove⟩ := exists_highest_coordinate_ne_zero hV
  have hjk : j ≤ k := le_of_not_gt fun h ↦ hn (hAbove j h)
  have hkS : k ∈ S := hS ▸ mem_flagPosition_of_highest_coordinate v.property k hk hAbove
  let u : S := ⟨k, hkS⟩
  have hne : u ≠ i := fun h ↦ (hj.trans_le hjk).ne (congrArg Subtype.val h).symm
  have hRead : v.val k = x u := congrFun (e.apply_symm_apply x) u
  exact hk (hRead.trans (Pi.single_eq_of_ne hne _))

end QtSelection.LR.Horn
