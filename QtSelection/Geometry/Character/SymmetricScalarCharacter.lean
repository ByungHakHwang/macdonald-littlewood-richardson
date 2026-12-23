import QtSelection.Geometry.Character.SignAverage

/-!
# One-dimensional characters of the symmetric group

Transpositions are conjugate, square to the identity, and generate the full
symmetric group. Thus any scalar character is trivial or the sign character.
-/

namespace QtSelection.Geometry.Character

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem symmetricScalarCharacter_ext_swap (χ ψ : Equiv.Perm ι →* Kˣ)
    (h : ∀ x y : ι, x ≠ y → χ (Equiv.swap x y) = ψ (Equiv.swap x y)) : χ = ψ := by
  apply MonoidHom.ext
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ x y hxy ih => rw [map_mul, map_mul, h x y hxy, ih]

/-- A field-valued multiplicative character of a finite symmetric group is trivial or sign. -/
theorem symmetricScalarCharacter_eq_one_or_sign (χ : Equiv.Perm ι →* Kˣ) :
    χ = 1 ∨ χ = permutationSign (k := K) (MonoidHom.id (Equiv.Perm ι)) := by
  classical
  by_cases h : ∃ x y : ι, x ≠ y
  · obtain ⟨x, y, hxy⟩ := h
    have hconj (u v : ι) (huv : u ≠ v) : χ (Equiv.swap u v) = χ (Equiv.swap x y) :=
      isConj_iff_eq.mp (χ.map_isConj (Equiv.Perm.isConj_swap huv hxy))
    have hsquare : (χ (Equiv.swap x y) : K) ^ 2 = 1 := by
      have hunit : χ (Equiv.swap x y) * χ (Equiv.swap x y) = 1 := by
        rw [← map_mul, Equiv.swap_mul_self, map_one]
      simpa only [pow_two, Units.val_mul, Units.val_one] using
        congrArg (fun a : Kˣ => (a : K)) hunit
    rcases sq_eq_one_iff.mp hsquare with htrivial | hsign
    · left
      refine symmetricScalarCharacter_ext_swap χ 1 fun u v huv => ?_
      rw [hconj u v huv]
      apply Units.ext
      exact htrivial
    · right
      refine symmetricScalarCharacter_ext_swap χ _ fun u v huv => ?_
      rw [hconj u v huv]
      apply Units.ext
      simpa [permutationSign, Equiv.Perm.sign_swap huv] using hsign
  · left
    apply symmetricScalarCharacter_ext_swap χ 1
    intro x y hxy
    exact (h ⟨x, y, hxy⟩).elim

end QtSelection.Geometry.Character
