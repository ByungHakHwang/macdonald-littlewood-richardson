import QtSelection.Geometry.Character.EulerPoincare
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# Cancellation in differences of finite-dimensional characters

The kernel and cokernel of a nonzero intertwiner give the same character
difference and have smaller total dimension. Thus a virtual character can
be written as a difference of representations admitting only the zero
map in the chosen direction.
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

universe u v

variable {K : Type u} [Field K] {G : Type v} [Group G]

/-- The direct sum of two finite-dimensional representations. -/
def fdRepSum (U V : FDRep K G) : FDRep K G :=
  FDRep.of (Representation.prod U.ρ V.ρ)

@[simp]
theorem fdRepSum_character (U V : FDRep K G) :
    (fdRepSum U V).character = U.character + V.character := by
  funext g
  exact LinearMap.trace_prodMap' (U.ρ g) (V.ρ g)

@[simp]
theorem finrank_fdRepSum (U V : FDRep K G) :
    Module.finrank K (fdRepSum U V) = Module.finrank K U + Module.finrank K V :=
  Module.finrank_prod

/-- A zero-dimensional representation. -/
def fdRepZero (K : Type u) [Field K] (G : Type v) [Group G] : FDRep K G :=
  FDRep.of (Representation.trivial K G (Fin 0 → K))

@[simp]
theorem fdRepZero_character : (fdRepZero K G).character = 0 := by
  funext g
  have : Subsingleton (fdRepZero K G) := inferInstanceAs (Subsingleton (Fin 0 → K))
  have hf : (fdRepZero K G).ρ g = 0 := Subsingleton.elim _ _
  rw [FDRep.character, hf, map_zero]
  rfl

private def fdRepIntertwiner {U V : FDRep K G} (f : U ⟶ V) :
    Representation.IntertwiningMap U.ρ V.ρ :=
  ((forget₂ (FDRep K G) (Rep K G)).map f).hom

private theorem fdRepIntertwiner_ne_zero {U V : FDRep K G} {f : U ⟶ V} (hf : f ≠ 0) :
    (fdRepIntertwiner f).toLinearMap ≠ 0 := by
  intro h
  apply hf
  let F := forget₂ (FDRep K G) (Rep K G)
  apply F.map_injective
  apply Rep.hom_injective
  apply Representation.IntertwiningMap.ext
  rw [Functor.map_zero, Rep.zero_hom, Representation.IntertwiningMap.zero_toLinearMap]
  change (fdRepIntertwiner f).toLinearMap = 0
  exact h

/-- Cancelling the image of a nonzero equivariant map preserves the character
difference and strictly decreases the sum of the dimensions. -/
theorem exists_fdRep_cancel_nonzero {U V : FDRep K G} (f : U ⟶ V) (hf : f ≠ 0) :
    ∃ U' V' : FDRep K G, U'.character - V'.character = U.character - V.character ∧
      Module.finrank K U' + Module.finrank K V' < Module.finrank K U + Module.finrank K V := by
  let d := fdRepIntertwiner f
  let U' := FDRep.of d.ker.toRepresentation
  let V' := FDRep.of d.range.quotient
  let W := FDRep.of d.range.toRepresentation
  have hU (g : G) : U.character g = U'.character g + W.character g :=
    trace_eq_ker_add_range d.toLinearMap (U.ρ g) (V.ρ g) (Representation.IntertwiningMap.isIntertwining U.ρ V.ρ d g)
      (fun _ hx ↦ d.ker.apply_mem_toSubmodule g hx)
      (fun _ hx ↦ d.range.apply_mem_toSubmodule g hx)
  have hV (g : G) : V.character g = W.character g + V'.character g :=
    trace_eq_restrict_add_quotient d.range.toSubmodule (V.ρ g)
      (fun _ hx ↦ d.range.apply_mem_toSubmodule g hx)
  have hdimU : Module.finrank K W + Module.finrank K U' = Module.finrank K U :=
    d.toLinearMap.finrank_range_add_finrank_ker
  have hdimV : Module.finrank K V' + Module.finrank K W = Module.finrank K V :=
    d.range.toSubmodule.finrank_quotient_add_finrank
  have hdimW : 0 < Module.finrank K W := by
    by_contra! hz
    apply fdRepIntertwiner_ne_zero hf
    apply LinearMap.range_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    exact Nat.eq_zero_of_le_zero hz
  refine ⟨U', V', ?_, by omega⟩
  funext g
  change U'.character g - V'.character g = U.character g - V.character g
  rw [hU, hV]
  ring

/-- A virtual character has a difference presentation with no nonzero
intertwiner from the first representation to the second. -/
theorem exists_fdRep_difference_minimal (U V : FDRep K G) :
    ∃ U' V' : FDRep K G, U'.character - V'.character = U.character - V.character ∧
      ∀ f : U' ⟶ V', f = 0 := by
  classical
  let P (n : ℕ) := ∀ U V : FDRep K G,
    Module.finrank K U + Module.finrank K V = n →
    ∃ U' V' : FDRep K G, U'.character - V'.character = U.character - V.character ∧
      ∀ f : U' ⟶ V', f = 0
  have hP (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U V hn
      by_cases h : ∀ f : U ⟶ V, f = 0
      · exact ⟨U, V, rfl, h⟩
      · obtain ⟨f, hf⟩ := not_forall.mp h
        obtain ⟨U', V', hdiff, hdim⟩ := exists_fdRep_cancel_nonzero f hf
        obtain ⟨U'', V'', hdiff', hz⟩ := ih _ (hdim.trans_eq hn) U' V' rfl
        exact ⟨U'', V'', hdiff'.trans hdiff, hz⟩
  exact hP _ U V rfl

private theorem fdRep_character_eq_zero_of_end_finrank_eq_zero (U : FDRep K G)
    (h : Module.finrank K (U ⟶ U) = 0) : U.character = 0 := by
  have : Subsingleton (U ⟶ U) :=
    (Module.finrank_eq_zero_iff_of_free K (U ⟶ U)).mp h
  have hId : (𝟙 U : U ⟶ U) = 0 := Subsingleton.elim _ _
  have hLinearId : (LinearMap.id : U →ₗ[K] U) = 0 :=
    congrArg (fun f : U ⟶ U ↦ (fdRepIntertwiner f).toLinearMap) hId
  have hZero (x : U) : x = 0 := DFunLike.congr_fun hLinearId x
  have : Subsingleton U := ⟨fun x y ↦ (hZero x).trans (hZero y).symm⟩
  funext g
  rw [FDRep.character, show U.ρ g = 0 from Subsingleton.elim _ _, map_zero]
  rfl

variable [Fintype G]

private def characterPairing (φ ψ : G → K) : K :=
  (Nat.card G : K)⁻¹ * ∑ g : G, φ g * ψ g⁻¹

private theorem characterPairing_comm (φ ψ : G → K) :
    characterPairing φ ψ = characterPairing ψ φ := by
  unfold characterPairing
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g ↦ φ g * ψ g⁻¹)]
  simp only [Equiv.inv_apply, inv_inv, mul_comm]

private theorem characterPairing_sub_self (φ ψ : G → K) :
    characterPairing (φ - ψ) (φ - ψ) =
      characterPairing φ φ - characterPairing φ ψ -
        (characterPairing ψ φ - characterPairing ψ ψ) := by
  simp only [characterPairing, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- A virtual character of norm one is the character of a representation
or the negative of such a character. -/
theorem fdRep_difference_eq_or_neg_of_norm_one [CharZero K] (U V : FDRep K G)
    (h : (Nat.card G : K)⁻¹ * ∑ g : G,
      (U.character - V.character) g * (U.character - V.character) g⁻¹ = 1) :
    ∃ W : FDRep K G, U.character - V.character = W.character ∨
      U.character - V.character = -W.character := by
  obtain ⟨U', V', hdiff, hHom⟩ := exists_fdRep_difference_minimal U V
  have : Subsingleton (U' ⟶ V') := ⟨fun f g ↦ (hHom f).trans (hHom g).symm⟩
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos))
  have hUV : characterPairing V'.character U'.character = 0 := by
    rw [characterPairing, FDRep.scalar_product_char_eq_finrank_equivariant,
      Module.finrank_eq_zero_of_subsingleton, Nat.cast_zero]
  have hVU : characterPairing U'.character V'.character = 0 :=
    (characterPairing_comm _ _).trans hUV
  have h' : characterPairing (U'.character - V'.character) (U'.character - V'.character) = 1 := by
    rw [hdiff]
    exact h
  rw [characterPairing_sub_self, hUV, hVU, sub_zero, zero_sub, sub_neg_eq_add,
    characterPairing, FDRep.scalar_product_char_eq_finrank_equivariant,
    characterPairing, FDRep.scalar_product_char_eq_finrank_equivariant] at h'
  have hs : Module.finrank K (U' ⟶ U') + Module.finrank K (V' ⟶ V') = 1 := by
    exact_mod_cast h'
  by_cases hU : Module.finrank K (U' ⟶ U') = 0
  · exact ⟨V', Or.inr (by rw [← hdiff, fdRep_character_eq_zero_of_end_finrank_eq_zero U' hU, zero_sub])⟩
  · have hV : Module.finrank K (V' ⟶ V') = 0 := by omega
    exact ⟨U', Or.inl (by rw [← hdiff, fdRep_character_eq_zero_of_end_finrank_eq_zero V' hV, sub_zero])⟩

private theorem characterPairing_neg_right (φ ψ : G → K) :
    characterPairing φ (-ψ) = -characterPairing φ ψ := by
  simp only [characterPairing, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private theorem fdRep_actual_pairing_eq_zero_of_mono_epi [CharZero K]
    [Invertible (Nat.card G : K)] {T Q V X : FDRep K G} [Projective X]
    (i : T ⟶ Q) (p : V ⟶ Q) [Mono i] [Epi p]
    (hV : characterPairing V.character X.character = 0) :
    characterPairing T.character X.character = 0 := by
  have h := FDRep.scalar_product_char_eq_finrank_equivariant X V
  change characterPairing V.character X.character = (Module.finrank K (X ⟶ V) : K) at h
  have hdim : Module.finrank K (X ⟶ V) = 0 := Nat.cast_eq_zero.mp (h.symm.trans hV)
  have : Subsingleton (X ⟶ V) :=
    (Module.finrank_eq_zero_iff_of_free K (X ⟶ V)).mp hdim
  have hzero (f : X ⟶ T) : f = 0 := by
    apply (cancel_mono i).mp
    have hfzero : Projective.factorThru (f ≫ i) p = 0 := Subsingleton.elim _ _
    simpa [hfzero] using (Projective.factorThru_comp (f ≫ i) p).symm
  have : Subsingleton (X ⟶ T) := ⟨fun f g ↦ (hzero f).trans (hzero g).symm⟩
  rw [characterPairing, FDRep.scalar_product_char_eq_finrank_equivariant,
    Module.finrank_eq_zero_of_subsingleton, Nat.cast_zero]

/-- Vanishing against a signed actual character passes from a representation
to every subrepresentation of a quotient. -/
theorem fdRep_signed_pairing_eq_zero_of_mono_epi [CharZero K]
    {Γ : Type u} [Group Γ] [Fintype Γ] {T Q V X : FDRep K Γ}
    (i : T ⟶ Q) (p : V ⟶ Q) [Mono i] [Epi p]
    {φ : Γ → K} (hφ : φ = X.character ∨ φ = -X.character)
    (hV : (Nat.card Γ : K)⁻¹ * ∑ g : Γ, V.character g * φ g⁻¹ = 0) :
    (Nat.card Γ : K)⁻¹ * ∑ g : Γ, T.character g * φ g⁻¹ = 0 := by
  have hcard : (Nat.card Γ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  let _ : NeZero (Nat.card Γ : K) := ⟨hcard⟩
  let _ : Invertible (Nat.card Γ : K) := invertibleOfNonzero hcard
  change characterPairing V.character φ = 0 at hV
  change characterPairing T.character φ = 0
  rcases hφ with hφ | hφ
  · rw [hφ] at hV ⊢
    exact fdRep_actual_pairing_eq_zero_of_mono_epi i p hV
  · rw [hφ, characterPairing_neg_right] at hV ⊢
    exact neg_eq_zero.mpr (fdRep_actual_pairing_eq_zero_of_mono_epi i p (neg_eq_zero.mp hV))

end QtSelection.Geometry.Character
