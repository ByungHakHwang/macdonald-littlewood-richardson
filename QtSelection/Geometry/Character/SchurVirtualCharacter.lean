import QtSelection.Geometry.Character.CompletePermutationCharacter
import QtSelection.Geometry.Character.VirtualCharacterCancellation

/-!
# Schur functions as signed genuine characters

Integral Kostka unitriangularity expresses the Schur class functions as
virtual characters. Their Hall norm is one, so cancellation of common
summands realizes each by a genuine character up to a sign.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Character

open CategoryTheory
open scoped TauCeti.DominanceOrder

variable (K G : Type u) [Field K] [Group G]

/-- An integral difference of two finite-dimensional characters. -/
def IsVirtualCharacter (χ : G → K) : Prop :=
  ∃ U V : FDRep K G, U.character - V.character = χ

private theorem isVirtualCharacter_of_rep (U : FDRep K G) :
    IsVirtualCharacter K G U.character := by
  exact ⟨U, fdRepZero K G, by rw [fdRepZero_character, sub_zero]⟩

private theorem isVirtualCharacter_zero : IsVirtualCharacter K G 0 :=
  ⟨fdRepZero K G, fdRepZero K G, sub_self _⟩

private theorem IsVirtualCharacter.add {χ ψ : G → K}
    (hχ : IsVirtualCharacter K G χ) (hψ : IsVirtualCharacter K G ψ) :
    IsVirtualCharacter K G (χ + ψ) := by
  obtain ⟨U, V, rfl⟩ := hχ
  obtain ⟨U', V', rfl⟩ := hψ
  refine ⟨fdRepSum U U', fdRepSum V V', ?_⟩
  rw [fdRepSum_character, fdRepSum_character]
  abel

private theorem IsVirtualCharacter.neg {χ : G → K}
    (hχ : IsVirtualCharacter K G χ) : IsVirtualCharacter K G (-χ) := by
  obtain ⟨U, V, rfl⟩ := hχ
  exact ⟨V, U, by rw [neg_sub]⟩

private theorem IsVirtualCharacter.sub {χ ψ : G → K}
    (hχ : IsVirtualCharacter K G χ) (hψ : IsVirtualCharacter K G ψ) :
    IsVirtualCharacter K G (χ - ψ) := by
  rw [sub_eq_add_neg]
  exact hχ.add K G (hψ.neg K G)

private theorem IsVirtualCharacter.nsmul {χ : G → K}
    (hχ : IsVirtualCharacter K G χ) (k : ℕ) : IsVirtualCharacter K G (k • χ) := by
  induction k with
  | zero =>
    rw [zero_nsmul]
    exact isVirtualCharacter_zero K G
  | succ k ih =>
    rw [succ_nsmul]
    exact ih.add K G hχ

private theorem isVirtualCharacter_sum {ι : Type*} (S : Finset ι) (χ : ι → G → K)
    (h : ∀ i ∈ S, IsVirtualCharacter K G (χ i)) :
    IsVirtualCharacter K G (∑ i ∈ S, χ i) :=
  Finset.sum_induction χ _ (fun _ _ ha hb ↦ ha.add K G hb) (isVirtualCharacter_zero K G) h

section Schur

variable (α : Type u) [Fintype α] [DecidableEq α] [CharZero K]
variable {N : ℕ}

theorem hallSchurClassFunction_isVirtual (h : Fintype.card α ≤ N) (p : (Fintype.card α).Partition) :
    IsVirtualCharacter K (Equiv.Perm α) (hallSchurClassFunction K α h p) := by
  classical
  let G := Equiv.Perm α
  let d := Fintype.card α
  suffices h' : ∀ q : (d.Partition)ᵒᵈ,
      IsVirtualCharacter K G (hallSchurClassFunction K α h (OrderDual.ofDual q)) from
    h' (OrderDual.toDual p)
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    let a := OrderDual.ofDual q
    let w (r : d.Partition) : G → K :=
      (TauCeti.kostkaNumber r a : K) • hallSchurClassFunction K α h r
    have hs : hallSchurClassFunction K α h a =
        (hallCompleteRepresentation K α a).character - ∑ r ∈ Finset.univ.erase a, w r := by
      have hcomp : (hallCompleteRepresentation K α a).character = ∑ r, w r :=
        hallCompleteRepresentation_character_eq_sum_kostka K α h a
      rw [← Finset.sum_erase_add Finset.univ w (Finset.mem_univ a)] at hcomp
      have ha : w a = hallSchurClassFunction K α h a := by simp [w, TauCeti.kostkaNumber_self]
      rw [hcomp, ha]
      abel
    change IsVirtualCharacter K G (hallSchurClassFunction K α h a)
    rw [hs]
    apply IsVirtualCharacter.sub K G (isVirtualCharacter_of_rep K G _)
    apply isVirtualCharacter_sum K G
    intro r hr
    by_cases hz : TauCeti.kostkaNumber r a = 0
    · simpa [w, hz] using isVirtualCharacter_zero K G
    · have hle := TauCeti.dominates_of_kostkaNumber_ne_zero hz
      have hlt : a < r := lt_of_le_of_ne hle (Finset.ne_of_mem_erase hr).symm
      have hvirt := ih (OrderDual.toDual r) hlt
      change IsVirtualCharacter K G ((TauCeti.kostkaNumber r a : K) • hallSchurClassFunction K α h r)
      rw [Nat.cast_smul_eq_nsmul K]
      exact hvirt.nsmul K G _

/-- Every Schur class function is a genuine character up to sign. -/
theorem hallSchurClassFunction_eq_or_neg (h : Fintype.card α ≤ N) (p : (Fintype.card α).Partition) :
    ∃ W : FDRep K (Equiv.Perm α), hallSchurClassFunction K α h p = W.character ∨
      hallSchurClassFunction K α h p = -W.character := by
  obtain ⟨U, V, hχ⟩ := hallSchurClassFunction_isVirtual K α h p
  have hn := hallSchurClassFunction_pairing K α h p p
  rw [← hχ, ite_eq_left rfl] at hn
  simpa only [hχ] using fdRep_difference_eq_or_neg_of_norm_one U V hn

/-- Vanishing of any Schur coordinate passes to a subrepresentation of
a quotient. Since Schur functions are signed characters, this is the
vanishing of an equivariant Hom space. -/
theorem hallFrobeniusVector_schurCoordinate_eq_zero_of_mono_epi (h : Fintype.card α ≤ N)
    {T Q V : FDRep K (Equiv.Perm α)} (i : T ⟶ Q) (e : V ⟶ Q) [Mono i] [Epi e]
    (p : (Fintype.card α).Partition)
    (hV : (hallSchurBasis K α h).repr (hallFrobeniusVector K α h V.ρ) p = 0) :
    (hallSchurBasis K α h).repr (hallFrobeniusVector K α h T.ρ) p = 0 := by
  rw [← hallClassFunction_pairing_schur, hallClassFunction_hallFrobeniusVector] at hV ⊢
  obtain ⟨W, hW⟩ := hallSchurClassFunction_eq_or_neg K α h p
  exact fdRep_signed_pairing_eq_zero_of_mono_epi i e hW hV

theorem hallFrobeniusVector_mem_schurSpan_of_mono_epi (h : Fintype.card α ≤ N)
    {T Q V : FDRep K (Equiv.Perm α)} (i : T ⟶ Q) (e : V ⟶ Q) [Mono i] [Epi e]
    (S : Set (Fintype.card α).Partition)
    (hV : hallFrobeniusVector K α h V.ρ ∈ Submodule.span K ((hallSchurBasis K α h) '' S)) :
    hallFrobeniusVector K α h T.ρ ∈ Submodule.span K ((hallSchurBasis K α h) '' S) := by
  apply (hallSchurBasis K α h).mem_span_image.mpr
  intro p hp
  by_contra hpS
  have hV0 : (hallSchurBasis K α h).repr (hallFrobeniusVector K α h V.ρ) p = 0 := by
    by_contra hVne
    exact hpS ((hallSchurBasis K α h).mem_span_image.mp hV (Finsupp.mem_support_iff.mpr hVne))
  exact (Finsupp.mem_support_iff.mp hp)
    (hallFrobeniusVector_schurCoordinate_eq_zero_of_mono_epi K α h i e p hV0)

end Schur

end QtSelection.Geometry.Character
