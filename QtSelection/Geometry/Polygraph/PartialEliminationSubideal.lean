module

public import QtSelection.Geometry.Polygraph.PartialEliminationBasis
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Compatibility of lifted partial elimination bases with extended ideals

The global partial elimination equalities for an extended ideal ensure that
the lifted basis simultaneously gives a basis of that ideal and of its quotient.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Polygraph

open Module Polynomial

private theorem ker_eq_span_of_independent_complement {K M N ι : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (b : Basis ι K M) (f : M →ₗ[K] N) (s : Set ι)
    (hzero : ∀ i ∈ s, f (b i) = 0)
    (hlin : LinearIndependent K (fun i : {i // i ∉ s} => f (b i.1))) :
    f.ker = Submodule.span K (b '' s) := by
  let P := Submodule.span K (b '' s)
  have hP : P ≤ f.ker := Submodule.span_le.mpr (by
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr (hzero i hi))
  let g := P.liftQ f hP
  let c := basisQuotientSpanComplement b P s rfl
  have hg : Function.Injective g := by
    apply LinearMap.injective_of_linearIndependent c.span_eq
    have heq : g ∘ c = fun i : {i // i ∉ s} => f (b i.1) := by
      funext i
      rw [Function.comp_apply, show c i = P.mkQ (b i.1) from
        basisQuotientSpanComplement_apply b P s rfl i]
      rfl
    exact heq.symm ▸ hlin
  refine le_antisymm (fun x hx => ?_) hP
  apply (Submodule.Quotient.mk_eq_zero P).mp
  apply hg
  rw [map_zero]
  exact LinearMap.mem_ker.mp hx

private def cutoffComplementEquiv {ι : Type*} (cutoff : ι → ℕ) (a : Set ι)
    [DecidablePred (· ∈ a)] :
    {j : Σ i : ι, Fin (cutoff i) // j.1 ∉ a} ≃ Σ i : ι, Fin (if i ∈ a then 0 else cutoff i) where
  toFun j := ⟨j.1.1, j.1.2.cast (ite_eq_right j.2).symm⟩
  invFun j := by
    have h : j.1 ∉ a := by
      intro hi
      simpa only [ite_eq_left hi, Nat.not_lt_zero] using j.2.isLt
    exact ⟨⟨j.1, j.2.cast (ite_eq_right h)⟩, h⟩
  left_inv j := Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
  right_inv j := Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

variable {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- The subset of the lifted common basis whose scalar factors lie in `I`
spans the extension of `I` to the polynomial quotient. -/
theorem partialEliminationBasis_span_extendedIdeal (b : Basis ι K R) (cutoff : ι → ℕ)
    (J : Ideal (Polynomial R))
    (hJ : ∀ d, (partialEliminationIdeal J (d + 1)).restrictScalars K =
      Submodule.span K (b '' {i | cutoff i ≤ d}))
    (I : Ideal R) (a : Set ι) (hI : I.restrictScalars K = Submodule.span K (b '' a))
    (hSub : ∀ d, partialEliminationIdeal (J ⊔ I.map Polynomial.C) (d + 1) =
      I ⊔ partialEliminationIdeal J (d + 1)) :
    (I.map (algebraMap R (Polynomial R ⧸ J))).restrictScalars K =
      Submodule.span K (partialEliminationBasis b cutoff J hJ '' {j | j.1 ∈ a}) := by
  classical
  let L := J ⊔ I.map Polynomial.C
  let cA (i : ι) := if i ∈ a then 0 else cutoff i
  have hL (d : ℕ) : (partialEliminationIdeal L (d + 1)).restrictScalars K =
      Submodule.span K (b '' {i | cA i ≤ d}) := by
    have hSet : a ∪ {i | cutoff i ≤ d} = {i | cA i ≤ d} := by
      ext i
      change (i ∈ a ∨ cutoff i ≤ d) ↔ cA i ≤ d
      by_cases hi : i ∈ a <;> simp [cA, hi]
    change (partialEliminationIdeal (J ⊔ I.map Polynomial.C) (d + 1)).restrictScalars K = _
    rw [hSub, Submodule.restrictScalars_sup, hI, hJ, ← Submodule.span_union, ← Set.image_union, hSet]
  let B := partialEliminationBasis b cutoff J hJ
  let D := partialEliminationBasis b cA L hL
  let f := Ideal.Quotient.factorₐ K (show J ≤ L from le_sup_left)
  let s : Set (Σ i : ι, Fin (cutoff i)) := {j | j.1 ∈ a}
  have hzero (j : Σ i : ι, Fin (cutoff i)) (hj : j ∈ s) : f (B j) = 0 := by
    have hb : b j.1 ∈ I := by
      change b j.1 ∈ I.restrictScalars K
      rw [hI]
      exact Submodule.subset_span ⟨j.1, hj, rfl⟩
    have hc : Polynomial.C (b j.1) ∈ L :=
      (show I.map Polynomial.C ≤ L from le_sup_right) (Ideal.mem_map_of_mem Polynomial.C hb)
    rw [show B j = Ideal.Quotient.mk J (monomial j.2 (b j.1)) from
      partialEliminationBasis_apply b cutoff J hJ j]
    change Ideal.Quotient.mk L (monomial j.2 (b j.1)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← C_mul_X_pow_eq_monomial]
    exact L.mul_mem_right _ hc
  let e : {j : Σ i : ι, Fin (cutoff i) // j ∉ s} ≃ Σ i : ι, Fin (cA i) :=
    cutoffComplementEquiv cutoff a
  have hmap : (fun j : {j // j ∉ s} => f (B j.1)) = D ∘ e := by
    funext j
    rw [Function.comp_apply, show B j.1 = Ideal.Quotient.mk J (monomial j.1.2 (b j.1.1)) from
      partialEliminationBasis_apply b cutoff J hJ j.1,
      show D (e j) = Ideal.Quotient.mk L (monomial (e j).2 (b (e j).1)) from
        partialEliminationBasis_apply b cA L hL (e j)]
    rfl
  have hker : f.toLinearMap.ker = Submodule.span K (B '' s) :=
    ker_eq_span_of_independent_complement B f.toLinearMap s hzero
      (hmap.symm ▸ D.linearIndependent.comp e e.injective)
  change _ = Submodule.span K (B '' s)
  rw [← hker]
  change (I.map (algebraMap R (Polynomial R ⧸ J))).restrictScalars K =
    (RingHom.ker (Ideal.Quotient.factor (show J ≤ L from le_sup_left))).restrictScalars K
  rw [Ideal.Quotient.factor_ker (show J ≤ L from le_sup_left)]
  dsimp only [L]
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_map]
  rfl

end QtSelection.Geometry.Polygraph
