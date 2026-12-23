/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file ../LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCetiProject/TauCeti at commit
f6a70c1b68fb4b512b07b51ae3725c4785d8a768,
TauCeti/Combinatorics/Hive/Multiplicity.lean, with the length-filtering lemma from
TauCeti/RingTheory/MvPolynomial/Symmetric/Schur/Basic.lean.
-/

module

public import QtSelection.Upstream.TauCeti.Hive.LittlewoodRichardson
public import QtSelection.Upstream.TauCeti.LittlewoodRichardson

/-!
# Schur multiplication by integer hive counts
-/

public section

open MvPolynomial YoungDiagram

namespace TauCeti.Hive

private theorem sum_nsmul_diagramSchurPoly_eq_sum_colLen_le {n N : ℕ} {R : Type*} [CommSemiring R] (c : n.Partition → ℕ) :
    ∑ ν, c ν • diagramSchurPoly N R (ofPartition ν) =
      ∑ ν : {ν : n.Partition // (ofPartition ν).colLen 0 ≤ N},
        c ν.val • diagramSchurPoly N R (ofPartition ν.val) := by
  rw [← Fintype.sum_subtype_add_sum_subtype fun ν => (ofPartition ν).colLen 0 ≤ N,
    Fintype.sum_eq_zero (fun ν : {ν // ¬(ofPartition ν).colLen 0 ≤ N} => _) fun ν => by
      rw [diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp ν.property), smul_zero],
    add_zero]




/-- **The hive model of the Littlewood–Richardson rule for Schur polynomials**: for polynomial
dominant weights `λ` and `μ` of `GL n` and any commutative semiring `R`, the product `s_λ · s_μ` in
`n` variables expands over all dominant weights `γ` of `GL n` with coefficients
`hiveCount (productBoundary λ μ γ)`. Non-polynomial weights `γ` have hive count zero, and only
finitely many `γ` contribute. -/
theorem schur_mul_eq_finsum_hiveCount {n : ℕ} {R : Type*} [CommSemiring R]
    (lam μ : DominantWeight n) (hl : lam.IsPolynomial) (hm : μ.IsPolynomial) :
    diagramSchurPoly n R lam.shape * diagramSchurPoly n R μ.shape =
      ∑ᶠ γ : DominantWeight n,
        (hiveCount (productBoundary lam μ γ) : R) •
          diagramSchurPoly n R γ.shape := by
  classical
  let Sub := {ν : (lam.shape.card + μ.shape.card).Partition // (ofPartition ν).colLen 0 ≤ n}
  let emb : Sub → DominantWeight n := fun ν => weightOfShape n (ofPartition ν.val)
  have hemb_inj : Function.Injective emb := fun ν₁ ν₂ h => Subtype.ext <|
    YoungDiagram.ofPartition_injective <|
      calc ofPartition ν₁.val = (emb ν₁).shape := (shape_weightOfShape ν₁.property).symm
        _ = (emb ν₂).shape := congrArg DominantWeight.shape h
        _ = ofPartition ν₂.val := shape_weightOfShape ν₂.property
  have hsupp : Function.support
      (fun γ : DominantWeight n =>
        (hiveCount (productBoundary lam μ γ) : R) • diagramSchurPoly n R γ.shape) ⊆
      (Finset.univ.image emb : Finset (DominantWeight n)) := by
    intro γ hγ
    rw [Function.mem_support] at hγ
    have hcnt : hiveCount (productBoundary lam μ γ) ≠ 0 := fun h0 => by
      simp [h0] at hγ
    rw [hiveCount_productBoundary_of_isPolynomial hl hm] at hcnt
    by_cases hpol : γ.IsPolynomial
    · simp only [hpol, ↓reduceIte] at hcnt
      have hne : Nonempty (LRTableau lam.shape γ.shape μ.shape) :=
        not_isEmpty_iff.mp fun _ => hcnt Nat.card_of_isEmpty
      obtain ⟨T⟩ := hne
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨γ.shape.toPartition T.card_eq, by simp⟩, Finset.mem_univ _, ?_⟩)
      simp [emb, weightOfShape_shape hpol]
    · simp [hpol] at hcnt
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun _ _ _ _ h => hemb_inj h,
    diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau,
    sum_nsmul_diagramSchurPoly_eq_sum_colLen_le]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hsh : (emb ν).shape = ofPartition ν.val := shape_weightOfShape ν.property
  have hpol : (emb ν).IsPolynomial := isPolynomial_weightOfShape n (ofPartition ν.val)
  rw [hiveCount_productBoundary_of_isPolynomial hl hm]
  simp only [hpol, ↓reduceIte, hsh, Nat.cast_smul_eq_nsmul]


end TauCeti.Hive
