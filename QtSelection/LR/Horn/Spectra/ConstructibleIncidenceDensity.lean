import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Topology
import QtSelection.LR.Horn.Spectra.PolynomialNonvanishing

/-!
# From constructible sets to generic complex incidences

A constructible condition on an affine space is constant on a principal
open defined by a nonzero polynomial. Its complex points are therefore
dense if they include a nonempty ordinary open set.
-/

noncomputable section

open Topology
open scoped Topology

namespace QtSelection.LR.Horn

variable {ι : Type*}

local notation "evalPoint" => MvPolynomial.pointToPoint (k := ℂ) (K := ℂ) (σ := ι)

private theorem mem_evalPoint (x : ι → ℂ) (f : MvPolynomial ι ℂ) :
    f ∈ (evalPoint x).asIdeal ↔ MvPolynomial.eval x f = 0 := by
  change f ∈ MvPolynomial.vanishingIdeal ℂ {x} ↔ _
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval]

private theorem exists_const_nonvanishingLocus_of_isOpen
    (U : Set (PrimeSpectrum (MvPolynomial ι ℂ))) (hU : IsOpen U) :
    ∃ f : MvPolynomial ι ℂ, f ≠ 0 ∧
      ((∀ x : ι → ℂ, MvPolynomial.eval x f ≠ 0 → evalPoint x ∈ U) ∨
       (∀ x : ι → ℂ, MvPolynomial.eval x f ≠ 0 → evalPoint x ∉ U)) := by
  by_cases h : U.Nonempty
  · obtain ⟨z, hz⟩ := h
    obtain ⟨S, hEq⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Uᶜ).mp hU.isClosed_compl
    have hNot : ¬ S ⊆ z.asIdeal := by
      intro hSub
      apply (show z ∉ Uᶜ from fun hMem ↦ hMem hz)
      rw [hEq, PrimeSpectrum.mem_zeroLocus]
      exact hSub
    obtain ⟨f, hfS, hfZ⟩ := Set.not_subset.mp hNot
    refine ⟨f, fun hf ↦ hfZ (hf ▸ z.asIdeal.zero_mem), Or.inl ?_⟩
    intro x hNonzero
    by_contra hX
    have hXcomp : evalPoint x ∈ Uᶜ := hX
    rw [hEq, PrimeSpectrum.mem_zeroLocus] at hXcomp
    exact hNonzero ((mem_evalPoint x f).mp (hXcomp hfS))
  · exact ⟨1, one_ne_zero, Or.inr fun x _ hx ↦ h ⟨evalPoint x, hx⟩⟩

/-- Every constructible condition is constant on the complex points of
some principal open given by a nonzero polynomial. -/
theorem exists_const_nonvanishingLocus_of_isConstructible
    {U : Set (PrimeSpectrum (MvPolynomial ι ℂ))} (hU : IsConstructible U) :
    ∃ f : MvPolynomial ι ℂ, f ≠ 0 ∧
      ((∀ x : ι → ℂ, MvPolynomial.eval x f ≠ 0 → evalPoint x ∈ U) ∨
       (∀ x : ι → ℂ, MvPolynomial.eval x f ≠ 0 → evalPoint x ∉ U)) := by
  induction hU using IsConstructible.empty_union_induction with
  | open_retrocompact U hOpen _ =>
      exact exists_const_nonvanishingLocus_of_isOpen U hOpen
  | union U _ V _ hIU hIV =>
      obtain ⟨f, hf, hfCond⟩ := hIU
      obtain ⟨g, hg, hgCond⟩ := hIV
      refine ⟨f * g, mul_ne_zero hf hg, ?_⟩
      have hProd (x : ι → ℂ) (hx : MvPolynomial.eval x (f * g) ≠ 0) :
          MvPolynomial.eval x f ≠ 0 ∧ MvPolynomial.eval x g ≠ 0 := by
        rw [map_mul] at hx
        exact mul_ne_zero_iff.mp hx
      rcases hfCond with hfIn | hfOut
      · exact Or.inl fun x hx ↦ Or.inl (hfIn x (hProd x hx).1)
      rcases hgCond with hgIn | hgOut
      · exact Or.inl fun x hx ↦ Or.inr (hgIn x (hProd x hx).2)
      · exact Or.inr fun x hx hMem ↦ hMem.elim (hfOut x (hProd x hx).1) (hgOut x (hProd x hx).2)
  | compl U _ hIU =>
      obtain ⟨f, hf, hfCond⟩ := hIU
      refine ⟨f, hf, ?_⟩
      rcases hfCond with hfIn | hfOut
      · exact Or.inr fun x hx hMem ↦ hMem (hfIn x hx)
      · exact Or.inl hfOut

/-- The complex points of a constructible condition are dense if they
contain a nonempty open set in the ordinary complex topology. -/
theorem dense_complexPoints_of_isConstructible
    {U : Set (PrimeSpectrum (MvPolynomial ι ℂ))} (hU : IsConstructible U)
    {V : Set (ι → ℂ)} (hV : IsOpen V) (hNonempty : V.Nonempty)
    (hIncl : V ⊆ evalPoint ⁻¹' U) :
    Dense (evalPoint ⁻¹' U) := by
  obtain ⟨f, hf, hCond⟩ := exists_const_nonvanishingLocus_of_isConstructible hU
  rcases hCond with hIn | hOut
  · exact (dense_eval_ne_zero hf).mono hIn
  · obtain ⟨x, hx⟩ := hNonempty
    obtain ⟨y, hy, hyV⟩ := (dense_eval_ne_zero hf).inter_nhds_nonempty (hV.mem_nhds hx)
    exact (hOut y hy (hIncl hyV)).elim

/-- If a constructible condition holds on a nonempty open subset of a
coordinate chart and its complex points are closed in that chart, it holds
at every point of the chart. -/
theorem forall_mem_of_constructible_complexPoints_closed
    {U : Set (PrimeSpectrum (MvPolynomial ι ℂ))} (hU : IsConstructible U)
    {W : Set (ι → ℂ)} (hW : IsOpen W)
    (hClosed : IsClosed {x : W | evalPoint x.val ∈ U})
    {V : Set W} (hV : IsOpen V) (hNonempty : V.Nonempty)
    (hIncl : V ⊆ {x : W | evalPoint x.val ∈ U}) :
    ∀ x : W, evalPoint x.val ∈ U := by
  have hEmbedding := hW.isOpenEmbedding_subtypeVal
  have hImage : Subtype.val '' V ⊆ evalPoint ⁻¹' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hIncl hx
  have hDense := dense_complexPoints_of_isConstructible hU
    (hEmbedding.isOpenMap V hV) (hNonempty.image Subtype.val) hImage
  have hDenseW : Dense {x : W | evalPoint x.val ∈ U} := hDense.preimage hEmbedding.isOpenMap
  intro x
  exact hClosed.closure_subset (hDenseW x)

end QtSelection.LR.Horn
