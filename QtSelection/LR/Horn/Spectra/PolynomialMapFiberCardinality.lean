import Mathlib.Analysis.Complex.Polynomial.Basic
import QtSelection.LR.Horn.Spectra.AffineIncidenceProjection
import QtSelection.LR.Horn.Spectra.ConstructibleFiberCardinality
import QtSelection.LR.Horn.Spectra.PolynomialMapGenericFibers

/-!
# The generic cardinality of a polynomial map fibre

Having at least a specified number of preimages is constructible. The
equations require each listed point to map to the target, and each pair
to admit a linear combination of coordinate differences equal to one.
-/

noncomputable section

open Topology

namespace QtSelection.LR.Horn

private abbrev PolynomialFiber {σ τ : Type*} (P : τ → MvPolynomial σ ℂ) (y : τ → ℂ) :=
  {x : σ → ℂ // (fun i ↦ MvPolynomial.eval x (P i)) = y}

private abbrev Witnesses (σ : Type*) (m : ℕ) := (Fin m × σ) ⊕ ((Fin m × Fin m) × σ)

private abbrev DistinctPair (m : ℕ) := {u : Fin m × Fin m // u.1 ≠ u.2}

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- The condition of having an injective list of `m` polynomial preimages
is the pullback of a constructible set of target parameters. -/
theorem exists_constructible_many_polynomial_preimages (P : τ → MvPolynomial σ ℂ) (m : ℕ) :
    ∃ C : Set (PrimeSpectrum (MvPolynomial τ ℂ)), IsConstructible C ∧
      ∀ y : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) y ∈ C ↔ Nonempty (Fin m ↪ PolynomialFiber P y) := by
  classical
  let κ := Witnesses σ m
  let R := MvPolynomial (κ ⊕ τ) ℂ
  let graph (ij : Fin m × τ) : R := MvPolynomial.rename (fun a ↦ Sum.inl (Sum.inl (ij.1, a))) (P ij.2)
    - MvPolynomial.X (.inr ij.2)
  let gap (ij : DistinctPair m) : R :=
    (∑ a : σ, MvPolynomial.X (.inl (.inr (ij.val, a))) *
      (MvPolynomial.X (.inl (.inl (ij.val.1, a))) - MvPolynomial.X (.inl (.inl (ij.val.2, a))))) - 1
  let equations := Set.range graph ∪ Set.range gap
  obtain ⟨C, hC, hProj⟩ := exists_pointToPoint_constructible_projection (Ideal.span equations)
  refine ⟨C, hC, fun y ↦ (hProj y).trans ?_⟩
  let x (u : κ → ℂ) (i : Fin m) (a : σ) := u (.inl (i, a))
  let w (u : κ → ℂ) (ij : Fin m × Fin m) (a : σ) := u (.inr (ij, a))
  have hEval (u : κ → ℂ) : Sum.elim u y ∈ MvPolynomial.zeroLocus ℂ (Ideal.span equations) ↔
      (∀ i j, MvPolynomial.eval (x u i) (P j) = y j) ∧
      ∀ ij : DistinctPair m, (∑ a : σ, w u ij.val a * (x u ij.val.1 a - x u ij.val.2 a)) = 1 := by
    let ev : R →+* ℂ := MvPolynomial.eval (Sum.elim u y)
    have hG (ij : Fin m × τ) : ev (graph ij) = MvPolynomial.eval (x u ij.1) (P ij.2) - y ij.2 := by
      let embed : σ → κ ⊕ τ := fun a ↦ Sum.inl (Sum.inl (ij.1, a))
      have hR : ev (MvPolynomial.rename embed (P ij.2)) = MvPolynomial.eval (x u ij.1) (P ij.2) :=
        MvPolynomial.eval_rename embed (Sum.elim u y) (P ij.2)
      have hY : ev (MvPolynomial.X (.inr ij.2)) = y ij.2 := MvPolynomial.eval_X _
      simp only [graph, map_sub]
      rw [hR, hY]
    have hD (ij : DistinctPair m) : ev (gap ij) =
        (∑ a : σ, w u ij.val a * (x u ij.val.1 a - x u ij.val.2 a)) - 1 := by
      have hW (a : σ) : ev (MvPolynomial.X (.inl (.inr (ij.val, a)))) = w u ij.val a := MvPolynomial.eval_X _
      have hX (i : Fin m) (a : σ) : ev (MvPolynomial.X (.inl (.inl (i, a)))) = x u i a := MvPolynomial.eval_X _
      simp only [gap, map_sub, map_sum, map_mul, map_one, hW, hX]
    rw [MvPolynomial.zeroLocus_span]
    change (∀ f ∈ equations, ev f = 0) ↔ _
    simp only [equations, Set.forall_mem_union, Set.forall_mem_range, hG, hD, sub_eq_zero, Prod.forall]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hG, hSep⟩ := (hEval u).mp hu
    let f (i : Fin m) : PolynomialFiber P y := ⟨x u i, funext (hG i)⟩
    refine ⟨⟨f, ?_⟩⟩
    intro i j hij
    by_contra hNe
    have hEq (a : σ) : x u i a = x u j a := congrFun
      (congrArg (fun z : PolynomialFiber P y ↦ z.val) hij) a
    have h := hSep ⟨(i, j), hNe⟩
    simp [hEq] at h
  · rintro ⟨f⟩
    let D (ij : Fin m × Fin m) : Prop := ∃ a : σ, (f ij.1).val a ≠ (f ij.2).val a
    let c (ij : Fin m × Fin m) (a : σ) : ℂ :=
      if h : D ij then if a = Classical.choose h then ((f ij.1).val a - (f ij.2).val a)⁻¹ else 0 else 0
    let u : κ → ℂ := Sum.elim (fun ia ↦ (f ia.1).val ia.2) (fun ia ↦ c ia.1 ia.2)
    refine ⟨u, (hEval u).mpr ⟨fun i j ↦ congrFun (f i).property j, fun ij ↦ ?_⟩⟩
    have hD : D ij.val := by
      change ∃ a : σ, (f ij.val.1).val a ≠ (f ij.val.2).val a
      by_contra! h
      exact ij.property (f.injective (Subtype.ext (funext h)))
    let a₀ := Classical.choose hD
    have ha₀ : (f ij.val.1).val a₀ - (f ij.val.2).val a₀ ≠ 0 := sub_ne_zero.mpr (Classical.choose_spec hD)
    have hC (a : σ) : c ij.val a = if a = a₀ then ((f ij.val.1).val a - (f ij.val.2).val a)⁻¹ else 0 := by
      change (if h : D ij.val then if a = Classical.choose h then
        ((f ij.val.1).val a - (f ij.val.2).val a)⁻¹ else 0 else 0) = _
      rw [dite_eq_left hD]
    change (∑ a : σ, c ij.val a * ((f ij.val.1).val a - (f ij.val.2).val a)) = 1
    rw [Fintype.sum_eq_single a₀ (fun a ha ↦ ?_)]
    · rw [hC, ite_eq_left rfl, inv_mul_cancel₀ ha₀]
    · rw [hC, ite_eq_right ha, zero_mul]

/-- The number of preimages of a polynomial map with at least as many
output coordinates as inputs is constant and finite on a nonempty
principal open set. The constant can be zero. -/
theorem exists_principal_open_const_card_polynomial_fibers_of_card_le
    (P : τ → MvPolynomial σ ℂ) (hCard : Fintype.card σ ≤ Fintype.card τ) :
    ∃ (f : MvPolynomial τ ℂ) (r : ℕ), f ≠ 0 ∧ ∀ y, MvPolynomial.eval y f ≠ 0 →
      Finite (PolynomialFiber P y) ∧ Nat.card (PolynomialFiber P y) = r := by
  apply exists_principal_open_const_card_of_constructible_and_bounded (PolynomialFiber P) _
    (exists_constructible_many_polynomial_preimages P)
  exact exists_principal_open_finite_fibers_bound_of_card_le P hCard

end QtSelection.LR.Horn
