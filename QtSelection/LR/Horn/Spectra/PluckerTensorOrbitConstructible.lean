import QtSelection.LR.Horn.Spectra.PluckerTensorAction
import QtSelection.LR.Horn.Spectra.AffineIncidenceProjection
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Constructibility of a Plücker tensor orbit

The action is polynomial in the acting matrix entries. Its determinant-one
orbit is a constructible projection of affine polynomial equations.
-/

noncomputable section

open Matrix Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private theorem exists_constructible_polynomial_hypersurface_image
    {σ τ : Type*} [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ ℂ) (d : MvPolynomial σ ℂ) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial τ ℂ)), IsConstructible S ∧
      ∀ z : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) (K := ℂ) z ∈ S ↔
        ∃ y : σ → ℂ, MvPolynomial.aeval y d = 0 ∧
          (fun t ↦ MvPolynomial.aeval y (P t)) = z := by
  let eqs : Unit ⊕ τ → MvPolynomial (σ ⊕ τ) ℂ := Sum.elim
    (fun _ ↦ MvPolynomial.rename Sum.inl d)
    (fun t ↦ MvPolynomial.rename Sum.inl (P t) - MvPolynomial.X (.inr t))
  obtain ⟨S, hS, hiff⟩ := exists_pointToPoint_constructible_projection
    (Ideal.span (Set.range eqs))
  refine ⟨S, hS, fun z ↦ (hiff z).trans ?_⟩
  apply exists_congr
  intro y
  rw [MvPolynomial.zeroLocus_span]
  change (∀ p ∈ Set.range eqs, MvPolynomial.eval (Sum.elim y z) p = 0) ↔
    MvPolynomial.eval y d = 0 ∧ (fun t ↦ MvPolynomial.eval y (P t)) = z
  have hEval (p : MvPolynomial σ ℂ) :
      MvPolynomial.eval (Sum.elim y z) (MvPolynomial.rename Sum.inl p) =
        MvPolynomial.eval y p := by
    rw [MvPolynomial.eval_rename]
    rfl
  have hD : MvPolynomial.eval (Sum.elim y z) (eqs (.inl ())) = MvPolynomial.eval y d :=
    hEval d
  have hP (t : τ) : MvPolynomial.eval (Sum.elim y z) (eqs (.inr t)) =
      MvPolynomial.eval y (P t) - z t := by
    simp only [eqs, Sum.elim_inr, MvPolynomial.eval_sub, hEval, MvPolynomial.eval_X]
  constructor
  · intro h
    have hEq (p : Unit ⊕ τ) : MvPolynomial.eval (Sum.elim y z) (eqs p) = 0 :=
      h _ (Set.mem_range_self p)
    refine ⟨hD ▸ hEq (.inl ()), funext fun t ↦ ?_⟩
    exact sub_eq_zero.mp (hP t ▸ hEq (.inr t))
  · rintro ⟨hd, he⟩ _ ⟨(_ | t), rfl⟩
    · rw [hD, hd]
    · rw [hP, congrFun he t, sub_self]

variable {m ι : Type*} [Fintype m] [LinearOrder m] [Fintype ι] [DecidableEq ι]

/-- The determinant-one orbit of a Plücker tensor is constructible on closed points. -/
theorem exists_constructible_pluckerTensor_orbit (r N : ι → ℕ)
    (v : PluckerTensorIndex m r N → ℂ) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial (PluckerTensorIndex m r N) ℂ)), IsConstructible S ∧
      ∀ z, MvPolynomial.pointToPoint (k := ℂ) (K := ℂ) z ∈ S ↔
        ∃ G : Matrix m m ℂ, G.det = 1 ∧ pluckerTensorMatrix r N G *ᵥ v = z := by
  let K := PluckerTensorIndex m r N
  let X : Matrix m m (MvPolynomial (m × m) ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let P (a : K) : MvPolynomial (m × m) ℂ :=
    ∑ b : K, (∏ p : Σ s, Fin (N s),
      (X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm (a p))
        (Set.powersetCard.ofFinEmbEquiv.symm (b p))).det) * MvPolynomial.C (v b)
  obtain ⟨S, hS, hiff⟩ := exists_constructible_polynomial_hypersurface_image P (X.det - 1)
  refine ⟨S, hS, fun z ↦ (hiff z).trans ?_⟩
  let e (y : m × m → ℂ) : Matrix m m ℂ := Matrix.of fun i j ↦ y (i, j)
  have hX (y : m × m → ℂ) : (MvPolynomial.aeval y).mapMatrix X = e y := by
    ext i j
    exact MvPolynomial.aeval_X y (i, j)
  have hD (y : m × m → ℂ) : MvPolynomial.aeval y (X.det - 1) = (e y).det - 1 := by
    rw [map_sub, AlgHom.map_det, hX, map_one]
  have hP (y : m × m → ℂ) :
      (fun a ↦ MvPolynomial.aeval y (P a)) = pluckerTensorMatrix r N (e y) *ᵥ v := by
    funext a
    simp only [P, map_sum, map_mul, map_prod, MvPolynomial.aeval_C, AlgHom.map_det,
      Matrix.mulVec, dotProduct, pluckerTensorMatrix, Matrix.of_apply, pluckerCompoundMatrix]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg (· * v b) (Finset.prod_congr rfl ?_)
    intro p _
    apply congrArg Matrix.det
    ext i j
    exact MvPolynomial.aeval_X y _
  constructor
  · rintro ⟨y, hd, hp⟩
    exact ⟨e y, sub_eq_zero.mp ((hD y) ▸ hd), (hP y).symm.trans hp⟩
  · rintro ⟨G, hd, hp⟩
    let y : m × m → ℂ := fun p ↦ G p.1 p.2
    have hG : e y = G := by ext i j; rfl
    refine ⟨y, ?_, (hP y).trans (hG ▸ hp)⟩
    rw [hD, hG, hd, sub_self]

end QtSelection.LR.Horn
