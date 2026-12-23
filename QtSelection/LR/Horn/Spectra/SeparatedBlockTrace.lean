import QtSelection.LR.Horn.Spectra.DirectSumSpectra
import QtSelection.LR.Horn.Spectra.SpectralContinuity

/-!
# Stability of a simple interleaving of Hermitian block spectra

For continuous families, a strictly decreasing interleaving at the center
remains decreasing on a neighborhood. On that neighborhood its selected
output slots give exactly the trace of the selected block.
-/

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace QtSelection.LR.Horn

variable {p q : ℕ}

/-- The entries of two lists placed at the slots specified by an equivalence. -/
def interleaveSpectra (e : Fin p ⊕ Fin q ≃ Fin (p + q)) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    Fin (p + q) → ℝ := Sum.elim a b ∘ e.symm

@[simp] theorem interleaveSpectra_left (e : Fin p ⊕ Fin q ≃ Fin (p + q))
    (a : Fin p → ℝ) (b : Fin q → ℝ) (i : Fin p) :
    interleaveSpectra e a b (e (.inl i)) = a i := by
  simp [interleaveSpectra]

@[simp] theorem interleaveSpectra_right (e : Fin p ⊕ Fin q ≃ Fin (p + q))
    (a : Fin p → ℝ) (b : Fin q → ℝ) (i : Fin q) :
    interleaveSpectra e a b (e (.inr i)) = b i := by
  simp [interleaveSpectra]

/-- An interleaving is determined by its left and right restrictions. -/
theorem interleaveSpectra_eq_of_parts (e : Fin p ⊕ Fin q ≃ Fin (p + q))
    {a : Fin p → ℝ} {b : Fin q → ℝ} {s : Fin (p + q) → ℝ}
    (ha : a = fun i ↦ s (e (.inl i))) (hb : b = fun i ↦ s (e (.inr i))) :
    interleaveSpectra e a b = s := by
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j <;> simp [ha, hb]

/-- The output slots occupied by the first block. -/
def interleavedLeftSlots (e : Fin p ⊕ Fin q ≃ Fin (p + q)) : Finset (Fin (p + q)) :=
  Finset.univ.image fun i : Fin p ↦ e (.inl i)

/-- A block diagonal direct sum using the standard index equivalence. -/
def blockDirectSum (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem blockDirectSum_isHermitian {A : Matrix (Fin p) (Fin p) ℂ} {B : Matrix (Fin q) (Fin q) ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (blockDirectSum A B).IsHermitian :=
  (Matrix.isHermitian_fromBlocks_iff.mpr
    ⟨ha, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hb⟩).submatrix _

variable {X : Type*} [TopologicalSpace X]
variable {A : X → Matrix (Fin p) (Fin p) ℂ} {B : X → Matrix (Fin q) (Fin q) ℂ}

/-- A prescribed strictly decreasing interleaving at the center gives the
ordered direct-sum eigenvalues throughout some neighborhood. -/
theorem eventually_sortedSpectrum_blockDirectSum (e : Fin p ⊕ Fin q ≃ Fin (p + q))
    (hA : ∀ x, (A x).IsHermitian) (hB : ∀ x, (B x).IsHermitian) {x₀ : X}
    (hAc : ContinuousAt A x₀) (hBc : ContinuousAt B x₀)
    (hSimple : StrictAnti (interleaveSpectra e (sortedSpectrum (hA x₀)) (sortedSpectrum (hB x₀)))) :
    ∀ᶠ x in 𝓝 x₀, sortedSpectrum (blockDirectSum_isHermitian (hA x) (hB x)) =
      interleaveSpectra e (sortedSpectrum (hA x)) (sortedSpectrum (hB x)) := by
  let s (x : X) := interleaveSpectra e (sortedSpectrum (hA x)) (sortedSpectrum (hB x))
  have hSA : ContinuousAt (fun x ↦ sortedSpectrum (hA x)) x₀ := by
    let f (x : X) : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℂ) := ⟨A x, hA x⟩
    let G (u : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℂ)) : Fin p → ℝ :=
      sortedSpectrum (show u.val.IsHermitian from u.property)
    have hfc : ContinuousAt f x₀ := hAc.codRestrict fun x ↦ hA x
    have hG : Continuous G := continuous_sortedSpectrum (n := p)
    change ContinuousAt (G ∘ f) x₀
    exact hG.continuousAt.comp hfc
  have hSB : ContinuousAt (fun x ↦ sortedSpectrum (hB x)) x₀ := by
    let f (x : X) : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℂ) := ⟨B x, hB x⟩
    let G (u : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℂ)) : Fin q → ℝ :=
      sortedSpectrum (show u.val.IsHermitian from u.property)
    have hfc : ContinuousAt f x₀ := hBc.codRestrict fun x ↦ hB x
    have hG : Continuous G := continuous_sortedSpectrum (n := q)
    change ContinuousAt (G ∘ f) x₀
    exact hG.continuousAt.comp hfc
  have hc (i : Fin (p + q)) : ContinuousAt (fun x ↦ s x i) x₀ := by
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl j => simpa only [s, interleaveSpectra_left, Function.comp_def] using
        (continuous_apply j).continuousAt.comp hSA
    | inr j => simpa only [s, interleaveSpectra_right, Function.comp_def] using
        (continuous_apply j).continuousAt.comp hSB
  have hOrder : ∀ᶠ x in 𝓝 x₀, StrictAnti (s x) := by
    change ∀ᶠ x in 𝓝 x₀, ∀ i j : Fin (p + q), i < j → s x j < s x i
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hij : i < j
    · exact ((hc j).eventually_lt (hc i) (hSimple hij)).mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ h ↦ (hij h).elim
  filter_upwards [hOrder] with x hx
  have ha : sortedSpectrum (hA x) = fun i ↦ s x (e (.inl i)) := by
    funext i
    simp [s]
  have hb : sortedSpectrum (hB x) = fun i ↦ s x (e (.inr i)) := by
    funext i
    simp [s]
  exact sortedSpectrum_directSum (hA x) (hB x) (s x) hx.antitone e ha hb

/-- The fixed set of output slots occupied by the first block continues to
sum to its real trace near the center. -/
theorem eventually_sum_sortedSpectrum_blockDirectSum_left (e : Fin p ⊕ Fin q ≃ Fin (p + q))
    (hA : ∀ x, (A x).IsHermitian) (hB : ∀ x, (B x).IsHermitian) {x₀ : X}
    (hAc : ContinuousAt A x₀) (hBc : ContinuousAt B x₀)
    (hSimple : StrictAnti (interleaveSpectra e (sortedSpectrum (hA x₀)) (sortedSpectrum (hB x₀)))) :
    ∀ᶠ x in 𝓝 x₀, (∑ k ∈ interleavedLeftSlots e,
          sortedSpectrum (blockDirectSum_isHermitian (hA x) (hB x)) k) = (A x).trace.re := by
  filter_upwards [eventually_sortedSpectrum_blockDirectSum e hA hB hAc hBc hSimple] with x hx
  rw [hx, interleavedLeftSlots, Finset.sum_image]
  · simp only [interleaveSpectra_left, trace_re_eq_sum_sortedSpectrum (hA x)]
  · exact fun _ _ _ _ he ↦ Sum.inl.inj (e.injective he)

end QtSelection.LR.Horn
