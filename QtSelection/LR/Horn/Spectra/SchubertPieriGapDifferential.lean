import QtSelection.LR.Horn.Spectra.LocalImplicitSection
import QtSelection.LR.Horn.Spectra.SchubertPieriGapTopology
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Analytic frame projection with horizontal gap coordinates

The simultaneous shear extends the smaller incidence frame polynomials
analytically. A row constraint whose gap derivative is invertible can
then be imposed by the vector implicit section theorem.
-/

noncomputable section

open scoped Matrix
open Topology

namespace QtSelection.LR.Horn

variable {n p : ℕ} {σ ρ : Type*} [Fintype σ] [Fintype ρ] [DecidableEq ρ]

private abbrev FrameIndex (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n
private abbrev FrameTuple (ρ : Type*) (n : ℕ) := FrameIndex ρ n → ℂ

omit [Fintype σ] [Fintype ρ] in
theorem pieriPivotGapShearPart_zero (s t : Fin p → Fin n) : pieriPivotGapShearPart s t 0 = 0 := by
  have h : pieriPivotGapMatrix s t 0 = 0 := by
    apply Matrix.ext
    intro i j
    simp [pieriPivotGapMatrix]
  simp only [pieriPivotGapShearPart, h, Matrix.zero_mul]

private def polynomialFrameMatrix (P : FrameIndex ρ n → MvPolynomial σ ℂ) (x : σ → ℂ) (j : ρ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k ↦ MvPolynomial.eval x (P (j,i,k))

/-- Extend the distinguished frame by the independent gap shears. -/
def schubertPieriGapFrameProjection (P : FrameIndex ρ n → MvPolynomial σ ℂ) (j₀ : ρ)
    (s t : Fin p → Fin n) (u : (σ → ℂ) × (PieriPivotGap s t → ℂ)) : FrameTuple ρ n :=
  fun i ↦ if i.1 = j₀ then
    ((1 + pieriPivotGapShearPart s t u.2) * polynomialFrameMatrix P u.1 i.1) i.2.1 i.2.2
  else MvPolynomial.eval u.1 (P i)

omit [Fintype σ] [Fintype ρ] in
@[simp] theorem schubertPieriGapFrameProjection_zero (P : FrameIndex ρ n → MvPolynomial σ ℂ) (j₀ : ρ)
    (s t : Fin p → Fin n) (x : σ → ℂ) :
    schubertPieriGapFrameProjection P j₀ s t (x,0) = fun i ↦ MvPolynomial.eval x (P i) := by
  funext i
  simp [schubertPieriGapFrameProjection, pieriPivotGapShearPart_zero, polynomialFrameMatrix]

private theorem analyticAt_matrixMulEntry {E ι κ ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] {A : E → Matrix ι κ ℂ} {B : E → Matrix κ ι' ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) x) (hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) x)
    (i : ι) (j : ι') : AnalyticAt ℂ (fun z ↦ (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun a _ ↦ (hA i a).mul (hB a j))

/-- Each extended frame entry is analytic in the ordinary and gap parameters. -/
theorem analyticAt_schubertPieriGapFrameProjection (P : FrameIndex ρ n → MvPolynomial σ ℂ) (j₀ : ρ)
    (s t : Fin p → Fin n) (u : (σ → ℂ) × (PieriPivotGap s t → ℂ)) :
    AnalyticAt ℂ (schubertPieriGapFrameProjection P j₀ s t) u := by
  let X := (σ → ℂ) × (PieriPivotGap s t → ℂ)
  let L : X →L[ℂ] (σ → ℂ) := ContinuousLinearMap.fst ℂ _ _
  let R : X →L[ℂ] (PieriPivotGap s t → ℂ) := ContinuousLinearMap.snd ℂ _ _
  have hL (i : σ) : AnalyticAt ℂ (fun q : X ↦ q.1 i) u := ((ContinuousLinearMap.proj i).comp L).analyticAt u
  have hP (j : FrameIndex ρ n) : AnalyticAt ℂ (fun q : X ↦ MvPolynomial.eval q.1 (P j)) u :=
    AnalyticAt.aeval_mvPolynomial hL (P j)
  have hZ (i : Fin n) (j : Fin p) : AnalyticAt ℂ (fun q : X ↦ pieriPivotGapMatrix s t q.2 i j) u := by
    by_cases hh : t j < i ∧ i ≤ s j
    · simp only [pieriPivotGapMatrix, Matrix.of_apply, dite_eq_left hh]
      exact ((ContinuousLinearMap.proj ⟨(j,i),hh⟩).comp R).analyticAt u
    · simpa only [pieriPivotGapMatrix, Matrix.of_apply, dite_eq_right hh] using analyticAt_const
  have hS (i j : Fin n) : AnalyticAt ℂ (fun q : X ↦ (1 + pieriPivotGapShearPart s t q.2) i j) u := by
    simp only [Matrix.add_apply]
    apply analyticAt_const.add
    exact analyticAt_matrixMulEntry
      (B := fun _ : X ↦ (1 : Matrix (Fin n) (Fin n) ℂ).submatrix t id) hZ
      (fun _ _ ↦ analyticAt_const) i j
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [schubertPieriGapFrameProjection]
  split
  · exact analyticAt_matrixMulEntry hS (fun j k ↦ hP (i.1,j,k)) i.2.1 i.2.2
  · exact hP i

/-- An invertible derivative of the row equations in the gap variables
gives local regularity for the extended incidence parameterized by the
Pieri shears. -/
theorem exists_openPartialHomeomorph_schubertPieriGapSection
    {T B : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] [CompleteSpace T]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (P : FrameIndex ρ n → MvPolynomial σ ℂ) (j₀ : ρ) (s t : Fin p → Fin n)
    (g : T → FrameTuple ρ n) (y₀ : T) (hg : AnalyticAt ℂ g y₀) (x : σ → ℂ)
    (hCentre : g y₀ = fun j ↦ MvPolynomial.eval x (P j))
    (D : (σ → ℂ) ≃L[ℂ] FrameTuple ρ n)
    (hRegular : HasStrictFDerivAt (fun z j ↦ MvPolynomial.eval z (P j))
      (D : (σ → ℂ) →L[ℂ] FrameTuple ρ n) x)
    (H : ((σ → ℂ) × (PieriPivotGap s t → ℂ)) × T → B)
    (hH : AnalyticAt ℂ H ((x,0),y₀)) (hAt : H ((x,0),y₀) = 0)
    (C : (PieriPivotGap s t → ℂ) ≃L[ℂ] B)
    (hLeft : HasStrictFDerivAt (fun z ↦ H ((z,0),y₀)) (0 : (σ → ℂ) →L[ℂ] B) x)
    (hRight : HasStrictFDerivAt (fun u ↦ H ((x,u),y₀)) (C : (PieriPivotGap s t → ℂ) →L[ℂ] B) 0) :
    let G (q : ((σ → ℂ) × (PieriPivotGap s t → ℂ)) × T) := schubertPieriGapFrameProjection P j₀ s t q.1 - g q.2
    let Z := vectorTransverseSectionSet G H 0
    ∃ U : OpenPartialHomeomorph Z T, (∃ u : Z, u.val = ((x,0),y₀) ∧ u ∈ U.source) ∧
      (U : Z → T) = (fun w ↦ w.val.2) := by
  dsimp only
  let E := (σ → ℂ) × (PieriPivotGap s t → ℂ)
  let G (q : E × T) := schubertPieriGapFrameProjection P j₀ s t q.1 - g q.2
  have hG : AnalyticAt ℂ G ((x,0),y₀) :=
    ((analyticAt_schubertPieriGapFrameProjection P j₀ s t (x,0)).compContinuousLinearMap
      (u := ContinuousLinearMap.fst ℂ E T) (x := ((x,0),y₀))).sub
      (hg.compContinuousLinearMap (u := ContinuousLinearMap.snd ℂ E T) (x := ((x,0),y₀)))
  have hG0 : HasStrictFDerivAt (fun z ↦ G ((z,0),y₀)) (D : (σ → ℂ) →L[ℂ] FrameTuple ρ n) x := by
    simpa only [G, schubertPieriGapFrameProjection_zero] using hRegular.sub_const (g y₀)
  obtain ⟨U, hCentreU, hU⟩ := exists_openPartialHomeomorph_vectorTransverseSectionMap G H x y₀ _ _
    hG.hasStrictFDerivAt hH.hasStrictFDerivAt D hG0 C hLeft hRight
  have hCentreG : G ((x,0),y₀) = 0 := by simp only [G, schubertPieriGapFrameProjection_zero, hCentre, sub_self]
  let z : vectorTransverseSectionSet G H 0 := ⟨((x,0),y₀), hCentreG, hAt⟩
  obtain ⟨V, hz, hV⟩ := exists_openPartialHomeomorph_vectorTransverseSection G H 0 z U hCentreU hU
  exact ⟨V, ⟨z,rfl,hz⟩, hV⟩

end QtSelection.LR.Horn
