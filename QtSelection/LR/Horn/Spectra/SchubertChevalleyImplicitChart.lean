import QtSelection.LR.Horn.Spectra.LocalImplicitSection
import QtSelection.LR.Horn.Spectra.SchubertCoverPivotChart
import Mathlib.Analysis.Analytic.Polynomial

/-!
# A local inverse for a simple Schubert boundary section

One transvection adds the single permitted entry of an adjacent pivot
chart. The row incidence determinant reads that entry at the central
parameter. Regularity of the smaller incidence frame projection then
gives a local inverse for the combined cut.
-/

noncomputable section

open scoped Matrix
open Filter Set Topology

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev FrameIndex (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n

variable {n p : ℕ} {σ ρ : Type*} [Fintype σ] [Fintype ρ] [DecidableEq ρ]

private def applyFramePolynomials (P : FrameIndex ρ n → MvPolynomial σ ℂ) (z : σ → ℂ)
    (j : ρ) : Square n := Matrix.of fun a b ↦ MvPolynomial.eval z (P (j,a,b))

/-- The frame projection when one flag is extended by a transvection. -/
def schubertChevalleyFrameProjection (P : FrameIndex ρ n → MvPolynomial σ ℂ) (j₀ : ρ)
    (a b : Fin n) (z : (σ → ℂ) × ℂ) : FrameIndex ρ n → ℂ := fun i ↦
  if i.1 = j₀ then (Matrix.transvection a b z.2 * applyFramePolynomials P z.1 i.1) i.2.1 i.2.2
    else MvPolynomial.eval z.1 (P i)

/-- The extended frame projection with the prescribed moving frames subtracted. -/
def schubertChevalleyFrameEquation {T : Type*} (P : FrameIndex ρ n → MvPolynomial σ ℂ) (j₀ : ρ)
    (a b : Fin n) (g : T → FrameIndex ρ n → ℂ) (z : ((σ → ℂ) × ℂ) × T) : FrameIndex ρ n → ℂ :=
  schubertChevalleyFrameProjection P j₀ a b z.1 - g z.2

omit [Fintype σ] [Fintype ρ] in
@[simp] theorem schubertChevalleyFrameProjection_zero (P : FrameIndex ρ n → MvPolynomial σ ℂ)
    (j₀ : ρ) (a b : Fin n) (z : σ → ℂ) :
    schubertChevalleyFrameProjection P j₀ a b (z,0) = fun i ↦ MvPolynomial.eval z (P i) := by
  funext i
  simp [schubertChevalleyFrameProjection, applyFramePolynomials]

/-- The determinant cutting out the moving row condition in the
normalized rectangular frame. -/
def schubertChevalleyRowEquation {T : Type*} (s : Fin p → Fin n) (a b : Fin n)
    (B : Matrix (Fin n) (Fin p) (MvPolynomial σ ℂ)) (R : T → Square n) (z : ((σ → ℂ) × ℂ) × T) : ℂ :=
  ((R z.2 * (Matrix.transvection a b z.1.2 * B.map (MvPolynomial.eval z.1.1))).submatrix s id).det

omit [Fintype σ] in
/-- At the specialization the row determinant is exactly the extra
entry of the adjacent pivot chart. -/
theorem schubertChevalleyRowEquation_central {T : Type*} (s t : Fin p → Fin n) (i : Fin p)
    (hChange : ∀ j, j ≠ i → s j = t j) (hAvoid : ∀ j, t j ≠ s i)
    (B : Matrix (Fin n) (Fin p) (MvPolynomial σ ℂ)) (R : T → Square n) (t₀ : T) (hR : R t₀ = 1)
    (hPivot : ∀ z : σ → ℂ, (B.map (MvPolynomial.eval z)).submatrix t id = 1)
    (hZero : ∀ z : σ → ℂ, MvPolynomial.eval z (B (s i) i) = 0) (z : σ → ℂ) (c : ℂ) :
    schubertChevalleyRowEquation s (s i) (t i) B R ((z,c),t₀) = c := by
  let M := B.map (MvPolynomial.eval z)
  have hNorm : (Matrix.transvection (s i) (t i) c * M).submatrix t id = 1 := by
    apply Matrix.ext
    intro j k
    change (Matrix.transvection (s i) (t i) c * M) (t j) k = (1 : Matrix (Fin p) (Fin p) ℂ) j k
    rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (hAvoid j)]
    exact congrFun (congrFun (hPivot z) j) k
  have hUnit : M (t i) i = 1 := by
    have h := congrFun (congrFun (hPivot z) i) i
    change M (t i) i = (1 : Matrix (Fin p) (Fin p) ℂ) i i at h
    exact h.trans (Matrix.one_apply_eq i)
  dsimp only [schubertChevalleyRowEquation]
  rw [hR, Matrix.one_mul, det_submatrix_eq_entry_of_single_pivot_change s t i hChange _ hNorm,
      Matrix.transvection_mul_apply_same, hUnit, mul_one, show M (s i) i = 0 from hZero z, zero_add]

private theorem analyticAt_mulMatrixEntry {E ι κ ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] {A : E → Matrix ι κ ℂ} {B : E → Matrix κ ι' ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) x) (hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) x)
    (i : ι) (j : ι') : AnalyticAt ℂ (fun z ↦ (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun a _ ↦ (hA i a).mul (hB a j))

private theorem analyticAt_transvectionEntry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b i j : Fin n) {c : E → ℂ} {x : E} (hc : AnalyticAt ℂ c x) :
    AnalyticAt ℂ (fun z ↦ Matrix.transvection a b (c z) i j) x := by
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split
  · exact analyticAt_const.add hc
  · exact analyticAt_const

omit [Fintype σ] in
private theorem analyticAt_evalFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {u : E → σ → ℂ} (hu : ∀ i, AnalyticAt ℂ (fun x ↦ u x i) z) (P : MvPolynomial σ ℂ) :
    AnalyticAt ℂ (fun x ↦ MvPolynomial.eval (u x) P) z :=
  AnalyticAt.aeval_mvPolynomial hu P

private theorem analyticAt_chevalleyFrameProjection (P : FrameIndex ρ n → MvPolynomial σ ℂ)
    (j₀ : ρ) (a b : Fin n) (z : (σ → ℂ) × ℂ) :
    AnalyticAt ℂ (schubertChevalleyFrameProjection P j₀ a b) z := by
  have hx (i : σ) : AnalyticAt ℂ (fun x : (σ → ℂ) × ℂ ↦ x.1 i) z :=
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (σ → ℂ) ℂ)).analyticAt z
  have hc : AnalyticAt ℂ (fun x : (σ → ℂ) × ℂ ↦ x.2) z :=
    (ContinuousLinearMap.snd ℂ (σ → ℂ) ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [schubertChevalleyFrameProjection]
  split
  · exact analyticAt_mulMatrixEntry (fun j k ↦ analyticAt_transvectionEntry a b j k hc)
      (fun j k ↦ analyticAt_evalFrame hx (P (i.1,j,k))) i.2.1 i.2.2
  · exact analyticAt_evalFrame hx (P i)

private theorem analyticAt_chevalleyRowEquation {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
    (s : Fin p → Fin n) (a b : Fin n)
    (B : Matrix (Fin n) (Fin p) (MvPolynomial σ ℂ)) (R : T → Square n)
    (z : ((σ → ℂ) × ℂ) × T) (hR : ∀ j k, AnalyticAt ℂ (fun t ↦ R t j k) z.2) :
    AnalyticAt ℂ (schubertChevalleyRowEquation s a b B R) z := by
  let Z := (σ → ℂ) × ℂ
  let fst : Z × T →L[ℂ] Z := ContinuousLinearMap.fst ℂ Z T
  have hx (i : σ) : AnalyticAt ℂ (fun x : Z × T ↦ x.1.1 i) z :=
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℂ (σ → ℂ) ℂ).comp fst)).analyticAt z
  have hc : AnalyticAt ℂ (fun x : Z × T ↦ x.1.2) z :=
    ((ContinuousLinearMap.snd ℂ (σ → ℂ) ℂ).comp fst).analyticAt z
  have ht (j k : Fin n) : AnalyticAt ℂ (fun x : Z × T ↦ R x.2 j k) z :=
    (hR j k).compContinuousLinearMap (u := ContinuousLinearMap.snd ℂ Z T) (x := z)
  have hEntry (j : Fin n) (k : Fin p) : AnalyticAt ℂ (fun x : Z × T ↦
      (R x.2 * (Matrix.transvection a b x.1.2 * B.map (MvPolynomial.eval x.1.1))) j k) z :=
    analyticAt_mulMatrixEntry ht (fun j k ↦ analyticAt_mulMatrixEntry
      (fun i l ↦ analyticAt_transvectionEntry a b i l hc) (fun i l ↦ analyticAt_evalFrame hx (B i l)) j k) j k
  change AnalyticAt ℂ (fun w : Z × T ↦ ((R w.2 * (Matrix.transvection a b w.1.2 *
    B.map (MvPolynomial.eval w.1.1))).submatrix s id).det) z
  simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq]
  apply Finset.analyticAt_fun_sum
  intro e _
  apply analyticAt_const.mul
  exact Finset.analyticAt_fun_prod _ (fun i _ ↦ hEntry (s (e i)) i)

/-- The local relative section has an inverse to the external-parameter
projection at every regular central point of an adjacent-pivot branch. -/
theorem exists_openPartialHomeomorph_schubertChevalleySection
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] [CompleteSpace T]
    (s t : Fin p → Fin n) (i : Fin p) (hChange : ∀ j, j ≠ i → s j = t j) (hAvoid : ∀ j, t j ≠ s i)
    (P : FrameIndex ρ n → MvPolynomial σ ℂ) (j₀ : ρ)
    (B : Matrix (Fin n) (Fin p) (MvPolynomial σ ℂ)) (R : T → Square n) (t₀ : T)
    (hR : R t₀ = 1) (hAnalytic : ∀ j k, AnalyticAt ℂ (fun t ↦ R t j k) t₀)
    (hPivot : ∀ z : σ → ℂ, (B.map (MvPolynomial.eval z)).submatrix t id = 1)
    (hZero : ∀ z : σ → ℂ, MvPolynomial.eval z (B (s i) i) = 0)
    (g : T → FrameIndex ρ n → ℂ) (hg : AnalyticAt ℂ g t₀)
    (x : σ → ℂ) (D : (σ → ℂ) ≃L[ℂ] (FrameIndex ρ n → ℂ))
    (hCentre : g t₀ = fun j ↦ MvPolynomial.eval x (P j))
    (hRegular : HasStrictFDerivAt (fun z j ↦ MvPolynomial.eval z (P j))
      (D : (σ → ℂ) →L[ℂ] (FrameIndex ρ n → ℂ)) x) :
    let G := schubertChevalleyFrameEquation P j₀ (s i) (t i) g
    let H := schubertChevalleyRowEquation s (s i) (t i) B R
    let W := transverseSectionSet G H 0
    ∃ U : OpenPartialHomeomorph W T, (∃ z : W, z.val = ((x, 0), t₀) ∧ z ∈ U.source) ∧
      (U : W → T) = (fun w ↦ w.val.2) := by
  dsimp only
  let G := schubertChevalleyFrameEquation P j₀ (s i) (t i) g
  let H := schubertChevalleyRowEquation s (s i) (t i) B R
  let W := transverseSectionSet G H 0
  let V := (σ → ℂ) × ℂ
  have hLeft := (analyticAt_chevalleyFrameProjection P j₀ (s i) (t i) (x,0)).compContinuousLinearMap
    (u := ContinuousLinearMap.fst ℂ V T) (x := ((x,0),t₀))
  have hRight := hg.compContinuousLinearMap (u := ContinuousLinearMap.snd ℂ V T) (x := ((x,0),t₀))
  have hG : HasStrictFDerivAt G (fderiv ℂ G ((x,0),t₀)) ((x,0),t₀) := (hLeft.sub hRight).hasStrictFDerivAt
  have hH := (analyticAt_chevalleyRowEquation s (s i) (t i) B R ((x,0),t₀) hAnalytic).hasStrictFDerivAt
  have hG0 : HasStrictFDerivAt (fun y ↦ G ((y, 0), t₀)) (D : (σ → ℂ) →L[ℂ] (FrameIndex ρ n → ℂ)) x := by
    simpa only [G, schubertChevalleyFrameEquation, schubertChevalleyFrameProjection_zero] using hRegular.sub_const (g t₀)
  have hSection (z : σ → ℂ) (c : ℂ) : H ((z,c),t₀) = c :=
    schubertChevalleyRowEquation_central s t i hChange hAvoid B R t₀ hR hPivot hZero z c
  obtain ⟨V, hxV, hV⟩ := exists_openPartialHomeomorph_transverseSectionMap G H x t₀ _ _ hG hH D hG0 1 one_ne_zero
    (Filter.Eventually.of_forall (fun y ↦ hSection y 0)) (Filter.Eventually.of_forall (fun c ↦ (hSection x c).trans (one_mul c).symm))
  have hAtCentre : G ((x,0),t₀) = 0 := by
    simp only [G, schubertChevalleyFrameEquation, schubertChevalleyFrameProjection_zero, hCentre, sub_self]
  let z₀ : W := ⟨((x,0),t₀), hAtCentre, hSection x 0⟩
  obtain ⟨U, hzU, hU⟩ := exists_openPartialHomeomorph_transverseSection G H 0 z₀ V hxV hV
  exact ⟨U, ⟨z₀, rfl, hzU⟩, hU⟩

end QtSelection.LR.Horn
