import QtSelection.LR.Horn.Spectra.SchubertPieriGapLifting
import QtSelection.LR.Horn.Spectra.SchubertPieriGapDifferential
import QtSelection.LR.Horn.Spectra.SchubertExactIncidenceHomeomorph

/-!
# The multi-frame horizontal pivot chart

Keep a plane and all its other flag positions fixed while applying the
gap shear to the distinguished frame. This is a homeomorphism between
the exact smaller incidence times the gap coordinates and the weak
larger incidence in the smaller pivot chart.
-/

noncomputable section

open Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p
private abbrev FrameTuple (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

variable {n p : ℕ} {ρ : Type*}

open Classical in
/-- Left multiplication on a distinguished frame of a tuple. -/
def schubertMultiplyFrameTuple (j₀ : ρ) (M : Square n) (x : FrameTuple ρ n) : FrameTuple ρ n :=
  fun u ↦ if u.1 = j₀ then (M * parameterFrameMatrix x u.1) u.2.1 u.2.2 else x u

theorem parameterFrameMatrix_schubertMultiplyFrameTuple_eq (j₀ : ρ) (M : Square n) (x : FrameTuple ρ n) :
    parameterFrameMatrix (schubertMultiplyFrameTuple j₀ M x) j₀ = M * parameterFrameMatrix x j₀ := by
  apply Matrix.ext
  intro i k
  simp [parameterFrameMatrix, schubertMultiplyFrameTuple]

theorem parameterFrameMatrix_schubertMultiplyFrameTuple_ne (j₀ j : ρ) (hj : j ≠ j₀)
    (M : Square n) (x : FrameTuple ρ n) :
    parameterFrameMatrix (schubertMultiplyFrameTuple j₀ M x) j = parameterFrameMatrix x j := by
  apply Matrix.ext
  intro i k
  simp [parameterFrameMatrix, schubertMultiplyFrameTuple, hj]

theorem continuous_schubertMultiplyFrameTuple (j₀ : ρ) :
    Continuous (fun z : Square n × FrameTuple ρ n ↦ schubertMultiplyFrameTuple j₀ z.1 z.2) := by
  apply continuous_pi
  rintro ⟨j,i,k⟩
  by_cases hj : j = j₀
  · simp only [schubertMultiplyFrameTuple, ite_eq_left hj]
    exact (continuous_fst.matrix_mul
      (continuous_matrix fun u v ↦ (continuous_apply (j,u,v)).comp continuous_snd)).matrix_elem i k
  · exact ((continuous_apply (j,i,k)).comp continuous_snd).congr
      (fun z ↦ by simp [schubertMultiplyFrameTuple, hj])

theorem schubertMultiplyFrameTuple_cancel (j₀ : ρ) (M N : Square n) (h : M * N = 1)
    (x : FrameTuple ρ n) : schubertMultiplyFrameTuple j₀ M (schubertMultiplyFrameTuple j₀ N x) = x := by
  funext u
  obtain ⟨j,i,k⟩ := u
  by_cases hj : j = j₀
  · subst j
    have hF : parameterFrameMatrix (schubertMultiplyFrameTuple j₀ M
        (schubertMultiplyFrameTuple j₀ N x)) j₀ = parameterFrameMatrix x j₀ := by
      rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq j₀ M,
        parameterFrameMatrix_schubertMultiplyFrameTuple_eq j₀ N, ← Matrix.mul_assoc, h, Matrix.one_mul]
    exact congrFun (congrFun hF i) k
  · simp [schubertMultiplyFrameTuple, hj]

theorem invertible_schubertMultiplyFrameTuple (j₀ : ρ) (M : Square n) (hM : M.det ≠ 0)
    (x : FrameTuple ρ n) (hx : ∀ j, (parameterFrameMatrix x j).det ≠ 0) :
    ∀ j, (parameterFrameMatrix (schubertMultiplyFrameTuple j₀ M x) j).det ≠ 0 := by
  intro j
  by_cases hj : j = j₀
  · subst j
    rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq, Matrix.det_mul]
    exact mul_ne_zero hM (hx j₀)
  · rw [parameterFrameMatrix_schubertMultiplyFrameTuple_ne j₀ j hj]
    exact hx j

/-- The weak larger frame incidence in the chart of a chosen smaller
position, with all other positions exact. -/
abbrev SchubertPieriMultiFrameIncidence (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n)) (j₀ : ρ)
    (s : Fin p → Fin n) :=
  {z : Gr n p × FrameTuple ρ n //
    (∀ j, (parameterFrameMatrix z.2 j).det ≠ 0) ∧
    flagPosition (grassmannianCoordinatePlane z.1) (coordinateHead n) = S₀ ∧
    (∀ j, j ≠ j₀ → flagPosition ((grassmannianCoordinatePlane z.1).map (parameterFrameMatrix z.2 j).mulVecLin)
      (coordinateHead n) = K j) ∧ CoordinateHeadSchubertIncidence (Finset.univ.image s)
      ((grassmannianCoordinatePlane z.1).map (parameterFrameMatrix z.2 j₀).mulVecLin) ∧
    GrassmannianPivotOpen (K j₀) z.1 (parameterFrameMatrix z.2 j₀)}

variable (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n)) (j₀ : ρ) (hT : (K j₀).card = p)
  (s : Fin p → Fin n)

private abbrev t := (K j₀).orderEmbOfFin hT
private abbrev Gap := PieriPivotGap s (t K j₀ hT) → ℂ

variable (hs : StrictMono s) (hLe : ∀ i, t K j₀ hT i ≤ s i)
  (hSep : ∀ i j, i < j → s i < t K j₀ hT j)

private def liftPieriMultiFrameIncidence
    (z : SchubertExactIncidence S₀ K p × Gap K j₀ hT s) :
    SchubertPieriMultiFrameIncidence S₀ K j₀ s := by
  let M : Square n := 1 + pieriPivotGapShearPart s (t K j₀ hT) z.2
  let x := schubertMultiplyFrameTuple j₀ M z.1.val.2
  have hM : M.det ≠ 0 :=
    det_one_add_pieriPivotGapShearPart_ne_zero s _ (t K j₀ hT).strictMono hSep z.2
  have hLift := lift_grassmannianPieriGap (K j₀) hT s hs hLe hSep z.1.val.1
    (parameterFrameMatrix z.1.val.2 j₀) (z.1.property.2.2 j₀) z.2
  refine ⟨(z.1.val.1, x), invertible_schubertMultiplyFrameTuple j₀ M hM _ z.1.property.1,
    z.1.property.2.1, ?_, ?_, ?_⟩
  · intro j hj
    rw [parameterFrameMatrix_schubertMultiplyFrameTuple_ne j₀ j hj]
    exact z.1.property.2.2 j
  · rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq]
    exact hLift.2.1
  · rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq]
    exact hLift.1

private def lowerPieriMultiFrameIncidence
    (z : SchubertPieriMultiFrameIncidence S₀ K j₀ s) :
    SchubertExactIncidence S₀ K p × Gap K j₀ hT s := by
  let a := grassmannianPieriGapRead (K j₀) hT s z.val.1 (parameterFrameMatrix z.val.2 j₀)
  let M : Square n := 1 - pieriPivotGapShearPart s (t K j₀ hT) a
  let x := schubertMultiplyFrameTuple j₀ M z.val.2
  have hM : M.det ≠ 0 :=
    det_one_sub_pieriPivotGapShearPart_ne_zero s _ (t K j₀ hT).strictMono hSep a
  refine ⟨⟨(z.val.1, x), invertible_schubertMultiplyFrameTuple j₀ M hM _ z.property.1,
    z.property.2.1, ?_⟩, a⟩
  intro j
  by_cases hj : j = j₀
  · subst j
    rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq]
    exact lower_grassmannianPieriGap (K j₀) hT s hs hLe hSep z.val.1 (parameterFrameMatrix z.val.2 j₀)
      z.property.2.2.2.2 z.property.2.2.2.1
  · rw [parameterFrameMatrix_schubertMultiplyFrameTuple_ne j₀ j hj]
    exact z.property.2.2.1 j hj

/-- Actual gap coordinates on the moving weak larger incidence. -/
def schubertPieriMultiFrameIncidenceHomeomorph :
    SchubertExactIncidence S₀ K p × Gap K j₀ hT s ≃ₜ SchubertPieriMultiFrameIncidence S₀ K j₀ s := by
  let f := liftPieriMultiFrameIncidence S₀ K j₀ hT s hs hLe hSep
  let g := lowerPieriMultiFrameIncidence S₀ K j₀ hT s hs hLe hSep
  let N := pieriPivotGapShearPart s (t K j₀ hT)
  have hLeft : Function.LeftInverse g f := by
    intro z
    have he : (g (f z)).2 = z.2 := by
      change grassmannianPieriGapRead (K j₀) hT s z.1.val.1
        (parameterFrameMatrix (schubertMultiplyFrameTuple j₀ (1 + N z.2) z.1.val.2) j₀) = z.2
      rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq]
      exact (lift_grassmannianPieriGap (K j₀) hT s hs hLe hSep z.1.val.1
        (parameterFrameMatrix z.1.val.2 j₀) (z.1.property.2.2 j₀) z.2).2.2
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) he
    change schubertMultiplyFrameTuple j₀ (1 - N (g (f z)).2)
      (schubertMultiplyFrameTuple j₀ (1 + N z.2) z.1.val.2) = z.1.val.2
    rw [he]
    exact schubertMultiplyFrameTuple_cancel j₀ _ _
      (pieriPivotGapShear_inverse s (t K j₀ hT) (t K j₀ hT).strictMono hSep z.2).2 _
  have hRight : Function.RightInverse g f := by
    intro z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change schubertMultiplyFrameTuple j₀ (1 + N (g z).2)
      (schubertMultiplyFrameTuple j₀ (1 - N (g z).2) z.val.2) = z.val.2
    exact schubertMultiplyFrameTuple_cancel j₀ _ _
      (pieriPivotGapShear_inverse s (t K j₀ hT) (t K j₀ hT).strictMono hSep (g z).2).1 _
  have hN : Continuous N := continuous_pieriPivotGapShearPart s (t K j₀ hT)
  have hForward : Continuous f := by
    have hW : Continuous (fun z : SchubertExactIncidence S₀ K p × Gap K j₀ hT s ↦ z.1.val.1) :=
      (continuous_fst.comp continuous_subtype_val).comp continuous_fst
    have hx : Continuous (fun z : SchubertExactIncidence S₀ K p × Gap K j₀ hT s ↦ z.1.val.2) :=
      (continuous_snd.comp continuous_subtype_val).comp continuous_fst
    have hM : Continuous (fun z : SchubertExactIncidence S₀ K p × Gap K j₀ hT s ↦ 1 + N z.2) :=
      continuous_const.add (hN.comp continuous_snd)
    exact (hW.prodMk ((continuous_schubertMultiplyFrameTuple j₀).comp (hM.prodMk hx))).subtype_mk _
  have hCoord : Continuous (fun z : SchubertPieriMultiFrameIncidence S₀ K j₀ s ↦ (g z).2) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hGap := continuousAt_grassmannianPieriGapRead (K j₀) hT s z.val.1
      (parameterFrameMatrix z.val.2 j₀) z.property.2.2.2.2
    have hInput : Continuous (fun z : SchubertPieriMultiFrameIncidence S₀ K j₀ s ↦
        (z.val.1, parameterFrameMatrix z.val.2 j₀)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_matrix fun i k ↦ (continuous_apply (j₀,i,k)).comp (continuous_snd.comp continuous_subtype_val))
    exact ContinuousAt.comp' (f := fun z : SchubertPieriMultiFrameIncidence S₀ K j₀ s ↦
      (z.val.1, parameterFrameMatrix z.val.2 j₀)) hGap hInput.continuousAt
  have hOriginal : Continuous (fun z : SchubertPieriMultiFrameIncidence S₀ K j₀ s ↦ (g z).1) := by
    have hW : Continuous (fun z : SchubertPieriMultiFrameIncidence S₀ K j₀ s ↦ z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hx : Continuous (fun z : SchubertPieriMultiFrameIncidence S₀ K j₀ s ↦ z.val.2) :=
      continuous_snd.comp continuous_subtype_val
    have hM : Continuous (fun z : SchubertPieriMultiFrameIncidence S₀ K j₀ s ↦ 1 - N (g z).2) :=
      continuous_const.sub (hN.comp hCoord)
    exact (hW.prodMk ((continuous_schubertMultiplyFrameTuple j₀).comp (hM.prodMk hx))).subtype_mk _
  exact {
    toFun := f
    invFun := g
    left_inv := hLeft
    right_inv := hRight
    continuous_toFun := hForward
    continuous_invFun := hOriginal.prodMk hCoord }

/-- Polynomial coordinates on the moving multi-frame weak incidence. -/
def schubertPieriMultiFrameParameterHomeomorph (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = S₀.card) :
    SchubertInvertibleParameters S₀ K × Gap K j₀ hT s ≃ₜ SchubertPieriMultiFrameIncidence S₀ K j₀ s :=
  ((schubertExactIncidenceHomeomorph S₀ K hS₀ hK).prodCongr (Homeomorph.refl _)).trans
    (schubertPieriMultiFrameIncidenceHomeomorph S₀ K j₀ hT s hs hLe hSep)

theorem schubertPieriMultiFrameParameterHomeomorph_frame [DecidableEq ρ] (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = S₀.card)
    (z : SchubertInvertibleParameters S₀ K × Gap K j₀ hT s) :
    (schubertPieriMultiFrameParameterHomeomorph S₀ K j₀ hT s hs hLe hSep hS₀ hK z).val.2 =
      schubertPieriGapFrameProjection (schubertFrameParameterPolynomial S₀ K) j₀ s (t K j₀ hT) (z.1.val,z.2) := by
  change schubertMultiplyFrameTuple j₀ (1 + pieriPivotGapShearPart s (t K j₀ hT) z.2)
    (schubertFrameProjection S₀ K z.1.val) = _
  funext i
  by_cases hi : i.1 = j₀
  · simp only [schubertMultiplyFrameTuple, schubertPieriGapFrameProjection, ite_eq_left hi]
    rfl
  · simp only [schubertMultiplyFrameTuple, schubertPieriGapFrameProjection, ite_eq_right hi]
    rfl

end QtSelection.LR.Horn
