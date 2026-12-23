import QtSelection.LR.Horn.Spectra.SchubertTopologicalCell
import QtSelection.LR.Horn.Spectra.SchubertFrameFiberEquiv
import QtSelection.LR.Horn.Spectra.SchubertGenericFiniteness
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Topological parametrization of exact Schubert incidence

The polynomial frame parameters give a homeomorphism onto the exact
incidence with invertible frames. The inverse reads the two normalized
cell frames and then reads the permitted entries of each frame block.
-/

noncomputable section

open scoped Matrix
open Topology

namespace QtSelection.LR.Horn

private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev FrameTuple (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

variable {n r : ℕ} {ρ : Type*}

/-- The projection from exact Schubert incidence parameters to the frame entries. -/
def schubertFrameProjection (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (z : SchubertFrameVariable S T → ℂ) : FrameTuple ρ n :=
  fun i ↦ MvPolynomial.eval z (schubertFrameParameterPolynomial S T i)

/-- The parameters whose frame tuple is invertible. -/
abbrev SchubertInvertibleParameters (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) :=
  {z : SchubertFrameVariable S T → ℂ // ∀ j, (parameterFrameMatrix (schubertFrameProjection S T z) j).det ≠ 0}

/-- A plane and an invertible tuple of frames with the indicated exact positions. -/
abbrev SchubertExactIncidence (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) (r : ℕ) :=
  {p : GrassmannianSpace (Space n) r × FrameTuple ρ n //
    (∀ j, (parameterFrameMatrix p.2 j).det ≠ 0) ∧
      flagPosition (grassmannianCoordinatePlane p.1) (coordinateHead n) = S ∧ ∀ j,
        flagPosition ((grassmannianCoordinatePlane p.1).map (parameterFrameMatrix p.2 j).mulVecLin)
          (coordinateHead n) = T j}

private theorem continuous_frameMatrix (j : ρ) :
    Continuous (fun y : FrameTuple ρ n ↦ parameterFrameMatrix y j) :=
  continuous_pi (fun i ↦ continuous_pi (fun k ↦ continuous_apply (j,i,k)))

theorem continuous_schubertFrameProjection (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) :
    Continuous (schubertFrameProjection S T) :=
  continuous_pi fun i ↦ MvPolynomial.continuous_eval (schubertFrameParameterPolynomial S T i)

theorem isOpen_schubertInvertibleParameters [Finite ρ] (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) :
    IsOpen {z : SchubertFrameVariable S T → ℂ | ∀ j, (parameterFrameMatrix (schubertFrameProjection S T z) j).det ≠ 0} := by
  classical
  rw [show {z : SchubertFrameVariable S T → ℂ | ∀ j, (parameterFrameMatrix (schubertFrameProjection S T z) j).det ≠ 0} =
    (⋂ j : ρ, {z : SchubertFrameVariable S T → ℂ |
      (parameterFrameMatrix (schubertFrameProjection S T z) j).det ≠ 0}) from by ext z; simp]
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_ne_fun (((continuous_frameMatrix j).comp (continuous_schubertFrameProjection S T)).matrix_det)
    continuous_const

private theorem frameFiber_plane_eq (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (hCard : ∀ j, (T j).card = S.card) (x : FrameTuple ρ n)
    (hDet : ∀ j, (parameterFrameMatrix x j).det ≠ 0)
    (z : {z : SchubertFrameVariable S T → ℂ // schubertFrameProjection S T z = x}) :
    (schubertFramePositionFiberEquiv S T hCard x hDet z).val = schubertParameterPlane S T z.val := rfl

private def toExactIncidence (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (hS : S.card = r) (hT : ∀ j, (T j).card = S.card)
    (z : SchubertInvertibleParameters S T) : SchubertExactIncidence S T r := by
  let W := grassmannianSchubertPlane S hS (z.val ∘ Sum.inl)
  let x := schubertFrameProjection S T z.val
  let V := schubertFramePositionFiberEquiv S T hT x z.property ⟨z.val, rfl⟩
  have hEq : grassmannianCoordinatePlane W = V.val :=
    (grassmannianCoordinatePlane_schubertPlane S hS _).trans (frameFiber_plane_eq S T hT x z.property ⟨z.val, rfl⟩).symm
  refine ⟨(W, x), z.property, ?_, ?_⟩
  · rw [hEq]
    exact V.property.1
  · intro j
    rw [hEq]
    exact V.property.2 j

private theorem continuous_toExactIncidence (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (hS : S.card = r) (hT : ∀ j, (T j).card = S.card) : Continuous (toExactIncidence S T hS hT) := by
  apply Continuous.subtype_mk
  exact ((continuous_grassmannianSchubertPlane S hS).comp
    (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp continuous_subtype_val)).prodMk
    ((continuous_schubertFrameProjection S T).comp continuous_subtype_val)

private def parameterFromExact (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (p : SchubertExactIncidence S T r) : SchubertFrameVariable S T → ℂ :=
  let a := grassmannianSchubertEntries S p.val.1 1
  let b (j : ρ) := grassmannianSchubertEntries (T j) p.val.1 (parameterFrameMatrix p.val.2 j)
  let B (j : ρ) : Square n := (1 - schubertCellShearPart (T j) (b j)) *
    parameterFrameMatrix p.val.2 j * schubertCellShear S a
  Sum.elim a (fun u ↦ Sum.elim (b u.1) (fun i : SchubertFrameEntry S (T u.1) ↦ B u.1 i.val.1 i.val.2) u.2)

private theorem continuous_cellShearPart (S : Finset (Fin n)) : Continuous (schubertCellShearPart S) := by
  refine continuous_pi (fun i ↦ continuous_pi (fun j ↦ ?_))
  by_cases hj : j ∈ S
  · by_cases hi : i ∈ S
    · simpa only [schubertCellShearPart, Matrix.of_apply, dite_eq_left hj, ite_eq_left hi] using continuous_const
    · simp only [schubertCellShearPart, Matrix.of_apply, dite_eq_left hj, ite_eq_right hi]
      exact (continuous_schubertCellMatrix S).matrix_elem i ⟨j, hj⟩
  · simpa only [schubertCellShearPart, Matrix.of_apply, dite_eq_right hj] using continuous_const

private theorem continuous_parameterFromExact (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) :
    Continuous (parameterFromExact S T (r := r)) := by
  let a (p : SchubertExactIncidence S T r) := grassmannianSchubertEntries S p.val.1 1
  let b (j : ρ) (p : SchubertExactIncidence S T r) :=
    grassmannianSchubertEntries (T j) p.val.1 (parameterFrameMatrix p.val.2 j)
  have hW : Continuous (fun p : SchubertExactIncidence S T r ↦ p.val.1) := continuous_fst.comp continuous_subtype_val
  have hM (j : ρ) : Continuous (fun p : SchubertExactIncidence S T r ↦ parameterFrameMatrix p.val.2 j) :=
    (continuous_frameMatrix j).comp (continuous_snd.comp continuous_subtype_val)
  have ha : Continuous a := continuous_iff_continuousAt.mpr (fun p ↦ by
    have h := continuousAt_grassmannianSchubertEntries S p.val.1 1 (by
      simpa only [Matrix.mulVecLin_one, Submodule.map_id] using p.property.2.1)
    exact ContinuousAt.comp' (f := fun p : SchubertExactIncidence S T r ↦ (p.val.1, (1 : Square n))) h
      (hW.prodMk continuous_const).continuousAt)
  have hb (j : ρ) : Continuous (b j) := continuous_iff_continuousAt.mpr (fun p ↦ by
    have h := continuousAt_grassmannianSchubertEntries (T j) p.val.1 (parameterFrameMatrix p.val.2 j) (p.property.2.2 j)
    exact ContinuousAt.comp' (f := fun p : SchubertExactIncidence S T r ↦ (p.val.1, parameterFrameMatrix p.val.2 j)) h
      (hW.prodMk (hM j)).continuousAt)
  have hB (j : ρ) : Continuous (fun p ↦ (1 - schubertCellShearPart (T j) (b j p)) *
      parameterFrameMatrix p.val.2 j * schubertCellShear S (a p)) :=
    ((continuous_const.sub ((continuous_cellShearPart (T j)).comp (hb j))).mul (hM j)).mul
      (continuous_const.add ((continuous_cellShearPart S).comp ha))
  apply continuous_pi
  rintro (i | ⟨j, i | i⟩)
  · exact (continuous_apply i).comp ha
  · exact (continuous_apply i).comp (hb j)
  · exact ((continuous_apply i.val.2).comp (continuous_apply i.val.1)).comp (hB j)

private theorem parameterFromExact_spec (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (p : SchubertExactIncidence S T r) :
    schubertParameterPlane S T (parameterFromExact S T p) = grassmannianCoordinatePlane p.val.1 ∧
      schubertFrameProjection S T (parameterFromExact S T p) = p.val.2 := by
  let W : CoordinateSchubertCell S := ⟨grassmannianCoordinatePlane p.val.1, p.property.2.1⟩
  let F (j : ρ) := parameterFrameMatrix p.val.2 j
  let Z (j : ρ) : CoordinateSchubertCell (T j) := ⟨W.val.map (F j).mulVecLin, p.property.2.2 j⟩
  let a := grassmannianSchubertEntries S p.val.1 1
  let b (j : ρ) := grassmannianSchubertEntries (T j) p.val.1 (F j)
  have ha : a = (coordinateSchubertCellEquiv S).symm W := by
    have h : ((grassmannianCoordinatePlane p.val.1).map ((1 : Square n)).mulVecLin) = W.val := by
      rw [Matrix.mulVecLin_one, Submodule.map_id]
    exact (grassmannianSchubertEntries_eq S p.val.1 1 (h.symm ▸ W.property)).trans
      (congrArg (coordinateSchubertCellEquiv S).symm (Subtype.ext h))
  have hb (j : ρ) : b j = (coordinateSchubertCellEquiv (T j)).symm (Z j) :=
    grassmannianSchubertEntries_eq (T j) p.val.1 (F j) (p.property.2.2 j)
  have hA : (parameterFromExact S T p ∘ Sum.inl) = a := rfl
  refine ⟨?_, funext (fun u ↦ ?_)⟩
  · unfold schubertParameterPlane
    rw [hA, ha]
    exact congrArg Subtype.val ((coordinateSchubertCellEquiv S).apply_symm_apply W)
  · let j := u.1
    obtain ⟨a', b', z', ha', hb', hFact⟩ := exists_schubertCellFrameParameters W (Z j) (F j) le_rfl
    have hAEq : a' = a := by
      rw [ha]
      exact (coordinateSchubertCellEquiv S).injective
        ((Subtype.ext ha').trans ((coordinateSchubertCellEquiv S).apply_symm_apply W).symm)
    have hBEq : b' = b j := by
      rw [hb]
      exact (coordinateSchubertCellEquiv (T j)).injective
        ((Subtype.ext hb').trans ((coordinateSchubertCellEquiv (T j)).apply_symm_apply (Z j)).symm)
    subst a' b'
    have hBlock : (1 - schubertCellShearPart (T j) (b j)) * F j * schubertCellShear S a =
        schubertFrameBlockMatrix S (T j) z' := by
      rw [hFact]
      calc
        _ = ((1 - schubertCellShearPart (T j) (b j)) * schubertCellShear (T j) (b j)) *
              schubertFrameBlockMatrix S (T j) z' * ((1 - schubertCellShearPart S a) * schubertCellShear S a) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [sub_mul_schubertCellShear, sub_mul_schubertCellShear, Matrix.one_mul, Matrix.mul_one]
    have hZ : (fun i : SchubertFrameEntry S (T j) ↦ parameterFromExact S T p (Sum.inr ⟨j, Sum.inr i⟩)) = z' := by
      funext i
      exact (congrArg (fun B : Square n ↦ B i.val.1 i.val.2) hBlock).trans (by
        simp only [schubertFrameBlockMatrix, Matrix.of_apply, dite_eq_left i.property]
        exact congrArg z' (Subtype.ext (Prod.eta _)))
    have hEval := eval_parameterPolynomial S T (parameterFromExact S T p) j
    rw [hA, hZ] at hEval
    change Matrix.of (fun i k ↦ MvPolynomial.eval (parameterFromExact S T p)
      (schubertFrameParameterPolynomial S T (j,i,k))) =
        schubertCellShear (T j) (b j) * schubertFrameBlockMatrix S (T j) z' * (1 - schubertCellShearPart S a) at hEval
    rw [← hFact] at hEval
    exact congrArg (fun M : Square n ↦ M u.2.1 u.2.2) hEval

private theorem injective_toExactIncidence (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (hS : S.card = r) (hT : ∀ j, (T j).card = S.card) : Function.Injective (toExactIncidence S T hS hT) := by
  intro z w h
  let x := schubertFrameProjection S T z.val
  have hProj : schubertFrameProjection S T w.val = x := (congrArg (fun p : SchubertExactIncidence S T r ↦ p.val.2) h).symm
  let E := schubertFramePositionFiberEquiv S T hT x z.property
  let z' : {z : SchubertFrameVariable S T → ℂ // schubertFrameProjection S T z = x} := ⟨z.val, rfl⟩
  let w' : {z : SchubertFrameVariable S T → ℂ // schubertFrameProjection S T z = x} := ⟨w.val, hProj⟩
  have hPlane : schubertParameterPlane S T z'.val = schubertParameterPlane S T w'.val := by
    have he := congrArg (fun p : SchubertExactIncidence S T r ↦ grassmannianCoordinatePlane p.val.1) h
    change grassmannianCoordinatePlane (grassmannianSchubertPlane S hS (z.val ∘ Sum.inl)) =
      grassmannianCoordinatePlane (grassmannianSchubertPlane S hS (w.val ∘ Sum.inl)) at he
    rw [grassmannianCoordinatePlane_schubertPlane, grassmannianCoordinatePlane_schubertPlane] at he
    exact he
  have hEq : E z' = E w' := Subtype.ext ((frameFiber_plane_eq S T hT x z.property z').trans
    (hPlane.trans (frameFiber_plane_eq S T hT x z.property w').symm))
  exact Subtype.ext (congrArg (fun u : {z : SchubertFrameVariable S T → ℂ // schubertFrameProjection S T z = x} ↦ u.val)
    (E.injective hEq))

/-- The invertible polynomial parameter chart is homeomorphic to the
exact incidence stratum in the compact Grassmannian times frame space. -/
def schubertExactIncidenceHomeomorph (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (hS : S.card = r) (hT : ∀ j, (T j).card = S.card) :
    SchubertInvertibleParameters S T ≃ₜ SchubertExactIncidence S T r := by
  let f := toExactIncidence S T hS hT
  have hInj := injective_toExactIncidence S T hS hT
  let g (p : SchubertExactIncidence S T r) : SchubertInvertibleParameters S T :=
    ⟨parameterFromExact S T p, fun j ↦ (parameterFromExact_spec S T p).2.symm ▸ p.property.1 j⟩
  have hRight : Function.RightInverse g f := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · apply grassmannianCoordinatePlane_injective
      change grassmannianCoordinatePlane (grassmannianSchubertPlane S hS (parameterFromExact S T p ∘ Sum.inl)) = _
      rw [grassmannianCoordinatePlane_schubertPlane]
      exact (parameterFromExact_spec S T p).1
    · exact (parameterFromExact_spec S T p).2
  exact {
    toFun := f
    invFun := g
    left_inv := fun z ↦ hInj (hRight (f z))
    right_inv := hRight
    continuous_toFun := continuous_toExactIncidence S T hS hT
    continuous_invFun := (continuous_parameterFromExact S T).subtype_mk _ }

theorem schubertExactIncidenceHomeomorph_frame (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (hS : S.card = r) (hT : ∀ j, (T j).card = S.card) (z : SchubertInvertibleParameters S T) :
    (schubertExactIncidenceHomeomorph S T hS hT z).val.2 = schubertFrameProjection S T z.val := rfl

end QtSelection.LR.Horn
