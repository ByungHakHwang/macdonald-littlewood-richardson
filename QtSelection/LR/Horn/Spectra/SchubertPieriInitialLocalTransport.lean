import QtSelection.LR.Horn.Spectra.SchubertPieriInitialImplicitChart
import QtSelection.LR.Horn.Spectra.SchubertPieriFourFrameChart

/-!
# The initial residual cuts the actual four-flag incidence

On the pivot open set, the row residual is equivalent to intersection
with the moving row subspace. The associated homeomorphism transports
a local inverse of the analytic equations to the Grassmannian incidence.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m d : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ
private abbrev Invertible (y : Frames 4 n) := ∀ j, (parameterFrameMatrix y j).det ≠ 0

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p)
  {S : Finset (Fin n)} (t : SchubertAdjacentPivot (K 1) S p)
  (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n (n-p+1-d)) (c : Fin m ⊕ Unit ≃ Fin p)

private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Raw := (Params S₀ K × ℂ) × Frames 4 n
private abbrev OpenParams := (SchubertInvertibleParameters S₀ K × ℂ) × Frames 4 n
private abbrev RawInc := SchubertPieriInitialAnalyticIncidence S₀ K hK t e c
private abbrev Equation := schubertChevalleyFrameEquation (schubertFrameParameterPolynomial S₀ K) 1
  (t.s t.pivot) (t.t t.pivot) (chevalleyDropRowFrame (n := n))
private abbrev Pivot (z : Raw S₀ K) : Prop :=
  (schubertPieriInitialRowMatrix S₀ K hK t e c z).toBlocks₁₁.det ≠ 0
private abbrev Residual (z : Raw S₀ K) :=
  pieriRowCutResidual (schubertPieriInitialRowMatrix S₀ K hK t e c z)
private def rawValue (u : OpenParams S₀ K) : Raw S₀ K := ((u.1.1.val,u.1.2),u.2)
private abbrev RawOpen : Set (RawInc S₀ K hK t e c) :=
  {z | Invertible z.val.2 ∧ Pivot S₀ K hK t e c z.val}
private abbrev ParamInc := {u : OpenParams S₀ K // Equation S₀ K t (rawValue S₀ K u) = 0 ∧
  Residual S₀ K hK t e c (rawValue S₀ K u) = 0 ∧ Invertible u.2 ∧
    Pivot S₀ K hK t e c (rawValue S₀ K u)}

private theorem continuous_rawValue : Continuous (rawValue S₀ K) :=
  (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk
    (continuous_snd.comp continuous_fst)).prodMk continuous_snd

private theorem parameter_invertible (u : Raw S₀ K) (hEq : Equation S₀ K t u = 0) (hInv : Invertible u.2) :
    ∀ j, (parameterFrameMatrix (schubertFrameProjection S₀ K u.1.1) j).det ≠ 0 := by
  have h : schubertTransvectFrameTuple (1 : Fin 3) (t.s t.pivot) (t.t t.pivot) u.1.2
      (schubertFrameProjection S₀ K u.1.1) = chevalleyDropRowFrame u.2 := sub_eq_zero.mp hEq
  intro j
  have hd : (parameterFrameMatrix (chevalleyDropRowFrame u.2) j).det ≠ 0 := by
    fin_cases j
    · exact hInv 0
    · exact hInv 1
    · exact hInv 3
  rw [← h, det_parameterFrameMatrix_schubertTransvectFrameTuple _ _ _ _ t.lt_pivot.ne.symm] at hd
  exact hd

private def rawOpenHomeomorph :
    RawOpen S₀ K hK t e c ≃ₜ ParamInc S₀ K hK t e c where
  toFun u := ⟨((⟨u.val.val.1.1,
    parameter_invertible S₀ K t u.val.val u.val.property.1 u.property.1⟩,u.val.val.1.2),u.val.val.2),
    u.val.property.1,u.val.property.2,u.property.1,u.property.2⟩
  invFun u := ⟨⟨rawValue S₀ K u.val,u.property.1,u.property.2.1⟩,u.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun u : RawOpen S₀ K hK t e c ↦ u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((((continuous_fst.comp continuous_fst).comp h).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_fst).comp h)).prodMk (continuous_snd.comp h)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_rawValue S₀ K).comp continuous_subtype_val

variable (hS₀ : S₀.card = p)

private abbrev Adjacent := SchubertAdjacentFrameIncidence S₀ K (1 : Fin 3) t
private abbrev H := schubertChevalleyParameterHomeomorph S₀ K 1 t hS₀ hK

private abbrev PlaneCut := {z : Adjacent S₀ K t × Frames 4 n //
  z.1.val.2 = chevalleyDropRowFrame z.2 ∧
  grassmannianCoordinatePlane z.1.val.1 ⊓
    (coordinateHead n (n-p+1-d)).comap (parameterFrameMatrix z.2 2).mulVecLin ≠ ⊥ ∧ Invertible z.2}

private def planeCutRaw (u : PlaneCut (d := d) S₀ K t) : Raw S₀ K :=
  rawValue S₀ K ((H S₀ K hK t hS₀).symm u.val.1,u.val.2)

private theorem continuous_planeCutRaw : Continuous (planeCutRaw (d := d) S₀ K hK t hS₀) :=
  (continuous_rawValue S₀ K).comp
    (((H S₀ K hK t hS₀).symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))

set_option maxHeartbeats 1400000 in
private def parameterHomeomorph :
    ParamInc S₀ K hK t e c ≃ₜ {u : PlaneCut (d := d) S₀ K t //
      Pivot S₀ K hK t e c (planeCutRaw S₀ K hK t hS₀ u)} := by
  let H₀ := H S₀ K hK t hS₀
  let E := H₀.prodCongr (Homeomorph.refl (Frames 4 n))
  let P (z : Adjacent S₀ K t × Frames 4 n) : Raw S₀ K :=
    rawValue S₀ K (H₀.symm z.1,z.2)
  let A (z : Adjacent S₀ K t × Frames 4 n) : Prop :=
    z.1.val.2 = chevalleyDropRowFrame z.2 ∧
    grassmannianCoordinatePlane z.1.val.1 ⊓ (coordinateHead n (n-p+1-d)).comap
      (parameterFrameMatrix z.2 2).mulVecLin ≠ ⊥ ∧ Invertible z.2
  let T := {z : Adjacent S₀ K t × Frames 4 n // A z ∧ Pivot S₀ K hK t e c (P z)}
  have hP (u : OpenParams S₀ K) : P (E u) = rawValue S₀ K u := by
    change rawValue S₀ K (H₀.symm (H₀ u.1),u.2) = rawValue S₀ K u
    rw [H₀.symm_apply_apply]
  have hE : ParamInc S₀ K hK t e c ≃ₜ T := E.subtype (by
    intro u
    let w := H₀ u.1
    let y := u.2
    let v := rawValue S₀ K u
    have hEq : Equation S₀ K t v = 0 ↔ w.val.2 = chevalleyDropRowFrame y := by
      change _ - _ = 0 ↔ _
      rw [sub_eq_zero, schubertChevalleyParameterHomeomorph_frame S₀ K 1 t hS₀ hK]
      rfl
    have hRow (hFrames : w.val.2 = chevalleyDropRowFrame y) (hInv : Invertible y)
        (hBlock : Pivot S₀ K hK t e c v) :
        Residual S₀ K hK t e c v = 0 ↔ grassmannianCoordinatePlane w.val.1 ⊓
          (coordinateHead n (n-p+1-d)).comap (parameterFrameMatrix y 2).mulVecLin ≠ ⊥ := by
      let A₀ := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval u.1.1.val)
      let B := schubertPieriStageShiftedColumns S₀ K hK t (u.1.1.val,u.1.2)
      let N := Matrix.transvection (t.s t.pivot) (t.t t.pivot) u.1.2
      have hB : B.submatrix t.t id = 1 :=
        schubertPieriStageShiftedColumns_pivot S₀ K hK t _
      have hInj : Function.Injective B.mulVecLin := by
        intro v w he
        funext j
        have hRead := normalized_matrix_mulVec_read t.t B hB
        exact (hRead v j).symm.trans ((congrFun he _).trans (hRead w j))
      have hFrame : parameterFrameMatrix y 1 =
          N * parameterFrameMatrix (schubertFrameProjection S₀ K u.1.1.val) 1 := by
        have h := congrArg (fun y' : Frames 3 n ↦ parameterFrameMatrix y' 1) hFrames
        rw [schubertChevalleyParameterHomeomorph_frame S₀ K 1 t hS₀ hK] at h
        -- Explicit arguments avoid a 32 s unification of the frame tuple.
        change parameterFrameMatrix (schubertTransvectFrameTuple (1 : Fin 3) (t.s t.pivot) (t.t t.pivot) u.1.2
          (schubertFrameProjection S₀ K u.1.1.val)) 1 = _ at h
        rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq, parameterFrameMatrix_chevalleyDropRowFrame_one] at h
        exact h.symm
      have hBase := range_eval_schubertFrameImageColumnPolynomial S₀ K hS₀ hK 1 u.1.1
      change A₀.mulVecLin.range = (grassmannianCoordinatePlane w.val.1).map
        (parameterFrameMatrix (schubertFrameProjection S₀ K u.1.1.val) 1).mulVecLin at hBase
      have hRange : B.mulVecLin.range = (grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix y 1).mulVecLin := by
        rw [show B = N * A₀ from schubertPieriStageShiftedColumns_eq_transvection S₀ K hK t _,
          range_mulVecLin_mul, hBase,hFrame,Matrix.mulVecLin_mul,Submodule.map_comp]
      exact (exists_ne_zero_mulVec_eq_zero_iff_pieriRowCutResidual _ hBlock).symm.trans
        (exists_ne_zero_pieriRowCutMatrix_mulVec_eq_zero_iff e c _ _ (hInv 1) B hInj
          (grassmannianCoordinatePlane w.val.1) hRange)
    change (_ = 0 ∧ _ = 0 ∧ Invertible y ∧ _) ↔ A (E u) ∧ Pivot S₀ K hK t e c (P (E u))
    rw [hP]
    change (_ = 0 ∧ _ = 0 ∧ Invertible y ∧ _) ↔
      ((w.val.2 = chevalleyDropRowFrame y ∧ _ ≠ ⊥ ∧ Invertible y) ∧ _)
    exact ⟨fun h ↦ ⟨⟨hEq.mp h.1,(hRow (hEq.mp h.1) h.2.2.1 h.2.2.2).mp h.2.1,h.2.2.1⟩,h.2.2.2⟩,
      fun h ↦ ⟨hEq.mpr h.1.1,(hRow h.1.1 h.1.2.2 h.2).mpr h.1.2.1,h.1.2.2,h.2⟩⟩)
  exact hE.trans
    { toFun := fun u ↦ ⟨⟨u.val,u.property.1⟩,u.property.2⟩
      invFun := fun u ↦ ⟨u.val.val,u.val.property,u.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

private def adjacentAsMultiFrame :
    Adjacent S₀ K t ≃ₜ SchubertPieriMultiFrameIncidence S₀ K (1 : Fin 3) t.s := by
  have hImage : Finset.univ.image t.s = S := image_orderEmbOfFin_univ S t.largeCard
  let f (z : Adjacent S₀ K t) : SchubertPieriMultiFrameIncidence S₀ K (1 : Fin 3) t.s := ⟨z.val,by
    refine ⟨z.property.1,z.property.2.1,z.property.2.2.1,?_,z.property.2.2.2.2⟩
    rw [hImage]
    exact z.property.2.2.2.1⟩
  let g (z : SchubertPieriMultiFrameIncidence S₀ K (1 : Fin 3) t.s) : Adjacent S₀ K t := ⟨z.val,by
    refine ⟨z.property.1,z.property.2.1,z.property.2.2.1,?_,z.property.2.2.2.2⟩
    exact (congrArg (fun T ↦ CoordinateHeadSchubertIncidence T
      ((grassmannianCoordinatePlane z.val.1).map (parameterFrameMatrix z.val.2 1).mulVecLin))
      hImage) ▸ z.property.2.2.2.1⟩
  exact {
    toFun := f
    invFun := g
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }

private def planeCutHomeomorph (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape d) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2) :
    PlaneCut (d := d) S₀ K t ≃ₜ chevalleyRelativeOpen L (K 1) p := by
  let E := (adjacentAsMultiFrame S₀ K t).prodCongr (Homeomorph.refl (Frames 4 n))
  let F : PlaneCut (d := d) S₀ K t ≃ₜ SchubertPieriFourFrameIncidence S₀ K t.s d :=
    E.subtype (fun _ ↦ Iff.rfl)
  exact F.trans (schubertPieriFourFrameIncidenceHomeomorph S₀ K t.s L hp hp₀ R hR hRef h0
    (h1.trans (image_orderEmbOfFin_univ S t.largeCard).symm) h2 h3)

/-- Transfer the local inverse of the initial raw row residual to the
actual four-frame incidence. -/
theorem exists_openPartialHomeomorph_schubertPieriInitialIncidence
    (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape d) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (u : RawInc S₀ K hK t e c) (hInv : Invertible u.val.2) (hPivot : Pivot S₀ K hK t e c u.val)
    (U : OpenPartialHomeomorph (RawInc S₀ K hK t e c) (Frames 4 n))
    (hu : u ∈ U.source) (hU : EqOn U (fun z : RawInc S₀ K hK t e c ↦ z.val.2) U.source) :
    ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
      (∃ w ∈ V.source, w.val =
        ((H S₀ K hK t hS₀ (⟨u.val.1.1,parameter_invertible S₀ K t u.val u.property.1 hInv⟩,u.val.1.2)).val.1,u.val.2)) ∧
      EqOn V (fun w : headFlagIncidenceSet L p ↦ w.val.2) V.source := by
  let C := RawInc S₀ K hK t e c
  let O := RawOpen S₀ K hK t e c
  let E := planeCutHomeomorph S₀ K t L hp hp₀ R hR hRef h0 h1 h2 h3
  let T : Set (chevalleyRelativeOpen L (K 1) p) := {z | Pivot S₀ K hK t e c
    (planeCutRaw S₀ K hK t hS₀ (E.symm z))}
  have hO : IsOpen O := ((isOpen_invertible_parameterFrames (n := n) (ρ := Fin 4)).preimage
    (continuous_snd.comp continuous_subtype_val)).inter
    ((isOpen_schubertPieriInitialRowPivot S₀ K hK t e c).preimage continuous_subtype_val)
  have hT : IsOpen T := (isOpen_schubertPieriInitialRowPivot S₀ K hK t e c).preimage
    ((continuous_planeCutRaw S₀ K hK t hS₀).comp E.symm.continuous)
  let J : O ≃ₜ T := (rawOpenHomeomorph S₀ K hK t e c).trans
    ((parameterHomeomorph S₀ K hK t e c hS₀).trans
      (E.subtype fun z ↦ by
        change Pivot S₀ K hK t e c (planeCutRaw S₀ K hK t hS₀ z) ↔
          Pivot S₀ K hK t e c (planeCutRaw S₀ K hK t hS₀ (E.symm (E z)))
        rw [E.symm_apply_apply]))
  let z : O := ⟨u,hInv,hPivot⟩
  obtain ⟨V,hV,hVeq⟩ := exists_openPartialHomeomorph_of_open_subtype_homeomorph hO hT J
    (fun x : C ↦ x.val.2) (fun w : chevalleyRelativeOpen L (K 1) p ↦ w.val.val.2)
    (fun _ ↦ rfl) z U hu hU
  let X := chevalleyRelativeOpen L (K 1) p
  let _ : Nonempty X := ⟨(J z).val⟩
  let I := (isOpen_chevalleyRelativeOpen L (K 1) hp).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (fun w : X ↦ w.val)
  let W := I.symm.trans V
  have hZI : (J z).val ∈ I.source := by simp [I]
  have hTarget : (J z).val.val ∈ I.target := I.map_source hZI
  have hBack : I.symm (J z).val.val = (J z).val := I.left_inv hZI
  refine ⟨W,⟨(J z).val.val,?_,rfl⟩,?_⟩
  · simpa [W,OpenPartialHomeomorph.trans_source,hTarget,hBack] using hV
  · intro w hw
    have hW : w ∈ I.target ∧ I.symm w ∈ V.source := by simpa [W,OpenPartialHomeomorph.trans_source] using hw
    change V (I.symm w) = w.val.2
    exact (hVeq hW.2).trans (congrArg (fun p : headFlagIncidenceSet L _ ↦ p.val.2) (I.right_inv hW.1))

end QtSelection.LR.Horn
