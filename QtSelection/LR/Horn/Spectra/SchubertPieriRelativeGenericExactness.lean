import QtSelection.LR.Horn.Spectra.SchubertPieriWordDegree
import QtSelection.LR.Horn.Spectra.SchubertPieriRelativeBoundaryExclusion
import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceTopology

/-!
# Generic exact positions for a relative Pieri branch

When the omitted rows lie above the surviving coordinates, every weak
solution of the relative row condition has the demanded positions on one
principal open. This includes exactness in the reference flag and both
retained outer flags.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Planes (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

variable {n p : ℕ}

private theorem finrank_coordinatePlane (w : Planes n p) :
    Module.finrank ℂ (grassmannianCoordinatePlane w) = p :=
  ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).finrank_map_eq w.val).trans w.property

private theorem exists_principal_open_no_pieriRelativePattern
    (K T : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p) (hT : ∀ j, (T j).card = p)
    (S : Finset (Fin n)) (hS : S.card = p) (hp : p ≤ n)
    (hPrefix : ∀ j a, a ≤ n → (K j ∩ spectralPrefix n a).card ≤ (T j ∩ spectralPrefix n a).card)
    (hNe : (S,T) ≠ (terminalSchubertReference n p,K))
    (a b : Fin p → Fin n) (ha : StrictAnti a) (hB : K 1 = pieriWordHeadPositions b)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (O : Finset (Fin n)) (hDisjoint : Disjoint (Finset.univ.image a) O)
    (hO : ∀ (i : Fin p) (r : Fin n), b i ≤ r → r ∉ (Finset.univ.image a) ∪ O → ∀ o ∈ O, b i < o)
    (hDimension : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) =
      Fintype.card (Fin 3 × Fin n × Fin n) + O.card)
    (L : ℕ) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : SchubertFrameVariable S T → ℂ, MvPolynomial.eval (schubertFrameProjection S T x) f ≠ 0 →
        let B := (schubertFrameImageColumnPolynomial S T hT 1).map (MvPolynomial.eval x)
        (B.mulVecLin.range.map (pieriReverseRead n) ⊓ pieriTail ℂ n L) ⊓
          flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ = ⊥ := by
  let c (i : Fin p) := ((T 1).orderEmbOfFin (hT 1) i).rev
  have hc : StrictAnti c := fun _ _ h ↦ Fin.rev_lt_rev.mpr (((T 1).orderEmbOfFin (hT 1)).strictMono h)
  have hb : StrictAnti b := fun _ _ h ↦ hInter.strictAnti h
  have hSlots : ∀ i, (T 1).orderEmbOfFin (hT 1) i = (c i).rev := fun i ↦ (Fin.rev_rev _).symm
  have hC : pieriWordHeadPositions c = T 1 := by
    unfold pieriWordHeadPositions
    simp_rw [← hSlots]
    exact image_orderEmbOfFin_univ _ _
  have hDom : ∀ i, b i ≤ c i := by
    have hSlotsB : (K 1).orderEmbOfFin (hK 1) = fun i ↦ (b i).rev := by
      symm
      apply Finset.orderEmbOfFin_unique (hK 1)
      · intro i
        rw [hB]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · intro i j hij
        exact Fin.rev_lt_rev.mpr (hb hij)
    intro i
    apply Fin.rev_le_rev.mp
    rw [← hSlots i, ← congrFun hSlotsB i]
    apply slotwise_le_of_prefix_card_le _ _ ((T 1).orderEmbOfFin (hT 1)).strictMono
      ((K 1).orderEmbOfFin (hK 1)).strictMono _ i
    intro k hk
    rw [image_orderEmbOfFin_univ, image_orderEmbOfFin_univ]
    exact hPrefix 1 k hk
  have hDegRef : (pi S).card ≤ (pi (terminalSchubertReference n p)).card := by
    rw [card_pi_terminalSchubertReference hp]
    have h := card_pi_add_compl S
    rw [hS, Finset.card_compl, Fintype.card_fin, hS] at h
    omega
  have hPi (j : Fin 3) : pi (T j) ≤ pi (K j) :=
    pi_le_of_prefix_card_le ((hT j).trans (hK j).symm) (hPrefix j)
  have hDegree (j : Fin 3) : (pi (T j)).card ≤ (pi (K j)).card := Finset.card_le_card (hPi j)
  have hStrict (j : Fin 3) (h : T j ≠ K j) : (pi (T j)).card < (pi (K j)).card := by
    apply Finset.card_lt_card
    exact lt_of_le_of_ne (hPi j) fun he ↦ h (eq_of_pi_eq_of_card_eq (YoungDiagram.ext he) ((hT j).trans (hK j).symm))
  have hMiddle := card_pi_pieriWordHeadPositions_add_displacement b c hb hc hDom
  rw [hC, ← hB] at hMiddle
  have hDimensionLe := card_schubertFrameVariable_add_middle_displacement_le S _ K T hS
    (card_terminalSchubertReference hp) hK hT hDegRef (hDegree 0) (hDegree 2) hMiddle
  rw [hDimension] at hDimensionLe
  have hProper : c ≠ b ∨ Fintype.card (SchubertFrameVariable S T) +
      (∑ i, ((c i).val-(b i).val)) < Fintype.card (Fin 3 × Fin n × Fin n) + O.card := by
    by_cases hbc : c = b
    · right
      have hMid : T 1 = K 1 := hC.symm.trans ((congrArg pieriWordHeadPositions hbc).trans hB.symm)
      have hDiff : (pi S).card < (pi (terminalSchubertReference n p)).card ∨
          (pi (T 0)).card < (pi (K 0)).card ∨ (pi (T 2)).card < (pi (K 2)).card := by
        by_contra! h
        have hRef : S = terminalSchubertReference n p := eq_terminalCoordinatePosition_of_card_pi_eq S hS
          ((le_antisymm hDegRef h.1).trans (card_pi_terminalSchubertReference hp))
        have h₀ : T 0 = K 0 := by by_contra he; exact (not_lt_of_ge h.2.1) (hStrict 0 he)
        have h₂ : T 2 = K 2 := by by_contra he; exact (not_lt_of_ge h.2.2) (hStrict 2 he)
        exact hNe (Prod.ext hRef (funext fun j ↦ by fin_cases j <;> assumption))
      rw [← hDimension]
      have h₀ := hDegree 0
      have h₂ := hDegree 2
      simp only [card_schubertFrameVariable,hS,card_terminalSchubertReference hp,Finset.card_compl,
        Fintype.card_fin,hK,hT,Fin.sum_univ_three,hbc,Nat.sub_self,Finset.sum_const_zero,hMid]
      omega
    · exact Or.inl hbc
  exact exists_principal_open_no_pieriRelativeBoundary_cell S T hT a b c ha hc hInter hDom hSlots
    O hDisjoint (fun i hi ↦ hO i (c i) (hDom i) hi) hDimensionLe hProper L

/-- Weak relative incidence at generic retained frames is exact in all
four coordinate positions, including the reference plane chart. -/
theorem exists_principal_open_exact_pieriRelativeIncidence
    (K : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p) (hp : p ≤ n)
    (a b : Fin p → Fin n) (ha : StrictAnti a) (hB : K 1 = pieriWordHeadPositions b)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (O : Finset (Fin n)) (hDisjoint : Disjoint (Finset.univ.image a) O)
    (hO : ∀ (i : Fin p) (r : Fin n), b i ≤ r → r ∉ (Finset.univ.image a) ∪ O → ∀ o ∈ O, b i < o)
    (hDimension : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) =
      Fintype.card (Fin 3 × Fin n × Fin n) + O.card)
    (L : ℕ) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
        (∀ j, (parameterFrameMatrix y j).det ≠ 0) ∧
        ∀ w : Planes n p, (w,y) ∈ headFlagIncidenceSet K p →
          ((((grassmannianCoordinatePlane w).map (parameterFrameMatrix y 1).mulVecLin).map
              (pieriReverseRead n) ⊓ pieriTail ℂ n L) ⊓
            flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥) →
          flagPosition (grassmannianCoordinatePlane w) (coordinateHead n) = terminalSchubertReference n p ∧
          ∀ j, flagPosition ((grassmannianCoordinatePlane w).map (parameterFrameMatrix y j).mulVecLin)
            (coordinateHead n) = K j := by
  classical
  let Ref := terminalSchubertReference n p
  let Pattern := {ST : Finset (Fin n) × (Fin 3 → Finset (Fin n)) //
    ST.1.card = p ∧ (∀ j, (ST.2 j).card = p) ∧
      (∀ j l, l ≤ n → (K j ∩ spectralPrefix n l).card ≤ (ST.2 j ∩ spectralPrefix n l).card) ∧
      ST ≠ (Ref,K)}
  let hT (z : Pattern) : ∀ j, (z.val.2 j).card = p := z.property.2.1
  have hEach (z : Pattern) := exists_principal_open_no_pieriRelativePattern K z.val.2 hK (hT z)
    z.val.1 z.property.1 hp z.property.2.2.1 z.property.2.2.2 a b ha hB hInter O hDisjoint hO hDimension L
  choose f hf hF using hEach
  let G := ∏ j : Fin 3, frameDetPolynomial (n := n) j
  have hG : G ≠ 0 := by
    let yId : Frames n := fun u ↦ (1 : Matrix (Fin n) (Fin n) ℂ) u.2.1 u.2.2
    have hEval : MvPolynomial.eval yId G = 1 := by
      simp only [G,map_prod,eval_frameDetPolynomial]
      have hId (j : Fin 3) : parameterFrameMatrix yId j = 1 := rfl
      simp only [hId,Matrix.det_one,Finset.prod_const_one]
    intro h
    rw [h,map_zero] at hEval
    exact zero_ne_one hEval
  let H := ∏ z : Pattern, f z
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun z _ ↦ hf z)
  refine ⟨G*H,mul_ne_zero hG hH,fun y hy ↦ ?_⟩
  rw [map_mul] at hy
  have hDet (j : Fin 3) : (parameterFrameMatrix y j).det ≠ 0 := by
    have h := (mul_ne_zero_iff.mp hy).1
    simp only [G,map_prod,eval_frameDetPolynomial] at h
    exact Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
  have hEval (z : Pattern) : MvPolynomial.eval y (f z) ≠ 0 := by
    have h := (mul_ne_zero_iff.mp hy).2
    simp only [H,map_prod] at h
    exact Finset.prod_ne_zero_iff.mp h z (Finset.mem_univ z)
  refine ⟨hDet,fun w hInc hMeet ↦ ?_⟩
  let W := grassmannianCoordinatePlane w
  let S := flagPosition (n := n) W (coordinateHead n)
  let T (j : Fin 3) := flagPosition (n := n) (W.map (parameterFrameMatrix y j).mulVecLin) (coordinateHead n)
  by_cases he : (S,T) = (Ref,K)
  · exact ⟨congrArg Prod.fst he,fun j ↦ congrFun (congrArg Prod.snd he) j⟩
  have hRank (V : Submodule ℂ (Fin n → ℂ)) : (flagPosition V (coordinateHead n)).card = Module.finrank ℂ V :=
    card_flagPosition V (coordinateHead n) (Module.finrank_fin_fun ℂ) (monotone_coordinateHead n) finrank_coordinateHead
  have hS : S.card = p := (hRank W).trans (finrank_coordinatePlane w)
  have hCards (j : Fin 3) : (T j).card = p :=
    (hRank _).trans (((Submodule.equivMapOfInjective _
      (Matrix.mulVec_injective_of_det_ne_zero (hDet j)) W).finrank_eq).symm.trans (finrank_coordinatePlane w))
  have hPrefix (j : Fin 3) (l : ℕ) (hl : l ≤ n) :
      (K j ∩ spectralPrefix n l).card ≤ (T j ∩ spectralPrefix n l).card := by
    rw [show T j = flagPosition (W.map (parameterFrameMatrix y j).mulVecLin) (coordinateHead n) from rfl,
      ← finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead l hl,
      ← finrank_inf_comap_frame_of_det _ (hDet j)]
    exact hInc j l hl
  let z : Pattern := ⟨(S,T),hS,hCards,hPrefix,he⟩
  let I : SchubertExactIncidence S T p := ⟨(w,y),hDet,rfl,fun _ ↦ rfl⟩
  let E := schubertExactIncidenceHomeomorph S T hS (fun i ↦ (hCards i).trans hS.symm)
  let x := E.symm I
  have hFrame : schubertFrameProjection S T x.val = y :=
    congrArg (fun v : SchubertExactIncidence S T p ↦ v.val.2) (E.apply_symm_apply I)
  have hNZ : MvPolynomial.eval (schubertFrameProjection S T x.val) (f z) ≠ 0 := by
    rw [hFrame]
    exact hEval z
  have hEmpty := hF z x.val hNZ
  have hRange := range_eval_schubertFrameImageColumnPolynomial S T hS hCards 1 x
  change ((schubertFrameImageColumnPolynomial S T hCards 1).map (MvPolynomial.eval x.val)).mulVecLin.range =
    (grassmannianCoordinatePlane (E x).val.1).map (parameterFrameMatrix (E x).val.2 1).mulVecLin at hRange
  rw [show E x = I from E.apply_symm_apply I] at hRange
  dsimp only at hEmpty
  change ((((schubertFrameImageColumnPolynomial S T hCards 1).map (MvPolynomial.eval x.val)).mulVecLin.range.map
    (pieriReverseRead n) ⊓ pieriTail ℂ n L) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ) = ⊥ at hEmpty
  rw [hRange] at hEmpty
  exact (hMeet hEmpty).elim

end QtSelection.LR.Horn
