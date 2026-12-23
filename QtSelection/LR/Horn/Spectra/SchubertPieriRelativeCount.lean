import QtSelection.LR.Horn.Spectra.PolynomialMapCoordinateSliceCount
import QtSelection.LR.Horn.Spectra.SchubertPieriRelativeSlice
import QtSelection.LR.Horn.Spectra.SchubertPieriStageSuccessorRegularity

/-!
# Generic stationary relative Pieri counts

On the frame open excluding deeper positions, the actual relative
fibres are precisely the polynomial zero slices. Their cardinalities
are finite and constant on a nonempty principal open.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev FrameIndex (n : ℕ) := Fin 3 × Fin n × Fin n
private abbrev Frames (n : ℕ) := FrameIndex n → ℂ

private theorem exists_principal_open_const_card_schubertPieriChildSlice
    (S : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p)
    (k : Fin p) (O : Finset (Fin n))
    (hNotPivot : ∀ r ∈ O, r.rev ∉ K 1)
    (hPrecedes : ∀ r ∈ O, r.rev < (K 1).orderEmbOfFin (hK 1) k)
    (hDim : Fintype.card (SchubertFrameVariable S K) = Fintype.card (FrameIndex n) + O.card) :
    ∃ (g : MvPolynomial (FrameIndex n) ℂ) (m : ℕ), g ≠ 0 ∧ ∀ y : Frames n, MvPolynomial.eval y g ≠ 0 →
      Finite {x : SchubertFrameVariable S K → ℂ // schubertPieriChildProjection S K hK k O x = (y,0)} ∧
      Nat.card {x : SchubertFrameVariable S K → ℂ // schubertPieriChildProjection S K hK k O x = (y,0)} = m := by
  classical
  let Z := schubertPieriChildZeroVariables S K hK k O hNotPivot hPrecedes
  have hCard : Z.card = O.card := card_schubertPieriChildZeroVariables S K hK k O hNotPivot hPrecedes
  obtain ⟨g,m,hg,hG⟩ := exists_principal_open_const_card_polynomial_coordinateSlice Z
    (schubertFrameParameterPolynomial S K) (hCard.symm ▸ hDim)
  refine ⟨g,m,hg,fun y hy ↦ ?_⟩
  obtain ⟨hFin,hCount⟩ := hG y hy
  let _ : Finite {x : SchubertFrameVariable S K → ℂ //
    schubertFrameProjection S K x = y ∧ ∀ i ∈ Z, x i = 0} := hFin
  let e := Equiv.subtypeEquivRight (p := fun x : SchubertFrameVariable S K → ℂ ↦
      schubertPieriChildProjection S K hK k O x = (y,0))
    (q := fun x ↦ schubertFrameProjection S K x = y ∧ ∀ i ∈ Z, x i = 0) fun x ↦ by
      constructor
      · intro hx
        refine ⟨congrArg Prod.fst hx,(schubertPieriChildColumnEntries_zero_iff S K hK k O hNotPivot hPrecedes x).mp ?_⟩
        intro r hr
        exact congrFun (congrArg Prod.snd hx) ⟨r,hr⟩
      · intro hx
        apply Prod.ext hx.1
        funext r
        exact (schubertPieriChildColumnEntries_zero_iff S K hK k O hNotPivot hPrecedes x).mpr hx.2 r.val r.property
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans hCount⟩

/-- A relative branch satisfying the omitted-row budget has an actual
finite incidence cardinality on a principal open of retained frames. -/
theorem exists_principal_open_const_card_schubertPieriRelativeFiber
    (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p) (hp : p ≤ n)
    (a c : Fin p → Fin n) (ha : StrictAnti a) (hWord : K 1 = pieriWordHeadPositions c)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ c)) (k : Fin p)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ c) k)
    (O : Finset (Fin n)) (hDisjoint : Disjoint (Finset.univ.image a) O)
    (hAbove : ∀ (i : Fin p) (r : Fin n), c i ≤ r → r ∉ (Finset.univ.image a) ∪ O → ∀ o ∈ O, c i < o)
    (hDim : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) =
      Fintype.card (FrameIndex n) + O.card) :
    ∃ (f : MvPolynomial (FrameIndex n) ℂ) (m : ℕ), f ≠ 0 ∧ ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
      Finite (schubertPieriRelativeFiber K a c k O y) ∧ Nat.card (schubertPieriRelativeFiber K a c k O y) = m := by
  classical
  let S := terminalSchubertReference n p
  have hS : S.card = p := card_terminalSchubertReference hp
  have hc : StrictAnti c := fun _ _ h ↦ hInter.strictAnti h
  have hSlots := congrFun (orderEmbOfFin_eq_pieriWordHeads (K 1) (hK 1) c hc hWord)
  obtain ⟨f,hf,hF⟩ := exists_principal_open_exact_pieriRelativeIncidence K hK hp a c ha hWord hInter
    O hDisjoint hAbove hDim (c k).val
  have hEquiv (y : Frames n) (hy : MvPolynomial.eval y f ≠ 0) :
      {x : SchubertFrameVariable S K → ℂ // schubertPieriChildProjection S K hK k O x = (y,0)} ≃
        schubertPieriRelativeFiber K a c k O y :=
    schubertPieriRelativeFiberEquiv_zeroSlice S K hS hK a c ha hc k (fun i hi ↦ Fin.ext (hFirst.2 i hi).symm)
      hFirst.1 hSlots O y (hF y hy).1 (fun w hw ↦ (hF y hy).2 w hw.1 hw.2)
  by_cases hSurvive : c k ∉ O
  · have hOriginal := Finset.mem_compl.mp (firstPieriChange_mem_original_complement a c ha hInter hFirst)
    have hNo : c k ∉ (Finset.univ.image a) ∪ O := fun h ↦ (Finset.mem_union.mp h).elim hOriginal hSurvive
    obtain ⟨hNot,hPre⟩ := pieriChildOmittedRows_free_of_surviving K hK a c hc k hFirst hWord O hDisjoint
      (hAbove k (c k) le_rfl hNo)
    obtain ⟨g,m,hg,hG⟩ := exists_principal_open_const_card_schubertPieriChildSlice S K hK k O hNot hPre hDim
    refine ⟨f*g,m,mul_ne_zero hf hg,fun y hy ↦ ?_⟩
    rw [map_mul] at hy
    have ⟨hyf,hyg⟩ := mul_ne_zero_iff.mp hy
    obtain ⟨hFin,hCount⟩ := hG y hyg
    let e := hEquiv y hyf
    exact ⟨Finite.of_equiv _ e,(Nat.card_congr e.symm).trans hCount⟩
  · refine ⟨f,0,hf,fun y hy ↦ ?_⟩
    let e := hEquiv y hy
    let _ : IsEmpty {x : SchubertFrameVariable S K → ℂ // schubertPieriChildProjection S K hK k O x = (y,0)} :=
      ⟨fun x ↦ hSurvive (pieriChildProjection_pivot_not_omitted S K hK k (c k) (hSlots k) O x.val y x.property)⟩
    refine ⟨Finite.of_equiv _ e,?_⟩
    rw [Nat.card_congr e.symm,Nat.card_of_isEmpty]

end QtSelection.LR.Horn
