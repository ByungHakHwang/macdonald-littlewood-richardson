import QtSelection.LR.Horn.Spectra.SchubertPieriRelativeLineElimination
import QtSelection.LR.Horn.Spectra.SchubertPieriChildCoordinates
import QtSelection.LR.Horn.Spectra.PolynomialMapGraphSubstitution

/-!
# Polynomial images of leading-line strata

The omitted nonpivot rows solve independent free entries in the
leading column. Earlier coefficients at surviving pivots remain as
additional source variables of the frame projection.
-/

noncomputable section

open Classical
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The eliminated nonpivot rows for a normalized line at position i. -/
def pieriRelativeFreeRows (c : Fin p → Fin n) (S : Finset (Fin n)) (i : Fin p) : Finset (Fin n) :=
  S.filter fun r ↦ c i < r ∧ r ∉ Finset.univ.image c

/-- The remaining earlier coefficients of that normalized line. -/
def pieriRelativeFreeCoefficients (c : Fin p → Fin n) (S : Finset (Fin n)) (i : Fin p) : Finset (Fin p) :=
  (Finset.Iio i).filter fun j ↦ c j ∉ S

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
  (c : Fin p → Fin n) (S : Finset (Fin n)) (i : Fin p)
  (hSlots : ∀ j, (K 1).orderEmbOfFin (hK 1) j = (c j).rev)

private abbrev Rows := pieriRelativeFreeRows c S i
private abbrev Coeffs := pieriRelativeFreeCoefficients c S i
private abbrev Var := SchubertFrameVariable S₀ K
private abbrev HeadSlots := (K 1).orderEmbOfFin (hK 1)

private theorem freeRows_not_pivot (hK : ∀ j, (K j).card = p)
    (hSlots : ∀ j, (K 1).orderEmbOfFin (hK 1) j = (c j).rev) (r : Fin n) (hr : r ∈ Rows c S i) : r.rev ∉ K 1 := by
  intro hm
  let j := ((K 1).orderIsoOfFin (hK 1)).symm ⟨r.rev,hm⟩
  have he : HeadSlots K hK j = r.rev :=
    congrArg Subtype.val (((K 1).orderIsoOfFin (hK 1)).apply_symm_apply ⟨r.rev,hm⟩)
  rw [hSlots] at he
  exact (Finset.mem_filter.mp hr).2.2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Fin.rev_injective he⟩)

private theorem freeRows_precedes (hSlots : ∀ j, (K 1).orderEmbOfFin (hK 1) j = (c j).rev)
    (r : Fin n) (hr : r ∈ Rows c S i) : r.rev < HeadSlots K hK i := by
  rw [hSlots]
  exact Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hr).2.1

/-- The ordinary variables solved by the omitted nonpivot rows. -/
def pieriRelativeEliminatedVariables : Finset (Var S₀ K) :=
  schubertPieriChildZeroVariables S₀ K hK i (Rows c S i)
    (freeRows_not_pivot K c S i hK hSlots) (freeRows_precedes K hK c S i hSlots)

private abbrev A := pieriRelativeEliminatedVariables S₀ K hK c S i hSlots
private abbrev V := PolynomialGraphVariable (A S₀ K hK c S i hSlots) (Coeffs c S i)
private abbrev rowVariable := schubertPieriChildRowVariable S₀ K hK i (Rows c S i)
  (freeRows_not_pivot K c S i hK hSlots) (freeRows_precedes K hK c S i hSlots)

private def variableColumn {S₀ : Finset (Fin n)} {K : Fin 3 → Finset (Fin n)} : Var S₀ K → Option (Fin n)
  | .inr ⟨_,Sum.inl u⟩ => some u.val.2.val
  | _ => none

private def earlierVariable (r : Rows c S i) (j : Coeffs c S i)
    (h : r.val.rev < HeadSlots K hK j.val) : Var S₀ K :=
  Sum.inr ⟨1,Sum.inl ⟨(r.val.rev,(K 1).orderIsoOfFin (hK 1) j.val),
    freeRows_not_pivot K c S i hK hSlots r.val r.property,h⟩⟩

private theorem earlierVariable_not_eliminated (r : Rows c S i) (j : Coeffs c S i)
    (h : r.val.rev < HeadSlots K hK j.val) :
    earlierVariable S₀ K hK c S i hSlots r j h ∉ A S₀ K hK c S i hSlots := by
  intro hA
  obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hA
  have hh := congrArg variableColumn hs
  change some (HeadSlots K hK i) = some (HeadSlots K hK j.val) at hh
  have hij := (HeadSlots K hK).injective (Option.some.inj hh)
  exact (Finset.mem_Iio.mp (Finset.mem_filter.mp j.property).1).ne hij.symm

private def earlierEntry (r : Rows c S i) (j : Coeffs c S i) : MvPolynomial (V S₀ K hK c S i hSlots) ℂ :=
  if h : r.val.rev < HeadSlots K hK j.val then
    MvPolynomial.X (.inl ⟨earlierVariable S₀ K hK c S i hSlots r j h,
      earlierVariable_not_eliminated S₀ K hK c S i hSlots r j h⟩)
  else 0

private theorem eval_earlierEntry (x : Var S₀ K → ℂ) (u : Coeffs c S i → ℂ)
    (r : Rows c S i) (j : Coeffs c S i) :
    MvPolynomial.eval (polynomialGraphValue (A S₀ K hK c S i hSlots) x u)
      (earlierEntry S₀ K hK c S i hSlots r j) =
      MvPolynomial.eval x (schubertFrameImageColumnPolynomial S₀ K hK 1 r.val.rev j.val) := by
  have hn := freeRows_not_pivot K c S i hK hSlots r.val r.property
  by_cases h : r.val.rev < HeadSlots K hK j.val
  · have hh : r.val.rev < ((K 1).orderIsoOfFin (hK 1) j.val).val := h
    simp only [earlierEntry,dite_eq_left h,MvPolynomial.eval_X,polynomialGraphValue,Sum.elim_inl,
      schubertFrameImageColumnPolynomial,schubertCellColumnPolynomial,Matrix.of_apply,
      dite_eq_right hn,dite_eq_left hh,earlierVariable]
  · have hh : ¬r.val.rev < ((K 1).orderIsoOfFin (hK 1) j.val).val := h
    simp only [earlierEntry,dite_eq_right h,map_zero,schubertFrameImageColumnPolynomial,
      schubertCellColumnPolynomial,Matrix.of_apply,dite_eq_right hn,dite_eq_right hh]

private def rowOfEliminated (w : A S₀ K hK c S i hSlots) : Rows c S i :=
  Classical.choose (Finset.mem_image.mp w.property)

private theorem rowVariable_rowOfEliminated (w : A S₀ K hK c S i hSlots) :
    rowVariable S₀ K hK c S i hSlots (rowOfEliminated S₀ K hK c S i hSlots w) = w.val :=
  (Classical.choose_spec (Finset.mem_image.mp w.property)).2

private def solvedVariable (w : A S₀ K hK c S i hSlots) : MvPolynomial (V S₀ K hK c S i hSlots) ℂ :=
  -∑ j : Coeffs c S i,
    earlierEntry S₀ K hK c S i hSlots (rowOfEliminated S₀ K hK c S i hSlots w) j * MvPolynomial.X (.inr j)

/-- A leading-line stratum of strictly lower dimension has its frame
image contained in the zero locus of a nonzero polynomial. -/
theorem exists_polynomial_vanishing_on_pieriRelativeLineFrames
    (hCard : Fintype.card (V S₀ K hK c S i hSlots) < Fintype.card (Fin 3 × Fin n × Fin n)) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : Var S₀ K → ℂ, ∀ v : Fin p → ℂ,
        (∀ k, c k ∈ S → v k = 0) →
        (∀ r ∈ S, c i < r → r ∉ Finset.univ.image c →
          MvPolynomial.eval x (schubertFrameImageColumnPolynomial S₀ K hK 1 r.rev i) =
            -(∑ k ∈ Finset.Iio i, MvPolynomial.eval x
              (schubertFrameImageColumnPolynomial S₀ K hK 1 r.rev k) * v k)) →
        MvPolynomial.eval (schubertFrameProjection S₀ K x) f = 0 := by
  obtain ⟨f,hf,hZ⟩ := exists_polynomial_vanishing_on_polynomialGraphImage
    (A S₀ K hK c S i hSlots) (solvedVariable S₀ K hK c S i hSlots)
    (schubertFrameParameterPolynomial S₀ K) hCard
  refine ⟨f,hf,fun x v hPiv hRows ↦ ?_⟩
  let u : Coeffs c S i → ℂ := fun k ↦ v k.val
  apply hZ x u
  intro w
  let r := rowOfEliminated S₀ K hK c S i hSlots w
  have hr := Finset.mem_filter.mp r.property
  rw [← rowVariable_rowOfEliminated S₀ K hK c S i hSlots w,
    ← eval_schubertPieriChildRowVariable S₀ K hK i (Rows c S i)
      (freeRows_not_pivot K c S i hK hSlots) (freeRows_precedes K hK c S i hSlots) x r]
  rw [hRows r.val hr.1 hr.2.1 hr.2.2]
  simp only [solvedVariable,map_neg,map_sum,map_mul,MvPolynomial.eval_X,
    eval_earlierEntry S₀ K hK c S i hSlots x u]
  simp only [polynomialGraphValue,Sum.elim_inr,u]
  congr 1
  let hSum (k : Fin p) : ℂ := MvPolynomial.eval x (schubertFrameImageColumnPolynomial S₀ K hK 1 r.val.rev k) * v k
  change (∑ k ∈ Finset.Iio i, hSum k) = ∑ k : Coeffs c S i, hSum k.val
  rw [Finset.univ_eq_attach,Finset.sum_attach]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hExcluded
  have hm : c k ∈ S := by
    by_contra hn
    exact hExcluded (Finset.mem_filter.mpr ⟨hk,hn⟩)
  simp only [hSum,hPiv k hm,mul_zero]

/-- The size of the graph parameter space accounts for every omitted
row above the leading position, whether pivot or free. -/
theorem card_pieriRelativeLineVariables_add_omitted (hc : StrictAnti c) :
    Fintype.card (PolynomialGraphVariable (pieriRelativeEliminatedVariables S₀ K hK c S i hSlots)
      (pieriRelativeFreeCoefficients c S i)) + (S.filter fun r ↦ c i < r).card =
        Fintype.card (SchubertFrameVariable S₀ K) + i.val := by
  let T := S.filter fun r ↦ c i < r
  let J := (Finset.Iio i).filter fun j ↦ c j ∈ S
  have hPivot : T.filter (fun r ↦ r ∈ Finset.univ.image c) = J.image c := by
    ext r
    constructor
    · intro hr
      obtain ⟨hT,hC⟩ := Finset.mem_filter.mp hr
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hS,hAbove⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_Iio.mpr (hc.lt_iff_gt.mp hAbove),hS⟩,rfl⟩
    · intro hr
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hc (Finset.mem_Iio.mp hi)⟩,
        Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have hFree : T.filter (fun r ↦ r ∉ Finset.univ.image c) = Rows c S i := by
    ext r
    simp only [T,pieriRelativeFreeRows,Finset.mem_filter,and_assoc]
  have hRows := Finset.card_filter_add_card_filter_not (s := T) (fun r ↦ r ∈ Finset.univ.image c)
  rw [hPivot,hFree,Finset.card_image_of_injective _ hc.injective] at hRows
  have hCoeff := Finset.card_filter_add_card_filter_not (s := Finset.Iio i) (fun j ↦ c j ∈ S)
  change J.card + (Coeffs c S i).card = _ at hCoeff
  rw [Fin.card_Iio] at hCoeff
  have hA : (A S₀ K hK c S i hSlots).card = (Rows c S i).card :=
    card_schubertPieriChildZeroVariables S₀ K hK i (Rows c S i)
      (freeRows_not_pivot K c S i hK hSlots) (freeRows_precedes K hK c S i hSlots)
  have hBound : (A S₀ K hK c S i hSlots).card ≤ Fintype.card (Var S₀ K) :=
    Finset.card_le_univ _
  have hGraph : Fintype.card (V S₀ K hK c S i hSlots) =
      (Fintype.card (Var S₀ K) - (A S₀ K hK c S i hSlots).card) + (Coeffs c S i).card := by
    change Fintype.card ({z : Var S₀ K // z ∉ A S₀ K hK c S i hSlots} ⊕ ↥(Coeffs c S i)) = _
    rw [Fintype.card_sum,Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_coe]
  change Fintype.card (V S₀ K hK c S i hSlots) + T.card = Fintype.card (Var S₀ K) + i.val
  rw [hGraph]
  omega

end QtSelection.LR.Horn
