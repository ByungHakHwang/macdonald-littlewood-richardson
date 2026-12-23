import QtSelection.LR.Horn.Spectra.SchubertChevalleyParameterChart

/-!
# Free variables cut out by a relative Pieri child

For a fixed changed column, each nonpivot omitted row preceding that
column's pivot is a distinct ordinary free-entry parameter.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
  (k : Fin p) (O : Finset (Fin n))
  (hNotPivot : ∀ r ∈ O, r.rev ∉ K 1)
  (hPrecedes : ∀ r ∈ O, r.rev < (K 1).orderEmbOfFin (hK 1) k)

/-- The free-entry variable read by an omitted row in the changed column. -/
def schubertPieriChildRowVariable (r : O) : SchubertFrameVariable S₀ K :=
  Sum.inr ⟨1,Sum.inl ⟨(r.val.rev,(K 1).orderIsoOfFin (hK 1) k),
    hNotPivot r.val r.property,hPrecedes r.val r.property⟩⟩

private def childRowOfVariable {S₀ : Finset (Fin n)} {K : Fin 3 → Finset (Fin n)} :
    SchubertFrameVariable S₀ K → Option (Fin n)
  | .inr ⟨_,Sum.inl u⟩ => some u.val.1.rev
  | _ => none

theorem injective_schubertPieriChildRowVariable :
    Function.Injective (schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes) := by
  intro r s h
  apply Subtype.ext
  have he := congrArg childRowOfVariable h
  change some r.val.rev.rev = some s.val.rev.rev at he
  simpa only [Fin.rev_rev, Option.some.injEq] using he

open Classical in
/-- The distinct ordinary variables forced to vanish in this child. -/
def schubertPieriChildZeroVariables : Finset (SchubertFrameVariable S₀ K) :=
  O.attach.image (schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes)

theorem card_schubertPieriChildZeroVariables :
    (schubertPieriChildZeroVariables S₀ K hK k O hNotPivot hPrecedes).card = O.card := by
  classical
  rw [schubertPieriChildZeroVariables,
    Finset.card_image_of_injective _ (injective_schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes),
    Finset.card_attach]

theorem eval_schubertPieriChildRowVariable (x : SchubertFrameVariable S₀ K → ℂ) (r : O) :
    MvPolynomial.eval x (schubertFrameImageColumnPolynomial S₀ K hK 1 r.val.rev k) =
      x (schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes r) := by
  have hn := hNotPivot r.val r.property
  have hp : r.val.rev < ((K 1).orderIsoOfFin (hK 1) k).val := hPrecedes r.val r.property
  simp only [schubertFrameImageColumnPolynomial,schubertCellColumnPolynomial,Matrix.of_apply,
    dite_eq_right hn,dite_eq_left hp,MvPolynomial.eval_X,schubertPieriChildRowVariable]

/-- The exact relative child equations amount to a coordinate slice. -/
theorem schubertPieriChildColumnEntries_zero_iff
    (x : SchubertFrameVariable S₀ K → ℂ) :
    (∀ r ∈ O, MvPolynomial.eval x (schubertFrameImageColumnPolynomial S₀ K hK 1 r.rev k) = 0) ↔
      ∀ i ∈ schubertPieriChildZeroVariables S₀ K hK k O hNotPivot hPrecedes, x i = 0 := by
  classical
  constructor
  · intro h i hi
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hi
    exact (eval_schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes x r).symm.trans
      (h r.val r.property)
  · intro h r hr
    let v : O := ⟨r,hr⟩
    rw [show MvPolynomial.eval x (schubertFrameImageColumnPolynomial S₀ K hK 1 r.rev k) =
      x (schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes v) from
        eval_schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes x v]
    exact h _ (Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩)

end QtSelection.LR.Horn
