import QtSelection.Geometry.Polygraph.HorizontalSectionEvaluation

/-!
# Horizontal coefficients of the generic arrangement

On a section, erasing a horizontal label keeps precisely the coefficients
of monomials which avoid that label. The surviving coefficients are indexed
by the pairs occurring in Haiman's equation (89).
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

universe u v w

section Erase

variable (C₀ : Type u) [CommRing C₀] {ι : Type v} [DecidableEq ι]

/-- Erase the indicated variables in a polynomial ring. -/
def eraseVariables (T : Finset ι) : MvPolynomial ι C₀ →ₐ[C₀] MvPolynomial ι C₀ :=
  aeval fun i ↦ if i ∈ T then 0 else X i

private theorem eraseVariables_eq_rename_killCompl (T : Finset ι) :
    eraseVariables C₀ T =
      (rename (R := C₀) (Subtype.val : {i : ι // i ∉ T} → ι)).comp
        (killCompl Subtype.val_injective) := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ T
  · simp [eraseVariables, killCompl, hi]
  · have h : i ∈ Set.range (Subtype.val : {i : ι // i ∉ T} → ι) := ⟨⟨i, hi⟩, rfl⟩
    rw [eraseVariables, aeval_X, ite_eq_right hi, AlgHom.comp_apply, killCompl, aeval_X, dite_eq_left h,
      rename_X]
    exact congrArg X (congrArg Subtype.val
      ((Equiv.ofInjective (Subtype.val : {i : ι // i ∉ T} → ι) Subtype.val_injective).apply_symm_apply ⟨i, h⟩)).symm

/-- The coefficient at an exponent survives precisely when its support
avoids all the erased labels. -/
theorem eraseVariables_coeff (T : Finset ι) (p : MvPolynomial ι C₀) (e : ι →₀ ℕ) :
    (eraseVariables C₀ T p).coeff e = if Disjoint T e.support then p.coeff e else 0 := by
  classical
  let f : {i : ι // i ∉ T} → ι := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  rw [eraseVariables_eq_rename_killCompl, AlgHom.comp_apply]
  change (rename f (killCompl hf p)).coeff e = _
  by_cases h : Disjoint T e.support
  · have hs : (e.support : Set ι) ⊆ Set.range f := by
      intro i hi
      exact ⟨⟨i, fun ht ↦ Finset.disjoint_left.mp h ht hi⟩, rfl⟩
    let d := e.comapDomain f hf.injOn
    have he : d.mapDomain f = e := e.mapDomain_comapDomain f hf hs
    rw [ite_eq_left h, ← he, coeff_rename_mapDomain f hf, coeff_killCompl]
  · rw [ite_eq_right h]
    apply coeff_rename_eq_zero
    intro d hd
    exfalso
    apply h
    apply Finset.disjoint_left.mpr
    intro i hi hSup
    have hMap : i ∈ (d.mapDomain f).support := hd.symm ▸ hSup
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hMap)
    exact j.property hi

private theorem eraseVariables_map {C₁ : Type w} [CommRing C₁] (f : C₀ →+* C₁) (T : Finset ι)
    (p : MvPolynomial ι C₀) :
    eraseVariables C₁ T (MvPolynomial.map f p) = MvPolynomial.map f (eraseVariables C₀ T p) := by
  have h : (eraseVariables C₁ T).toRingHom.comp (MvPolynomial.map f) =
      (MvPolynomial.map f).comp (eraseVariables C₀ T).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [eraseVariables]
    · intro i
      by_cases hi : i ∈ T <;> simp [eraseVariables, hi]
  exact DFunLike.congr_fun h p

end Erase

variable (K : Type u) [Field K] (ι : Type v) (κ : Type w) [DecidableEq ι]

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "F" => FractionRing V

private theorem orderedAsHorizontalPolynomial_arrangementSectionEval
    {m : ℕ} {original : Finset ι} {added : Finset κ}
    (s : ArrangementSection ι κ m original added) (a : A) :
    orderedAsHorizontalPolynomial K ι (arrangementSectionEval K ι κ s a) =
      eraseVariables F s.val.2 (evalHorizontalSections K ι κ a s.val.1) := by
  change MvPolynomial.map (algebraMap V F)
    (orderedCoordinateAxesEquiv K ι (eraseHorizontal K ι s.val.2 (restrict K ι κ s.val.1 a))) = _
  rw [orderedCoordinateAxesEquiv_eraseHorizontal]
  exact (eraseVariables_map V (algebraMap V F) s.val.2
    (orderedCoordinateAxesEquiv K ι (restrict K ι κ s.val.1 a))).symm

omit [DecidableEq ι] in
private theorem orderedAsHorizontalPolynomial_injective :
    Function.Injective (orderedAsHorizontalPolynomial K ι) :=
  (MvPolynomial.map_injective (algebraMap V F) (IsFractionRing.injective V F)).comp
    (orderedCoordinateAxesEquiv K ι).injective

/-- The coefficient form of the arrangement ideal used in Haiman's generic count. -/
theorem mem_arrangementIdeal_iff_horizontalCoeffs (m : ℕ) (original : Finset ι) (added : Finset κ) (a : A) :
    a ∈ arrangementIdeal K ι κ m original added ↔
      ∀ (f : κ → ι) (e : ι →₀ ℕ), m ≤ (original \ (e.support ∪ added.image f)).card →
        (evalHorizontalSections K ι κ a f).coeff e = 0 := by
  rw [mem_arrangementIdeal_iff]
  constructor
  · intro ha f e he
    let T := original \ (e.support ∪ added.image f)
    have hE : Disjoint T e.support := by
      apply Finset.disjoint_left.mpr
      intro i hi hf
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hf)
    have hA : Disjoint T (added.image f) := by
      apply Finset.disjoint_left.mpr
      intro i hi hf
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hf)
    let s : ArrangementSection ι κ m original added := ⟨(f, T), Finset.sdiff_subset, hA, he⟩
    have hEval := orderedAsHorizontalPolynomial_arrangementSectionEval K ι κ s a
    rw [ha s, map_zero] at hEval
    have hCoeff := congrArg (fun p : MvPolynomial ι F ↦ p.coeff e) hEval.symm
    change (eraseVariables F T (evalHorizontalSections K ι κ a f)).coeff e = 0 at hCoeff
    rwa [eraseVariables_coeff, ite_eq_left hE] at hCoeff
  · intro ha s
    apply orderedAsHorizontalPolynomial_injective K ι
    rw [orderedAsHorizontalPolynomial_arrangementSectionEval K ι κ, map_zero]
    apply MvPolynomial.ext
    intro e
    rw [eraseVariables_coeff]
    change (if Disjoint s.val.2 e.support then (evalHorizontalSections K ι κ a s.val.1).coeff e else 0) = 0
    by_cases he : Disjoint s.val.2 e.support
    · rw [ite_eq_left he]
      have hSub : s.val.2 ⊆ original \ (e.support ∪ added.image s.val.1) := by
        intro i hi
        refine Finset.mem_sdiff.mpr ⟨s.property.1 hi, ?_⟩
        intro hu
        rcases Finset.mem_union.mp hu with hf | hf
        · exact Finset.disjoint_left.mp he hi hf
        · exact Finset.disjoint_left.mp s.property.2.1 hi hf
      exact ha _ _ (s.property.2.2.trans (Finset.card_le_card hSub))
    · rw [ite_eq_right he]

end QtSelection.Geometry.Polygraph
