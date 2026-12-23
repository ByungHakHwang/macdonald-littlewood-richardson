import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Regularity of polynomial coordinates

Quotienting by a selection of coordinates leaves the polynomial ring on the
remaining coordinates. This proves regularity of the list of variables.
-/

noncomputable section

open scoped Pointwise

namespace QtSelection.Geometry.Column

open MvPolynomial RingTheory.Sequence

variable {K σ : Type*} [CommRing K]

private def variableQuotientEval (s : Set σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial {i : σ // i ∉ s} K := by
  classical
  exact aeval fun i ↦ if h : i ∈ s then 0 else X ⟨i, h⟩

private theorem variableQuotientEval_X_mem (s : Set σ) (i : σ) (h : i ∈ s) :
    variableQuotientEval (K := K) s (X i) = 0 := by
  classical
  simp [variableQuotientEval, h]

private theorem variableQuotientEval_X_notMem (s : Set σ) (i : σ) (h : i ∉ s) :
    variableQuotientEval (K := K) s (X i) = X ⟨i, h⟩ := by
  classical
  simp [variableQuotientEval, h]

/-- Killing the coordinates in `s` leaves the polynomial algebra on its complement. -/
def variableQuotientEquiv (s : Set σ) :
    (MvPolynomial σ K ⧸ Ideal.span (X (R := K) '' s)) ≃ₐ[K] MvPolynomial {i : σ // i ∉ s} K := by
  classical
  let P := MvPolynomial σ K
  let J : Ideal P := Ideal.span (X (R := K) '' s)
  let q := Ideal.Quotient.mkₐ K J
  let f : (P ⧸ J) →ₐ[K] MvPolynomial {i : σ // i ∉ s} K :=
    Ideal.Quotient.liftₐ J (variableQuotientEval s) (fun _ h ↦
      (Ideal.span_le.mpr (by
        rintro _ ⟨i, hi, rfl⟩
        exact variableQuotientEval_X_mem s i hi) h :
        _ ∈ RingHom.ker (variableQuotientEval s).toRingHom))
  let g := q.comp (rename (Subtype.val : {i : σ // i ∉ s} → σ))
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    change variableQuotientEval (K := K) s (rename Subtype.val (X i)) = X i
    rw [rename_X, variableQuotientEval_X_notMem s i.val i.property]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change g (variableQuotientEval s (X i)) = q (X i)
    by_cases hi : i ∈ s
    · rw [variableQuotientEval_X_mem s i hi, map_zero]
      have hm : X i ∈ J := Ideal.subset_span
        (show X (R := K) i ∈ X (R := K) '' s from ⟨i, hi, rfl⟩)
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
    · rw [variableQuotientEval_X_notMem s i hi]
      change q (rename Subtype.val (X ⟨i, hi⟩)) = q (X i)
      rw [rename_X]

@[simp]
theorem variableQuotientEquiv_mk (s : Set σ) (p : MvPolynomial σ K) :
    variableQuotientEquiv (K := K) s (Ideal.Quotient.mk _ p) = variableQuotientEval s p := rfl

private theorem isSMulRegular_variableQuotient (s : Set σ) (i : σ) (hi : i ∉ s) :
    IsSMulRegular (MvPolynomial σ K ⧸ Ideal.span (X (R := K) '' s)) (X (R := K) i) := by
  let J : Ideal (MvPolynomial σ K) := Ideal.span (X (R := K) '' s)
  let e := variableQuotientEquiv (K := K) s
  let y : MvPolynomial {i : σ // i ∉ s} K := X ⟨i, hi⟩
  refine (Equiv.isSMulRegular_congr (e := e.toEquiv) (s := y) ?_).mpr
    MvPolynomial.isRegular_X.isSMulRegular
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change e (Ideal.Quotient.mk J (X i * p)) = y * e (Ideal.Quotient.mk J p)
  change variableQuotientEval s (X i * p) = y * variableQuotientEval s p
  exact ((variableQuotientEval (K := K) s).map_mul (X i) p).trans
    (congrArg (· * variableQuotientEval s p) (variableQuotientEval_X_notMem s i hi))

private theorem mem_take_ofFn_variable {n k : ℕ} {p : MvPolynomial (Fin n) K} :
    p ∈ (List.ofFn (X (R := K) (σ := Fin n))).take k ↔
      p ∈ X (R := K) '' {i : Fin n | i.val < k} := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
    have hj' : j < k ∧ j < n := by
      simpa only [List.length_take, List.length_ofFn, Nat.lt_min] using hj
    refine ⟨⟨j, hj'.2⟩, hj'.1, ?_⟩
    simpa only [List.getElem_take, List.getElem_ofFn] using he
  · rintro ⟨i, hi, rfl⟩
    change i.val < k at hi
    refine List.mem_iff_getElem.mpr ⟨i.val, ?_, ?_⟩
    · simpa only [List.length_take, List.length_ofFn, Nat.lt_min] using And.intro hi i.isLt
    · simp only [List.getElem_take, List.getElem_ofFn]

/-- The coordinate variables form a weakly regular sequence in the polynomial ring. -/
theorem mvPolynomial_X_isWeaklyRegular (K : Type*) [CommRing K] (n : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin n) K) (List.ofFn (X (R := K) (σ := Fin n))) := by
  classical
  constructor
  intro j hj
  let P := MvPolynomial (Fin n) K
  let l := List.ofFn (X (R := K) (σ := Fin n))
  let s : Set (Fin n) := {i | i.val < j}
  let J : Ideal P := Ideal.span (X (R := K) '' s)
  have hjn : j < n := by simpa only [List.length_ofFn] using hj
  let i : Fin n := ⟨j, hjn⟩
  have hi : i ∉ s := Nat.lt_irrefl j
  have hJ : (Ideal.ofList (l.take j) • (⊤ : Submodule P P)) = (J : Submodule P P) := by
    change ((Ideal.ofList (l.take j) • (⊤ : Ideal P)) : Submodule P P) = J
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact congrArg Ideal.span (Set.ext fun _ ↦ mem_take_ofFn_variable)
  change IsSMulRegular (P ⧸ (Ideal.ofList (l.take j) • (⊤ : Submodule P P))) l[j]
  rw [show l[j] = X i from List.getElem_ofFn _]
  exact ((Submodule.quotEquivOfEq _ _ hJ).isSMulRegular_congr (X i)).mpr
    (isSMulRegular_variableQuotient s i hi)

/-- Over a nontrivial base ring, the coordinate variables form a regular sequence. -/
theorem mvPolynomial_X_isRegular (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    IsRegular (MvPolynomial (Fin n) K) (List.ofFn (X (R := K) (σ := Fin n))) where
  toIsWeaklyRegular := mvPolynomial_X_isWeaklyRegular K n
  top_ne_smul := by
    let P := MvPolynomial (Fin n) K
    let l := List.ofFn (X (R := K) (σ := Fin n))
    change (⊤ : Ideal P) ≠ Ideal.ofList l • (⊤ : Ideal P)
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    intro h
    have hle : Ideal.ofList l ≤ RingHom.ker (constantCoeff : P →+* K) := by
      apply Ideal.span_le.mpr
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact constantCoeff_X K i
    have h1 : (1 : P) ∈ Ideal.ofList l := h ▸ Submodule.mem_top
    have hz : constantCoeff (1 : P) = 0 := hle h1
    exact one_ne_zero ((map_one constantCoeff).symm.trans hz)

end QtSelection.Geometry.Column
