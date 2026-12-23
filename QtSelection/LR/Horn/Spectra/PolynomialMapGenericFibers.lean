import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Generic fibres of an affine polynomial map

More output coordinates than input variables give a nonzero polynomial
relation. When there are at least as many outputs, adjoining one input
coordinate gives a relation in that coordinate. Away from the leading
coefficients of these relations, every input coordinate has finitely
many possible values in a fibre.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]

/-- More polynomials than variables satisfy a nonzero polynomial relation. -/
theorem exists_polynomial_relation_of_card_lt (P : τ → MvPolynomial σ k)
    (hCard : Fintype.card σ < Fintype.card τ) :
    ∃ f : MvPolynomial τ k, f ≠ 0 ∧ MvPolynomial.aeval P f = 0 := by
  by_contra! hNo
  have hIndependent : AlgebraicIndependent k P := algebraicIndependent_iff.mpr
    (fun f hf ↦ by by_contra h; exact (hNo f h) hf)
  have h := hIndependent.lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at h
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast] at h
  exact hCard.not_ge (by exact_mod_cast h)

omit [Fintype σ] [Fintype τ] in
private theorem eval_relation_of_aeval_eq_zero {P : τ → MvPolynomial σ k} {f : MvPolynomial τ k}
    (h : MvPolynomial.aeval P f = 0) (x : σ → k) :
    MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (P i)) f = 0 := by
  have h' := congrArg (MvPolynomial.aeval x : MvPolynomial σ k →ₐ[k] k) h
  rw [map_zero, MvPolynomial.comp_aeval_apply] at h'
  exact h'

/-- With fewer input variables than output coordinates, the image lies in
the zero locus of a nonzero polynomial. -/
theorem exists_polynomial_vanishing_on_image_of_card_lt (P : τ → MvPolynomial σ k)
    (hCard : Fintype.card σ < Fintype.card τ) :
    ∃ f : MvPolynomial τ k, f ≠ 0 ∧
      ∀ x : σ → k, MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (P i)) f = 0 := by
  obtain ⟨f, hf, h⟩ := exists_polynomial_relation_of_card_lt P hCard
  exact ⟨f, hf, eval_relation_of_aeval_eq_zero h⟩

private theorem exists_coordinate_relations_of_card_le (P : τ → MvPolynomial σ k)
    (hCard : Fintype.card σ ≤ Fintype.card τ) :
    ∃ G : σ → Polynomial (MvPolynomial τ k), (∀ i, G i ≠ 0) ∧
      ∀ (x : σ → k) i,
        Polynomial.IsRoot (Polynomial.map (MvPolynomial.eval (fun j ↦ MvPolynomial.eval x (P j))) (G i)) (x i) := by
  classical
  have hPlus : Fintype.card σ < Fintype.card (Option τ) := by rw [Fintype.card_option]; omega
  have hRel (i : σ) : ∃ f : MvPolynomial (Option τ) k, f ≠ 0 ∧
      MvPolynomial.aeval (fun j ↦ Option.elim j (MvPolynomial.X i) P) f = 0 :=
    exists_polynomial_relation_of_card_lt _ hPlus
  choose f hf h using hRel
  let E := MvPolynomial.optionEquivLeft k τ
  refine ⟨fun i ↦ E (f i), fun i ↦ ?_, fun x i ↦ ?_⟩
  · intro hZero
    exact hf i (E.injective (hZero.trans E.map_zero.symm))
  · have hx := eval_relation_of_aeval_eq_zero (h i) x
    have hVal : (fun j : Option τ ↦ MvPolynomial.eval x (Option.elim j (MvPolynomial.X i) P)) =
        (fun j ↦ Option.elim j (x i) (fun a ↦ MvPolynomial.eval x (P a))) := by
      funext j
      cases j <;> simp
    rw [hVal, MvPolynomial.optionEquivLeft_elim_eval] at hx
    exact hx

/-- A polynomial map with at least as many output coordinates as input
variables has uniformly bounded finite fibres on a principal
nonvanishing locus. -/
theorem exists_principal_open_finite_fibers_bound_of_card_le (P : τ → MvPolynomial σ k)
    (hCard : Fintype.card σ ≤ Fintype.card τ) :
    ∃ (f : MvPolynomial τ k) (N : ℕ), f ≠ 0 ∧ ∀ y : τ → k, MvPolynomial.eval y f ≠ 0 →
      {x : σ → k | (fun i ↦ MvPolynomial.eval x (P i)) = y}.Finite ∧
      Nat.card {x : σ → k // (fun i ↦ MvPolynomial.eval x (P i)) = y} ≤ N := by
  classical
  obtain ⟨G, hG, hRoot⟩ := exists_coordinate_relations_of_card_le P hCard
  let c (i : σ) := (G i).leadingCoeff
  have hc (i : σ) : c i ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG i)
  let f := ∏ i, c i
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hc i)
  refine ⟨f, ∏ i, (G i).natDegree, hf, fun y hy ↦ ?_⟩
  have hCoeff (i : σ) : MvPolynomial.eval y (c i) ≠ 0 := by
    change MvPolynomial.eval y (∏ i, c i) ≠ 0 at hy
    rw [map_prod] at hy
    exact Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i)
  have hNonzero (i : σ) : Polynomial.map (MvPolynomial.eval y) (G i) ≠ 0 := by
    intro hZero
    have he := congrArg (fun g : Polynomial k ↦ g.coeff (G i).natDegree) hZero
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at he
    exact hCoeff i he
  let S (i : σ) := (Polynomial.map (MvPolynomial.eval y) (G i)).roots.toFinset
  let T : Set (σ → k) := {x | (fun i ↦ MvPolynomial.eval x (P i)) = y}
  have hMem (x : σ → k) (hx : x ∈ T) (i : σ) : x i ∈ S i := by
    change (fun j ↦ MvPolynomial.eval x (P j)) = y at hx
    have h := hRoot x i
    rw [hx] at h
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hNonzero i)).mpr h)
  have hFinite : T.Finite := (Set.Finite.pi' (fun i ↦ (S i).finite_toSet)).subset
    (fun x hx i ↦ hMem x hx i)
  let e (x : T) (i : σ) : S i := ⟨x.val i, hMem x.val x.property i⟩
  have he : Function.Injective e := fun x z h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  have hBound := Nat.card_le_card_of_injective e he
  have hTarget : Nat.card ((i : σ) → S i) = ∏ i, (S i).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_coe]
  rw [hTarget] at hBound
  refine ⟨hFinite, hBound.trans ?_⟩
  exact Finset.prod_le_prod (fun i _ ↦ (Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots_map_le_natDegree (G i)))

/-- A polynomial map with at least as many output coordinates as input
variables has finite fibres on a principal nonvanishing locus. -/
theorem exists_principal_open_finite_fibers_of_card_le (P : τ → MvPolynomial σ k)
    (hCard : Fintype.card σ ≤ Fintype.card τ) :
    ∃ f : MvPolynomial τ k, f ≠ 0 ∧ ∀ y : τ → k, MvPolynomial.eval y f ≠ 0 →
      {x : σ → k | (fun i ↦ MvPolynomial.eval x (P i)) = y}.Finite := by
  obtain ⟨f, _, hf, hFinite⟩ := exists_principal_open_finite_fibers_bound_of_card_le P hCard
  exact ⟨f, hf, fun y hy ↦ (hFinite y hy).1⟩

end QtSelection.LR.Horn
