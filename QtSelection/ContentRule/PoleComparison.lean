import QtSelection.ContentRule.SplitRelations

/-!
# Second-order terms of the relations of a splitting

The rows of three diagrams give generators of ideals over `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)`. We assume
that the coefficients of the splitting, applied to products of generators of the output, are
combinations of products of generators of the inputs with coefficients in the polynomials in `x`.
We compare the terms at `e₁ e₂` and obtain a linear relation between the coefficients of the
generators which move a row to the previous row and the second derivative of the splitting.

After division by a power of `x`, the coefficients of a generator form a deformation of a unit
vector over the Laurent polynomials in `x`. We invert the matrices of the inputs in the same form.
So the relations say that a multilinear form, evaluated at such vectors, is a polynomial in `x`
times a power of `x`, and one of its coefficients is zero. We compute this coefficient by expanding
the multilinear form in `e₁` and `e₂`. The products of a term at `e₁` and a term at `e₂` give the
second derivative, and each term at `e₁ e₂` moves one exponent by one, since the splitting preserves
degrees.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Function

variable {d m : ℕ}

@[to_additive]
private theorem prod_role {M : Type*} [CommMonoid M] (f : Role → M) :
    ∏ r, f r = f .left * f .right * f .output := by
  change ∏ r ∈ {.left, .right, .output}, f r = _
  rw [prod_insert (by simp), prod_insert (by simp), prod_singleton, mul_assoc]

/-! ### Degrees -/

section Degree

open MvPolynomial TauCeti

/-- The degrees of the monomials of a factor of a homogeneous polynomial. -/
private theorem degree_eq_of_mul {σ : Type*} {p q : MvPolynomial σ ℚ} {m n : ℕ}
    (hp : p.IsHomogeneous m) (h₀ : p ≠ 0) (hpq : (p * q).IsHomogeneous n) {c : σ →₀ ℕ}
    (hc : q.coeff c ≠ 0) : m + c.degree = n := by
  by_contra h
  have h₁ (i : ℕ) : homogeneousComponent (m + c.degree) (p * homogeneousComponent i q) =
      if m + c.degree = m + i then p * homogeneousComponent i q else 0 :=
    homogeneousComponent_of_mem (hp.mul (homogeneousComponent_isHomogeneous i q))
  have h₂ : homogeneousComponent (m + c.degree) (p * q) = p * homogeneousComponent c.degree q := by
    conv_lhs => rw [← sum_homogeneousComponent q]
    simp only [mul_sum, map_sum, h₁, add_right_inj, sum_ite_eq, mem_range]
    exact ite_eq_left (Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.mpr hc)))
  rw [homogeneousComponent_of_mem hpq, ite_eq_right h] at h₂
  have h₃ := congrArg (·.coeff c) ((mul_eq_zero.mp h₂.symm).resolve_left h₀)
  exact hc (by simpa [coeff_homogeneousComponent] using h₃)

private theorem exists_isHomogeneous_vandermonde (n : ℕ) :
    ∃ D, (vandermonde n ℚ).IsHomogeneous D ∧ 2 * D + n = n ^ 2 := by
  refine ⟨_, IsHomogeneous.prod _ _ _ fun i _ ↦ IsHomogeneous.prod _ _ _ fun j _ ↦
    (isHomogeneous_X ℚ i).sub (isHomogeneous_X ℚ j), ?_⟩
  have h : ∑ i : Fin n, ∑ j ∈ Ioi i, 1 = ∑ i ∈ range n, i := by
    simp only [sum_const, Fin.card_Ioi, smul_eq_mul, mul_one]
    rw [sum_range fun i ↦ i]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp [Fin.val_rev]; omega
  rw [h, mul_comm, sum_range_id_mul_two]
  cases n
  · rfl
  · simp; ring

private theorem isHomogeneous_alternant {n : ℕ} (a : Fin n → ℕ) :
    (alternant (Fin n) ℚ a).IsHomogeneous (∑ i, a i) := by
  rw [alternant_eq_sum]
  refine IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have h : (∏ i, (X (σ i) : MvPolynomial (Fin n) ℚ) ^ a i).IsHomogeneous (∑ i, a i) :=
    IsHomogeneous.prod _ _ _ fun i _ ↦ isHomogeneous_X_pow (σ i) (a i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h₁ | h₁
  · rwa [h₁, one_smul]
  · rw [h₁, Units.neg_smul, one_smul]
    exact h.neg

private theorem splitValue_of_neg {τ : SplitIndex d → ℤ} {p : SplitIndex d} (hp : τ p < 0) :
    splitValue τ = 0 := by
  obtain ⟨r, q⟩ := p
  cases r
  · exact ite_eq_right fun h ↦ absurd (h.1 q) (not_le.mpr hp)
  · exact ite_eq_right fun h ↦ absurd (h.2 q) (not_le.mpr hp)
  · have h : exponentSchur (d := d + d) (fun p ↦ τ ⟨.output, p⟩) = 0 := by
      rw [exponentSchur, ite_eq_right fun h ↦ absurd (h q) (not_le.mpr hp)]
    simp [splitValue, h]

/-- The splitting preserves degrees. -/
private theorem sum_eq_of_splitValue_ne_zero {τ : SplitIndex d → ℤ} (hτ : splitValue τ ≠ 0) :
    ∑ p, roleSign p.1 * τ p = -(d : ℤ) ^ 2 := by
  have h₀ (p : SplitIndex d) : 0 ≤ τ p := by
    by_contra h
    exact hτ (splitValue_of_neg (not_le.mp h))
  obtain ⟨D, hD, hD'⟩ := exists_isHomogeneous_vandermonde (d + d)
  obtain ⟨E, hE, hE'⟩ := exists_isHomogeneous_vandermonde d
  have h₂ := vandermonde_mul_exponentSchur (d := d + d) (x := fun p ↦ τ ⟨.output, p⟩) fun p ↦ h₀ _
  have h₃ := ((isHomogeneous_alternant fun p : Fin (d + d) ↦ (τ ⟨.output, p⟩).toNat).mul
    (hE.rename_isHomogeneous (f := Fin.castAdd d))).mul
      (hE.rename_isHomogeneous (f := Fin.natAdd d))
  rw [← h₂, mul_assoc, mul_assoc] at h₃
  rw [splitValue, ite_eq_left ⟨fun p ↦ h₀ _, fun p ↦ h₀ _⟩, mul_assoc] at hτ
  have h₁ := degree_eq_of_mul hD (vandermonde_ne_zero _ ℚ) h₃ hτ
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_add] at h₁
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.append_left, Fin.append_right] at h₁
  zify at h₁ hD' hE'
  simp only [Int.toNat_of_nonneg (h₀ _)] at h₁
  rw [Fintype.sum_sigma, sum_role]
  simp only [roleSign, one_mul, neg_one_mul, sum_neg_distrib]
  change ∑ p : Fin d, τ ⟨.left, p⟩ + ∑ p : Fin d, τ ⟨.right, p⟩ +
    -∑ p : Fin (d + d), τ ⟨.output, p⟩ = _
  linarith

end Degree

/-! ### Multilinear maps at a deformed point -/

section Multilinear

variable {R ι M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M]
  (f : MultilinearMap R (fun _ : ι ↦ M) R) {e₁ e₂ : R}

/-- The expansion of a multilinear map in a parameter of square zero. -/
private theorem map_add_smul (h₁ : e₁ * e₁ = 0) (x a : ι → M) :
    f (x + e₁ • a) = f x + e₁ * ∑ p, f (update x p (a p)) := by
  have h (s : Finset ι) (hs : s ∈ univ.filter (2 ≤ #·)) : f (s.piecewise (e₁ • a) x) = 0 := by
    have h₂ : s.piecewise (e₁ • a) x =
        s.piecewise (fun i ↦ e₁ • s.piecewise a x i) (s.piecewise a x) := by
      ext1 i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [h₂, f.map_piecewise_smul (fun _ ↦ e₁), prod_const,
      ← Nat.add_sub_cancel' (mem_filter.mp hs).2, pow_add, pow_two, h₁, zero_mul, zero_smul]
  rw [f.map_add_eq_map_add_linearDeriv_add, sum_eq_zero h, add_zero, f.linearDeriv_apply, mul_sum]
  simp only [Pi.smul_apply, f.map_update_smul, smul_eq_mul]

/-- The expansion of a multilinear map in two parameters of square zero. -/
private theorem map_deformation (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0) (x a b r : ι → M) :
    f (x + e₁ • a + e₂ • (b + e₁ • r)) = f x + e₁ * ∑ p, f (update x p (a p)) +
      e₂ * ∑ p, f (update x p (b p)) +
      e₁ * e₂ * ∑ p, ∑ q, f (update (update x p (b p)) q (update a p (r p) q)) := by
  have h (p : ι) : update (x + e₁ • a) p ((b + e₁ • r) p) =
      update x p (b p) + e₁ • update a p (r p) := by
    ext1 q
    rcases eq_or_ne q p with rfl | hq <;> simp [*]
  simp only [map_add_smul f h₂, h, map_add_smul f h₁, sum_add_distrib, ← mul_sum]
  ring

end Multilinear

/-! ### The pairing with the coefficients of the splitting -/

section Pairing

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The multilinear form `v ↦ ∑ σ, splitValue σ * ∏ p, v p (σ p)`. -/
private def splitForm (d m : ℕ) (R : Type*) [CommRing R] [Algebra ℂ R] :
    MultilinearMap R (fun _ : SplitIndex d ↦ Fin m → R) R :=
  ∑ σ : SplitIndex d → Fin m, algebraMap ℂ R (splitValue fun p ↦ (σ p : ℕ)) •
    (MultilinearMap.mkPiAlgebra R (SplitIndex d) R).compLinearMap fun p ↦ LinearMap.proj (σ p)

private theorem splitForm_apply (v : SplitIndex d → Fin m → R) : splitForm d m R v =
    ∑ σ : SplitIndex d → Fin m, algebraMap ℂ R (splitValue fun p ↦ (σ p : ℕ)) * ∏ p, v p (σ p) := by
  simp [splitForm]

/-- The unit vector of the coordinate `n`, which is zero if there is no such coordinate. -/
private def unitVec (m : ℕ) (R : Type*) [CommRing R] (n : ℤ) : Fin m → R :=
  fun s ↦ if ((s : ℕ) : ℤ) = n then 1 else 0

/-- The variables of the inputs. -/
private def inputVar (d : ℕ) : Fin (d + d) → SplitIndex d :=
  Fin.append (fun p ↦ ⟨.left, p⟩) fun p ↦ ⟨.right, p⟩

private theorem inputVar_fst (v : Fin (d + d)) : (inputVar d v).1 = variableRole d v := by
  refine Fin.addCases (fun p ↦ ?_) (fun p ↦ ?_) v <;>
    simp only [inputVar, variableRole, Fin.append_left, Fin.append_right]

private theorem roleSign_inputVar (v : Fin (d + d)) : roleSign (inputVar d v).1 = 1 := by
  refine Fin.addCases (fun p ↦ ?_) (fun p ↦ ?_) v <;>
    simp only [inputVar, Fin.append_left, Fin.append_right, roleSign]

/-- The exponents of the inputs and of the output as one family. -/
private def joinExponents (d m : ℕ) :
    (Fin (d + d) → Fin m) × (Fin (d + d) → Fin m) ≃ (SplitIndex d → Fin m) where
  toFun x
    | ⟨.left, p⟩ => x.1 (Fin.castAdd d p)
    | ⟨.right, p⟩ => x.1 (Fin.natAdd d p)
    | ⟨.output, p⟩ => x.2 p
  invFun σ := (fun v ↦ σ (inputVar d v), fun v ↦ σ ⟨.output, v⟩)
  left_inv x := by
    refine Prod.ext (funext fun v ↦ ?_) rfl
    refine Fin.addCases (fun p ↦ ?_) (fun p ↦ ?_) v <;>
      simp only [inputVar, Fin.append_left, Fin.append_right]
  right_inv σ := by
    ext1 ⟨r, p⟩
    cases r
    · exact congrArg σ (Fin.append_left _ _ _)
    · exact congrArg σ (Fin.append_right _ _ _)
    · rfl

@[to_additive]
private theorem prod_index {M : Type*} [CommMonoid M] (f : SplitIndex d → M) :
    ∏ p, f p = (∏ v, f (inputVar d v)) * ∏ v : Fin (d + d), f ⟨.output, v⟩ := by
  rw [Fintype.prod_sigma, prod_role, Fin.prod_univ_add]
  simp only [inputVar, Fin.append_left, Fin.append_right]
  rfl

private theorem joinExponents_inputVar (x : (Fin (d + d) → Fin m) × (Fin (d + d) → Fin m))
    (v : Fin (d + d)) : joinExponents d m x (inputVar d v) = x.1 v :=
  congrFun (congrArg Prod.fst ((joinExponents d m).left_inv x)) v

private theorem splitExponents_eq (e K : Fin (d + d) → Fin m) :
    splitExponents e K = fun p ↦ ((joinExponents d m (e, K) p : ℕ) : ℤ) := by
  ext1 ⟨r, p⟩
  cases r <;> rfl

/-- The relations evaluated at vectors that invert the matrices of the inputs. -/
private theorem splitForm_of_relation {A : Role → Matrix (Fin m) (Fin m) R}
    {τ : SplitIndex d → Fin m} {c : (Fin (d + d) → Fin m) → R}
    (hc : ∀ e : Fin (d + d) → Fin m,
      ∑ K' : Fin (d + d) → Fin m, (∏ v : Fin (d + d), A .output (τ ⟨.output, v⟩) (K' v)) *
          algebraMap ℂ R (splitValue (splitExponents e K')) =
        ∑ e' : Fin (d + d) → Fin m, c e' * ∏ v, A (variableRole d v) (e' v) (e v))
    {u : SplitIndex d → Fin m → R} {X : SplitIndex d → R}
    (hOut : ∀ (v : Fin (d + d)) s, A .output (τ ⟨.output, v⟩) s = X ⟨.output, v⟩ * u ⟨.output, v⟩ s)
    (hIn : ∀ v i, ∑ s, A (variableRole d v) i s * u (inputVar d v) s =
      if i = τ (inputVar d v) then X (inputVar d v) else 0) :
    (∏ v : Fin (d + d), X ⟨.output, v⟩) * splitForm d m R u =
      c (fun v ↦ τ (inputVar d v)) * ∏ v, X (inputVar d v) := by
  calc _ = ∑ e : Fin (d + d) → Fin m, (∑ K' : Fin (d + d) → Fin m,
        (∏ v : Fin (d + d), A .output (τ ⟨.output, v⟩) (K' v)) *
          algebraMap ℂ R (splitValue (splitExponents e K'))) * ∏ v, u (inputVar d v) (e v) := by
        rw [splitForm_apply, ← (joinExponents d m).sum_comp, Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun e _ ↦ ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun K' _ ↦ ?_
        rw [prod_index, splitExponents_eq]
        simp only [hOut, prod_mul_distrib, joinExponents_inputVar]
        change _ * (_ * (_ * ∏ v : Fin (d + d), u ⟨.output, v⟩ (K' v))) = _
        ring
    _ = ∑ e' : Fin (d + d) → Fin m, c e' * ∏ v,
        ∑ s, A (variableRole d v) (e' v) s * u (inputVar d v) s := by
        simp only [hc, sum_mul, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
        rw [sum_comm]
        simp only [prod_mul_distrib, mul_assoc]
    _ = _ := by
        rw [Fintype.sum_eq_single fun v ↦ τ (inputVar d v)]
        · simp only [hIn, ite_true]
        · intro e' he
          obtain ⟨v, hv⟩ := Function.ne_iff.mp he
          rw [prod_eq_zero (mem_univ v) ((hIn v _).trans (ite_eq_right hv)), mul_zero]

end Pairing

/-! ### The vectors of the generators -/

section Vectors

variable {R : Type*} [CommRing R]

private theorem unitVec_dotProduct (n n' : ℤ) : unitVec m R n ⬝ᵥ unitVec m R n' =
    if n = n' ∧ 0 ≤ n ∧ n < m then 1 else 0 := by
  simp only [dotProduct, unitVec, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · obtain ⟨rfl, h₁, h₂⟩ := h
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h₁
    rw [Fintype.sum_eq_single ⟨i, by omega⟩ fun s hs ↦ ite_eq_right fun h ↦
      hs (Fin.ext (Int.ofNat_inj.mp h))]
    simp
  · refine sum_eq_zero fun s _ ↦ ?_
    split_ifs <;> first | rfl | omega

private theorem unitVec_dotProduct_apply {i : ℕ} (hi : i < m) (q : ℕ → R) :
    unitVec m R i ⬝ᵥ (fun s ↦ q s) = q i := by
  simp only [dotProduct, unitVec, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single ⟨i, hi⟩ fun s hs ↦ ite_eq_right fun h ↦
      hs (Fin.ext (Int.ofNat_inj.mp h))]
  simp

variable [Algebra ℂ R] (L : ℕ) (e₁ e₂ α β : R) (z w : ℤ → ℂ) (Q : ℕ → ℕ → R)

/-- The coefficients of the generator of the row `i`, divided by its power of `x`. -/
private def rowVec (m i : ℕ) : Fin m → R :=
  unitVec m R i + e₁ • -(α * algebraMap ℂ R (z i)) • unitVec m R (i + L) +
    e₂ • (-(β * algebraMap ℂ R (w (i - L - 1))) • unitVec m R (i - L - 1) +
      e₁ • fun s : Fin m ↦ Q i s)

/-- The coefficients of a variable of the input after the inversion of the matrix of the rows. -/
private def colVec (m t : ℕ) : Fin m → R :=
  unitVec m R t + e₁ • (α * algebraMap ℂ R (z (t - L))) • unitVec m R (t - L) +
    e₂ • ((β * algebraMap ℂ R (w t)) • unitVec m R (t + L + 1) +
      e₁ • ((α * β * algebraMap ℂ R (z (t + 1) * w t + z (t - L) * w (t - L))) •
        unitVec m R (t + 1) - fun s : Fin m ↦ Q s t))

variable {L e₁ e₂ α β z w Q}

omit [Algebra ℂ R] in
private theorem dotProduct_deformation (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0)
    (a b c r a' b' c' r' : Fin m → R) :
    (a + e₁ • b + e₂ • (c + e₁ • r)) ⬝ᵥ (a' + e₁ • b' + e₂ • (c' + e₁ • r')) =
      a ⬝ᵥ a' + e₁ * (a ⬝ᵥ b' + b ⬝ᵥ a') + e₂ * (a ⬝ᵥ c' + c ⬝ᵥ a') +
        e₁ * e₂ * (a ⬝ᵥ r' + r ⬝ᵥ a' + b ⬝ᵥ c' + c ⬝ᵥ b') := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  linear_combination
    h₁ * (b ⬝ᵥ b' + e₂ * (b ⬝ᵥ r' + r ⬝ᵥ b') + e₂ * e₂ * (r ⬝ᵥ r')) +
      h₂ * (c ⬝ᵥ c' + e₁ * (c ⬝ᵥ r' + r ⬝ᵥ c'))

/-- The vectors `colVec` are the columns of the inverse matrix. -/
private theorem rowVec_dotProduct_colVec (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0) {N : ℕ}
    (hz : ∀ i, (N : ℤ) ≤ i → z i = 0) (hw : ∀ i < 0, w i = 0) (hm : N + L ≤ m) {i t : ℕ}
    (hi : i < m) (ht : t < m) :
    rowVec L e₁ e₂ α β z w Q m i ⬝ᵥ colVec L e₁ e₂ α β z w Q m t = if i = t then 1 else 0 := by
  have h₃ : (if i = t then 1 else 0 : R) = unitVec m R i ⬝ᵥ unitVec m R t := by
    rw [unitVec_dotProduct]
    exact if_congr (by omega) rfl rfl
  have h₄ : (fun s : Fin m ↦ Q i s) ⬝ᵥ unitVec m R t = Q i t := by
    rw [dotProduct_comm, unitVec_dotProduct_apply ht]
  rw [rowVec, colVec, dotProduct_deformation h₁ h₂, ← h₃]
  simp only [dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, h₄,
    unitVec_dotProduct_apply hi fun s ↦ Q s t, unitVec_dotProduct]
  have h₅ : α * algebraMap ℂ R (z (t - L)) * (if (i : ℤ) = t - L ∧ 0 ≤ (i : ℤ) ∧ (i : ℤ) < m
      then 1 else 0) + -(α * algebraMap ℂ R (z i)) *
        (if (i : ℤ) + L = t ∧ 0 ≤ (i : ℤ) + L ∧ (i : ℤ) + L < m then 1 else 0) = 0 := by
    by_cases h : (i : ℤ) + L = t
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), show (i : ℤ) = t - L by omega]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
  have h₆ : β * algebraMap ℂ R (w t) * (if (i : ℤ) = t + L + 1 ∧ 0 ≤ (i : ℤ) ∧ (i : ℤ) < m
      then 1 else 0) + -(β * algebraMap ℂ R (w (i - L - 1))) *
        (if (i : ℤ) - L - 1 = t ∧ 0 ≤ (i : ℤ) - L - 1 ∧ (i : ℤ) - L - 1 < m then 1 else 0) = 0 := by
    by_cases h : (i : ℤ) - L - 1 = t
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), h]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
  have h₇ : z i * (if (i : ℤ) + L = t + L + 1 ∧ 0 ≤ (i : ℤ) + L ∧ (i : ℤ) + L < m
      then 1 else 0) = z (t + 1) * if (i : ℤ) = t + 1 ∧ 0 ≤ (i : ℤ) ∧ (i : ℤ) < m
        then 1 else 0 := by
    by_cases h : (i : ℤ) = t + 1
    · have h' : (i : ℤ) = t + 1 ∧ 0 ≤ (i : ℤ) ∧ (i : ℤ) < m := by omega
      rw [ite_eq_left h', h]
      split_ifs with h'
      · rfl
      · rw [hz _ (by omega), zero_mul, zero_mul]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, mul_zero]
  have h₈ : w (i - L - 1) * (if (i : ℤ) - L - 1 = t - L ∧ 0 ≤ (i : ℤ) - L - 1 ∧
      (i : ℤ) - L - 1 < m then 1 else 0) =
        w (t - L) * if (i : ℤ) = t + 1 ∧ 0 ≤ (i : ℤ) ∧ (i : ℤ) < m then 1 else 0 := by
    by_cases h : (i : ℤ) = t + 1
    · have h' : (i : ℤ) = t + 1 ∧ 0 ≤ (i : ℤ) ∧ (i : ℤ) < m := by omega
      rw [ite_eq_left h', show (i : ℤ) - L - 1 = t - L by omega]
      split_ifs with h'
      · rfl
      · rw [hw _ (by omega), zero_mul, zero_mul]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, mul_zero]
  replace h₇ := congrArg (algebraMap ℂ R) h₇
  replace h₈ := congrArg (algebraMap ℂ R) h₈
  simp only [map_mul, map_add, apply_ite (algebraMap ℂ R), map_one, map_zero] at h₇ h₈ ⊢
  linear_combination e₁ * h₅ + e₂ * h₆ - e₁ * e₂ * α * β *
    (algebraMap ℂ R (w t) * h₇ + algebraMap ℂ R (z (t - L)) * h₈)

end Vectors

/-! ### The form at the vectors of the generators -/

section Expansion

variable {R : Type*} [CommRing R] [Algebra ℂ R] {τ : SplitIndex d → ℤ}

private theorem moveExponent_same (τ : SplitIndex d → ℤ) (p : SplitIndex d) (a : ℤ) :
    moveExponent τ p a p = τ p + roleSign p.1 * a := by simp [moveExponent]

private theorem moveExponent_ne (τ : SplitIndex d → ℤ) {p q : SplitIndex d} (h : q ≠ p) (a : ℤ) :
    moveExponent τ p a q = τ q := by simp [moveExponent, h]

private theorem moveExponent_add (τ : SplitIndex d → ℤ) (p : SplitIndex d) (a b : ℤ) :
    moveExponent (moveExponent τ p a) p b = moveExponent τ p (a + b) := by
  rw [moveExponent, moveExponent, moveExponent, add_assoc, ← Pi.single_add, mul_add]

private theorem roleSign_mul_self (r : Role) : roleSign r * roleSign r = 1 := by cases r <;> rfl

private theorem roleSign_of_ne {r : Role} (h : r ≠ .output) : roleSign r = 1 := by
  cases r <;> first | rfl | exact absurd rfl h

private theorem sum_moveExponent (τ : SplitIndex d → ℤ) (p : SplitIndex d) (a : ℤ) :
    ∑ q, roleSign q.1 * moveExponent τ p a q = ∑ q, roleSign q.1 * τ q + a := by
  simp only [moveExponent, Pi.add_apply, mul_add, sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single p fun q hq ↦ by rw [Pi.single_eq_of_ne hq, mul_zero],
    Pi.single_eq_same, ← mul_assoc, roleSign_mul_self, one_mul]

private theorem splitForm_unitVec {n : SplitIndex d → ℤ} (hn : ∀ p, n p < m) :
    splitForm d m R (fun p ↦ unitVec m R (n p)) = algebraMap ℂ R (splitValue n) := by
  simp only [splitForm_apply, unitVec, prod_ite_zero, prod_const_one, mem_univ, forall_true_left]
  by_cases h : ∀ p, 0 ≤ n p
  · have h₁ (p) : (((n p).toNat : ℕ) : ℤ) = n p := Int.toNat_of_nonneg (h p)
    rw [Fintype.sum_eq_single fun p ↦ ⟨(n p).toNat, by have := hn p; have := h₁ p; omega⟩]
    · simp [h₁]
    · intro σ hσ
      rw [ite_eq_right, mul_zero]
      exact fun h₂ ↦ hσ (funext fun p ↦ Fin.ext (Int.ofNat_inj.mp ((h₂ p).trans (h₁ p).symm)))
  · obtain ⟨p, hp⟩ := not_forall.mp h
    rw [splitValue_of_neg (not_le.mp hp), Rat.cast_zero, map_zero]
    refine sum_eq_zero fun σ _ ↦ ?_
    rw [ite_eq_right, mul_zero]
    exact fun h₂ ↦ hp (h₂ p ▸ Int.natCast_nonneg _)

omit [Algebra ℂ R] in
private theorem update_unitVec (n : SplitIndex d → ℤ) (p : SplitIndex d) (a : ℤ) :
    update (fun q ↦ unitVec m R (n q)) p (unitVec m R (moveExponent n p a p)) =
      fun q ↦ unitVec m R (moveExponent n p a q) := by
  ext1 q
  rcases eq_or_ne q p with rfl | hq
  · rw [update_self]
  · rw [update_of_ne hq, moveExponent_ne n hq]

private theorem splitForm_update_smul {n : SplitIndex d → ℤ} {p : SplitIndex d} {a : ℤ}
    (hn : ∀ q, moveExponent n p a q < m) (x : R) :
    splitForm d m R (update (fun q ↦ unitVec m R (n q)) p
      (x • unitVec m R (moveExponent n p a p))) =
        x * algebraMap ℂ R (splitValue (moveExponent n p a)) := by
  rw [MultilinearMap.map_update_smul, update_unitVec, splitForm_unitVec hn, smul_eq_mul]

/-- Only one coordinate of a vector contributes, since the splitting preserves degrees. -/
private theorem splitForm_update (hτ : IsNearSplit τ) {p : SplitIndex d}
    (hm : ∀ p, τ p + 1 < m) {v : Fin m → R} {x : R}
    (hv : ∀ s : Fin m, ((s : ℕ) : ℤ) = τ p + roleSign p.1 → v s = x) :
    splitForm d m R (update (fun q ↦ unitVec m R (τ q)) p v) =
      x * algebraMap ℂ R (splitValue (moveExponent τ p 1)) := by
  have hσ : roleSign p.1 ≤ 1 := by cases p.1 <;> decide
  have h₁ (s : Fin m) : moveExponent τ p (roleSign p.1 * ((s : ℕ) - τ p)) p = (s : ℕ) := by
    rw [moveExponent_same, ← mul_assoc, roleSign_mul_self]
    ring
  have h₂ : v = ∑ s, v s • unitVec m R (moveExponent τ p (roleSign p.1 * ((s : ℕ) - τ p)) p) := by
    ext1 i
    simp [h₁, unitVec, Fin.val_inj]
  have h₃ (s : Fin m) (hs : ((s : ℕ) : ℤ) ≠ τ p + roleSign p.1) :
      splitValue (moveExponent τ p (roleSign p.1 * ((s : ℕ) - τ p))) = 0 := by
    by_contra h
    have h₄ := sum_eq_of_splitValue_ne_zero h
    rw [sum_moveExponent, hτ.degree] at h₄
    refine hs ?_
    linear_combination roleSign p.1 * h₄ - ((s : ℕ) - τ p) * roleSign_mul_self p.1
  conv_lhs => rw [h₂]
  rw [MultilinearMap.map_update_sum]
  have h₅ (s : Fin m) := splitForm_update_smul (m := m) (n := τ) (p := p)
    (a := roleSign p.1 * ((s : ℕ) - τ p)) (fun q ↦ by
      rcases eq_or_ne q p with rfl | hq
      · rw [h₁]; omega
      · rw [moveExponent_ne τ hq]; have := hm q; omega) (v s)
  simp only [h₅]
  by_cases h : 0 ≤ τ p + roleSign p.1
  · have h₆ : (((τ p + roleSign p.1).toNat : ℕ) : ℤ) = τ p + roleSign p.1 := Int.toNat_of_nonneg h
    rw [Fintype.sum_eq_single ⟨(τ p + roleSign p.1).toNat, by have := hm p; omega⟩]
    · rw [hv _ h₆]
      congr 5
      simp only [h₆]
      rw [add_sub_cancel_left, roleSign_mul_self]
    · intro s hs
      rw [h₃ s fun h₇ ↦ hs (Fin.ext (Int.ofNat_inj.mp (h₇.trans h₆.symm)))]
      simp
  · rw [splitValue_of_neg (p := p) (by rw [moveExponent_same]; omega), Rat.cast_zero, map_zero,
      mul_zero]
    refine sum_eq_zero fun s _ ↦ ?_
    rw [h₃ s fun h₇ ↦ h (h₇ ▸ Int.natCast_nonneg _), Rat.cast_zero, map_zero, mul_zero]

private theorem moveExponent_lt {L : ℕ} (hm : ∀ p, τ p + (L + 1) < m) (p : SplitIndex d) {a : ℤ}
    (h₁ : a ≤ L + 1) (h₂ : -a ≤ L + 1) (q : SplitIndex d) : moveExponent τ p a q < m := by
  have := hm q
  rcases eq_or_ne q p with rfl | hq
  · rw [moveExponent_same]
    have h₃ : roleSign q.1 = 1 ∨ roleSign q.1 = -1 := by cases q.1 <;> decide
    rcases h₃ with h₃ | h₃ <;> rw [h₃] <;> omega
  · rw [moveExponent_ne τ hq]
    omega

variable {L : ℕ} {e₁ e₂ α β : R}

/-- The expansion of the form if the vectors are deformed by the two moves. -/
private theorem splitForm_deformation (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0) (hτ : IsNearSplit τ)
    (hm : ∀ p, τ p + (L + 1) < m) {A B : SplitIndex d → ℂ} {r : SplitIndex d → Fin m → R}
    {x : SplitIndex d → R}
    (hr : ∀ p (s : Fin m), ((s : ℕ) : ℤ) = τ p + roleSign p.1 → r p s = x p) :
    splitForm d m R ((fun p ↦ unitVec m R (τ p)) +
        e₁ • (fun p ↦ (α * algebraMap ℂ R (A p)) • unitVec m R (moveExponent τ p (-L) p)) +
        e₂ • ((fun p ↦ (β * algebraMap ℂ R (B p)) • unitVec m R (moveExponent τ p (L + 1) p)) +
          e₁ • r)) =
      algebraMap ℂ R (splitValue τ) +
        e₁ * α * algebraMap ℂ R (∑ p, A p * splitValue (moveExponent τ p (-L))) +
        e₂ * β * algebraMap ℂ R (∑ p, B p * splitValue (moveExponent τ p (L + 1))) +
        e₁ * e₂ * α * β * algebraMap ℂ R (∑ p, ∑ q, if q = p then 0 else
          B p * A q * splitValue (moveExponent (moveExponent τ p (L + 1)) q (-L))) +
        ∑ p, e₁ * e₂ * x p * algebraMap ℂ R (splitValue (moveExponent τ p 1)) := by
  have h₃ (p q : SplitIndex d) : splitForm d m R (update
      (update (fun p ↦ unitVec m R (τ p)) p
        ((β * algebraMap ℂ R (B p)) • unitVec m R (moveExponent τ p (L + 1) p))) q
      (update (fun p ↦ (α * algebraMap ℂ R (A p)) • unitVec m R (moveExponent τ p (-L) p)) p
        (r p) q)) =
      (if q = p then x p * algebraMap ℂ R (splitValue (moveExponent τ p 1)) else 0) +
        α * β * algebraMap ℂ R (if q = p then 0 else
          B p * A q * splitValue (moveExponent (moveExponent τ p (L + 1)) q (-L))) := by
    rcases eq_or_ne q p with rfl | hq
    · rw [update_self, update_idem, splitForm_update hτ (fun p ↦ by have := hm p; omega) (hr q)]
      simp
    · have h₄ : moveExponent τ q (-L) q = moveExponent (moveExponent τ p (L + 1)) q (-L) q := by
        rw [moveExponent_same, moveExponent_same, moveExponent_ne τ hq]
      rw [update_of_ne hq, update_comm hq.symm, MultilinearMap.map_update_smul,
        update_comm hq, update_unitVec, h₄, splitForm_update_smul fun s ↦ ?_]
      · simp only [ite_eq_right hq, map_mul, smul_eq_mul]
        ring
      · rcases eq_or_ne s q with rfl | hs
        · rw [← h₄]
          exact moveExponent_lt hm s (by omega) (by omega) s
        · rw [moveExponent_ne _ hs]
          exact moveExponent_lt hm p (by omega) (by omega) s
  rw [map_deformation _ h₁ h₂, splitForm_unitVec fun p ↦ by have := hm p; omega]
  simp only [splitForm_update_smul (moveExponent_lt hm _ (show -(L : ℤ) ≤ L + 1 by omega)
    (show - -(L : ℤ) ≤ L + 1 by omega)), splitForm_update_smul (moveExponent_lt hm _
      (show (L + 1 : ℤ) ≤ L + 1 by omega) (show -(L + 1 : ℤ) ≤ L + 1 by omega)), h₃,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, ← map_sum, mul_assoc, ← map_mul]
  ring

end Expansion

/-! ### Laurent polynomials -/

section Laurent

open Polynomial (toLaurent)
open LaurentPolynomial (C T)

variable {S : Type*} [CommRing S]

/-- The coefficient at `x ^ n`. -/
private def laurentCoeff (S : Type*) [CommRing S] (n : ℤ) : LaurentPolynomial S →+ S where
  toFun f := f.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem laurentCoeff_mul (n a : ℤ) (s : S) (f : LaurentPolynomial S) :
    laurentCoeff S n (f * (C s * T a)) = laurentCoeff S (n - a) f * s := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  conv_lhs => rw [← sub_add_cancel n a]
  exact AddMonoidAlgebra.coeff_mul_single_add _ _ _ _

private theorem laurentCoeff_single (n a : ℤ) (s : S) :
    laurentCoeff S n (C s * T a) = if a = n then s else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

private theorem laurentCoeff_toLaurent (n : ℤ) (p : Polynomial S) :
    laurentCoeff S n (toLaurent p) = if 0 ≤ n then p.coeff n.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial i s =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      laurentCoeff_single, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | rfl | omega

private theorem prod_T {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    ∏ i ∈ s, (T (a i) : LaurentPolynomial S) = T (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, LaurentPolynomial.T_add]

private theorem rowPolynomial_monomial (s : S) (a b n : ℕ) :
    toLaurent ((rowPolynomial S (.C s * (.X 0 ^ a * .X 1 ^ b))).coeff n) =
      if n = b then C s * T a else 0 := by
  have h : rowPolynomial S (.C s * (.X 0 ^ a * .X 1 ^ b)) =
      Polynomial.C (Polynomial.C s * Polynomial.X ^ a) * Polynomial.X ^ b := by
    simp [rowPolynomial, Polynomial.algebraMap_apply, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact Polynomial.toLaurent_C_mul_X_pow a s
  · exact map_zero _

private theorem coeff_rowPolynomial (P : MvPolynomial (Fin 2) S) (a b : ℕ) :
    ((rowPolynomial S P).coeff b).coeff a =
      P.coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial c s =>
    have h : rowPolynomial S (.monomial c s) =
        Polynomial.C (Polynomial.C s * Polynomial.X ^ c 0) * Polynomial.X ^ c 1 := by
      rw [rowPolynomial, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_two]
      simp [Polynomial.algebraMap_apply, mul_assoc]
    rw [h, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    have h₁ : c = Finsupp.single 0 a + Finsupp.single 1 b ↔ b = c 1 ∧ a = c 0 := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨rfl, rfl⟩
        ext i
        fin_cases i <;> simp
    rw [if_congr h₁ rfl rfl]
    by_cases h₂ : b = c 1 <;> by_cases h₃ : a = c 0 <;> simp [h₂, h₃]

variable [Algebra ℂ S]

private theorem algebraMap_laurent (u : ℂ) :
    algebraMap ℂ (LaurentPolynomial S) u = C (algebraMap ℂ S u) := rfl

/-- The entries at `e₁ e₂` of the generators, divided by the power of `x` of the row. -/
private def topEntry (S : Type*) [CommRing S] [Algebra ℂ S] (η : ℕ → ℕ)
    (H : ℕ → MvPolynomial (Fin 2) ℂ) (i a : ℕ) : LaurentPolynomial S :=
  toLaurent ((rowPolynomial S (.map (algebraMap ℂ S) (H i))).coeff a) * T (-(η i : ℤ))

variable {e₁ e₂ : S} {ρ : S →+ ℂ}

/-- The terms at `e₁ e₂` of the generators are read off from the polynomials `H`. -/
private theorem coeff_topEntry (hρ : ∀ u, ρ (e₁ * e₂ * algebraMap ℂ S u) = u) {j k : ℕ}
    (η : ℕ → ℕ) (H : ℕ → MvPolynomial (Fin 2) ℂ) (i a : ℕ) (u : ℂ) :
    ρ (laurentCoeff S (k - 1 - j) (C e₁ * C e₂ * topEntry S η H i a *
      algebraMap ℂ (LaurentPolynomial S) u)) =
      (if j + 1 ≤ η i + k then (H i).coeff (Finsupp.single 0 (η i + k - (j + 1)) +
        Finsupp.single 1 a) else 0) * u := by
  have h : C e₁ * C e₂ * topEntry S η H i a * algebraMap ℂ (LaurentPolynomial S) u =
      toLaurent ((rowPolynomial S (.map (algebraMap ℂ S) (H i))).coeff a) *
        (C (e₁ * e₂ * algebraMap ℂ S u) * T (-(η i : ℤ))) := by
    rw [topEntry, algebraMap_laurent, map_mul, map_mul]
    ring
  rw [h, laurentCoeff_mul, laurentCoeff_toLaurent, coeff_rowPolynomial, MvPolynomial.coeff_map]
  split_ifs with h₁ h₂ h₂
  · rw [show ((k : ℤ) - 1 - j - -(η i : ℤ)).toNat = η i + k - (j + 1) by omega, mul_left_comm,
      ← map_mul, hρ]
  · omega
  · omega
  · simp

end Laurent

/-! ### The relations over the Laurent polynomials -/

section Relations

open Polynomial (toLaurent)
open LaurentPolynomial (C T)

variable {N L j k : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S] {e₁ e₂ : S}

/-- The rows of the matrix of the generators are the vectors `rowVec` times powers of `x`. -/
private theorem toLaurent_rowMatrix (hk : 1 ≤ k) {η : ℕ → ℕ} {z w : ℤ → ℂ}
    {H : ℕ → MvPolynomial (Fin 2) ℂ} (hw : ∀ i < 0, w i = 0) (hz : ∀ i : ℕ, η i < j → z i = 0)
    {F : ℕ → MvPolynomial (Fin 2) S}
    (hF : ∀ i, F i = .X 0 ^ η i * .X 1 ^ i -
      .C (e₁ * algebraMap ℂ S (z i)) * (.X 0 ^ (η i - j) * .X 1 ^ (i + L)) -
      .C (e₂ * algebraMap ℂ S (w (i - L - 1))) * (.X 0 ^ (η i + k - 1) * .X 1 ^ (i - L - 1)) +
      .C (e₁ * e₂) * .map (algebraMap ℂ S) (H i)) (i s : Fin m) :
    toLaurent (rowMatrix F m i s) = T (η i) * rowVec L (C e₁) (C e₂) (T (-(j : ℤ))) (T (k - 1)) z w
      (topEntry S η H) m i s := by
  have h₀ : (.X 0 ^ η i * .X 1 ^ (i : ℕ) : MvPolynomial (Fin 2) S) =
      .C 1 * (.X 0 ^ η i * .X 1 ^ (i : ℕ)) := by rw [map_one, one_mul]
  have h₁ (p : MvPolynomial (Fin 2) S) : toLaurent ((rowPolynomial S (.C (e₁ * e₂) * p)).coeff s) =
      C (e₁ * e₂) * toLaurent ((rowPolynomial S p).coeff s) := by
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, Polynomial.coeff_smul, Polynomial.smul_eq_C_mul,
      map_mul, Polynomial.toLaurent_C]
  have h₂ : (T (-(η i : ℤ)) * T (η i) : LaurentPolynomial S) = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  rw [rowMatrix, Matrix.of_apply, hF, h₀]
  simp only [map_add, map_sub, Polynomial.coeff_add, Polynomial.coeff_sub, rowPolynomial_monomial,
    h₁]
  have h₃ : (if (s : ℕ) = i then C 1 * T (η i) else 0 : LaurentPolynomial S) =
      T (η i) * unitVec m _ i s := by
    simp only [unitVec, Nat.cast_inj, mul_ite, mul_one, mul_zero, map_one, one_mul]
  have h₄ : (if (s : ℕ) = i + L then C (e₁ * algebraMap ℂ S (z i)) * T (η i - j : ℕ) else 0 :
      LaurentPolynomial S) = T (η i) * (C e₁ * (T (-(j : ℤ)) *
        algebraMap ℂ (LaurentPolynomial S) (z i) * unitVec m _ (i + L) s)) := by
    simp only [unitVec, show (((s : ℕ) : ℤ) = i + L) ↔ (s : ℕ) = i + L by omega]
    split_ifs
    · rcases lt_or_ge (η i) j with h | h
      · simp [hz i h]
      · rw [Nat.cast_sub h, sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, algebraMap_laurent]
        ring
    · ring
  have h₅ : (if (s : ℕ) = i - L - 1 then C (e₂ * algebraMap ℂ S (w (i - L - 1))) *
      T (η i + k - 1 : ℕ) else 0 : LaurentPolynomial S) = T (η i) * (C e₂ * (T (k - 1) *
        algebraMap ℂ (LaurentPolynomial S) (w (i - L - 1)) * unitVec m _ (i - L - 1) s)) := by
    rcases lt_or_ge ((i : ℤ) - L - 1) 0 with h | h
    · simp [hw _ h]
    · simp only [unitVec, show (((s : ℕ) : ℤ) = i - L - 1) ↔ (s : ℕ) = i - L - 1 by omega]
      split_ifs
      · rw [Nat.cast_sub (by omega), Nat.cast_add, add_sub_assoc, Nat.cast_one,
          LaurentPolynomial.T_add, map_mul, algebraMap_laurent]
        ring
      · ring
  rw [h₃, h₄, h₅, rowVec, map_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, topEntry]
  linear_combination -C e₁ * C e₂ *
    toLaurent ((rowPolynomial S (.map (algebraMap ℂ S) (H i))).coeff s) * h₂

/-- The relations at the exponents `n`, multiplied by the inverse matrices of the inputs. -/
private theorem exists_splitForm_eq (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0)
    {F : Role → ℕ → MvPolynomial (Fin 2) S} {η : Role → ℕ → ℕ} {z w : Role → ℤ → ℂ}
    {Q : Role → ℕ → ℕ → LaurentPolynomial S} {α β : LaurentPolynomial S}
    (hF : ∀ r (i s : Fin m), toLaurent (rowMatrix (F r) m i s) =
      T (η r i) * rowVec L (C e₁) (C e₂) α β (z r) (w r) (Q r) m i s)
    (hz : ∀ r i, (N : ℤ) ≤ i → z r i = 0) (hw : ∀ r, ∀ i < 0, w r i = 0) (hm : N + L ≤ m)
    {n : SplitIndex d → ℕ} (hn : ∀ p, n p < m)
    (hRel : HasSplitRelations d m fun r ↦ rowMatrix (F r) m) :
    ∃ c : Polynomial S, splitForm d m _ (fun p ↦ if p.1 = .output
      then rowVec L (C e₁) (C e₂) α β (z p.1) (w p.1) (Q p.1) m (n p)
      else colVec L (C e₁) (C e₂) α β (z p.1) (w p.1) (Q p.1) m (n p)) =
        toLaurent c * T (∑ p, roleSign p.1 * (η p.1 (n p) : ℤ)) := by
  have hC {e : S} (he : e * e = 0) : (C e * C e : LaurentPolynomial S) = 0 := by
    rw [← map_mul, he, map_zero]
  obtain ⟨c, hc⟩ := hRel fun v ↦ ⟨n ⟨.output, v⟩, hn _⟩
  have h₃ := splitForm_of_relation (A := fun r ↦ (rowMatrix (F r) m).map toLaurent)
    (τ := fun p ↦ ⟨n p, hn p⟩) (c := fun e ↦ toLaurent (c e)) (u := fun p ↦ if p.1 = .output
      then rowVec L (C e₁) (C e₂) α β (z p.1) (w p.1) (Q p.1) m (n p)
      else colVec L (C e₁) (C e₂) α β (z p.1) (w p.1) (Q p.1) m (n p))
    (X := fun p ↦ T (η p.1 (n p))) (fun e ↦ ?_) (fun v s ↦ ?_) (fun v i ↦ ?_)
  · refine ⟨c fun v ↦ ⟨n (inputVar d v), hn _⟩, ?_⟩
    rw [prod_T, prod_T] at h₃
    have h₄ : ∑ p, roleSign p.1 * (η p.1 (n p) : ℤ) =
        ∑ v, (η (inputVar d v).1 (n (inputVar d v)) : ℤ) +
          -∑ v : Fin (d + d), (η .output (n ⟨.output, v⟩) : ℤ) := by
      rw [sum_index, ← sum_neg_distrib]
      exact congrArg₂ _ (sum_congr rfl fun v _ ↦ by rw [roleSign_inputVar, one_mul])
        (sum_congr rfl fun v _ ↦ neg_one_mul _)
    rw [h₄, LaurentPolynomial.T_add, ← mul_assoc, ← h₃, mul_right_comm, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, one_mul]
  · have := congrArg toLaurent (hc e)
    simp only [map_sum, map_mul, map_prod, Polynomial.toLaurent_C] at this
    exact this
  · rw [ite_eq_left rfl]
    exact hF .output _ s
  · have h₄ : (inputVar d v).1 ≠ .output := fun h ↦ by
      have := roleSign_inputVar v
      rw [h] at this
      cases this
    rw [← inputVar_fst, ite_eq_right h₄]
    simp only [Matrix.map_apply, hF, mul_assoc, ← mul_sum]
    refine (congrArg _ (rowVec_dotProduct_colVec (hC h₁) (hC h₂) (hz _) (hw _) hm i.2
      (hn (inputVar d v)))).trans ?_
    simp only [Fin.ext_iff, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [h]
    · rfl

end Relations

/-! ### The comparison of coefficients -/

section Comparison

open LaurentPolynomial (C T)

variable {N L j k : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S] {e₁ e₂ : S} {ρ : S →+ ℂ}
  {U : DiagramTriple} {z w : Role × Fin N → ℂ} {H : Role → ℕ → MvPolynomial (Fin 2) ℂ}

private theorem extendRow_eq_zero (z : Role × Fin N → ℂ) (r : Role) {i : ℤ}
    (hi : i < 0 ∨ (N : ℤ) ≤ i) : extendRow z r i = 0 := dite_eq_right (by omega)

/-- The term of `mixedValue` at the variables `p` and `q`. -/
private def mixedTerm (L : ℕ) (τ : SplitIndex d → ℤ) (z w : Role × Fin N → ℂ) (p q : SplitIndex d) :
    ℂ :=
  roleSign p.1 * roleSign q.1 * extendRow w p.1 (min (τ p) (moveExponent τ p (L + 1) p)) *
    extendRow z q.1 (min (moveExponent τ p (L + 1) q)
      (moveExponent (moveExponent τ p (L + 1)) q (-L) q)) *
    (splitValue (moveExponent (moveExponent τ p (L + 1)) q (-L)) : ℂ)

/-- The factor at `e₁ e₂` if the exponent `p` is moved by one. -/
private def topFactor (S : Type*) [CommRing S] [Algebra ℂ S] (U : DiagramTriple) (L j k : ℕ)
    (z w : Role × Fin N → ℂ) (H : Role → ℕ → MvPolynomial (Fin 2) ℂ) (n : SplitIndex d → ℕ)
    (p : SplitIndex d) : LaurentPolynomial S :=
  if p.1 = .output then topEntry S (U.diagram p.1).rowLen (H p.1) (n p) (n p - 1) else
    T (-(j : ℤ)) * T (k - 1) * algebraMap ℂ (LaurentPolynomial S)
      (extendRow z p.1 (n p + 1) * extendRow w p.1 (n p) +
        extendRow z p.1 (n p - L) * extendRow w p.1 (n p - L)) -
          topEntry S (U.diagram p.1).rowLen (H p.1) (n p + 1) (n p)

omit [Algebra ℂ S] in
private theorem T_mul_T (j k : ℕ) :
    (T (-(j : ℤ)) * T (k - 1) : LaurentPolynomial S) = T (k - 1 - j) := by
  rw [← LaurentPolynomial.T_add]
  congr 1
  ring

/-- The terms at `e₁ e₂` which belong to one variable. -/
private theorem coeff_topFactor (hρ : ∀ u, ρ (e₁ * e₂ * algebraMap ℂ S u) = u)
    (n : SplitIndex d → ℕ) (p : SplitIndex d) :
    ρ (laurentCoeff S (k - 1 - j) (C e₁ * C e₂ * topFactor S U L j k z w H n p *
      algebraMap ℂ (LaurentPolynomial S) (splitValue (moveExponent (fun p ↦ (n p : ℤ)) p 1)))) =
      roleSign p.1 * (splitValue (moveExponent (fun p ↦ (n p : ℤ)) p 1) : ℂ) *
        secondCoeff (U.diagram p.1) L j k (extendRow z p.1) (extendRow w p.1) (H p.1)
          (raisedIndex (fun p ↦ (n p : ℤ)) p) + mixedTerm L (fun p ↦ (n p : ℤ)) z w p p := by
  have h₁ (v : ℂ) (u : ℂ) : ρ (laurentCoeff S (k - 1 - j) (C e₁ * C e₂ * (T (-(j : ℤ)) * T (k - 1) *
      algebraMap ℂ (LaurentPolynomial S) v) * algebraMap ℂ (LaurentPolynomial S) u)) = v * u := by
    rw [show C e₁ * C e₂ * (T (-(j : ℤ)) * T (k - 1) * algebraMap ℂ (LaurentPolynomial S) v) *
      algebraMap ℂ (LaurentPolynomial S) u = C (e₁ * e₂ * algebraMap ℂ S (v * u)) * T (k - 1 - j) by
        rw [T_mul_T, algebraMap_laurent, algebraMap_laurent, map_mul, map_mul, map_mul, map_mul]
        ring, laurentCoeff_single, ite_eq_left rfl, hρ]
  rw [mixedTerm, moveExponent_add, show (L : ℤ) + 1 + -L = 1 by ring]
  generalize hx : ((splitValue (moveExponent (fun p ↦ (n p : ℤ)) p 1) : ℚ) : ℂ) = x
  simp only [raisedIndex, moveExponent_same]
  by_cases hp : p.1 = .output
  · have hσ : roleSign p.1 = -1 := by rw [hp]; rfl
    rw [topFactor, ite_eq_left hp, coeff_topEntry hρ, hσ]
    rcases Nat.eq_zero_or_pos (n p) with h₀ | h₀
    · rw [← hx, splitValue_of_neg (p := p) (by rw [moveExponent_same, hσ]; omega)]
      simp
    · rw [show min (n p : ℤ) (n p + -1 * 1) = (n p - 1 : ℕ) by omega,
        show min (n p : ℤ) (n p + -1 * (L + 1)) = (n p - 1 : ℕ) - L by omega,
        show min (n p + -1 * (L + 1) : ℤ) (n p + -1 * 1) = (n p - 1 : ℕ) - L by omega]
      simp only [secondCoeff, Int.natCast_nonneg, true_and, Int.toNat_natCast,
        Nat.sub_add_cancel h₀]
      push_cast
      ring
  · have hσ := roleSign_of_ne hp
    rw [topFactor, ite_eq_right hp, mul_sub, sub_mul, map_sub, map_sub, coeff_topEntry hρ, h₁, hσ]
    rw [show min (n p : ℤ) (n p + 1 * 1) = n p by omega,
      show min (n p : ℤ) (n p + 1 * (L + 1)) = n p by omega,
      show min (n p + 1 * (L + 1) : ℤ) (n p + 1 * 1) = n p + 1 by omega]
    simp only [secondCoeff, Int.natCast_nonneg, true_and, Int.toNat_natCast]
    push_cast
    ring

/-- The vectors of the generators are deformations of unit vectors along the moves. -/
private theorem vectors_eq {R : Type*} [CommRing R] [Algebra ℂ R] {e₁ e₂ α β : R}
    {z w : Role → ℤ → ℂ} {Q : Role → ℕ → ℕ → R} (n : SplitIndex d → ℕ) :
    (fun p : SplitIndex d ↦ if p.1 = .output then rowVec L e₁ e₂ α β (z p.1) (w p.1) (Q p.1) m (n p)
      else colVec L e₁ e₂ α β (z p.1) (w p.1) (Q p.1) m (n p)) =
    (fun p ↦ unitVec m R (n p)) + e₁ • (fun p ↦ (α * algebraMap ℂ R (roleSign p.1 *
        z p.1 (min (n p) (moveExponent (fun p ↦ (n p : ℤ)) p (-L) p)))) •
          unitVec m R (moveExponent (fun p ↦ (n p : ℤ)) p (-L) p)) +
      e₂ • ((fun p ↦ (β * algebraMap ℂ R (roleSign p.1 *
        w p.1 (min (n p) (moveExponent (fun p ↦ (n p : ℤ)) p (L + 1) p)))) •
          unitVec m R (moveExponent (fun p ↦ (n p : ℤ)) p (L + 1) p)) +
        e₁ • fun p ↦ if p.1 = .output then fun s : Fin m ↦ Q p.1 (n p) s else
          (α * β * algebraMap ℂ R (z p.1 (n p + 1) * w p.1 (n p) + z p.1 (n p - L) *
            w p.1 (n p - L))) • unitVec m R (n p + 1) - fun s : Fin m ↦ Q p.1 s (n p)) := by
  ext1 p
  simp only [Pi.add_apply, Pi.smul_apply, moveExponent_same]
  by_cases hp : p.1 = .output
  · have hσ : roleSign p.1 = -1 := by rw [hp]; rfl
    rw [ite_eq_left hp, ite_eq_left hp, rowVec, hσ,
      show min (n p : ℤ) (n p + -1 * -L) = n p by omega,
      show min (n p : ℤ) (n p + -1 * (L + 1)) = n p - L - 1 by omega,
      show (n p + -1 * -L : ℤ) = n p + L by omega,
      show (n p + -1 * (L + 1) : ℤ) = n p - L - 1 by omega]
    simp
  · have hσ := roleSign_of_ne hp
    rw [ite_eq_right hp, ite_eq_right hp, colVec, hσ,
      show min (n p : ℤ) (n p + 1 * -L) = n p - L by omega,
      show min (n p : ℤ) (n p + 1 * (L + 1)) = n p by omega,
      show (n p + 1 * -L : ℤ) = n p - L by omega,
      show (n p + 1 * (L + 1) : ℤ) = n p + L + 1 by omega]
    simp

/-- The comparison of the coefficients at `e₁ e₂ x ^ (k - 1 - j)` over a general algebra. -/
private theorem sum_add_mixedValue (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0)
    (hρ : ∀ u, ρ (e₁ * e₂ * algebraMap ℂ S u) = u) (hρ₀ : ∀ u, ρ (algebraMap ℂ S u) = 0)
    (hρ₁ : ∀ u, ρ (e₁ * algebraMap ℂ S u) = 0) (hρ₂ : ∀ u, ρ (e₂ * algebraMap ℂ S u) = 0)
    (hk : 1 ≤ k) {F : Role → ℕ → MvPolynomial (Fin 2) S}
    (hF : ∀ r i, F r i = .X 0 ^ (U.diagram r).rowLen i * .X 1 ^ i -
      .C (e₁ * algebraMap ℂ S (extendRow z r i)) *
        (.X 0 ^ ((U.diagram r).rowLen i - j) * .X 1 ^ (i + L)) -
      .C (e₂ * algebraMap ℂ S (extendRow w r (i - L - 1))) *
        (.X 0 ^ ((U.diagram r).rowLen i + k - 1) * .X 1 ^ (i - L - 1)) +
      .C (e₁ * e₂) * .map (algebraMap ℂ S) (H r i))
    (hz : ∀ r (i : ℕ), (U.diagram r).rowLen i < j → extendRow z r i = 0)
    {n : SplitIndex d → ℕ} (hτ : IsNearSplit fun p ↦ (n p : ℤ))
    (hWeight : splitWeight U (fun p ↦ (n p : ℤ)) = k - j) (hm : N + L ≤ m)
    (hn : ∀ p, n p + (L + 1) < m) (hRel : HasSplitRelations d m fun r ↦ rowMatrix (F r) m) :
    ∑ p, roleSign p.1 * (splitValue (moveExponent (fun p ↦ (n p : ℤ)) p 1) : ℂ) *
      secondCoeff (U.diagram p.1) L j k (extendRow z p.1) (extendRow w p.1) (H p.1)
        (raisedIndex (fun p ↦ (n p : ℤ)) p) + mixedValue L (fun p ↦ (n p : ℤ)) z w = 0 := by
  have hC {e : S} (he : e * e = 0) : (C e * C e : LaurentPolynomial S) = 0 := by
    rw [← map_mul, he, map_zero]
  obtain ⟨c, hc⟩ := exists_splitForm_eq h₁ h₂ (N := N) (L := L) (z := extendRow z)
    (w := extendRow w) (n := n)
    (fun r ↦ toLaurent_rowMatrix (m := m) hk (fun i hi ↦ extendRow_eq_zero w r (.inl hi)) (hz r)
      (hF r)) (fun r i hi ↦ extendRow_eq_zero z r (.inr hi))
      (fun r i hi ↦ extendRow_eq_zero w r (.inl hi)) hm (fun p ↦ by have := hn p; omega) hRel
  replace hc := (congrArg (splitForm d m _) (vectors_eq
    (Q := fun r ↦ topEntry S (U.diagram r).rowLen (H r)) n)).symm.trans hc
  beta_reduce at hc
  rw [splitForm_deformation (hC h₁) (hC h₂) hτ (fun p ↦ mod_cast hn p)
    (x := topFactor S U L j k z w H n) (fun p s hs ↦ ?_)] at hc
  · have h₃ (s : S) (hs : ρ s = 0) (a b : ℤ) : ρ (laurentCoeff S a (C s * T b)) = 0 := by
      rw [laurentCoeff_single]
      split_ifs
      · exact hs
      · exact map_zero ρ
    have h₄ (u : ℂ) : ρ (laurentCoeff S (k - 1 - j) (algebraMap ℂ _ u)) = 0 := by
      simpa [algebraMap_laurent] using h₃ _ (hρ₀ u) (k - 1 - j) 0
    have h₅ {e : S} (he : ∀ u, ρ (e * algebraMap ℂ S u) = 0) (a : ℤ) (u : ℂ) :
        ρ (laurentCoeff S (k - 1 - j) (C e * T a * algebraMap ℂ _ u)) = 0 := by
      rw [algebraMap_laurent, mul_right_comm, ← map_mul]
      exact h₃ _ (he u) _ _
    have h₆ (u : ℂ) : ρ (laurentCoeff S (k - 1 - j) (C e₁ * C e₂ * T (-(j : ℤ)) * T (k - 1) *
        algebraMap ℂ _ u)) = u := by
      rw [algebraMap_laurent, mul_assoc (C e₁ * C e₂), T_mul_T, mul_right_comm, ← map_mul,
        ← map_mul, laurentCoeff_single, ite_eq_left rfl, hρ]
    have h₇ : ρ (laurentCoeff S (k - 1 - j) (Polynomial.toLaurent c * T (k - j))) = 0 := by
      have := laurentCoeff_mul (k - 1 - j) (k - j) 1 (Polynomial.toLaurent c)
      rw [map_one, one_mul, laurentCoeff_toLaurent, ite_eq_right (by omega), zero_mul] at this
      rw [this, map_zero]
    have h₈ : (∑ p, roleSign p.1 * ((U.diagram p.1).rowLen (n p) : ℤ)) = k - j := hWeight
    rw [h₈] at hc
    replace hc := congrArg (fun f ↦ ρ (laurentCoeff S (k - 1 - j) f)) hc
    simp only [map_add, map_sum ρ, map_sum (laurentCoeff S _), h₄, h₅ hρ₁, h₅ hρ₂, h₆, h₇,
      coeff_topFactor hρ, sum_add_distrib, zero_add] at hc
    have h₉ (p q : SplitIndex d) : mixedTerm L (fun p ↦ (n p : ℤ)) z w p q = (if q = p then 0 else
        (roleSign p.1 *
          extendRow w p.1 (min (n p) (moveExponent (fun p ↦ (n p : ℤ)) p (L + 1) p))) *
        (roleSign q.1 * extendRow z q.1 (min (n q) (moveExponent (fun p ↦ (n p : ℤ)) q (-L) q))) *
        splitValue (moveExponent (moveExponent (fun p ↦ (n p : ℤ)) p (L + 1)) q (-L))) +
        if q = p then mixedTerm L (fun p ↦ (n p : ℤ)) z w p p else 0 := by
      rcases eq_or_ne q p with rfl | hq
      · rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]
      · rw [ite_eq_right hq, ite_eq_right hq, add_zero, mixedTerm, moveExponent_same _ q,
          moveExponent_same _ q, moveExponent_ne _ hq]
        ring
    change _ + ∑ p, ∑ q, mixedTerm L (fun p ↦ (n p : ℤ)) z w p q = 0
    rw [sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ h₉ p q]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    linear_combination hc
  · simp only [topFactor]
    by_cases hp : p.1 = .output
    · rw [hp, roleSign] at hs
      rw [ite_eq_left hp, ite_eq_left hp, show (s : ℕ) = n p - 1 by omega]
    · rw [ite_eq_right hp, ite_eq_right hp]
      rw [roleSign_of_ne hp] at hs
      simp only [Pi.sub_apply, Pi.smul_apply, unitVec, smul_eq_mul, Nat.cast_add, Nat.cast_one,
        show (s : ℕ) = n p + 1 by omega, ite_true, mul_one]

end Comparison

/-- The coefficient at `e₁ e₂`. -/
private def topCoeff : BiDual →+ ℂ where
  toFun s := s.snd.snd
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The changes of the splitting by the coefficients at `e₁ e₂` which move one exponent by one add
up to minus the second derivative of the splitting. -/
theorem sum_secondCoeff_add_mixedValue_of_relations {N L j k : ℕ} {T : DiagramTriple}
    {τ : SplitIndex d → ℤ} {z w : Role × Fin N → ℂ} (hτ : IsNearSplit τ) (hk : 1 ≤ k)
    (hWeight : splitWeight T τ = k - j) {I : Role → Ideal (MvPolynomial (Fin 2) BiDual)}
    {H : Role → ℕ → MvPolynomial (Fin 2) ℂ}
    (hLift : ∀ r, IsRowLift (T.diagram r) N L j k (extendRow z r) (extendRow w r) (I r) (H r))
    (hRel : ∀ᶠ m in Filter.atTop, HasSplitRelations (S := BiDual) d m fun r ↦
      rowMatrix (S := BiDual) (fun i ↦ rowGenerator (T.diagram r) L j k (extendRow z r)
        (extendRow w r) (H r i) i) m) :
    ∑ p, roleSign p.1 * (splitValue (moveExponent τ p 1) : ℂ) *
      secondCoeff (T.diagram p.1) L j k (extendRow z p.1) (extendRow w p.1) (H p.1)
        (raisedIndex τ p) + mixedValue L τ z w = 0 := by
  lift τ to SplitIndex d → ℕ using hτ.nonneg with n
  obtain ⟨m, hRel, hm⟩ :=
    (hRel.and (Filter.eventually_ge_atTop (N + L + ∑ p, n p + L + 2))).exists
  refine sum_add_mixedValue (S := BiDual) (e₁ := BiDual.first) (e₂ := BiDual.second)
    (ρ := topCoeff) ?_ DualNumber.eps_mul_eps (fun u ↦ ?_) (fun u ↦ rfl) (fun u ↦ ?_) (fun u ↦ ?_)
    hk (fun _ _ ↦ rfl) (fun r ↦ (hLift r).left_short) hτ hWeight (by omega) (fun p ↦ ?_) hRel
  · ext <;> simp [BiDual.first]
  · change (BiDual.first * BiDual.second * algebraMap ℂ BiDual u).snd.snd = u
    simp [BiDual.first, BiDual.second]
    rfl
  · change (BiDual.first * algebraMap ℂ BiDual u).snd.snd = 0
    simp [BiDual.first, TrivSqZeroExt.algebraMap_eq_inl']
  · change (BiDual.second * algebraMap ℂ BiDual u).snd.snd = 0
    simp [BiDual.second]
    rfl
  · have := single_le_sum (fun p _ ↦ Nat.zero_le (n p)) (mem_univ p)
    omega

end QtSelection.ContentRule
