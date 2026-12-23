import QtSelection.ContentRule.LiftedRows

/-!
# The second-order terms of the generators of the rows

An ideal over `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)` contains a deformation of the first monomial after each
row of a diagram, and the monomials of the diagram are independent modulo the ideal. The terms at
`e₁` and `e₂` are given by the vectors `z` and `w`. We compute from them the terms at `e₁ e₂` that
move a row to the row before it. If the degrees of `z` and `w` add up to `x⁻¹ y⁻¹`, then the
generators of two adjacent rows give a recursion for these terms. If they add up to `y⁻¹`, then we
compute the trace of the multiplication by `y` in the basis of the monomials of the diagram.

A monomial after a row is reduced with the generator of this row. A term at `e₁` or `e₂` is reduced
a second time and gives a term at `e₁ e₂`, and a monomial outside the diagram with the factor
`e₁ e₂` is zero.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset MvPolynomial

variable {μ : YoungDiagram} {N L j k : ℕ} {z w : ℤ → ℂ} {H : ℕ → MvPolynomial (Fin 2) ℂ}

/-- The monomial `u x ^ a y ^ b`. -/
private def mon (u : ℂ) (a b : ℕ) : MvPolynomial (Fin 2) ℂ := C u * (X 0 ^ a * X 1 ^ b)

/-- The exponents of the monomial at a cell. -/
private def expo (c : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 c.2 + Finsupp.single 1 c.1

private theorem mon_mul (u : ℂ) (a b a' b' : ℕ) :
    X 0 ^ a' * X 1 ^ b' * mon u a b = mon u (a + a') (b + b') := by
  simp only [mon, pow_add]; ring

private theorem mon_zero (a b : ℕ) : mon 0 a b = 0 := by simp [mon]

private theorem C_mul_mon (u v : ℂ) (a b : ℕ) : C u * mon v a b = mon (u * v) a b := by
  simp only [mon, C_mul, mul_assoc]

private theorem mon_eq_monomial (u : ℂ) (a b : ℕ) : mon u a b = monomial (expo (b, a)) u := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_two, mon]
  simp [expo]

private theorem eq_expo_iff {c : ℕ × ℕ} {m : Fin 2 →₀ ℕ} : m = expo c ↔ c = (m 1, m 0) := by
  constructor
  · rintro rfl; simp [expo]
  · rintro rfl; ext x; fin_cases x <;> simp [expo]

private theorem coeff_mon (u : ℂ) (a b : ℕ) : (mon u a b).coeff (expo (b, a)) = u := by
  rw [mon_eq_monomial, coeff_monomial, ite_eq_left rfl]

private theorem coeff_pow_mul (P : MvPolynomial (Fin 2) ℂ) (a b a' b' : ℕ) :
    (X 0 ^ a' * X 1 ^ b' * P).coeff (expo (b, a)) =
      if a' ≤ a ∧ b' ≤ b then P.coeff (expo (b - b', a - a')) else 0 := by
  have h : X 0 ^ a' * X 1 ^ b' = monomial (expo (b', a')) (1 : ℂ) := by
    rw [← mon_eq_monomial, mon, C_1, one_mul]
  rw [h, coeff_monomial_mul', one_mul]
  congr 1
  · simp [Finsupp.le_def, expo, Fin.forall_fin_two]
  · congr 1; ext x; fin_cases x <;> simp [expo]

private theorem secondCoeff_natCast (i : ℕ) : secondCoeff μ L j k z w H i =
    z (i - L) * w (i - L) - if j + 1 ≤ μ.rowLen (i + 1) + k then
      (H (i + 1)).coeff (expo (i, μ.rowLen (i + 1) + k - (j + 1))) else 0 := by
  simp [secondCoeff, expo]

private theorem sum_Icc_sub (f : ℤ → ℂ) (L : ℕ) (n : ℤ) :
    ∑ h ∈ Icc (n - L) n, f h = ∑ h ∈ Icc (n - 1 - L) (n - 1), f h + f n - f (n - 1 - L) := by
  have h₁ : Icc (n - 1 - L) n = insert (n - 1 - L) (Icc (n - L) n) := by
    ext; simp only [mem_insert, mem_Icc]; omega
  have h₂ : Icc (n - 1 - L) n = insert n (Icc (n - 1 - L) (n - 1)) := by
    ext; simp only [mem_insert, mem_Icc]; omega
  have h₃ := h₁.symm.trans h₂
  apply_fun fun s ↦ ∑ h ∈ s, f h at h₃
  rw [sum_insert (by simp), sum_insert (by simp)] at h₃
  linear_combination h₃

/-! ### Sums over the rows -/

private theorem sum_ite_le (n c : ℕ) (p : ℂ) :
    ∑ b ∈ range n, (if c ≤ b then p else 0) = ((n - c : ℕ) : ℂ) * p := by
  rw [← sum_filter, show (range n).filter (c ≤ ·) = Ico c n by ext; simp; omega, sum_const,
    Nat.card_Ico, nsmul_eq_mul]

/-- The sum of the diagonal entries over a row of length `n`, if the next row has length `m`. -/
private theorem sum_diag (n m c d j : ℕ) (p r s : ℂ) :
    ∑ b ∈ range n, (if m ≤ b then
      (if c ≤ b then p else 0) + (if d ≤ b + j then r else 0) - s else 0) =
      ((n - max m c : ℕ) : ℂ) * p + ((n - max m (d - j) : ℕ) : ℂ) * r - ((n - m : ℕ) : ℂ) * s := by
  simp only [← sum_ite_le, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [max_le_iff, Nat.sub_le_iff_le_add]
  split_ifs <;> first | (exfalso; omega) | ring

private theorem sum_shift {N : ℕ} (L : ℕ) {t : ℤ → ℂ} {G : ℕ → ℂ} (ht : ∀ i < 0, t i = 0)
    (hG : ∀ i, N ≤ i → G i = 0) :
    ∑ i ∈ range N, t (i - L) * G i = ∑ i ∈ range N, t i * G (i + L) := by
  have h₁ := sum_range_add (fun i : ℕ ↦ t (i - L) * G i) N L
  have h₂ := sum_range_add (fun i : ℕ ↦ t (i - L) * G i) L N
  rw [sum_eq_zero (s := range L) fun i _ ↦ by rw [hG _ (by omega), mul_zero], add_zero] at h₁
  rw [sum_eq_zero (s := range L) fun i hi ↦ by
    rw [ht _ (by have := mem_range.mp hi; omega), zero_mul], zero_add, add_comm L] at h₂
  rw [← h₁, h₂]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [add_comm L i]; push_cast; ring_nf

/-- The sum of the diagonal entries over all rows, for rows of lengths `η`. -/
private theorem sum_rows {N L j : ℕ} {η : ℕ → ℕ} {z w : ℤ → ℂ} (hη : Antitone η)
    (hN : ∀ i, N ≤ i → η i = 0) (hz : ∀ i < 0, z i = 0) (hw : ∀ i < 0, w i = 0)
    (h₁ : ∀ i : ℕ, η i < η (i + L + 1) + j → z i = z (i + 1))
    (h₂ : ∀ i : ℕ, η (i + L) + (j + 1) ≤ η i → w i = w (i - 1)) (s : ℕ → ℂ) :
    ∑ i ∈ range N, (((η i - max (η (i + 1)) (η (i + L + 1) + j) : ℕ) : ℂ) * (z (i + 1) * w i) +
      ((η i - max (η (i + 1)) (η (i - L) - j) : ℕ) : ℂ) * (z (i - L) * w (i - L)) -
        ((η i - η (i + 1) : ℕ) : ℂ) * s i) =
    ∑ i ∈ range N, (((η i - η (i + 1) : ℤ) : ℂ) * (z (i - L) * w (i - L) - s i) -
      (((η i - η (i + L + 1) : ℤ) : ℂ) - j) * (z i - z (i + 1)) * w i) := by
  let G (i : ℕ) : ℕ := η i - η (i + 1) - (η i - max (η (i + 1)) (η (i - L) - j))
  let f (i : ℕ) : ℂ := ((η i - (η (i + L) + j) : ℕ) : ℂ) * (z i * w i)
  have hf (i : ℕ) : ((η i - max (η (i + 1)) (η (i + L + 1) + j) : ℕ) : ℂ) * (z (i + 1) * w i) +
      ((η i - max (η (i + 1)) (η (i - L) - j) : ℕ) : ℂ) * (z (i - L) * w (i - L)) -
        ((η i - η (i + 1) : ℕ) : ℂ) * s i -
      (((η i - η (i + 1) : ℤ) : ℂ) * (z (i - L) * w (i - L) - s i) -
        (((η i - η (i + L + 1) : ℤ) : ℂ) - j) * (z i - z (i + 1)) * w i) =
      f i - f (i + 1) + (z i * w i * G (i + L) - z (i - L) * w (i - L) * G i) := by
    have a₁ := hη (show i ≤ i + 1 by omega)
    have a₂ := hη (show i + 1 ≤ i + L + 1 by omega)
    have a₃ := hη (show i + L ≤ i + L + 1 by omega)
    have b₁ : ((η i - max (η (i + 1)) (η (i - L) - j) : ℕ) : ℂ) + G i + η (i + 1) = η i := by
      norm_cast; simp only [G]; omega
    have b₂ : ((η i - η (i + 1) : ℕ) : ℂ) + η (i + 1) = η i := by norm_cast; omega
    simp only [f, show i + 1 + L = i + L + 1 by omega]
    push_cast
    rcases lt_or_ge (η i) (η (i + L + 1) + j) with hi | hi
    · rw [show η i - max (η (i + 1)) (η (i + L + 1) + j) = 0 by omega,
        show η i - (η (i + L) + j) = 0 by omega, show η (i + 1) - (η (i + L + 1) + j) = 0 by omega,
        show G (i + L) = 0 by simp only [G, Nat.add_sub_cancel]; omega, h₁ i hi]
      push_cast
      linear_combination z (i - L) * w (i - L) * b₁ - s i * b₂
    · have b₃ : (G (i + L) : ℂ) + (η i - (η (i + L) + j) : ℕ) + η (i + L + 1) + j = η i := by
        norm_cast; simp only [G, Nat.add_sub_cancel]; omega
      have b₄ : ((η i - max (η (i + 1)) (η (i + L + 1) + j) : ℕ) : ℂ) +
          (η (i + 1) - (η (i + L + 1) + j) : ℕ) + η (i + L + 1) + j = η i := by
        norm_cast; omega
      have b₅ : ((η (i + 1) - (η (i + L + 1) + j) : ℕ) : ℂ) * (w (i + 1) - w i) = 0 := by
        rcases Nat.eq_zero_or_pos (η (i + 1) - (η (i + L + 1) + j)) with h₀ | h₀
        · rw [h₀, Nat.cast_zero, zero_mul]
        · have := h₂ (i + 1) (by rw [show i + 1 + L = i + L + 1 by omega]; omega)
          push_cast at this
          rw [this, add_sub_cancel_right, sub_self, mul_zero]
      linear_combination z (i - L) * w (i - L) * b₁ - s i * b₂ - z i * w i * b₃ +
        z (i + 1) * w i * b₄ + z (i + 1) * b₅
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_congr rfl fun i _ ↦ hf i, sum_add_distrib,
    sum_range_sub', sum_sub_distrib, sum_shift (t := fun i ↦ z i * w i) (G := fun i ↦ (G i : ℂ)) L
      (fun i hi ↦ by rw [hz i hi, zero_mul]) (fun i hi ↦ by simp [G, hN i hi]), sub_self, add_zero]
  have f₁ : f N = 0 := by simp [f, hN N le_rfl]
  have f₂ : f 0 = 0 := by
    simp only [f]
    rcases Nat.eq_zero_or_pos (η 0 - (η (0 + L) + j)) with h₀ | h₀
    · rw [h₀, Nat.cast_zero, zero_mul]
    · rw [h₂ 0 (by omega), hw _ (by simp), mul_zero, mul_zero]
  rw [f₁, f₂, sub_self]

/-! ### Reduction to the monomials of the diagram -/

section Rewriting

variable {S A : Type*} [CommRing S] [Algebra ℂ S] [CommRing A] [Algebra S A] {e₁ e₂ : S}
  {ρ : S →+ ℂ} {q : MvPolynomial (Fin 2) S →ₐ[S] A}

/-- The elements `e₁` and `e₂` of `S` have square zero, `ρ` is the coefficient at `e₁ e₂`, and the
images of the generators of the rows in `A` are zero. -/
private structure RowRelations (μ : YoungDiagram) (L j k : ℕ) (z w : ℤ → ℂ)
    (H : ℕ → MvPolynomial (Fin 2) ℂ) (e₁ e₂ : S) (ρ : S →+ ℂ) (q : MvPolynomial (Fin 2) S →ₐ[S] A) :
    Prop where
  first_sq : e₁ * e₁ = 0
  second_sq : e₂ * e₂ = 0
  coeff_both : ∀ u, ρ (e₁ * e₂ * algebraMap ℂ S u) = u
  coeff_second : ∀ u, ρ (e₂ * algebraMap ℂ S u) = 0
  pos : 1 ≤ k
  rel : ∀ i : ℕ, q (X 0 ^ μ.rowLen i * X 1 ^ i -
    C (e₁ * algebraMap ℂ S (z i)) * (X 0 ^ (μ.rowLen i - j) * X 1 ^ (i + L)) -
    C (e₂ * algebraMap ℂ S (w (i - L - 1))) * (X 0 ^ (μ.rowLen i + k - 1) * X 1 ^ (i - L - 1)) +
    C (e₁ * e₂) * MvPolynomial.map (algebraMap ℂ S) (H i)) = 0
  left_neg : ∀ i, i < 0 → z i = 0
  right_neg : ∀ i, i < 0 → w i = 0
  left_short : ∀ i : ℕ, μ.rowLen i < j → z i = 0
  left_eq : ∀ i : ℕ, μ.rowLen i < μ.rowLen (i + L + 1) + j → z i = z (i + 1)
  right_eq : ∀ i : ℕ, μ.rowLen (i + L) + k ≤ μ.rowLen i → w i = w (i - 1)

/-- The class of a polynomial with complex coefficients. -/
private def cls (q : MvPolynomial (Fin 2) S →ₐ[S] A) : MvPolynomial (Fin 2) ℂ →+* A :=
  q.toRingHom.comp (MvPolynomial.map (algebraMap ℂ S))

omit [Algebra ℂ S] in
private theorem smul_eq (q : MvPolynomial (Fin 2) S →ₐ[S] A) (s : S) (a : A) :
    s • a = q (C s) * a := by
  rw [Algebra.smul_def, ← q.commutes]; rfl

private theorem cls_mon (u : ℂ) (a b : ℕ) :
    cls q (mon u a b) = algebraMap ℂ S u • q (X 0 ^ a * X 1 ^ b) := by
  rw [smul_eq q]; simp [cls, mon]

private theorem cls_mon_eq (u : ℂ) (a b : ℕ) :
    cls q (mon u a b) = cls q (C u) * cls q (mon 1 a (b + 0)) := by
  rw [← map_mul, C_mul_mon, mul_one, add_zero]

private theorem coord_mon (B : Module.Basis μ.cells S A)
    (hB : ∀ c, B c = q (X 0 ^ c.1.2 * X 1 ^ c.1.1)) (c : μ.cells) {a b : ℕ} (ha : a < μ.rowLen b)
    (u : ℂ) : B.coord c (cls q (mon u a b)) = if c.1 = (b, a) then algebraMap ℂ S u else 0 := by
  have hc : (b, a) ∈ μ.cells := by
    rwa [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  rw [cls_mon, ← hB ⟨(b, a), hc⟩, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact if_congr (by rw [eq_comm, Subtype.ext_iff]) rfl rfl

namespace RowRelations

section General

variable (h : RowRelations μ L j k z w H e₁ e₂ ρ q)

include h

/-- The monomials after the row `i`, reduced once. -/
private theorem reduce {i a : ℕ} (ha : μ.rowLen i ≤ a) (b : ℕ) :
    cls q (mon 1 a (i + b)) = e₁ • cls q (mon (z i) (a - j) (i + L + b)) +
      e₂ • cls q (mon (w (i - L - 1)) (a + k - 1) (i - L - 1 + b)) -
      (e₁ * e₂) • cls q (X 0 ^ (a - μ.rowLen i) * X 1 ^ b * H i) := by
  have hz : mon (z i) (a - j) (i + L + b) =
      X 0 ^ (a - μ.rowLen i) * X 1 ^ b * mon (z i) (μ.rowLen i - j) (i + L) := by
    rcases lt_or_ge (μ.rowLen i) j with hj | hj
    · simp [h.left_short i hj, mon_zero]
    · rw [mon_mul]; congr 1; omega
  have hk := h.pos
  rw [hz, show mon (w (i - L - 1)) (a + k - 1) (i - L - 1 + b) =
      X 0 ^ (a - μ.rowLen i) * X 1 ^ b * mon (w (i - L - 1)) (μ.rowLen i + k - 1) (i - L - 1) by
    rw [mon_mul]; congr 1; omega, show mon 1 a (i + b) =
      X 0 ^ (a - μ.rowLen i) * X 1 ^ b * mon 1 (μ.rowLen i) i by rw [mon_mul]; congr 1; omega]
  have hm := h.rel i
  simp only [map_add, map_sub, map_mul, map_pow] at hm
  simp only [smul_eq q, mon, cls, RingHom.comp_apply, map_mul, map_pow, map_C, map_X, map_one,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  linear_combination q (X 0) ^ (a - μ.rowLen i) * q (X 1) ^ b * hm

/-- The monomials after the row `i` in the terms at `e₁`. -/
private theorem first_reduce {i a : ℕ} (ha : μ.rowLen i ≤ a) (u : ℂ) :
    e₁ • cls q (mon u a i) =
      (e₁ * e₂) • cls q (mon (u * w (i - L - 1)) (a + k - 1) (i - L - 1)) := by
  rw [cls_mon_eq, h.reduce ha, mul_sub, mul_add, smul_sub, smul_add, ← C_mul_mon u, map_mul _ (C u)]
  simp only [mul_smul_comm, smul_smul, ← mul_assoc, h.first_sq, zero_mul, zero_smul, zero_add,
    sub_zero, add_zero]

/-- The monomials after the row `i` in the terms at `e₂`. -/
private theorem second_reduce {i a : ℕ} (ha : μ.rowLen i ≤ a) (u : ℂ) :
    e₂ • cls q (mon u a i) = (e₁ * e₂) • cls q (mon (u * z i) (a - j) (i + L)) := by
  rw [cls_mon_eq, h.reduce ha, mul_sub, mul_add, smul_sub, smul_add, ← C_mul_mon u, map_mul _ (C u)]
  simp only [mul_smul_comm, smul_smul, ← mul_assoc, h.second_sq, mul_comm e₁, zero_mul,
    zero_smul, sub_zero, add_zero]

/-- The monomials after the row `i` in the terms at `e₁ e₂`. -/
private theorem both_reduce {i a : ℕ} (ha : μ.rowLen i ≤ a) (u : ℂ) :
    (e₁ * e₂) • cls q (mon u a i) = 0 := by
  rw [mul_smul, h.second_reduce ha, smul_smul, ← mul_assoc, h.first_sq, zero_mul, zero_smul]

/-- The terms at `e₁ e₂` in the standard monomials. -/
private theorem both_cls (P : MvPolynomial (Fin 2) ℂ) : (e₁ * e₂) • cls q P =
    ∑ c : μ.cells, (e₁ * e₂ * algebraMap ℂ S (P.coeff (expo c.1))) •
      q (X 0 ^ c.1.2 * X 1 ^ c.1.1) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, smul_add, hP, hQ, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, mul_add, add_smul, sum_add_distrib]
  | monomial m u =>
    simp only [coeff_monomial, eq_expo_iff]
    rw [show monomial m u = mon u (m 0) (m 1) by
      rw [mon_eq_monomial, ← eq_expo_iff.mpr (rfl : (m 1, m 0) = _)]]
    by_cases hm : (m 1, m 0) ∈ μ.cells
    · rw [sum_eq_single ⟨_, hm⟩ (fun c _ hc ↦ ?_) (by simp), ite_eq_left rfl, cls_mon, smul_smul]
      rw [ite_eq_right fun hc' ↦ hc (Subtype.ext hc'), map_zero, mul_zero, zero_smul]
    · rw [h.both_reduce, sum_eq_zero fun c _ ↦ ?_]
      · rw [ite_eq_right fun hc ↦ hm (by rw [← hc]; exact c.2), map_zero, mul_zero, zero_smul]
      · rwa [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, not_lt] at hm

/-- If `e₁ e₂ P` is zero, then the coefficients of `P` at the cells of the diagram are zero. -/
private theorem coeff_eq_zero
    (hI : LinearIndependent S fun c : μ.cells ↦ q (X 0 ^ c.1.2 * X 1 ^ c.1.1))
    {P : MvPolynomial (Fin 2) ℂ} (hP : (e₁ * e₂) • cls q P = 0) {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    P.coeff (expo c) = 0 := by
  rw [h.both_cls] at hP
  rw [← h.coeff_both (P.coeff (expo c)), Fintype.linearIndependent_iff.mp hI _ hP ⟨c, hc⟩,
    map_zero]

private theorem coord_both (B : Module.Basis μ.cells S A)
    (hB : ∀ c, B c = q (X 0 ^ c.1.2 * X 1 ^ c.1.1)) (c : μ.cells) (P : MvPolynomial (Fin 2) ℂ) :
    ρ (B.coord c ((e₁ * e₂) • cls q P)) = P.coeff (expo c.1) := by
  simp only [h.both_cls, ← hB]
  rw [Module.Basis.coord_apply, Module.Basis.repr_sum_self, h.coeff_both]

private theorem coord_first (B : Module.Basis μ.cells S A)
    (hB : ∀ c, B c = q (X 0 ^ c.1.2 * X 1 ^ c.1.1)) {i b : ℕ} (hc : (i, b) ∈ μ.cells) {u : ℂ}
    (hu : j ≤ b ∨ u = 0) (hk : k = j + 1) :
    ρ (B.coord ⟨_, hc⟩ (e₁ • cls q (mon u (b - j) (i + L + 1)))) =
      if μ.rowLen (i + L + 1) + j ≤ b then u * w i else 0 := by
  rcases hu with hb | rfl
  · split_ifs with hi
    · rw [h.first_reduce (by omega), h.coord_both B hB]
      rw [show b - j + k - 1 = b by omega, show i + L + 1 - L - 1 = i by omega, coeff_mon]
      congr 2; push_cast; ring
    · rw [map_smul, coord_mon B hB _ (by omega), ite_eq_right (by simp; omega), smul_zero, map_zero]
  · simp [mon_zero]

private theorem coord_second (B : Module.Basis μ.cells S A)
    (hB : ∀ c, B c = q (X 0 ^ c.1.2 * X 1 ^ c.1.1)) {i b : ℕ} (hc : (i, b) ∈ μ.cells) :
    ρ (B.coord ⟨_, hc⟩ (e₂ • cls q (mon (w (i - L)) (b + j) (i - L)))) =
      if μ.rowLen (i - L) ≤ b + j then z (i - L) * w (i - L) else 0 := by
  rcases lt_or_ge i L with hi | hi
  · simp [h.right_neg (i - L) (by omega), mon_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel, show ((n + L : ℕ) : ℤ) - L = n by push_cast; ring]
  split_ifs with hi
  · rw [h.second_reduce hi, h.coord_both B hB, Nat.add_sub_cancel, coeff_mon, mul_comm]
  · rw [map_smul, coord_mon B hB _ (by omega)]
    split_ifs <;> simp [h.coeff_second]

/-- The coefficient at `e₁ e₂` of a diagonal entry of the multiplication by `y`. -/
private theorem coord_diag (B : Module.Basis μ.cells S A)
    (hB : ∀ c, B c = q (X 0 ^ c.1.2 * X 1 ^ c.1.1)) (hk : k = j + 1) {i b : ℕ}
    (hc : (i, b) ∈ μ.cells) :
    ρ (B.coord ⟨_, hc⟩ (q (X 1) * B ⟨_, hc⟩)) = if μ.rowLen (i + 1) ≤ b then
      (if μ.rowLen (i + L + 1) + j ≤ b then z (i + 1) * w i else 0) +
        (if μ.rowLen (i - L) ≤ b + j then z (i - L) * w (i - L) else 0) -
          (H (i + 1)).coeff (expo (i, μ.rowLen (i + 1))) else 0 := by
  have hm : q (X 1) * B ⟨_, hc⟩ = cls q (mon 1 b (i + 1)) := by
    rw [cls_mon, map_one, one_smul, hB, ← map_mul]; congr 1; ring
  rw [hm]
  by_cases hb : μ.rowLen (i + 1) ≤ b
  · have hr := h.reduce hb 0
    rw [add_zero, add_zero, add_zero, show i + 1 + L = i + L + 1 by omega,
      show i + 1 - L - 1 = i - L by omega,
      show ((i + 1 : ℕ) : ℤ) - L - 1 = i - L by push_cast; ring, Nat.cast_add_one,
      show b + k - 1 = b + j by omega] at hr
    have hz : j ≤ b ∨ z (i + 1) = 0 := by
      rcases le_or_gt j b with hj | hj
      · exact .inl hj
      · exact .inr (by exact_mod_cast h.left_short (i + 1) (by omega))
    rw [hr, map_sub, map_add, map_sub, map_add, h.coord_first B hB hc hz hk,
      h.coord_second B hB hc, h.coord_both B hB, coeff_pow_mul,
      ite_eq_left (c := _ ∧ _) ⟨Nat.sub_le .., Nat.zero_le i⟩, ite_eq_left hb, Nat.sub_zero,
      show b - (b - μ.rowLen (i + 1)) = μ.rowLen (i + 1) by omega]
  · rw [coord_mon B hB _ (by omega), ite_eq_right (by simp), ite_eq_right hb, map_zero]

/-- The coefficient at `e₁ e₂` of the trace of the multiplication by `y`. -/
private theorem trace (B : Module.Basis μ.cells S A)
    (hB : ∀ c, B c = q (X 0 ^ c.1.2 * X 1 ^ c.1.1)) (hk : k = j + 1) (hN : μ.colLen 0 ≤ N) :
    ρ (LinearMap.trace S A (LinearMap.mulLeft S (q (X 1)))) =
      ∑ i ∈ range N, ((μ.rowLen i - μ.rowLen (i + 1) : ℤ) * secondCoeff μ L j k z w H i -
        ((μ.rowLen i - μ.rowLen (i + L + 1) : ℤ) - j) * (z i - z (i + 1)) * w i) := by
  have hN' (i : ℕ) (hi : N ≤ i) : μ.rowLen i = 0 := by
    by_contra h₀
    have := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h₀))
    omega
  rw [LinearMap.trace_eq_matrix_trace S B, Matrix.trace, map_sum]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    ← Module.Basis.coord_apply]
  rw [sum_congr rfl fun c _ ↦ h.coord_diag B hB hk c.2, sum_coe_sort μ.cells fun c ↦
    if μ.rowLen (c.1 + 1) ≤ c.2 then
      (if μ.rowLen (c.1 + L + 1) + j ≤ c.2 then z (c.1 + 1) * w c.1 else 0) +
        (if μ.rowLen (c.1 - L) ≤ c.2 + j then z (c.1 - L) * w (c.1 - L) else 0) -
          (H (c.1 + 1)).coeff (expo (c.1, μ.rowLen (c.1 + 1))) else 0,
    sum_finset_product μ.cells (range N) (fun i ↦ range (μ.rowLen i)) fun c ↦ ?_]
  · simp only [sum_diag, secondCoeff_natCast]
    rw [sum_rows (fun _ _ ↦ μ.rowLen_anti _ _) hN' h.left_neg h.right_neg h.left_eq
      fun i hi ↦ h.right_eq i (hk ▸ hi)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (by omega), hk, Nat.add_sub_cancel]
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, mem_range, mem_range]
    refine ⟨fun hc ↦ ⟨?_, hc⟩, And.right⟩
    by_contra h₀
    rw [hN' _ (by omega)] at hc
    omega

end General

/-- The relation at `e₁ e₂` between the generators of two adjacent rows for `k = j`. -/
private theorem adjacent (h : RowRelations μ L j j z w H e₁ e₂ ρ q) (i : ℕ) :
    (e₁ * e₂) • cls q (mon ((z i - z (i + 1)) * w i) (μ.rowLen i - 1) i +
      mon ((w (i - L - 1) - w (i - L)) * z (i - L)) (μ.rowLen i - 1) i -
      X 0 ^ 0 * X 1 ^ 1 * H i +
      X 0 ^ (μ.rowLen i - μ.rowLen (i + 1)) * X 1 ^ 0 * H (i + 1)) = 0 := by
  have hj := h.pos
  have h₁ := h.reduce (le_refl (μ.rowLen i)) 1
  have h₂ := h.reduce (μ.rowLen_anti i (i + 1) i.le_succ) 0
  have hz : e₁ • cls q (mon (z i - z (i + 1)) (μ.rowLen i - j) (i + L + 1)) =
      (e₁ * e₂) • cls q (mon ((z i - z (i + 1)) * w i) (μ.rowLen i - 1) i) := by
    rcases lt_or_ge (μ.rowLen i) (μ.rowLen (i + L + 1) + j) with hi | hi
    · simp [h.left_eq i hi, mon_zero]
    · rw [h.first_reduce (by omega)]
      congr 4
      · push_cast; ring_nf
      · omega
      · omega
  have hw : e₂ • cls q (mon (w (i - L - 1) - w (i - L)) (μ.rowLen i + j - 1) (i - L)) =
      (e₁ * e₂) • cls q (mon ((w (i - L - 1) - w (i - L)) * z (i - L)) (μ.rowLen i - 1) i) := by
    rcases lt_or_ge i L with hi | hi
    · simp [h.right_neg (i - L) (by omega), h.right_neg (i - L - 1) (by omega), mon_zero]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hn : ((n + L : ℕ) : ℤ) - L = n := by push_cast; ring
    rw [hn, Nat.add_sub_cancel]
    rcases lt_or_ge (μ.rowLen n) (μ.rowLen (n + L) + j) with hi | hi
    · rw [h.second_reduce (by omega : μ.rowLen n ≤ μ.rowLen (n + L) + j - 1),
        show μ.rowLen (n + L) + j - 1 - j = μ.rowLen (n + L) - 1 by omega]
    · simp [h.right_eq n hi, mon_zero]
  have mon_sub (u v : ℂ) (a b : ℕ) : mon (u - v) a b = mon u a b - mon v a b := by
    simp only [mon, C_sub, sub_mul]
  rw [mon_sub, map_sub, smul_sub] at hz hw
  rw [map_add, map_sub, map_add, smul_add, smul_sub, smul_add, ← hz, ← hw]
  rw [Nat.sub_self] at h₁
  rw [add_zero, h₁, add_zero, add_zero, show i + 1 + L = i + L + 1 by omega,
    show i + 1 - L - 1 = i - L by omega, show ((i + 1 : ℕ) : ℤ) - L - 1 = i - L by push_cast; ring,
    Nat.cast_add_one] at h₂
  have hi : mon (w (i - L - 1)) (μ.rowLen i + j - 1) (i - L - 1 + 1) =
      mon (w (i - L - 1)) (μ.rowLen i + j - 1) (i - L) := by
    rcases le_or_gt i L with hi | hi
    · simp [h.right_neg (i - L - 1) (by omega), mon_zero]
    · congr 1; omega
  rw [hi] at h₂
  linear_combination (exp := 1) h₂

/-- The recursion for the terms at `e₁ e₂`. -/
private theorem secondCoeff_sub (h : RowRelations μ L j j z w H e₁ e₂ ρ q)
    (hI : LinearIndependent S fun c : μ.cells ↦ q (X 0 ^ c.1.2 * X 1 ^ c.1.1)) (i : ℕ) :
    secondCoeff μ L j j z w H i = secondCoeff μ L j j z w H (i - 1) + (z i - z (i + 1)) * w i -
      (z (i - 1 - L) - z (i - 1 - L + 1)) * w (i - 1 - L) := by
  have hj := h.pos
  rw [show (i : ℤ) - 1 - L = i - L - 1 by ring, sub_add_cancel]
  rcases Nat.eq_zero_or_pos (μ.rowLen i) with hi | hi
  · have hi' := μ.rowLen_anti i (i + 1) i.le_succ
    have h₁ : z i = 0 := h.left_short i (by omega)
    have h₂ : z (i + 1) = 0 := by exact_mod_cast h.left_short (i + 1) (by omega)
    have h₃ : z (i - L) = 0 ∨ w (i - L) = w (i - L - 1) := by
      rcases lt_or_ge i L with hL | hL
      · exact .inl (h.left_neg _ (by omega))
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
        rw [show ((n + L : ℕ) : ℤ) - L = n by push_cast; ring]
        rcases lt_or_ge (μ.rowLen n) j with hn | hn
        · exact .inl (h.left_short n hn)
        · exact .inr (h.right_eq n (by omega))
    have h₄ : secondCoeff μ L j j z w H i = z (i - L) * w (i - L) := by
      rw [secondCoeff_natCast, ite_eq_right (by omega), sub_zero]
    have h₅ : secondCoeff μ L j j z w H (i - 1) = z (i - L - 1) * w (i - L - 1) := by
      rcases i with _ | i
      · simp [secondCoeff, h.left_neg (-1 - L) (by omega), h.left_neg (-L - 1) (by omega)]
      · rw [show ((i + 1 : ℕ) : ℤ) - 1 = i by push_cast; ring, secondCoeff_natCast,
          ite_eq_right (by omega), sub_zero]
        push_cast; ring_nf
    rw [h₁, h₂, h₄, h₅]
    rcases h₃ with h₃ | h₃ <;> rw [h₃] <;> ring
  · have hc := h.coeff_eq_zero hI (h.adjacent i) (c := (i, μ.rowLen i - 1))
      (by rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, coeff_mon,
      coeff_pow_mul] at hc
    have h₄ : secondCoeff μ L j j z w H i = z (i - L) * w (i - L) -
        if μ.rowLen i - μ.rowLen (i + 1) ≤ μ.rowLen i - 1 ∧ 0 ≤ i then
          (H (i + 1)).coeff (expo (i - 0, μ.rowLen i - 1 - (μ.rowLen i - μ.rowLen (i + 1))))
        else 0 := by
      have := μ.rowLen_anti i (i + 1) i.le_succ
      rw [secondCoeff_natCast]
      congr 1
      by_cases h₀ : 1 ≤ μ.rowLen (i + 1)
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        congr 3; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h₅ : secondCoeff μ L j j z w H (i - 1) = z (i - L - 1) * w (i - L - 1) -
        if 0 ≤ μ.rowLen i - 1 ∧ 1 ≤ i then
          (H i).coeff (expo (i - 1, μ.rowLen i - 1 - 0)) else 0 := by
      rcases i with _ | i
      · simp [secondCoeff, h.left_neg (-1 - L) (by omega), h.left_neg (-L - 1) (by omega)]
      · rw [show ((i + 1 : ℕ) : ℤ) - 1 = i by push_cast; ring, secondCoeff_natCast,
          ite_eq_left (by omega), ite_eq_left (by omega)]
        congr 1
        · push_cast; ring_nf
        · congr 3; omega
    rw [h₄, h₅]
    linear_combination -hc

private theorem secondCoeff_eq (h : RowRelations μ L j j z w H e₁ e₂ ρ q)
    (hI : LinearIndependent S fun c : μ.cells ↦ q (X 0 ^ c.1.2 * X 1 ^ c.1.1)) (n : ℕ) :
    secondCoeff μ L j j z w H (n - 1) =
      ∑ h ∈ Icc ((n : ℤ) - 1 - L) (n - 1), (z h - z (h + 1)) * w h := by
  induction n with
  | zero =>
    rw [sum_eq_zero fun i hi ↦ by rw [h.right_neg i (by simp at hi; omega), mul_zero]]
    simp [secondCoeff, h.left_neg (-1 - L) (by omega)]
  | succ n ih =>
    rw [Nat.cast_add_one, add_sub_cancel_right, h.secondCoeff_sub hI, ih, sum_Icc_sub _ L n]

end RowRelations

end Rewriting

variable {I : Ideal (MvPolynomial (Fin 2) BiDual)}

/-- The coefficient at `e₁ e₂`. -/
private def topCoeff : BiDual →+ ℂ where
  toFun s := s.snd.snd
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem IsRowLift.rowRelations (h : IsRowLift μ N L j k z w I H) (hk : 1 ≤ k) :
    RowRelations μ L j k z w H BiDual.first BiDual.second topCoeff
      (Ideal.Quotient.mkₐ BiDual I) where
  first_sq := by ext <;> simp [BiDual.first]
  second_sq := DualNumber.eps_mul_eps
  coeff_both u := by
    change (BiDual.first * BiDual.second * algebraMap ℂ BiDual u).snd.snd = u
    simp [BiDual.first, BiDual.second]
    rfl
  coeff_second u := by
    change (BiDual.second * algebraMap ℂ BiDual u).snd.snd = 0
    simp [BiDual.second]
    rfl
  pos := hk
  rel i := Ideal.Quotient.eq_zero_iff_mem.mpr (h.mem i)
  left_neg i hi := h.left_eq_zero i (.inl hi)
  right_neg i hi := h.right_eq_zero i (.inl hi)
  left_short := h.left_short
  left_eq := h.left_eq
  right_eq := h.right_eq

/-- The coefficients at `e₁ e₂` for `k = j` are sums of the products of the differences of `z` with
`w` over `L + 1` rows. -/
theorem IsRowLift.secondCoeff_eq (h : IsRowLift μ N L j j z w I H) (hj : 1 ≤ j)
    (_hN : μ.colLen 0 ≤ N)
    (hI : LinearIndependent BiDual fun c : μ.cells ↦
      Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) BiDual)) {i : ℤ}
    (hi : 0 ≤ i) :
    secondCoeff μ L j j z w H i = ∑ h ∈ Icc (i - L) i, (z h - z (h + 1)) * w h := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  simpa using (h.rowRelations hj).secondCoeff_eq hI (n + 1)

/-- The coefficient at `e₁ e₂` of the trace of the multiplication by `y` for `k = j + 1`. -/
theorem IsRowLift.trace_mul_X_one (h : IsRowLift μ N L j (j + 1) z w I H) (hN : μ.colLen 0 ≤ N)
    (hI : LinearIndependent BiDual fun c : μ.cells ↦
      Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) BiDual))
    (hI' : Submodule.span BiDual (Set.range fun c : μ.cells ↦
      Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) BiDual)) = ⊤) :
    (LinearMap.trace BiDual _ (LinearMap.mulLeft BiDual
      (Ideal.Quotient.mk I (X 1 : MvPolynomial (Fin 2) BiDual)))).snd.snd =
      ∑ i ∈ range N, ((μ.rowLen i - μ.rowLen (i + 1) : ℤ) * secondCoeff μ L j (j + 1) z w H i -
        ((μ.rowLen i - μ.rowLen (i + L + 1) : ℤ) - j) * (z i - z (i + 1)) * w i) :=
  (h.rowRelations (Nat.le_add_left 1 j)).trace (Module.Basis.mk hI hI'.ge)
    (fun _ ↦ Module.Basis.mk_apply ..) rfl hN

end QtSelection.ContentRule
