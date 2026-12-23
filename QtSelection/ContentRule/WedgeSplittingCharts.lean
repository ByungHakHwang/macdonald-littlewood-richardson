import QtSelection.ContentRule.WedgeSplittingCoprime
import QtSelection.Geometry.MonomialChart.OpenFamily
import QtSelection.Geometry.RowPolynomial

/-!
# Ferrers charts and the ideal of the two inputs

Let `I₁, I₂` be ideals of `R[x, y]` whose quotients have the standard monomials of diagrams
`D₁, D₂` as bases. Writing `R[x, y]` as polynomials in `y` over `R[x]` (`rowsEquiv`), each ideal
contains a triangular family `f_i = x^{η_i} y^i - (standard remainder)` (`exists_isTriangular`),
and it is spanned by this family over `R[x]` (`mem_span_rows`). Give the monomial `x^b y^e` the
weight `b - ∑_v η_v(e_v)`. Every polynomial in `2d` variables is a combination of the products
`∏_v f_v(e_v)(y_v)` plus a polynomial of negative weight (`exists_sub_isStandard`), and only zero
is both (`eq_zero_of_isStandard`). The construction commutes with base change, so membership in
`∏ I₁(y'_i) ∏ I₂(y''_j)` after a base change is the vanishing of the base change of finitely
many coefficients (`map_mem_wedgeIdeal_iff`).
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Finset

section Triangular

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The total row length `∑_v η_v(e_v)` of an exponent of the variables `y_v`. -/
def rowWeight (η : σ → ℕ → ℕ) (e : σ →₀ ℕ) : ℕ := ∑ v, η v (e v)

/-- A polynomial is standard if the monomial `x^b y^e` occurs only for `b < ∑_v η_v(e_v)`. -/
def IsStandard (η : σ → ℕ → ℕ) (P : MvPolynomial σ (Polynomial R)) : Prop :=
  ∀ e b, rowWeight η e ≤ b → (P.coeff e).coeff b = 0

/-- A family `f_i` with leading term `x^{η_i} y^i` and standard remainder. -/
structure IsTriangular (η : ℕ → ℕ) (f : ℕ → Polynomial (Polynomial R)) : Prop where
  natDegree_le : ∀ i k, ((f i).coeff k).natDegree ≤ η k
  coeff_eq : ∀ i k, ((f i).coeff k).coeff (η k) = if k = i then 1 else 0

/-- The products `∏_v f_v(e_v)(y_v)`. -/
def basisProd (f : σ → ℕ → Polynomial (Polynomial R)) (e : σ → ℕ) :
    MvPolynomial σ (Polynomial R) :=
  ∏ v, Polynomial.aeval (X v) (f v (e v))

variable {η : σ → ℕ → ℕ} {f : σ → ℕ → Polynomial (Polynomial R)}

private theorem coeff_basisProd (e : σ → ℕ) (e' : σ →₀ ℕ) :
    (basisProd f e).coeff e' = ∏ v, (f v (e v)).coeff (e' v) := by
  simpa [basisProd] using coeff_prod_aeval (fun v ↦ f v (e v)) 1 e'

private theorem coeff_prod_of_natDegree_le' {ι : Type*} (s : Finset ι) (p : ι → Polynomial R)
    (n : ι → ℕ) (h : ∀ i ∈ s, (p i).natDegree ≤ n i) :
    (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, p i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (p i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    have ha' := h a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha, prod_insert ha]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add ha' ih₁),
      by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ha' ih₁, ih₂]⟩

private theorem natDegree_coeff_basisProd_le (hf : ∀ v, IsTriangular (η v) (f v)) (e : σ → ℕ)
    (e' : σ →₀ ℕ) : ((basisProd f e).coeff e').natDegree ≤ rowWeight η e' := by
  rw [coeff_basisProd]
  exact (coeff_prod_of_natDegree_le' _ _ _ fun v _ ↦ (hf v).natDegree_le _ _).1

private theorem coeff_coeff_basisProd (hf : ∀ v, IsTriangular (η v) (f v)) (e : σ → ℕ)
    (e' : σ →₀ ℕ) :
    ((basisProd f e).coeff e').coeff (rowWeight η e') = if ⇑e' = e then 1 else 0 := by
  rw [coeff_basisProd, rowWeight,
    (coeff_prod_of_natDegree_le' _ _ _ fun v _ ↦ (hf v).natDegree_le _ _).2]
  simp only [(hf _).coeff_eq]
  split_ifs with h
  · simp [h]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

private theorem coeff_monomial_mul_basisProd (hf : ∀ v, IsTriangular (η v) (f v))
    {w b : ℕ} (c : R) (e : σ → ℕ) (e' : σ →₀ ℕ) (hb : w + rowWeight η e' ≤ b) :
    (Polynomial.monomial w c * (basisProd f e).coeff e').coeff b =
      if b = w + rowWeight η e' ∧ ⇑e' = e then c else 0 := by
  rw [show b = (b - w) + w by omega, Polynomial.coeff_monomial_mul]
  by_cases h : b - w = rowWeight η e'
  · rw [h, coeff_coeff_basisProd hf]
    by_cases he : ⇑e' = e <;> simp [he, add_comm]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_coeff_basisProd_le hf e e').trans_lt (by omega)), mul_zero]
    exact (ite_eq_right fun h' ↦ h (by omega)).symm

private theorem exists_sub_fil (hf : ∀ v, IsTriangular (η v) (f v)) (w : ℕ)
    (P : MvPolynomial σ (Polynomial R))
    (hP : ∀ e b, w + 1 + rowWeight η e ≤ b → (P.coeff e).coeff b = 0) :
    ∃ j ∈ Submodule.span (Polynomial R) (Set.range (basisProd f)),
      ∀ e b, w + rowWeight η e ≤ b → ((P - j).coeff e).coeff b = 0 := by
  refine ⟨∑ e ∈ P.support, Polynomial.monomial w ((P.coeff e).coeff (w + rowWeight η e)) •
    basisProd f ⇑e, sum_mem fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
    fun e' b hb ↦ ?_⟩
  simp only [coeff_sub, Polynomial.coeff_sub, coeff_sum, coeff_smul, smul_eq_mul,
    Polynomial.finsetSum_coeff, coeff_monomial_mul_basisProd hf _ _ _ hb]
  by_cases hb' : b = w + rowWeight η e'
  · subst hb'
    have hinj : ∀ e ∈ P.support, ⇑e' = ⇑e ↔ e = e' := fun e _ ↦
      ⟨fun h ↦ (DFunLike.coe_injective h).symm, fun h ↦ by rw [h]⟩
    simp only [true_and]
    rw [Finset.sum_congr rfl fun e he ↦ by rw [if_congr (hinj e he) rfl rfl], Finset.sum_ite_eq']
    split_ifs with he
    · exact sub_self _
    · rw [notMem_support_iff.mp he, Polynomial.coeff_zero, sub_zero]
  · simp only [hb', false_and, ite_false, sum_const_zero, sub_zero]
    exact hP e' b (by omega)

/-- Every polynomial is a combination of the products `∏_v f_v(e_v)(y_v)` plus a standard
polynomial. -/
theorem exists_sub_isStandard (hf : ∀ v, IsTriangular (η v) (f v))
    (P : MvPolynomial σ (Polynomial R)) :
    ∃ j ∈ Submodule.span (Polynomial R) (Set.range (basisProd f)), IsStandard η (P - j) := by
  have key : ∀ w (P : MvPolynomial σ (Polynomial R)),
      (∀ e b, w + rowWeight η e ≤ b → (P.coeff e).coeff b = 0) →
      ∃ j ∈ Submodule.span (Polynomial R) (Set.range (basisProd f)), IsStandard η (P - j) := by
    intro w
    induction w with
    | zero => exact fun P hP ↦ ⟨0, zero_mem _, by simpa [IsStandard] using hP⟩
    | succ w ih =>
      intro P hP
      obtain ⟨j₁, hj₁, h₁⟩ := exists_sub_fil hf w P hP
      obtain ⟨j₂, hj₂, h₂⟩ := ih _ h₁
      exact ⟨j₁ + j₂, add_mem hj₁ hj₂, by rwa [sub_add_eq_sub_sub]⟩
  refine key (P.support.sup fun e ↦ (P.coeff e).natDegree + 1) P fun e b hb ↦ ?_
  by_cases he : e ∈ P.support
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have := Finset.le_sup (f := fun e ↦ (P.coeff e).natDegree + 1) he
    omega
  · rw [notMem_support_iff.mp he, Polynomial.coeff_zero]

/-- A standard combination of the products `∏_v f_v(e_v)(y_v)` is zero. -/
theorem eq_zero_of_isStandard (hf : ∀ v, IsTriangular (η v) (f v))
    {j : MvPolynomial σ (Polynomial R)}
    (hj : j ∈ Submodule.span (Polynomial R) (Set.range (basisProd f))) (hs : IsStandard η j) :
    j = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hj
  by_contra hne
  have hc : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact hne (by simp)
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image c.support (fun e ↦ (c e).natDegree) hc
  set W := (c e₀).natDegree
  let e' : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm e₀
  have h := hs e' (W + rowWeight η e') (by omega)
  simp only [Finsupp.sum, coeff_sum, coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff] at h
  rw [Finset.sum_eq_single e₀] at h
  · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl
      (natDegree_coeff_basisProd_le hf _ _), coeff_coeff_basisProd hf] at h
    simp only [e', Finsupp.coe_equivFunOnFinite_symm, ite_true, mul_one] at h
    exact Finsupp.mem_support_iff.mp he₀ (Polynomial.leadingCoeff_eq_zero.mp h)
  · intro e he hne'
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hmax e he)
      (natDegree_coeff_basisProd_le hf _ _), coeff_coeff_basisProd hf]
    simp [e', Ne.symm hne']
  · intro h'
    exact (h' he₀).elim

omit [DecidableEq σ] in
private theorem basisProd_mem_productIdeal {K : σ → Ideal (Polynomial (Polynomial R))}
    (hfK : ∀ v i, f v i ∈ K v) (e : σ → ℕ) : basisProd f e ∈ productIdeal K :=
  Ideal.prod_mem_prod fun v _ ↦ Ideal.mem_map_of_mem _ (hfK v _)

/-- If each `K_v` is spanned by the `f_v(i)` over `R[x]`, then the product of the ideals
`K_v(y_v)` is spanned by the products `∏_v f_v(e_v)(y_v)`. -/
theorem mem_span_basisProd {K : σ → Ideal (Polynomial (Polynomial R))}
    (hK : ∀ v, ∀ p ∈ K v, p ∈ Submodule.span (Polynomial R) (Set.range (f v)))
    {E : MvPolynomial σ (Polynomial R)} (hE : E ∈ productIdeal K) :
    E ∈ Submodule.span (Polynomial R) (Set.range (basisProd f)) := by
  refine Submodule.span_le.mpr ?_ (mem_span_pureProducts hE)
  rintro _ ⟨a, ha, rfl⟩
  choose c hc using fun v ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hK v _ (ha v))
  have h (v : σ) : Polynomial.aeval (X v : MvPolynomial σ (Polynomial R)) (a v) =
      ∑ i ∈ (c v).support, c v i • Polynomial.aeval (X v) (f v i) := by
    rw [← hc v, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  simp only [h, Finset.prod_univ_sum]
  refine sum_mem fun e _ ↦ ?_
  have : ∏ v, c v (e v) • Polynomial.aeval (X v : MvPolynomial σ (Polynomial R)) (f v (e v)) =
      (∏ v, c v (e v)) • basisProd f e := by
    simp only [← C_mul', Finset.prod_mul_distrib, map_prod, basisProd]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

end Triangular

section OneVariable

variable {R : Type*} [CommRing R]

/-- A polynomial in `y` over `R[x]` is standard for the row lengths `η` if `x^b y^k` occurs only
for `b < η k`. -/
def IsStandardRow (η : ℕ → ℕ) (p : Polynomial (Polynomial R)) : Prop :=
  ∀ k b, η k ≤ b → (p.coeff k).coeff b = 0

private theorem coeff_aeval_unit (q : Polynomial (Polynomial R)) (e : Unit →₀ ℕ) :
    (Polynomial.aeval (X () : MvPolynomial Unit (Polynomial R)) q).coeff e = q.coeff (e ()) := by
  simpa using coeff_prod_aeval (σ := Unit) (fun _ ↦ q) 1 e

/-- A submodule that contains a triangular family and meets the standard polynomials only in
zero is spanned by the family. -/
theorem mem_span_of_isTriangular {η : ℕ → ℕ} {f : ℕ → Polynomial (Polynomial R)}
    (hf : IsTriangular η f) {F : Submodule (Polynomial R) (Polynomial (Polynomial R))}
    (hmem : ∀ i, f i ∈ F) (hstd : ∀ s ∈ F, IsStandardRow η s → s = 0)
    {p : Polynomial (Polynomial R)} (hp : p ∈ F) :
    p ∈ Submodule.span (Polynomial R) (Set.range f) := by
  let ι := (Polynomial.aeval (R := Polynomial R)
    (X () : MvPolynomial Unit (Polynomial R))).toLinearMap
  obtain ⟨j, hj, hs⟩ := exists_sub_isStandard (η := fun _ ↦ η) (f := fun _ ↦ f)
    (fun _ ↦ hf) (ι p)
  have hrange : Set.range (basisProd (σ := Unit) fun _ ↦ f) = ι '' Set.range f := by
    ext P
    simp only [basisProd, Fintype.prod_unique, Set.mem_range, Set.mem_image, ι,
      AlgHom.toLinearMap_apply, exists_exists_eq_and]
    exact ⟨fun ⟨e, he⟩ ↦ ⟨e (), he⟩, fun ⟨i, hi⟩ ↦ ⟨fun _ ↦ i, hi⟩⟩
  rw [hrange, Submodule.span_image] at hj
  obtain ⟨j', hj', rfl⟩ := hj
  have hzero : p - j' = 0 := by
    refine hstd _ (sub_mem hp (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem) hj'))
      fun k b hb ↦ ?_
    have := hs (Finsupp.single () k) b (by simpa [rowWeight] using hb)
    rw [← map_sub] at this
    change ((Polynomial.aeval (X () : MvPolynomial Unit (Polynomial R)) (p - j')).coeff
      (Finsupp.single () k)).coeff b = 0 at this
    rwa [coeff_aeval_unit, Finsupp.single_eq_same] at this
  rwa [sub_eq_zero.mp hzero]

end OneVariable

section Ferrers

open Geometry Geometry.QuadraticChart Geometry.MonomialChart

private def planeFin : PlaneVar ≃ Fin 2 where
  toFun
    | .x => 0
    | .y => 1
  invFun i := if i = 0 then .x else .y
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The plane ring as polynomials in `y` with coefficients in `R[x]`. -/
def rowsEquiv (R : Type*) [CommRing R] : Plane (R := R) ≃ₐ[R] Polynomial (Polynomial R) :=
  (renameEquiv R planeFin).trans (RowPolynomials.planeEquiv R)

variable {R : Type*} [CommRing R]

private theorem rowsEquiv_X_x : rowsEquiv R (X .x) = Polynomial.C Polynomial.X := by
  simp only [rowsEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  exact RowPolynomials.planeEquiv_X_zero

private theorem rowsEquiv_X_y : rowsEquiv R (X .y) = Polynomial.X := by
  simp only [rowsEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  exact RowPolynomials.planeEquiv_X_one

private theorem rowsEquiv_word (a b : ℕ) :
    rowsEquiv R (word (a, b)) = Polynomial.monomial b (Polynomial.monomial a 1) := by
  rw [word, map_mul, map_pow, map_pow, rowsEquiv_X_x, rowsEquiv_X_y, ← Polynomial.C_pow,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.X_pow_eq_monomial]

/-- The identification `rowsEquiv` commutes with base change. -/
theorem rowsEquiv_map {S : Type*} [CommRing S] (φ : R →+* S) (p : Plane (R := R)) :
    rowsEquiv S (MvPolynomial.map φ p) =
      Polynomial.map (Polynomial.mapRingHom φ) (rowsEquiv R p) := by
  simp only [rowsEquiv, AlgEquiv.trans_apply, renameEquiv_apply]
  rw [← MvPolynomial.map_rename]
  exact RowPolynomials.planeEquiv_map φ _

/-- An ideal of the plane ring as an ideal of polynomials in `y` over `R[x]`. -/
def rowIdeal (I : Ideal (Plane (R := R))) : Ideal (Polynomial (Polynomial R)) :=
  I.map (rowsEquiv R)

/-- Membership in `rowIdeal I` is membership in `I`. -/
theorem mem_rowIdeal {I : Ideal (Plane (R := R))} {p : Polynomial (Polynomial R)} :
    p ∈ rowIdeal I ↔ (rowsEquiv R).symm p ∈ I := by
  rw [rowIdeal, Ideal.mem_map_of_equiv]
  exact ⟨fun ⟨x, hx, h⟩ ↦ by rwa [← h, AlgEquiv.symm_apply_apply],
    fun h ↦ ⟨_, h, AlgEquiv.apply_symm_apply _ _⟩⟩

/-- Base change maps `rowIdeal I` into the `rowIdeal` of the base change. -/
theorem map_mem_rowIdeal {S : Type*} [CommRing S] (φ : R →+* S) {I : Ideal (Plane (R := R))}
    {p : Polynomial (Polynomial R)} (hp : p ∈ rowIdeal I) :
    Polynomial.map (Polynomial.mapRingHom φ) p ∈ rowIdeal (I.map (MvPolynomial.map φ)) := by
  rw [mem_rowIdeal] at hp ⊢
  rw [show Polynomial.map (Polynomial.mapRingHom φ) p =
    rowsEquiv S (MvPolynomial.map φ ((rowsEquiv R).symm p)) by rw [rowsEquiv_map,
      AlgEquiv.apply_symm_apply], AlgEquiv.symm_apply_apply]
  exact Ideal.mem_map_of_mem _ hp

private theorem coeff_coeff_sum_cells (D : YoungDiagram) (r : D.cells → R) (k b : ℕ) :
    ((∑ c : D.cells, r c • Polynomial.monomial c.val.1 (Polynomial.monomial c.val.2 1)).coeff
      k).coeff b = if h : (k, b) ∈ D.cells then r ⟨(k, b), h⟩ else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_monomial,
    smul_eq_mul, apply_ite (fun q : Polynomial R ↦ q.coeff b), Polynomial.coeff_zero, mul_ite,
    mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(k, b), h⟩]
    · simp
    · rintro ⟨⟨k', b'⟩, hc⟩ _ hne
      simp only at hne ⊢
      split_ifs with h₁ h₂
      · exact (hne (Subtype.ext (Prod.ext h₁ h₂))).elim
      all_goals rfl
    · simp
  · refine Finset.sum_eq_zero fun ⟨⟨k', b'⟩, hc⟩ _ ↦ ?_
    simp only
    split_ifs with h₁ h₂
    · subst h₁ h₂
      exact (h hc).elim
    all_goals rfl

private theorem eq_sum_cells {D : YoungDiagram} {s : Polynomial (Polynomial R)}
    (hs : IsStandardRow D.rowLen s) :
    s = ∑ c : D.cells, ((s.coeff c.val.1).coeff c.val.2) •
      Polynomial.monomial c.val.1 (Polynomial.monomial c.val.2 1) := by
  ext k b
  rw [coeff_coeff_sum_cells]
  split_ifs with h
  · rfl
  · refine hs k b (not_lt.mp fun hb ↦ h ?_)
    exact (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hb)

private theorem rowsEquiv_symm_monomial (c : ℕ × ℕ) :
    (rowsEquiv R).symm (Polynomial.monomial c.1 (Polynomial.monomial c.2 1)) = word c.swap := by
  obtain ⟨a, b⟩ := c
  rw [AlgEquiv.symm_apply_eq, Prod.swap_prod_mk, rowsEquiv_word]

variable {D : YoungDiagram} {I : Ideal (Plane (R := R))}

/-- With a Ferrers monomial basis, a standard polynomial in the ideal is zero. -/
theorem eq_zero_of_isStandardRow (h : HasMonomialBasis (fun c : D.cells ↦ c.val.swap) I)
    {s : Polynomial (Polynomial R)} (hs : s ∈ rowIdeal I) (hstd : IsStandardRow D.rowLen s) :
    s = 0 := by
  obtain ⟨Bs, hBs⟩ := h
  rw [mem_rowIdeal, eq_sum_cells hstd, map_sum] at hs
  simp only [map_smul, rowsEquiv_symm_monomial] at hs
  have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hs
  have hc := Fintype.linearIndependent_iff.mp Bs.linearIndependent _ (by
    rw [← h0, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hBs]
    change _ = Ideal.Quotient.mkₐ R I _
    rw [map_smul]
    rfl)
  rw [eq_sum_cells hstd]
  exact Finset.sum_eq_zero fun c _ ↦ by rw [hc c, zero_smul]

/-- With a Ferrers monomial basis, every polynomial is congruent to a standard one. -/
theorem exists_isStandardRow_sub_mem (h : HasMonomialBasis (fun c : D.cells ↦ c.val.swap) I)
    (p : Polynomial (Polynomial R)) :
    ∃ s, IsStandardRow D.rowLen s ∧ p - s ∈ rowIdeal I := by
  obtain ⟨Bs, hBs⟩ := h
  let r := Bs.repr (Ideal.Quotient.mk I ((rowsEquiv R).symm p))
  refine ⟨∑ c : D.cells, r c • Polynomial.monomial c.val.1 (Polynomial.monomial c.val.2 1),
    fun k b hb ↦ ?_, ?_⟩
  · rw [coeff_coeff_sum_cells, dite_eq_right]
    intro hk
    exact (not_lt.mpr hb) (YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hk))
  · rw [mem_rowIdeal, map_sub, ← Ideal.Quotient.eq, map_sum]
    simp only [map_smul, rowsEquiv_symm_monomial]
    rw [← Bs.sum_repr (Ideal.Quotient.mk I ((rowsEquiv R).symm p)), map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hBs]
    change Ideal.Quotient.mkₐ R I _ = _
    rw [map_smul]
    rfl

/-- With a Ferrers monomial basis, the ideal contains a triangular family for the row lengths. -/
theorem exists_isTriangular (h : HasMonomialBasis (fun c : D.cells ↦ c.val.swap) I) :
    ∃ f : ℕ → Polynomial (Polynomial R), IsTriangular D.rowLen f ∧ ∀ i, f i ∈ rowIdeal I := by
  choose s hs hmem using fun i : ℕ ↦ exists_isStandardRow_sub_mem h
    (Polynomial.monomial i (Polynomial.monomial (D.rowLen i) (1 : R)))
  refine ⟨fun i ↦ _ - s i, ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩, hmem⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_monomial]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs with h
      · subst h
        exact Polynomial.natDegree_monomial_le _
      · simp
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun b hb ↦ hs i k b hb.le
  · rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hs i k _ le_rfl, sub_zero,
      Polynomial.coeff_monomial]
    split_ifs with h₁ h₂ h₂
    · rw [h₁, Polynomial.coeff_monomial, ite_eq_left rfl]
    · exact (h₂ h₁.symm).elim
    · exact (h₁ h₂.symm).elim
    · rfl

/-- The ideal is spanned over `R[x]` by a triangular family that it contains. -/
theorem mem_span_rows (h : HasMonomialBasis (fun c : D.cells ↦ c.val.swap) I)
    {f : ℕ → Polynomial (Polynomial R)} (hf : IsTriangular D.rowLen f)
    (hmem : ∀ i, f i ∈ rowIdeal I) {p : Polynomial (Polynomial R)} (hp : p ∈ rowIdeal I) :
    p ∈ Submodule.span (Polynomial R) (Set.range f) :=
  mem_span_of_isTriangular hf (F := (rowIdeal I).restrictScalars (Polynomial R)) hmem
    (fun _ hs hstd ↦ eq_zero_of_isStandardRow h hs hstd) hp

end Ferrers

section BaseChange

variable {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The base change of the coefficients of a polynomial in `y` over `R[x]`. -/
abbrev mapRows (p : Polynomial (Polynomial R)) : Polynomial (Polynomial T) :=
  Polynomial.map (Polynomial.mapRingHom φ) p

/-- Triangular families are preserved by base change. -/
theorem IsTriangular.map {η : ℕ → ℕ} {f : ℕ → Polynomial (Polynomial R)}
    (hf : IsTriangular η f) : IsTriangular η fun i ↦ mapRows φ (f i) where
  natDegree_le i k := by
    rw [Polynomial.coeff_map]
    exact Polynomial.natDegree_map_le.trans (hf.natDegree_le i k)
  coeff_eq i k := by
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, hf.coeff_eq]
    split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
/-- Base change commutes with evaluation at a variable. -/
theorem map_aeval_X {B B' : Type*} [CommRing B] [CommRing B'] (ψ : B →+* B') (v : σ)
    (p : Polynomial B) :
    MvPolynomial.map ψ (Polynomial.aeval (X v : MvPolynomial σ B) p) =
      Polynomial.aeval (X v) (Polynomial.map ψ p) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂,
    map_X]
  congr 1
  ext b
  simp [MvPolynomial.algebraMap_eq]

omit [DecidableEq σ] in
private theorem map_basisProd (f : σ → ℕ → Polynomial (Polynomial R)) (e : σ → ℕ) :
    MvPolynomial.map (Polynomial.mapRingHom φ) (basisProd f e) =
      basisProd (fun v i ↦ mapRows φ (f v i)) e := by
  simp only [basisProd, map_prod, map_aeval_X]

omit [DecidableEq σ] in
private theorem map_mem_span_basisProd {f : σ → ℕ → Polynomial (Polynomial R)}
    {j : MvPolynomial σ (Polynomial R)}
    (hj : j ∈ Submodule.span (Polynomial R) (Set.range (basisProd f))) :
    MvPolynomial.map (Polynomial.mapRingHom φ) j ∈
      Submodule.span (Polynomial T) (Set.range (basisProd fun v i ↦ mapRows φ (f v i))) := by
  induction hj using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨e, rfl⟩ := hP
    exact Submodule.subset_span ⟨e, (map_basisProd φ f e).symm⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul b P _ hP =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hP

omit [DecidableEq σ] in
/-- Standard polynomials are preserved by base change. -/
theorem IsStandard.map {η : σ → ℕ → ℕ} {P : MvPolynomial σ (Polynomial R)}
    (hs : IsStandard η P) : IsStandard η (MvPolynomial.map (Polynomial.mapRingHom φ) P) := by
  intro e b hb
  rw [coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, hs e b hb, map_zero]

omit [Fintype σ] [DecidableEq σ] in
/-- A polynomial vanishes after base change if and only if all its coefficients do. -/
theorem map_eq_zero_iff (P : MvPolynomial σ (Polynomial R)) :
    MvPolynomial.map (Polynomial.mapRingHom φ) P = 0 ↔ ∀ e b, φ ((P.coeff e).coeff b) = 0 := by
  constructor
  · intro h e b
    have := congrArg (fun Q ↦ (Q.coeff e).coeff b) h
    simpa [coeff_map, Polynomial.coeff_map] using this
  · intro h
    ext e b
    simp [coeff_map, Polynomial.coeff_map, h]

/-- `splitDet` commutes with base change. -/
theorem map_splitDet {B B' : Type*} [CommRing B] [CommRing B'] (ψ : B →+* B') {N d : ℕ}
    (g : Fin (d + d) → Polynomial B) :
    MvPolynomial.map ψ (splitDet N g) = splitDet N fun j ↦ Polynomial.map ψ (g j) := by
  simp only [splitDet, map_sum, map_mul, map_C, map_splitSum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  congr 2
  rw [wedgeVec, wedgeVec, RingHom.map_det]
  congr 1
  ext a b
  simp [Polynomial.coeff_map]

end BaseChange

section Chart

open Geometry Geometry.QuadraticChart Geometry.MonomialChart

variable {R : Type*} [CommRing R] {N d : ℕ}

/-- The rows `f₁` at the first `d` variables and `f₂` at the last `d` variables. -/
def sideRows (d : ℕ) (f₁ f₂ : ℕ → Polynomial (Polynomial R)) :
    Fin (d + d) → ℕ → Polynomial (Polynomial R) :=
  Fin.append (fun _ ↦ f₁) (fun _ ↦ f₂)

/-- The row lengths of `D₁` at the first `d` variables and of `D₂` at the last `d`. -/
def sideRowLen (d : ℕ) (D₁ D₂ : YoungDiagram) : Fin (d + d) → ℕ → ℕ :=
  Fin.append (fun _ ↦ D₁.rowLen) (fun _ ↦ D₂.rowLen)

/-- The rows of the two sides form a triangular family. -/
theorem isTriangular_sideRows {D₁ D₂ : YoungDiagram} {f₁ f₂ : ℕ → Polynomial (Polynomial R)}
    (h₁ : IsTriangular D₁.rowLen f₁) (h₂ : IsTriangular D₂.rowLen f₂) (v : Fin (d + d)) :
    IsTriangular (sideRowLen d D₁ D₂ v) (sideRows d f₁ f₂ v) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) v
  · rw [sideRowLen, sideRows, Fin.append_left, Fin.append_left]
    exact h₁
  · rw [sideRowLen, sideRows, Fin.append_right, Fin.append_right]
    exact h₂

/-- On a chart where both ideals have Ferrers monomial bases, a base change of `E` lies in
`∏ I₁(y'_i) ∏ I₂(y''_j)` if and only if the base change of its standard part vanishes. -/
theorem map_mem_wedgeIdeal_iff {T : Type*} [CommRing T] (φ : R →+* T)
    {I₁ I₂ : Ideal (Plane (R := R))} {D₁ D₂ : YoungDiagram}
    {f₁ f₂ : ℕ → Polynomial (Polynomial R)} (hf₁ : IsTriangular D₁.rowLen f₁)
    (hf₂ : IsTriangular D₂.rowLen f₂) (hm₁ : ∀ i, f₁ i ∈ rowIdeal I₁)
    (hm₂ : ∀ i, f₂ i ∈ rowIdeal I₂)
    (hb₁ : HasMonomialBasis (fun c : D₁.cells ↦ c.val.swap) (I₁.map (MvPolynomial.map φ)))
    (hb₂ : HasMonomialBasis (fun c : D₂.cells ↦ c.val.swap) (I₂.map (MvPolynomial.map φ)))
    {E j : MvPolynomial (Fin (d + d)) (Polynomial R)}
    (hj : j ∈ Submodule.span (Polynomial R) (Set.range (basisProd (sideRows d f₁ f₂))))
    (hs : IsStandard (sideRowLen d D₁ D₂) (E - j)) :
    MvPolynomial.map (Polynomial.mapRingHom φ) E ∈ wedgeIdeal d
        (rowIdeal (I₁.map (MvPolynomial.map φ))) (rowIdeal (I₂.map (MvPolynomial.map φ))) ↔
      MvPolynomial.map (Polynomial.mapRingHom φ) (E - j) = 0 := by
  set f' := fun v i ↦ mapRows φ (sideRows d f₁ f₂ v i)
  have hf' : ∀ v, IsTriangular (sideRowLen d D₁ D₂ v) (f' v) :=
    fun v ↦ (isTriangular_sideRows hf₁ hf₂ v).map φ
  have hmem : ∀ v i, f' v i ∈ sideIdeal d (rowIdeal (I₁.map (MvPolynomial.map φ)))
      (rowIdeal (I₂.map (MvPolynomial.map φ))) v := by
    intro v i
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) v
    · simp only [f', sideRows, sideIdeal, Fin.append_left]
      exact map_mem_rowIdeal φ (hm₁ i)
    · simp only [f', sideRows, sideIdeal, Fin.append_right]
      exact map_mem_rowIdeal φ (hm₂ i)
  have hK : ∀ v, ∀ p ∈ sideIdeal d (rowIdeal (I₁.map (MvPolynomial.map φ)))
      (rowIdeal (I₂.map (MvPolynomial.map φ))) v,
      p ∈ Submodule.span (Polynomial T) (Set.range (f' v)) := by
    intro v
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) v
    · simp only [f', sideRows, sideIdeal, Fin.append_left]
      exact fun p hp ↦ mem_span_rows hb₁ (hf₁.map φ) (fun i ↦ map_mem_rowIdeal φ (hm₁ i)) hp
    · simp only [f', sideRows, sideIdeal, Fin.append_right]
      exact fun p hp ↦ mem_span_rows hb₂ (hf₂.map φ) (fun i ↦ map_mem_rowIdeal φ (hm₂ i)) hp
  have hj' := map_mem_span_basisProd φ hj
  constructor
  · intro hE
    refine eq_zero_of_isStandard hf' ?_ (hs.map φ)
    rw [map_sub]
    exact sub_mem (mem_span_basisProd hK hE) hj'
  · intro h0
    rw [show E = j + (E - j) by ring, map_add, h0, add_zero]
    exact (Submodule.span_le (p := (wedgeIdeal d _ _).restrictScalars (Polynomial T))).mpr
      (Set.range_subset_iff.mpr (basisProd_mem_productIdeal hmem)) hj'

/-- Elements of a triangular family have degree below the bound on the rows. -/
theorem degree_lt_of_isTriangular {η : ℕ → ℕ} {f : ℕ → Polynomial (Polynomial R)}
    (hf : IsTriangular η f) (hη : ∀ k, N ≤ k → η k = 0) {i : ℕ} (hi : i < N) :
    (f i).degree < N := by
  refine Polynomial.degree_lt_iff_coeff_zero _ _ |>.mpr fun k hk ↦ ?_
  have h₀ := hf.natDegree_le i k
  rw [hη k hk, Nat.le_zero] at h₀
  rw [Polynomial.eq_C_of_natDegree_eq_zero h₀]
  have := hf.coeff_eq i k
  rw [hη k hk, ite_eq_right (by omega)] at this
  rw [this, map_zero]

private theorem coeff_of_isTriangular {η : ℕ → ℕ} {f : ℕ → Polynomial (Polynomial R)}
    (hf : IsTriangular η f) {k : ℕ} (hk : η k = 0) (i : ℕ) :
    (f i).coeff k = if k = i then 1 else 0 := by
  have h₀ := hf.natDegree_le i k
  rw [hk, Nat.le_zero] at h₀
  rw [Polynomial.eq_C_of_natDegree_eq_zero h₀]
  have := hf.coeff_eq i k
  rw [hk] at this
  rw [this]
  split_ifs <;> simp

/-- An element of degree below `N` of the span of a triangular family is a combination of the
first `N` members, if the rows from `N` on are empty. -/
theorem exists_eq_sum_of_mem_span {η : ℕ → ℕ} {f : ℕ → Polynomial (Polynomial R)}
    (hf : IsTriangular η f) (hη : ∀ k, N ≤ k → η k = 0) {g : Polynomial (Polynomial R)}
    (hg : g ∈ Submodule.span (Polynomial R) (Set.range f)) (hdeg : g.degree < N) :
    ∃ c : Fin N → Polynomial R, g = ∑ i, c i • f i := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  have hsupp : c.support ⊆ Finset.range N := by
    intro i hi
    rw [Finset.mem_range]
    by_contra hN
    have h := Polynomial.coeff_eq_zero_of_degree_lt (n := i)
      (hdeg.trans_le (by exact_mod_cast not_lt.mp hN))
    rw [Finsupp.sum, Polynomial.finsetSum_coeff] at h
    simp only [Polynomial.coeff_smul, coeff_of_isTriangular hf (hη i (not_lt.mp hN)),
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, ite_true] at h
    exact Finsupp.mem_support_iff.mp hi h
  refine ⟨fun i ↦ c i, ?_⟩
  rw [Finsupp.sum, Finset.sum_subset hsupp fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ c i • f i) N).symm

/-- Expansion of `splitDet` by the multilinearity of the wedge product. -/
theorem splitDet_eq_sum {N' : ℕ} (f : Fin N' → Polynomial (Polynomial R))
    (c : Matrix (Fin N') (Fin (d + d)) (Polynomial R)) {g : Fin (d + d) → Polynomial (Polynomial R)}
    (hg : ∀ j, g j = ∑ i, c i j • f i) :
    splitDet N g = ∑ L : RowSet N' (d + d),
      C (c.submatrix (RowSet.row L) id).det * splitDet N fun j ↦ f (RowSet.row L j) := by
  have hw (K : RowSet N (d + d)) : wedgeVec N g K = ∑ L : RowSet N' (d + d),
      wedgeVec N (fun j ↦ f (RowSet.row L j)) K * (c.submatrix (RowSet.row L) id).det := by
    have hM : (Matrix.of fun a b ↦ (g b).coeff (RowSet.row K a)) =
        (Matrix.of fun (a : Fin (d + d)) (i : Fin N') ↦ (f i).coeff (RowSet.row K a)) * c := by
      refine Matrix.ext fun a b ↦ ?_
      simp [hg, Matrix.mul_apply, Polynomial.finsetSum_coeff, mul_comm]
    rw [wedgeVec, hM, LR.Horn.det_rectangular_mul_eq_sum_minors]
    rfl
  simp only [splitDet, hw, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
  rw [map_mul]
  ring

end Chart

end QtSelection.ContentRule
