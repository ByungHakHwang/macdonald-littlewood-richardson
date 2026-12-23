import QtSelection.LR.SchurCoproduct
import QtSelection.Diagram
import QtSelection.LR.Horn.Spectra.RectangularCauchyBinet
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Wedge products of the rows and the splitting map

A set `I = {i_0 < ⋯ < i_{r-1}}` of rows below `N` stands for the wedge product
`e_I = y^{i_0} ∧ ⋯ ∧ y^{i_{r-1}}`, and `RowSet.diagram I` is the diagram `π₀(I)` whose beta
numbers in `r` rows are the elements of `I`. The coordinates of `g_0 ∧ ⋯ ∧ g_{r-1}` are the
maximal minors `wedgeVec N g` of the coefficients. The splitting map `Δ` from `⋀^{2d}` to
`⋀^d ⊗ ⋀^d` has the matrix `splitMatrix` of Littlewood–Richardson coefficients
`LR.coefficient π₀(I) π₀(J) π₀(K)`.

The main results are the splitting of the alternant of `2d` rows,
`rowAlternant_split`, which follows from the coproduct of Schur polynomials, the Cauchy–Binet
expansion `evalDet_eq_crossProduct_mul` of `det (g_j(y_i))` as the product of
`∏ (y''_j - y'_i)` and `splitDet N g`, and the extraction `pairCoeff_splitDet` of the
coordinates `Δ (g_0 ∧ ⋯ ∧ g_{2d-1})` from the coefficients of `splitDet N g`.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Matrix Finset TauCeti

/-- Sets of `r` rows among the first `N` rows. -/
abbrev RowSet (N r : ℕ) := Set.powersetCard (Fin N) r

namespace RowSet

variable {N r : ℕ}

/-- The rows of a set in increasing order. -/
def row (I : RowSet N r) : Fin r ↪o Fin N := Set.powersetCard.ofFinEmbEquiv.symm I

private theorem row_injective : Function.Injective (row : RowSet N r → Fin r ↪o Fin N) :=
  Set.powersetCard.ofFinEmbEquiv.symm.injective

private theorem strictAnti_row_rev (I : RowSet N r) :
    StrictAnti fun j : Fin r ↦ (row I j.rev : ℕ) :=
  fun _ _ h ↦ (row I).strictMono (Fin.rev_lt_rev.mpr h)

/-- The diagram `π₀(I)`: its beta numbers in `r` rows are the elements of `I`. -/
def diagram (I : RowSet N r) : YoungDiagram :=
  (YoungDiagram.exists_eq_betaNumber_of_strictAnti (strictAnti_row_rev I)).choose

/-- The diagram `π₀(I)` has at most `r` rows. -/
theorem colLen_diagram (I : RowSet N r) : (diagram I).colLen 0 ≤ r :=
  (YoungDiagram.exists_eq_betaNumber_of_strictAnti (strictAnti_row_rev I)).choose_spec.1

/-- The beta numbers of `π₀(I)` in `r` rows are the elements of `I`. -/
theorem betaNumber_diagram (I : RowSet N r) (j : Fin r) :
    (diagram I).betaNumber r j = row I j.rev :=
  (YoungDiagram.exists_eq_betaNumber_of_strictAnti (strictAnti_row_rev I)).choose_spec.2 j

/-- A set of rows is determined by its diagram `π₀(I)`. -/
theorem diagram_injective : Function.Injective (diagram : RowSet N r → YoungDiagram) := by
  intro I J h
  refine row_injective (DFunLike.ext _ _ fun j ↦ Fin.ext ?_)
  have := betaNumber_diagram I j.rev
  rw [h, betaNumber_diagram, Fin.rev_rev] at this
  exact this.symm

end RowSet
section Alternants

variable {B : Type*} [CommRing B] {N r d : ℕ}

/-- The alternant `det (y_i ^ k_j)` of a set of rows `k_0 < ⋯ < k_{r-1}`. -/
def rowAlternant (B : Type*) [CommRing B] (I : RowSet N r) : MvPolynomial (Fin r) B :=
  alternant (Fin r) B fun j ↦ (RowSet.row I j : ℕ)

/-- The determinant `det (g_j(y_i))` in `r` variables. -/
def evalDet (g : Fin r → Polynomial B) : MvPolynomial (Fin r) B :=
  (Matrix.of fun i j ↦ Polynomial.aeval (X i) (g j)).det

/-- The coordinates of `g_0 ∧ ⋯ ∧ g_{r-1}` in the basis of wedge products of the powers of `y`:
the maximal minors of the matrix of coefficients. -/
def wedgeVec (N : ℕ) (g : Fin r → Polynomial B) (I : RowSet N r) : B :=
  (Matrix.of fun a b ↦ (g b).coeff (RowSet.row I a)).det

/-- The exponents of the leading monomial of the alternant of a set of rows. -/
def rowExponent (I : RowSet N r) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (RowSet.row I i : ℕ)

/-- The coefficients of a product of polynomials in permuted variables. -/
theorem coeff_prod_aeval {σ : Type*} [Fintype σ] [DecidableEq σ] (p : σ → Polynomial B)
    (τ : Equiv.Perm σ) (e : σ →₀ ℕ) :
    (∏ i, Polynomial.aeval (X (τ i) : MvPolynomial σ B) (p i)).coeff e =
      ∏ i, (p i).coeff (e (τ i)) := by
  have h (i : σ) : Polynomial.aeval (X i : MvPolynomial σ B) (p (τ.symm i)) =
      ∑ k ∈ (p (τ.symm i)).support, monomial (Finsupp.single i k) ((p (τ.symm i)).coeff k) := by
    conv_lhs => rw [(p (τ.symm i)).as_sum_support]
    simp [map_sum, Polynomial.aeval_monomial, monomial_eq, Finsupp.prod_single_index]
  rw [← τ.symm.prod_comp (fun i ↦ (p i).coeff (e (τ i))),
    ← τ.symm.prod_comp (fun i ↦ Polynomial.aeval (X (τ i) : MvPolynomial σ B) (p i))]
  simp only [Equiv.apply_symm_apply]
  simp_rw [h, Finset.prod_univ_sum, MvPolynomial.prod_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single (fun i ↦ e i)]
  · rw [ite_eq_left]
    ext i
    simp
  · intro k _ hk
    refine ite_eq_right fun he ↦ hk (funext fun i ↦ ?_)
    rw [← he]
    simp [Finsupp.single_apply]
  · intro he
    obtain ⟨i, hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr he)
    rw [Polynomial.notMem_support_iff] at hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    split_ifs <;> rfl

private theorem coeff_evalDet (g : Fin r → Polynomial B) (I : RowSet N r) :
    (evalDet g).coeff (rowExponent I) = wedgeVec N g I := by
  rw [evalDet, wedgeVec, det_apply, det_apply, coeff_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    ← map_intCast (C : B →+* MvPolynomial (Fin r) B), coeff_C_mul]
  simp only [of_apply]
  rw [coeff_prod_aeval]
  rfl

private theorem rowAlternant_eq_evalDet (I : RowSet N r) :
    rowAlternant B I = evalDet fun j ↦ Polynomial.X ^ (RowSet.row I j : ℕ) := by
  simp [rowAlternant, evalDet, alternant_def]

private theorem eq_of_row_comp {I J : RowSet N r} {τ : Equiv.Perm (Fin r)}
    (h : ∀ j, (RowSet.row J (τ j) : ℕ) = RowSet.row I j) : I = J := by
  have key (K : RowSet N r) (x : Fin N) : x ∈ Set.range (RowSet.row K) ↔ x ∈ K.1 :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K x
  refine Subtype.ext (Finset.ext fun x ↦ ?_)
  rw [← key, ← key]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨τ j, Fin.ext (h j)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨τ.symm j, Fin.ext (by rw [← h, Equiv.apply_symm_apply])⟩

open scoped Classical in
private theorem coeff_rowAlternant (I J : RowSet N r) :
    (rowAlternant B I).coeff (rowExponent J) = if I = J then 1 else 0 := by
  rw [rowAlternant, coeff_alternant]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single 1]
    · simp
    · intro τ hτ hne
      refine (hne (Equiv.ext fun j ↦ (RowSet.row I).injective (Fin.ext ?_))).elim
      exact congrFun (Finset.mem_filter.mp hτ).2 j
    · intro h1
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext; simp [rowExponent]⟩) h1
  · refine Finset.sum_eq_zero fun τ hτ ↦ (h ?_).elim
    exact eq_of_row_comp fun j ↦ congrFun (Finset.mem_filter.mp hτ).2 j

private theorem rowAlternant_eq_mul (I : RowSet N r) :
    rowAlternant B I =
      diagramSchurPoly r B (RowSet.diagram I) * alternant (Fin r) B fun j ↦ (j : ℕ) := by
  have hβ : (fun j : Fin r ↦ (RowSet.diagram I).betaNumber r j) =
      (fun j ↦ (RowSet.row I j : ℕ)) ∘ Fin.revPerm := by
    funext j
    simp [RowSet.betaNumber_diagram]
  have hδ : (fun j : Fin r ↦ r - 1 - (j : ℕ)) = (fun j : Fin r ↦ (j : ℕ)) ∘ Fin.revPerm := by
    funext j
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have h := diagramSchurPoly_mul_alternant (R := B) r (RowSet.diagram I) (RowSet.colLen_diagram I)
  rw [hβ, hδ, alternant_comp_perm, alternant_comp_perm, mul_smul_comm] at h
  exact ((smul_left_cancel_iff (Equiv.Perm.sign Fin.revPerm)).mp h).symm

private theorem alternant_val_eq_prod (r : ℕ) :
    alternant (Fin r) B (fun j ↦ (j : ℕ)) = ∏ i : Fin r, ∏ j ∈ Ioi i, (X j - X i) := by
  rw [alternant_def, ← det_vandermonde]
  rfl

/-- The product of the differences between the variables of the second set and of the first. -/
def crossProduct (B : Type*) [CommRing B] (d : ℕ) : MvPolynomial (Fin (d + d)) B :=
  ∏ i : Fin d, ∏ j : Fin d, (X (Fin.natAdd d j) - X (Fin.castAdd d i))

private theorem prod_Ioi {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n) (f : Fin n → M) :
    ∏ j ∈ Ioi i, f j = ∏ j, if i < j then f j else 1 := by
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

private theorem alternant_val_split :
    alternant (Fin (d + d)) B (fun j ↦ (j : ℕ)) = crossProduct B d *
      (rename (Fin.castAdd d) (alternant (Fin d) B fun j ↦ (j : ℕ)) *
        rename (Fin.natAdd d) (alternant (Fin d) B fun j ↦ (j : ℕ))) := by
  have h₁ (x y : Fin d) : Fin.castAdd d x < Fin.natAdd d y := by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h₂ (x y : Fin d) : ¬ Fin.natAdd d x < Fin.castAdd d y := by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h₃ (x y : Fin d) : Fin.castAdd d x < Fin.castAdd d y ↔ x < y := by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
  have h₄ (x y : Fin d) : Fin.natAdd d x < Fin.natAdd d y ↔ x < y := by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
    omega
  simp only [alternant_val_eq_prod, map_prod, prod_Ioi, crossProduct, apply_ite (rename _),
    map_sub, rename_X, map_one]
  simp only [Fin.prod_univ_add, h₁, h₂, h₃, h₄, ite_true, ite_false, Finset.prod_const_one,
    mul_one, Finset.prod_mul_distrib]
  ring

end Alternants

section Split

variable {N d : ℕ}

/-- The entry `Δ_{(I,J),K}` of the map that splits `2d` variables into two sets of `d`
variables: a Littlewood–Richardson coefficient of the diagrams `π₀(I)`, `π₀(J)`, `π₀(K)`. -/
def splitCoeff (I J : RowSet N d) (K : RowSet N (d + d)) : ℕ :=
  LR.coefficient (RowSet.diagram I) (RowSet.diagram J) (RowSet.diagram K)

/-- The matrix of the map `Δ` from `⋀^{2d}` to `⋀^d ⊗ ⋀^d`, on the wedge products of the first
`N` powers of `y`. -/
def splitMatrix (R : Type*) [Semiring R] (d N : ℕ) :
    Matrix (RowSet N d × RowSet N d) (RowSet N (d + d)) R :=
  Matrix.of fun p K ↦ (splitCoeff p.1 p.2 K : R)

namespace RowSet

/-- The set of rows given by the beta numbers of a diagram in `d` rows. -/
def ofDiagram (D : YoungDiagram) (h : ∀ j : Fin d, D.betaNumber d j < N) : RowSet N d :=
  Set.powersetCard.ofFinEmbEquiv <| OrderEmbedding.ofStrictMono
    (fun j : Fin d ↦ (⟨D.betaNumber d j.rev, h _⟩ : Fin N)) fun _ _ hj ↦
      D.betaNumber_lt_betaNumber (Fin.rev_lt_rev.mpr hj) (Fin.is_lt _)

private theorem diagram_ofDiagram {D : YoungDiagram} (hD : D.colLen 0 ≤ d)
    (h : ∀ j : Fin d, D.betaNumber d j < N) : diagram (ofDiagram D h) = D := by
  refine YoungDiagram.eq_of_betaNumber_eq (colLen_diagram _) hD fun i hi ↦ ?_
  have := betaNumber_diagram (ofDiagram D h) ⟨i, hi⟩
  rw [this]
  simp only [ofDiagram, row, Equiv.symm_apply_apply]
  change D.betaNumber d ((⟨i, hi⟩ : Fin d).rev.rev) = _
  rw [Fin.rev_rev]

private theorem betaNumber_lt (K : RowSet N (d + d)) {D : YoungDiagram} (hD : D ≤ diagram K)
    (j : Fin d) : D.betaNumber d j < N := by
  have hj := j.isLt
  have hK := betaNumber_diagram K ⟨0, by omega⟩
  have h₁ := (row K (⟨0, by omega⟩ : Fin (d + d)).rev).isLt
  have h₂ := rowLen_mono hD 0
  have h₃ := D.rowLen_anti 0 j (Nat.zero_le _)
  simp only [YoungDiagram.betaNumber_def] at hK ⊢
  omega

end RowSet

private theorem schurPoly_fin (n : ℕ) {a : ℕ} (p : a.Partition) :
    schurPoly (Fin n) ℚ p = diagramSchurPoly n ℚ (YoungDiagram.ofPartition p) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]

private theorem toPartition_eq {a : ℕ} {D : YoungDiagram} (h : D.card = a) {p : a.Partition}
    (hp : D = YoungDiagram.ofPartition p) : D.toPartition h = p := by
  subst hp
  exact YoungDiagram.toPartition_ofPartition

/-- One term of the splitting of a Schur polynomial in `d + d` variables. -/
private def splitTerm (K D₁ D₂ : YoungDiagram) : MvPolynomial (Fin (d + d)) ℚ :=
  (LR.coefficient D₁ D₂ K : ℚ) •
    (rename (Fin.castAdd d) (diagramSchurPoly d ℚ D₁) *
      rename (Fin.natAdd d) (diagramSchurPoly d ℚ D₂))

private theorem splitTerm_ne_zero {K D₁ D₂ : YoungDiagram} (h : splitTerm (d := d) K D₁ D₂ ≠ 0) :
    LR.coefficient D₁ D₂ K ≠ 0 ∧ D₁.colLen 0 ≤ d ∧ D₂.colLen 0 ≤ d := by
  refine ⟨fun hc ↦ h (by simp [splitTerm, hc]), not_lt.mp fun hD ↦ h ?_,
    not_lt.mp fun hD ↦ h ?_⟩
  · simp [splitTerm, diagramSchurPoly_eq_zero_of_lt_colLen hD]
  · simp [splitTerm, diagramSchurPoly_eq_zero_of_lt_colLen hD]

private theorem diagramSchurPoly_split (K : RowSet N (d + d)) :
    diagramSchurPoly (d + d) ℚ (RowSet.diagram K) = ∑ p : RowSet N d × RowSet N d,
      (splitCoeff p.1 p.2 K : ℚ) •
        (rename (Fin.castAdd d) (diagramSchurPoly d ℚ (RowSet.diagram p.1)) *
          rename (Fin.natAdd d) (diagramSchurPoly d ℚ (RowSet.diagram p.2))) := by
  set D := RowSet.diagram K
  have h := LR.schurPoly_coproduct ℚ d d D.card (D.toPartition rfl)
  rw [schurPoly_fin, YoungDiagram.ofPartition_toPartition] at h
  rw [h]
  simp only [schurPoly_fin, ← Nat.cast_smul_eq_nsmul ℚ]
  change _ = ∑ p : RowSet N d × RowSet N d, splitTerm D (RowSet.diagram p.1) (RowSet.diagram p.2)
  set g := fun p : RowSet N d × RowSet N d ↦ ((RowSet.diagram p.1).card, (RowSet.diagram p.2).card)
  set T := univ.filter fun p : RowSet N d × RowSet N d ↦
    splitTerm (d := d) D (RowSet.diagram p.1) (RowSet.diagram p.2) ≠ 0
  conv_rhs => rw [← Finset.sum_filter_ne_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := antidiagonal D.card)]
  · refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij_ne_zero (fun p hp _ ↦ ((RowSet.diagram p.1).toPartition
        (congrArg Prod.fst (Finset.mem_filter.mp hp).2),
      (RowSet.diagram p.2).toPartition (congrArg Prod.snd (Finset.mem_filter.mp hp).2)))
      (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p _ _ q _ _ hpq
      have h₁ := congrArg (fun x ↦ (YoungDiagram.ofPartition x.1 : YoungDiagram)) hpq
      have h₂ := congrArg (fun x ↦ (YoungDiagram.ofPartition x.2 : YoungDiagram)) hpq
      simp only [YoungDiagram.ofPartition_toPartition] at h₁ h₂
      exact Prod.ext (RowSet.diagram_injective h₁) (RowSet.diagram_injective h₂)
    · rintro ⟨lam, mu⟩ _ hne
      obtain ⟨hc, h₁, h₂⟩ := splitTerm_ne_zero hne
      have hle₁ : YoungDiagram.ofPartition lam ≤ D := by
        by_contra hn
        exact hc (LR.coefficient_eq_zero_of_not_le hn)
      have hle₂ : YoungDiagram.ofPartition mu ≤ D := by
        by_contra hn
        rw [LR.coefficient_comm] at hc
        exact hc (LR.coefficient_eq_zero_of_not_le hn)
      have e₁ := RowSet.diagram_ofDiagram h₁ (RowSet.betaNumber_lt K hle₁)
      have e₂ := RowSet.diagram_ofDiagram h₂ (RowSet.betaNumber_lt K hle₂)
      refine ⟨(RowSet.ofDiagram _ (RowSet.betaNumber_lt K hle₁),
        RowSet.ofDiagram _ (RowSet.betaNumber_lt K hle₂)), ?_, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa only [e₁, e₂, splitTerm] using hne
        · simp only [g, e₁, e₂, YoungDiagram.card_ofPartition]
      · simpa only [e₁, e₂, splitTerm] using hne
      · exact Prod.ext (toPartition_eq (by rw [e₁]; exact YoungDiagram.card_ofPartition _) e₁)
          (toPartition_eq (by rw [e₂]; exact YoungDiagram.card_ofPartition _) e₂)
    · intro p _ _
      simp only [YoungDiagram.ofPartition_toPartition, splitTerm]
  · intro p hp
    have hc := (splitTerm_ne_zero (Finset.mem_filter.mp hp).2).1
    rw [Finset.mem_antidiagonal]
    by_contra hn
    exact hc (LR.coefficient_eq_zero_of_card_ne (Ne.symm hn))

private theorem map_rowAlternant {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {r : ℕ} (I : RowSet N r) : map f (rowAlternant R I) = rowAlternant S I := by
  simp only [rowAlternant, alternant_def, RingHom.map_det]
  congr 1
  ext i j
  simp

private theorem map_crossProduct {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (crossProduct R d) = crossProduct S d := by
  simp [crossProduct, map_prod]

/-- The sum `∑ Δ_{(I,J),K} a_I(y') a_J(y'')` over the pairs of sets of rows. -/
def splitSum (B : Type*) [CommRing B] (K : RowSet N (d + d)) : MvPolynomial (Fin (d + d)) B :=
  ∑ p : RowSet N d × RowSet N d, (splitCoeff p.1 p.2 K : MvPolynomial (Fin (d + d)) B) *
    (rename (Fin.castAdd d) (rowAlternant B p.1) * rename (Fin.natAdd d) (rowAlternant B p.2))

/-- The polynomial `splitSum` commutes with base change. -/
theorem map_splitSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (K : RowSet N (d + d)) : map f (splitSum R K) = splitSum S K := by
  simp [splitSum, map_sum, map_rename, map_rowAlternant]

private theorem rowAlternant_split_rat (K : RowSet N (d + d)) :
    rowAlternant ℚ K = crossProduct ℚ d * splitSum ℚ K := by
  rw [rowAlternant_eq_mul, diagramSchurPoly_split, alternant_val_split, splitSum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [rowAlternant_eq_mul, rowAlternant_eq_mul, map_mul, map_mul, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul]
  ring

/-- **Splitting of alternants.** The alternant of a set of `2d` rows is the product of the
differences `y''_j - y'_i` with the sum of `Δ_{(I,J),K} a_I(y') a_J(y'')`. -/
theorem rowAlternant_split (B : Type*) [CommRing B] (K : RowSet N (d + d)) :
    rowAlternant B K = crossProduct B d * splitSum B K := by
  have hinj : Function.Injective (map (Int.castRingHom ℚ) : MvPolynomial (Fin (d + d)) ℤ → _) :=
    map_injective _ (Int.castRingHom ℚ).injective_int
  have hℤ : rowAlternant ℤ K = crossProduct ℤ d * splitSum ℤ K := by
    apply hinj
    rw [map_mul, map_rowAlternant, map_crossProduct, map_splitSum]
    exact rowAlternant_split_rat K
  have := congrArg (map (Int.castRingHom B)) hℤ
  rwa [map_mul, map_rowAlternant, map_crossProduct, map_splitSum] at this

end Split

section CauchyBinet

variable {B : Type*} [CommRing B] {N r d : ℕ}

private theorem aeval_eq_sum_fin {A : Type*} [CommRing A] [Algebra B A] {p : Polynomial B}
    (hp : p.degree < N) (x : A) :
    Polynomial.aeval x p = ∑ k : Fin N, algebraMap B A (p.coeff k) * x ^ (k : ℕ) := by
  by_cases h : p = 0
  · simp [h]
  rw [Polynomial.aeval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h).mpr hp),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k • x ^ k)]
  simp [Algebra.smul_def]

/-- **Cauchy–Binet.** The determinant `det (g_j(y_i))` is the sum over the sets of rows of the
minors of the coefficients times the alternants. -/
theorem evalDet_eq_sum {g : Fin r → Polynomial B} (hg : ∀ j, (g j).degree < N) :
    evalDet g = ∑ K : RowSet N r, C (wedgeVec N g K) * rowAlternant B K := by
  have hM : (Matrix.of fun i j ↦ Polynomial.aeval (X i : MvPolynomial (Fin r) B) (g j)) =
      (Matrix.of fun (i : Fin r) (k : Fin N) ↦ (X i : MvPolynomial (Fin r) B) ^ (k : ℕ)) *
        Matrix.of fun (k : Fin N) j ↦ C ((g j).coeff k) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [of_apply, aeval_eq_sum_fin (hg j), mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [of_apply, of_apply, mul_comm, algebraMap_eq]
  rw [evalDet, hM, LR.Horn.det_rectangular_mul_eq_sum_minors]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [mul_comm, wedgeVec, RingHom.map_det, rowAlternant, alternant_def]
  rfl

/-- The quotient `det (g_j(y_i)) / ∏ (y''_j - y'_i)`, written with the minors of `g`. -/
def splitDet (N : ℕ) (g : Fin (d + d) → Polynomial B) : MvPolynomial (Fin (d + d)) B :=
  ∑ K : RowSet N (d + d), C (wedgeVec N g K) * splitSum B K

/-- Cauchy–Binet: `det (g_j(y_i)) = ∏ (y''_j - y'_i) · splitDet N g` for `g_j` of degree below
`N`. -/
theorem evalDet_eq_crossProduct_mul {g : Fin (d + d) → Polynomial B}
    (hg : ∀ j, (g j).degree < N) : evalDet g = crossProduct B d * splitDet N g := by
  rw [evalDet_eq_sum hg, splitDet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [rowAlternant_split]
  ring

end CauchyBinet

section Extraction

variable {B : Type*} [CommRing B] {N d : ℕ}

private theorem castAdd_ne_natAdd {i j : Fin d} : Fin.castAdd d i ≠ Fin.natAdd d j := by
  rw [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

private theorem mapDomain_add_apply_castAdd (a b : Fin d →₀ ℕ) (i : Fin d) :
    (a.mapDomain (Fin.castAdd d) + b.mapDomain (Fin.natAdd d)) (Fin.castAdd d i) = a i := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective d d),
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact castAdd_ne_natAdd hj.symm),
    add_zero]

private theorem mapDomain_add_apply_natAdd (a b : Fin d →₀ ℕ) (i : Fin d) :
    (a.mapDomain (Fin.castAdd d) + b.mapDomain (Fin.natAdd d)) (Fin.natAdd d i) = b i := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective d d),
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact castAdd_ne_natAdd hj),
    zero_add]

private theorem mapDomain_add_inj {a b a' b' : Fin d →₀ ℕ} :
    a'.mapDomain (Fin.castAdd d) + b'.mapDomain (Fin.natAdd d) =
      a.mapDomain (Fin.castAdd d) + b.mapDomain (Fin.natAdd d) ↔ a' = a ∧ b' = b := by
  refine ⟨fun h ↦ ⟨Finsupp.ext fun i ↦ ?_, Finsupp.ext fun i ↦ ?_⟩, fun h ↦ by rw [h.1, h.2]⟩
  · simpa only [mapDomain_add_apply_castAdd] using DFunLike.congr_fun h (Fin.castAdd d i)
  · simpa only [mapDomain_add_apply_natAdd] using DFunLike.congr_fun h (Fin.natAdd d i)

private theorem coeff_rename_mul_rename (p q : MvPolynomial (Fin d) B) (a b : Fin d →₀ ℕ) :
    (rename (Fin.castAdd d) p * rename (Fin.natAdd d) q).coeff
      (a.mapDomain (Fin.castAdd d) + b.mapDomain (Fin.natAdd d)) = p.coeff a * q.coeff b := by
  conv_lhs => rw [p.as_sum, q.as_sum]
  simp only [map_sum, rename_monomial, Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial,
    coeff_sum, coeff_monomial, mapDomain_add_inj, ite_and]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha
      simp [ha]
    · intro ha
      simp [notMem_support_iff.mp ha]
  · intro b' _ hb
    refine Finset.sum_eq_zero fun a' _ ↦ ?_
    simp [hb]
  · intro hb
    refine Finset.sum_eq_zero fun a' _ ↦ ?_
    simp [notMem_support_iff.mp hb]

/-- The exponent `y'^I y''^J` of the leading monomial of `a_I(y') a_J(y'')`. -/
def pairExponent (I J : RowSet N d) : Fin (d + d) →₀ ℕ :=
  (rowExponent I).mapDomain (Fin.castAdd d) + (rowExponent J).mapDomain (Fin.natAdd d)

/-- The coefficients of `y'^I y''^J`: they recover the coordinates in the basis `e_I ⊗ e_J`. -/
def pairCoeff (N : ℕ) (P : MvPolynomial (Fin (d + d)) B) (p : RowSet N d × RowSet N d) : B :=
  P.coeff (pairExponent p.1 p.2)

private theorem pairCoeff_rename_mul_rename (P Q : MvPolynomial (Fin d) B)
    (p : RowSet N d × RowSet N d) :
    pairCoeff N (rename (Fin.castAdd d) P * rename (Fin.natAdd d) Q) p =
      P.coeff (rowExponent p.1) * Q.coeff (rowExponent p.2) :=
  coeff_rename_mul_rename P Q _ _

/-- The coordinates of a product of two determinants are products of maximal minors. -/
theorem pairCoeff_evalDet_mul (a b : Fin d → Polynomial B) (p : RowSet N d × RowSet N d) :
    pairCoeff N (rename (Fin.castAdd d) (evalDet a) * rename (Fin.natAdd d) (evalDet b)) p =
      wedgeVec N a p.1 * wedgeVec N b p.2 := by
  rw [pairCoeff_rename_mul_rename, coeff_evalDet, coeff_evalDet]

private theorem pairCoeff_splitSum (K : RowSet N (d + d)) (p : RowSet N d × RowSet N d) :
    pairCoeff N (splitSum B K) p = splitCoeff p.1 p.2 K := by
  classical
  rw [splitSum, pairCoeff, coeff_sum, Finset.sum_eq_single p]
  · rw [← map_natCast (C : B →+* MvPolynomial (Fin (d + d)) B), coeff_C_mul]
    change _ * pairCoeff N _ p = _
    rw [pairCoeff_rename_mul_rename, coeff_rowAlternant, coeff_rowAlternant]
    simp
  · intro q _ hq
    rw [← map_natCast (C : B →+* MvPolynomial (Fin (d + d)) B), coeff_C_mul]
    change _ * pairCoeff N _ p = _
    rw [pairCoeff_rename_mul_rename, coeff_rowAlternant, coeff_rowAlternant]
    rcases q with ⟨q₁, q₂⟩
    by_cases h₁ : q₁ = p.1
    · have h₂ : q₂ ≠ p.2 := fun h₂ ↦ hq (Prod.ext h₁ h₂)
      simp [h₂]
    · simp [h₁]
  · simp

/-- The coordinates of `splitDet N g` are the coordinates of `Δ (g_0 ∧ ⋯ ∧ g_{2d-1})`. -/
theorem pairCoeff_splitDet (g : Fin (d + d) → Polynomial B) (p : RowSet N d × RowSet N d) :
    pairCoeff N (splitDet N g) p = (splitMatrix B d N *ᵥ wedgeVec N g) p := by
  simp only [splitDet, pairCoeff, coeff_sum, coeff_C_mul, mulVec, dotProduct, splitMatrix,
    of_apply]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← pairCoeff, pairCoeff_splitSum, mul_comm]

end Extraction

end QtSelection.ContentRule
