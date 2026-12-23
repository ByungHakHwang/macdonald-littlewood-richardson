import QtSelection.Macdonald
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Restricting Macdonald polynomials by setting the last variable to zero

The first difference operator intertwines with this substitution up to the affine
transformation `D ↦ t D + 1`. The numerator version proved here keeps the common
Vandermonde factor explicit.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald

variable {K : Type*} {N : ℕ}

/-- Set the last variable to zero and retain the other variables in their order. -/
def restrictLast [CommSemiring K] :
    MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin N) K :=
  aeval (Fin.snoc X 0)

@[simp]
theorem restrictLast_X_castSucc [CommSemiring K] (i : Fin N) :
    restrictLast (K := K) (X i.castSucc) = X i := by
  simp [restrictLast]

@[simp]
theorem restrictLast_X_last [CommSemiring K] :
    restrictLast (K := K) (X (Fin.last N)) = 0 := by
  simp [restrictLast]

theorem restrictLast_scaleVar_castSucc [CommSemiring K] (c : K) (i : Fin N)
    (p : MvPolynomial (Fin (N + 1)) K) :
    restrictLast (scaleVar c i.castSucc p) = scaleVar c i (restrictLast p) := by
  have h : restrictLast.comp (scaleVar c i.castSucc) = (scaleVar c i).comp restrictLast := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [(Fin.castSucc_ne_last i).symm]
    · by_cases hk : k = i
      · subst k
        simp
      · simp [hk]
  exact DFunLike.congr_fun h p

theorem restrictLast_scaleVar_last [CommSemiring K] (c : K)
    (p : MvPolynomial (Fin (N + 1)) K) :
    restrictLast (scaleVar c (Fin.last N) p) = restrictLast p := by
  have h : restrictLast.comp (scaleVar c (Fin.last N)) = restrictLast := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp [Fin.castSucc_ne_last]
  exact DFunLike.congr_fun h p

private theorem Ioi_castSucc (i : Fin N) :
    Finset.Ioi i.castSucc = insert (Fin.last N) ((Finset.Ioi i).map Fin.castSuccEmb) := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [Fin.castSucc_lt_last]
  · simp [Fin.le_last]

/-- The Vandermonde acquires one factor of every retained variable under restriction. -/
theorem restrictLast_vandermonde [CommRing K] :
    restrictLast (vandermonde (N + 1) K) =
      (∏ i : Fin N, (X i : MvPolynomial (Fin N) K)) * vandermonde N K := by
  have hLast : Finset.Ioi (Fin.last N) = ∅ := by
    ext i
    simp [not_lt_of_ge (Fin.le_last i)]
  have hNot (i : Fin N) : Fin.last N ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
    simp
  simp only [vandermonde, map_prod, map_sub]
  rw [Fin.prod_univ_castSucc]
  simp only [hLast, Finset.prod_empty, mul_one, Ioi_castSucc, Finset.prod_insert (hNot _),
    Finset.prod_map, Fin.castSuccEmb_apply, restrictLast_X_castSucc, restrictLast_X_last,
    sub_zero]
  rw [Finset.prod_mul_distrib]

private theorem scaleVar_prod_X [CommRing K] (c : K) (i : Fin N) :
    scaleVar c i (∏ j : Fin N, (X j : MvPolynomial (Fin N) K)) =
      c • ∏ j : Fin N, (X j : MvPolynomial (Fin N) K) := by
  classical
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), scaleVar_X_same]
  have hp : ∏ j ∈ (Finset.univ : Finset (Fin N)).erase i, scaleVar c i (X j) =
      ∏ j ∈ (Finset.univ : Finset (Fin N)).erase i, (X j : MvPolynomial (Fin N) K) :=
    Finset.prod_congr rfl (fun j hj ↦ scaleVar_X_of_ne c (Finset.ne_of_mem_erase hj))
  rw [hp, smul_mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- Substitution into the first Macdonald numerator, including its common monomial factor. -/
theorem restrictLast_macdonaldNumerator [CommRing K] (q t : K)
    (p : MvPolynomial (Fin (N + 1)) K) :
    restrictLast (macdonaldNumerator q t p) =
      (∏ i : Fin N, (X i : MvPolynomial (Fin N) K)) *
        (t • macdonaldNumerator q t (restrictLast p) +
          vandermonde N K * restrictLast p) := by
  simp only [macdonaldNumerator, map_sum, map_mul]
  rw [Fin.sum_univ_castSucc]
  simp only [restrictLast_scaleVar_castSucc, restrictLast_scaleVar_last,
    restrictLast_vandermonde, map_mul, scaleVar_prod_X]
  rw [mul_add, Finset.smul_sum, Finset.mul_sum, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp only [smul_eq_C_mul]
  ring

private theorem finLast_notMem_castSucc_range : Fin.last N ∉ Set.range Fin.castSuccEmb := by
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

@[simp]
theorem restrictLast_rename_castSucc [CommSemiring K] (p : MvPolynomial (Fin N) K) :
    restrictLast (rename Fin.castSucc p) = p := by
  have h : restrictLast.comp (rename Fin.castSucc) = AlgHom.id K (MvPolynomial (Fin N) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact DFunLike.congr_fun h p

/-- Coefficients after restriction are the coefficients with zero exponent in the last variable. -/
theorem coeff_restrictLast [CommSemiring K] (m : Fin N →₀ ℕ)
    (p : MvPolynomial (Fin (N + 1)) K) :
    (restrictLast p).coeff m = p.coeff (m.embDomain Fin.castSuccEmb) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    change (restrictLast p).coeff m + (restrictLast q).coeff m =
      p.coeff (m.embDomain Fin.castSuccEmb) + q.coeff (m.embDomain Fin.castSuccEmb)
    rw [hp, hq]
  | monomial d c =>
    by_cases hlast : d (Fin.last N) = 0
    · let d' : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ d i.castSucc)
      have hEmb : d'.embDomain Fin.castSuccEmb = d := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Finsupp.embDomain_of_notMem_range _ _ _ finLast_notMem_castSucc_range, hlast]
        · rw [← Fin.castSuccEmb_apply, Finsupp.embDomain_apply_self]
          simp [d']
      have hRename : rename Fin.castSucc (monomial d' c) =
          monomial (d'.embDomain Fin.castSuccEmb) c := by
        rw [rename_monomial, Finsupp.embDomain_eq_mapDomain]
        rfl
      rw [← hEmb, ← hRename, restrictLast_rename_castSucc, hRename]
      simp only [coeff_monomial, (Finsupp.embDomain_injective Fin.castSuccEmb).eq_iff]
    · have hZero : restrictLast (monomial d c) = 0 := by
        change aeval (Fin.snoc X 0) (monomial d c) = _
        rw [aeval_monomial, Finsupp.prod,
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hlast), mul_zero]
        simp [zero_pow hlast]
      have hNe : d ≠ m.embDomain Fin.castSuccEmb := by
        intro hd
        apply hlast
        rw [hd, Finsupp.embDomain_of_notMem_range _ _ _ finLast_notMem_castSucc_range]
      simp [hZero, coeff_monomial, hNe]

/-- Setting the last variable to zero preserves symmetry among the other variables. -/
theorem restrictLast_isSymmetric [CommSemiring K] {p : MvPolynomial (Fin (N + 1)) K}
    (hp : p.IsSymmetric) : (restrictLast p).IsSymmetric := by
  intro e
  let e' := e.viaEmbedding (Fin.castSuccEmb : Fin N ↪ Fin (N + 1))
  have h : (rename (R := K) e).comp restrictLast = restrictLast.comp (rename e') := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have he' := e.viaEmbedding_apply_of_notMem (Fin.castSuccEmb : Fin N ↪ Fin (N + 1))
        (Fin.last N) finLast_notMem_castSucc_range
      simp [e', he']
    · have he' : e' i.castSucc = (e i).castSucc :=
        e.viaEmbedding_apply (Fin.castSuccEmb : Fin N ↪ Fin (N + 1)) i
      simp [he']
  simpa only [AlgHom.comp_apply, hp e'] using DFunLike.congr_fun h p

/-- Delete the last entry of a partition vector. -/
def dropLast (lam : Nat.PartitionVector (N + 1)) : Nat.PartitionVector N :=
  ⟨fun i ↦ lam i.castSucc, fun _ _ hij ↦ lam.antitone (Fin.castSucc_le_castSucc_iff.mpr hij)⟩

@[simp]
theorem dropLast_apply (lam : Nat.PartitionVector (N + 1)) (i : Fin N) :
    dropLast lam i = lam i.castSucc :=
  rfl

theorem macdonaldEigenvalue_dropLast [CommSemiring K] (q t : K)
    (lam : Nat.PartitionVector (N + 1)) :
    macdonaldEigenvalue q t lam =
      t * macdonaldEigenvalue q t (dropLast lam) + q ^ lam (Fin.last N) := by
  have hRev (i : Fin N) : (i.castSucc.rev : ℕ) = (i.rev : ℕ) + 1 := by
    simp only [Fin.val_rev, Fin.val_castSucc]
    omega
  rw [macdonaldEigenvalue, Fin.sum_univ_castSucc, macdonaldEigenvalue, Finset.mul_sum]
  simp only [hRev, pow_succ, dropLast_apply, Fin.rev_last, Fin.val_zero, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm t, mul_assoc]

private theorem restrictLast_numerator_eigenspace (lam : Nat.PartitionVector (N + 1)) :
    macdonaldParamT • macdonaldNumerator macdonaldParamQ macdonaldParamT
      (restrictLast (macdonaldP lam)) +
        vandermonde N _ * restrictLast (macdonaldP lam) =
      macdonaldEigenvalue macdonaldParamQ macdonaldParamT lam •
        (vandermonde N _ * restrictLast (macdonaldP lam)) := by
  have h := congrArg (fun p ↦ restrictLast p) (macdonaldNumerator_macdonaldP lam)
  rw [restrictLast_macdonaldNumerator, map_smul, map_mul, restrictLast_vandermonde] at h
  rw [mul_assoc, ← mul_smul_comm] at h
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i) h

private theorem macdonaldParamT_ne_zero : macdonaldParamT ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero _)

/-- Appending a zero part does not change the Macdonald polynomial after restriction. -/
theorem restrictLast_macdonaldP_of_last_eq_zero (lam : Nat.PartitionVector (N + 1))
    (hLast : lam (Fin.last N) = 0) :
    restrictLast (macdonaldP lam) = macdonaldP (dropLast lam) := by
  have h := restrictLast_numerator_eigenspace lam
  rw [macdonaldEigenvalue_dropLast, hLast, pow_zero, add_smul, one_smul, mul_smul] at h
  have hEig := smul_right_injective _ macdonaldParamT_ne_zero (add_right_cancel h)
  have h₁ : (partitionVectorFinsupp (dropLast lam)).embDomain Fin.castSuccEmb =
      partitionVectorFinsupp lam := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ finLast_notMem_castSucc_range]
      exact hLast.symm
    · rw [← Fin.castSuccEmb_apply, Finsupp.embDomain_apply_self]
      rfl
  have hCoeff : (restrictLast (macdonaldP lam)).coeff
      (partitionVectorFinsupp (dropLast lam)) = 1 := by
    rw [coeff_restrictLast, h₁]
    exact (isLexUnitriangular_macdonaldP lam).coeff_self
  let K := FractionRing (MvPolynomial (Fin 2) ℚ)
  have hInj : Function.Injective fun (l : Nat.PartitionVector N) ↦
      macdonaldEigenvalue macdonaldParamQ macdonaldParamT l :=
    fun _ _ he ↦ Subtype.ext (macdonaldEigenvalue_injective macdonaldParamQ
      macdonaldParamT (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) K)
      injective_toAlgHom_macdonaldField (IsScalarTower.toAlgHom_apply _ _ _ _)
      (IsScalarTower.toAlgHom_apply _ _ _ _) he)
  rw [eq_smul_of_macdonaldNumerator_eq macdonaldParamQ macdonaldParamT hInj
    (restrictLast_isSymmetric (macdonaldP_isSymmetric lam))
    (macdonaldP_isSymmetric (dropLast lam)) hEig (macdonaldNumerator_macdonaldP (dropLast lam))
    (isLexUnitriangular_macdonaldP (dropLast lam)).coeff_self, hCoeff, one_smul]

/-- A Macdonald polynomial vanishes after restriction if its partition has a positive last
part. The hypothetical eigenvalue of a nonzero restriction is ruled out by (q=t=0)
in the polynomial eigenvalue identity. -/
theorem restrictLast_macdonaldP_of_last_ne_zero (lam : Nat.PartitionVector (N + 1))
    (hLast : lam (Fin.last N) ≠ 0) :
    restrictLast (macdonaldP lam) = 0 := by
  let R := MvPolynomial (Fin 2) ℚ
  let K := FractionRing R
  let g : MvPolynomial (Fin N) K := restrictLast (macdonaldP lam)
  by_contra hg
  have hgSymm := restrictLast_isSymmetric (macdonaldP_isSymmetric lam)
  have hNonzero : ∃ mu : Nat.PartitionVector N, g.coeff (partitionVectorFinsupp mu) ≠ 0 := by
    by_contra! hZero
    exact hg (eq_zero_of_isSymmetric_of_coeff_eq_zero hgSymm hZero)
  obtain ⟨mu, hmu, hmax⟩ := exists_lexKey_max_coeff_ne_zero g hNonzero
  let e := macdonaldEigenvalue macdonaldParamQ macdonaldParamT lam
  let e' := (e - 1) / macdonaldParamT
  have hs : macdonaldParamT * e' = e - 1 := by
    dsimp [e']
    field_simp [macdonaldParamT_ne_zero]
  have h : macdonaldNumerator macdonaldParamQ macdonaldParamT g =
      e' • (vandermonde N K * g) := by
    apply smul_right_injective _ macdonaldParamT_ne_zero
    dsimp only
    rw [← mul_smul, hs, sub_smul, one_smul]
    exact eq_sub_of_add_eq (restrictLast_numerator_eigenspace lam)
  have he := eq_macdonaldEigenvalue_of_max macdonaldParamQ macdonaldParamT e' hgSymm h hmu hmax
  have hBig : e = macdonaldParamT * macdonaldEigenvalue macdonaldParamQ macdonaldParamT mu + 1 := by
    rw [← he, hs, sub_add_cancel]
  have hPoly : macdonaldEigenvalue (X 0 : R) (X 1) lam =
      X 1 * macdonaldEigenvalue (X 0 : R) (X 1) mu + 1 := by
    apply IsFractionRing.injective R K
    simpa only [map_add, map_mul, map_one, map_macdonaldEigenvalue] using hBig
  have hOrigin := congrArg (eval fun _ : Fin 2 ↦ (0 : ℚ)) hPoly
  simp only [map_add, map_mul, map_one, map_macdonaldEigenvalue, eval_X, zero_mul, zero_add]
    at hOrigin
  rw [macdonaldEigenvalue_dropLast] at hOrigin
  simp [zero_pow hLast] at hOrigin

/-- Append a zero part to a finite partition vector. -/
def appendZero (lam : Nat.PartitionVector N) : Nat.PartitionVector (N + 1) :=
  ⟨Fin.snoc lam 0, by
    intro i j
    refine Fin.lastCases ?_ (fun jj ↦ ?_) j
    · simp
    · refine Fin.lastCases ?_ (fun ii ↦ ?_) i
      · intro h
        exact ((not_le.mpr (Fin.castSucc_lt_last jj)) h).elim
      · intro h
        simpa only [Fin.snoc_castSucc] using
          lam.antitone (Fin.castSucc_le_castSucc_iff.mp h)⟩

@[simp]
theorem appendZero_last (lam : Nat.PartitionVector N) :
    appendZero lam (Fin.last N) = 0 := by
  simp [appendZero]

@[simp]
theorem appendZero_castSucc (lam : Nat.PartitionVector N) (i : Fin N) :
    appendZero lam i.castSucc = lam i := by
  simp [appendZero]

@[simp]
theorem dropLast_appendZero (lam : Nat.PartitionVector N) : dropLast (appendZero lam) = lam := by
  apply Nat.PartitionVector.ext
  intro i
  exact appendZero_castSucc lam i

theorem appendZero_dropLast (lam : Nat.PartitionVector (N + 1))
    (h : lam (Fin.last N) = 0) :
    appendZero (dropLast lam) = lam := by
  apply Nat.PartitionVector.ext
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact (appendZero_last (dropLast lam)).trans h.symm
  · exact appendZero_castSucc (dropLast lam) j

/-- The last-variable restriction as an algebra map on symmetric polynomials. -/
def restrictLastSymmetric [CommSemiring K] :
    symmetricSubalgebra (Fin (N + 1)) K →ₐ[K] symmetricSubalgebra (Fin N) K :=
  (restrictLast.comp (symmetricSubalgebra _ K).val).codRestrict _ fun p ↦
    (mem_symmetricSubalgebra _).mpr (restrictLast_isSymmetric ((mem_symmetricSubalgebra _).mp p.2))

theorem restrictLastSymmetric_basis_of_last_eq_zero (lam : Nat.PartitionVector (N + 1))
    (h : lam (Fin.last N) = 0) :
    restrictLastSymmetric (basis (N + 1) lam) = basis N (dropLast lam) := by
  apply Subtype.ext
  change restrictLast (basis (N + 1) lam : MvPolynomial (Fin (N + 1)) CoefficientField) =
    (basis N (dropLast lam) : MvPolynomial (Fin N) CoefficientField)
  rw [coe_basis, coe_basis, restrictLast_macdonaldP_of_last_eq_zero lam h]

@[simp]
theorem restrictLastSymmetric_basis_appendZero (lam : Nat.PartitionVector N) :
    restrictLastSymmetric (basis (N + 1) (appendZero lam)) = basis N lam := by
  rw [restrictLastSymmetric_basis_of_last_eq_zero _ (appendZero_last lam), dropLast_appendZero]

theorem restrictLastSymmetric_basis_of_last_ne_zero (lam : Nat.PartitionVector (N + 1))
    (h : lam (Fin.last N) ≠ 0) :
    restrictLastSymmetric (basis (N + 1) lam) = 0 := by
  apply Subtype.ext
  change restrictLast (basis (N + 1) lam : MvPolynomial (Fin (N + 1)) CoefficientField) = 0
  rw [coe_basis, restrictLast_macdonaldP_of_last_ne_zero lam h]

/-- A coefficient at an index with last entry zero survives restriction unchanged. -/
theorem repr_restrictLastSymmetric (p : symmetricSubalgebra (Fin (N + 1)) CoefficientField)
    (nu : Nat.PartitionVector N) :
    (basis N).repr (restrictLastSymmetric p) nu = (basis (N + 1)).repr p (appendZero nu) := by
  classical
  have hMaps : ((basis N).coord nu).comp restrictLastSymmetric.toLinearMap =
      (basis (N + 1)).coord (appendZero nu) := by
    apply (basis (N + 1)).ext
    intro lam
    change (basis N).repr (restrictLastSymmetric (basis (N + 1) lam)) nu =
      (basis (N + 1)).repr (basis (N + 1) lam) (appendZero nu)
    by_cases hlast : lam (Fin.last N) = 0
    · have heq : lam = appendZero nu ↔ dropLast lam = nu :=
        ⟨fun h ↦ by rw [h, dropLast_appendZero],
          fun h ↦ (appendZero_dropLast lam hlast).symm.trans (congrArg appendZero h)⟩
      simp only [restrictLastSymmetric_basis_of_last_eq_zero lam hlast,
        Module.Basis.repr_self, Finsupp.single_apply, heq]
    · have hne : lam ≠ appendZero nu := fun h ↦ hlast (h ▸ appendZero_last nu)
      simp [restrictLastSymmetric_basis_of_last_ne_zero lam hlast, hne]
  exact LinearMap.congr_fun hMaps p

/-- The finite Macdonald structure coefficient is stable when each index is padded by zero. -/
theorem structureCoeff_appendZero (lam mu nu : Nat.PartitionVector N) :
    structureCoeff (appendZero lam) (appendZero mu) (appendZero nu) =
      structureCoeff lam mu nu := by
  unfold structureCoeff productCoeff
  rw [← repr_restrictLastSymmetric, map_mul, restrictLastSymmetric_basis_appendZero,
    restrictLastSymmetric_basis_appendZero]

/-- Take the first `N` row lengths of a Young diagram as a partition vector. -/
def partitionVectorOfDiagram (N : ℕ) (lam : YoungDiagram) : Nat.PartitionVector N :=
  ⟨fun i ↦ lam.rowLen i, fun _ _ hij ↦ lam.rowLen_anti _ _ hij⟩

@[simp]
theorem partitionVectorOfDiagram_apply (lam : YoungDiagram) (i : Fin N) :
    partitionVectorOfDiagram N lam i = lam.rowLen i :=
  rfl

theorem partitionVectorOfDiagram_succ (lam : YoungDiagram) (h : lam.colLen 0 ≤ N) :
    partitionVectorOfDiagram (N + 1) lam = appendZero (partitionVectorOfDiagram N lam) := by
  apply Nat.PartitionVector.ext
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [partitionVectorOfDiagram_apply, appendZero_last]
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le h
  · rw [partitionVectorOfDiagram_apply, appendZero_castSucc, partitionVectorOfDiagram_apply]
    rfl

/-- A diagram is recovered from its partition vector when all positive rows are retained. -/
theorem youngDiagram_partitionVectorOfDiagram (lam : YoungDiagram) (h : lam.colLen 0 ≤ N) :
    youngDiagram (partitionVectorOfDiagram N lam) = lam := by
  apply YoungDiagram.rowLen_injective
  funext i
  by_cases hi : i < N
  · exact rowLen_youngDiagram (partitionVectorOfDiagram N lam) ⟨i, hi⟩
  · rw [youngDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_gt hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (h.trans (Nat.le_of_not_gt hi))]

/-- The Macdonald polynomial of a diagram in a prescribed number of variables. -/
def diagramMacdonaldP (n : ℕ) (lam : YoungDiagram) :
    MvPolynomial (Fin n) CoefficientField :=
  if lam.colLen 0 ≤ n then macdonaldP (partitionVectorOfDiagram n lam) else 0

/-- The diagram-indexed finite Macdonald polynomials form a compatible family under
zero-last-variable substitution. -/
theorem restrictLast_diagramMacdonaldP (lam : YoungDiagram) :
    restrictLast (diagramMacdonaldP (N + 1) lam) = diagramMacdonaldP N lam := by
  unfold diagramMacdonaldP
  by_cases h : lam.colLen 0 ≤ N
  · rw [ite_eq_left h, ite_eq_left (h.trans (Nat.le_succ N)),
      partitionVectorOfDiagram_succ lam h,
      restrictLast_macdonaldP_of_last_eq_zero _ (appendZero_last _), dropLast_appendZero]
  · rw [ite_eq_right h]
    by_cases hs : lam.colLen 0 ≤ N + 1
    · rw [ite_eq_left hs]
      apply restrictLast_macdonaldP_of_last_ne_zero
      have hc : (N, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge h)
      exact (YoungDiagram.mem_iff_lt_rowLen.mp hc).ne'
    · rw [ite_eq_right hs, map_zero]

/-- The smallest finite alphabet containing all three diagrams. -/
def requiredVariables (lam mu nu : YoungDiagram) : ℕ :=
  max (lam.colLen 0) (max (mu.colLen 0) (nu.colLen 0))

/-- The stable structure coefficient, indexed by Young diagrams. -/
def stableStructureCoeff (lam mu nu : YoungDiagram) : CoefficientField :=
  let n := requiredVariables lam mu nu
  structureCoeff (partitionVectorOfDiagram n lam) (partitionVectorOfDiagram n mu)
    (partitionVectorOfDiagram n nu)

/-- Every finite alphabet containing the three diagrams computes the stable coefficient. -/
theorem structureCoeff_ofDiagram_eq_stable (lam mu nu : YoungDiagram) (n : ℕ)
    (hn : requiredVariables lam mu nu ≤ n) :
    structureCoeff (partitionVectorOfDiagram n lam) (partitionVectorOfDiagram n mu)
      (partitionVectorOfDiagram n nu) = stableStructureCoeff lam mu nu := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hl : lam.colLen 0 ≤ n := (le_max_left _ _).trans hn
    have hm : mu.colLen 0 ≤ n := (le_max_of_le_right (le_max_left _ _)).trans hn
    have ho : nu.colLen 0 ≤ n := (le_max_of_le_right (le_max_right _ _)).trans hn
    rw [partitionVectorOfDiagram_succ lam hl, partitionVectorOfDiagram_succ mu hm,
      partitionVectorOfDiagram_succ nu ho, structureCoeff_appendZero, ih]

end QtSelection.Macdonald
