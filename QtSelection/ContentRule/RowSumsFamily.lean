import QtSelection.ContentRule.RowSumsGraph
import QtSelection.Geometry.RowPolynomial.Shifted
import QtSelection.Geometry.IdealTangent.AffineFamily
import QtSelection.Geometry.IdealTangent.Transport

/-!
# Tools for the degeneration of a disjoint union to a row sum

The affine substitutions `x ↦ a x + b` of the plane, the scaling of the first-order part of the
dual numbers, and the evaluation of dual numbers over the polynomials in a parameter `c`. The row
generators `x ^ μ_i (x - c) ^ ν_i y ^ i` of the union of two monomial ideals at `0` and `c`, and
the parts of a polynomial of a given degree in `x`. A tangent lift of an ideal with a quotient
basis gives a family over the dual numbers. The ideal of such a family, written with two
polynomial components, is compatible with base change, scaling, coordinate changes and disjoint
unions.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial TrivSqZeroExt Geometry Geometry.MonomialTangent Geometry.Replication
  DualPolynomial RowPolynomials

local notation "P" => MvPolynomial (Fin 2) ℂ

section Substitution

/-- The substitution `x ↦ a x + b` of the plane. -/
def xAffine (a b : ℂ) (ha : a ≠ 0) : P ≃ₐ[ℂ] P :=
  AlgEquiv.ofAlgHom (aeval ![C a * X 0 + C b, X 1]) (aeval ![C a⁻¹ * (X 0 - C b), X 1])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.coe_comp, Function.comp_apply, aeval_X, map_mul, map_sub,
          aeval_C, algebraMap_eq, Matrix.cons_val_zero, AlgHom.coe_id, id_eq]
        rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
      · simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.coe_comp, Function.comp_apply, aeval_X, map_mul, map_add,
          aeval_C, algebraMap_eq, Matrix.cons_val_zero, AlgHom.coe_id, id_eq]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
      · simp)

variable {a b : ℂ} {ha : a ≠ 0}

@[simp] theorem xAffine_X_zero : xAffine a b ha (X 0) = C a * X 0 + C b := by
  change aeval _ (X 0) = _
  simp

@[simp] theorem xAffine_X_one : xAffine a b ha (X 1) = X 1 := by
  change aeval _ (X 1) = _
  simp

private theorem xAffine_apply (p : P) : xAffine a b ha p = aeval ![C a * X 0 + C b, X 1] p := rfl

private theorem planeEquiv_C (c : ℂ) :
    RowPolynomials.planeEquiv ℂ (C c) = Polynomial.C (Polynomial.C c) := by
  have h := (RowPolynomials.planeEquiv ℂ).commutes c
  rw [← MvPolynomial.algebraMap_eq, h, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]

/-- The substitution is computed row by row in `x`. -/
theorem planeEquiv_xAffine_coeff (p : P) (k : ℕ) :
    (RowPolynomials.planeEquiv ℂ (xAffine a b ha p)).coeff k =
      ((RowPolynomials.planeEquiv ℂ p).coeff k).comp
        (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  have h : (RowPolynomials.planeEquiv ℂ).toRingHom.comp (xAffine a b ha).toRingHom =
      (Polynomial.mapRingHom (Polynomial.compRingHom
        (Polynomial.C a * Polynomial.X + Polynomial.C b))).comp
          (RowPolynomials.planeEquiv ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : xAffine a b ha (C c) = C c := (xAffine a b ha).commutes c
      simp [hc, planeEquiv_C]
    · intro i
      fin_cases i
      · simp [RowPolynomials.planeEquiv_X_zero, planeEquiv_C]
      · simp [RowPolynomials.planeEquiv_X_one]
  have := congrArg (fun f ↦ (f p).coeff k) h
  simpa using this

end Substitution

section Dual

/-- Multiplication of the first-order part by a nonzero scalar. -/
def dualScale (B : Type*) [CommRing B] [Algebra ℂ B] (t : ℂ) (ht : t ≠ 0) :
    DualNumber B ≃ₐ[ℂ] DualNumber B where
  toFun z := inl z.fst + inr (t • z.snd)
  invFun z := inl z.fst + inr (t⁻¹ • z.snd)
  left_inv z := TrivSqZeroExt.ext (by simp) (by simp [smul_smul, inv_mul_cancel₀ ht])
  right_inv z := TrivSqZeroExt.ext (by simp) (by simp [smul_smul, mul_inv_cancel₀ ht])
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by
    simp [smul_add, mul_comm])
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp [smul_add])
  commutes' c := TrivSqZeroExt.ext (by simp [algebraMap_eq_inl'])
    (by simp [algebraMap_eq_inl'])

@[simp] theorem dualScale_fst {B : Type*} [CommRing B] [Algebra ℂ B] {t : ℂ} {ht : t ≠ 0}
    (z : DualNumber B) : (dualScale B t ht z).fst = z.fst := by
  simp [dualScale]

@[simp] theorem dualScale_snd {B : Type*} [CommRing B] [Algebra ℂ B] {t : ℂ} {ht : t ≠ 0}
    (z : DualNumber B) : (dualScale B t ht z).snd = t • z.snd := by
  simp [dualScale]

/-- Evaluation of the coefficients of the dual numbers over the polynomials in `c`. -/
def dualEval (c₀ : ℂ) : DualNumber (Polynomial ℂ) →ₐ[ℂ] DualNumber ℂ where
  toRingHom := mapDualRingHom (Polynomial.evalRingHom c₀)
  commutes' a := by
    apply TrivSqZeroExt.ext <;> simp [algebraMap_eq_inl', components]

private theorem split_map_dualScale (t : ℂ) (ht : t ≠ 0) (p : MvPolynomial (Fin 2) (DualNumber ℂ)) :
    splitDualCoefficients (MvPolynomial.map (dualScale ℂ t ht).toRingHom p) =
      dualScale P t ht (splitDualCoefficients p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, splitDualCoefficients_C, splitDualCoefficients_C]
    apply TrivSqZeroExt.ext <;> simp [smul_eq_C_mul]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp, splitDualCoefficients_X]
    congr 1
    apply TrivSqZeroExt.ext <;> simp

private theorem split_map_mapDual {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin 2) (DualNumber R)) :
    splitDualCoefficients (MvPolynomial.map (mapDualRingHom f) p) =
      mapDualRingHom (MvPolynomial.map f) (splitDualCoefficients p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, splitDualCoefficients_C, splitDualCoefficients_C]
    apply TrivSqZeroExt.ext <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp, splitDualCoefficients_X]
    congr 1
    apply TrivSqZeroExt.ext <;> simp

@[simp] theorem dualNumberCongr_fst {B C : Type*} [CommRing B] [CommRing C] (e : B ≃+* C)
    (v : DualNumber B) : (dualNumberCongr e v).fst = e v.fst := rfl

@[simp] theorem dualNumberCongr_snd {B C : Type*} [CommRing B] [CommRing C] (e : B ≃+* C)
    (v : DualNumber B) : (dualNumberCongr e v).snd = e v.snd := rfl

private theorem split_extend (e : P ≃ₐ[ℂ] P) (p : MvPolynomial (Fin 2) (DualNumber ℂ)) :
    splitDualCoefficients (PolynomialCoordinateChange.extend (algebraMap ℂ (DualNumber ℂ)) e p) =
      dualNumberCongr e.toRingEquiv (splitDualCoefficients p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc := (PolynomialCoordinateChange.extend (algebraMap ℂ (DualNumber ℂ)) e).commutes c
    rw [MvPolynomial.algebraMap_eq] at hc
    rw [hc, splitDualCoefficients_C]
    have h (a : ℂ) : e.toRingEquiv (C a) = C a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact e.commutes a
    apply TrivSqZeroExt.ext <;> simp [h]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, PolynomialCoordinateChange.extend_X, splitDualCoefficients_X]
    congr 1
    rw [show algebraMap ℂ (DualNumber ℂ) = inlHom ℂ ℂ from rfl, splitDualCoefficients_map_inl]
    apply TrivSqZeroExt.ext <;> simp

end Dual

section Rows

/-- A polynomial lies in the plane ideal of row polynomials if each row polynomial divides
the corresponding coefficient in `y`. -/
theorem mem_planeIdeal_iff {R : Type*} [CommRing R] {h : ℕ} (D : RowPolynomials R h)
    (p : MvPolynomial (Fin 2) R) :
    p ∈ D.planeIdeal ↔ ∀ k, D.polynomial k ∣ (planeEquiv R p).coeff k := by
  rw [RowPolynomials.planeIdeal, Ideal.mem_comap, mem_ideal_iff]
  rfl

private theorem dvd_of_dvd_comp {f g : Polynomial ℂ} {a b : ℂ} (ha : a ≠ 0) (m : ℕ)
    (h : g ∣ f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b))
    (hg : g = Polynomial.X ^ m) :
    (Polynomial.X - Polynomial.C b) ^ m ∣ f := by
  set q := Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b) with hqdef
  have hq : (Polynomial.C a * Polynomial.X + Polynomial.C b).comp q = Polynomial.X := by
    rw [hqdef, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.C_comp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1,
      one_mul, sub_add_cancel]
  have h' : g.comp q ∣ f := by
    have := map_dvd (Polynomial.compRingHom q) h
    rwa [Polynomial.coe_compRingHom_apply, Polynomial.coe_compRingHom_apply,
      Polynomial.comp_assoc, hq, Polynomial.comp_X] at this
  rw [hg, Polynomial.X_pow_comp, hqdef, mul_pow, ← Polynomial.C_pow] at h'
  exact (Polynomial.C_mul_dvd (pow_ne_zero m (inv_ne_zero ha))).mp h'

/-- A polynomial whose substitutions `x ↦ c₀ x` and `x ↦ c₀ (x + 1)` lie in the ideals of `μ`
and `ν` lies in the ideal of the rows `x ^ μ_i (x - c₀) ^ ν_i`. -/
theorem mem_productAtCentres {μ ν : YoungDiagram} {c₀ : ℂ} (hc : c₀ ≠ 0) {p : P}
    (hμ : xAffine c₀ 0 hc p ∈ diagramIdeal ℂ μ) (hν : xAffine c₀ c₀ hc p ∈ diagramIdeal ℂ ν) :
    p ∈ (productAtCentres ℂ 0 c₀ μ ν).planeIdeal := by
  rw [← planeIdeal_atCentre_zero, mem_planeIdeal_iff] at hμ hν
  rw [mem_planeIdeal_iff]
  intro k
  have h1 := dvd_of_dvd_comp hc (μ.rowLen k) ((planeEquiv_xAffine_coeff p k) ▸ hμ k) (by simp)
  have h2 := dvd_of_dvd_comp hc (ν.rowLen k) ((planeEquiv_xAffine_coeff p k) ▸ hν k) (by simp)
  have hcop : IsCoprime (Polynomial.X - Polynomial.C (0 : ℂ)) (Polynomial.X - Polynomial.C c₀) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by simpa using hc)
  exact hcop.pow.mul_dvd h1 h2

/-- A polynomial over the polynomials in `c` lies in a row ideal if all its evaluations at
`c₀ ≠ 0` lie in the evaluated row ideal. -/
theorem mem_planeIdeal_of_eval {h : ℕ} (D : RowPolynomials (Polynomial ℂ) h)
    (q : MvPolynomial (Fin 2) (Polynomial ℂ))
    (hq : ∀ c₀ : ℂ, c₀ ≠ 0 → MvPolynomial.map (Polynomial.evalRingHom c₀) q ∈
      (D.map (Polynomial.evalRingHom c₀)).planeIdeal) :
    q ∈ D.planeIdeal := by
  rw [mem_planeIdeal_iff]
  intro k
  set f := (planeEquiv (Polynomial ℂ) q).coeff k
  have hg := D.monic k
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg]
  have hr (c₀ : ℂ) (hc : c₀ ≠ 0) : (f %ₘ D.polynomial k).map (Polynomial.evalRingHom c₀) = 0 := by
    have h1 := (mem_planeIdeal_iff _ _).mp (hq c₀ hc) k
    rw [planeEquiv_map, Polynomial.coeff_map] at h1
    rw [Polynomial.map_modByMonic _ hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr h1
  refine Polynomial.ext fun n ↦ ?_
  rw [Polynomial.coeff_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono (fun c₀ hc ↦ ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl
  have := congrArg (fun r ↦ r.coeff n) (hr c₀ hc)
  simpa [Polynomial.coeff_map] using this

end Rows

section Family

private def familyOfBasis {R : Type*} [CommRing R] {n : ℕ} (J : Ideal (MvPolynomial (Fin 2) R))
    (b : Module.Basis (Fin n) R (MvPolynomial (Fin 2) R ⧸ J)) : AffineFamily (Fin 2) R n := by
  refine ⟨J, Module.Finite.of_basis b, Module.Projective.of_basis b, ?_⟩
  intro p
  let _ := Module.Free.of_basis b
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_eq_card_basis b,
    Fintype.card_fin]
  rfl

/-- A family over the dual numbers given by a tangent lift of an ideal with a quotient basis. -/
def liftFamily {R : Type*} [CommRing R] {I : Ideal (MvPolynomial (Fin 2) R)} {ι : Type*}
    [Fintype ι] (e : Module.Basis ι R (MvPolynomial (Fin 2) R ⧸ I))
    (v : ι → MvPolynomial (Fin 2) R) (hv : ∀ i, Ideal.Quotient.mk I (v i) = e i)
    (L : Ideal (DualNumber (MvPolynomial (Fin 2) R))) (hL : IsTangentLift I L) {n : ℕ}
    (hn : Fintype.card ι = n) : AffineFamily (Fin 2) (DualNumber R) n :=
  let f := (polynomialDualAlgEquiv (σ := Fin 2) (R := R)).symm
  let q := Ideal.quotientEquivAlg L (L.map f.toRingHom) f rfl
  familyOfBasis (L.map f.toRingHom) (((liftQuotientBasis L e v hv hL).map q.toLinearEquiv).reindex
    (Fintype.equivFinOfCardEq hn))

/-- The family of a tangent lift has this lift as its split ideal. -/
theorem liftFamily_split {R : Type*} [CommRing R] {I : Ideal (MvPolynomial (Fin 2) R)}
    {ι : Type*} [Fintype ι] (e : Module.Basis ι R (MvPolynomial (Fin 2) R ⧸ I))
    (v : ι → MvPolynomial (Fin 2) R) (hv : ∀ i, Ideal.Quotient.mk I (v i) = e i)
    (L : Ideal (DualNumber (MvPolynomial (Fin 2) R))) (hL : IsTangentLift I L) {n : ℕ}
    (hn : Fintype.card ι = n) :
    (liftFamily e v hv L hL hn).ideal.map splitDualCoefficients = L :=
  Ideal.map_of_equiv (polynomialDualAlgEquiv (σ := Fin 2) (R := R)).symm.toRingEquiv

end Family

section Affine

variable {a b : ℂ} {ha : a ≠ 0}

@[simp] private theorem xAffine_C (c : ℂ) : xAffine a b ha (C c) = C c :=
  (xAffine a b ha).commutes c

/-- The composition of two affine substitutions of `x`. -/
theorem xAffine_xAffine {a' b' : ℂ} (ha' : a' ≠ 0) (p : P) :
    xAffine a b ha (xAffine a' b' ha' p) =
      xAffine (a' * a) (a' * b + b') (mul_ne_zero ha' ha) p := by
  have h : (xAffine a b ha).toAlgHom.comp (xAffine a' b' ha').toAlgHom =
      (xAffine (a' * a) (a' * b + b') (mul_ne_zero ha' ha)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, Fin.zero_eta,
        xAffine_X_zero, map_add, map_mul, xAffine_C]
      ring
    · simp
  exact congrArg (fun f ↦ f p) h

private theorem xAffine_one_zero (p : P) : xAffine 1 0 one_ne_zero p = p := by
  have h : (xAffine 1 0 one_ne_zero).toAlgHom = AlgHom.id ℂ P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact congrArg (fun f ↦ f p) h

private theorem xAffine_symm_zero (p : P) :
    (xAffine a 0 ha).symm p = xAffine a⁻¹ 0 (inv_ne_zero ha) p := by
  rw [AlgEquiv.symm_apply_eq, xAffine_xAffine]
  simp only [inv_mul_cancel₀ ha, mul_zero, add_zero]
  exact (xAffine_one_zero p).symm

private theorem monomial_fin_two (d : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial d c = C c * X 0 ^ d 0 * X 1 ^ d 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, mul_assoc]

private theorem coeff_xAffine_zero (p : P) (d : Fin 2 →₀ ℕ) :
    (xAffine a 0 ha p).coeff d = a ^ d 0 * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have h : xAffine a 0 ha (monomial u c) = monomial u (c * a ^ u 0) := by
      rw [monomial_fin_two, monomial_fin_two, map_mul, map_mul, map_pow, map_pow, xAffine_C,
        xAffine_X_zero, xAffine_X_one, C_0, add_zero, mul_pow, C_mul, C_pow]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hu
    · rw [hu]; ring
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]

end Affine

section Generators

variable {R : Type*} [CommRing R]

/-- The row generators `x ^ μ_i (x - c) ^ ν_i y ^ i` of two diagrams at the centres `0`
and `c`. -/
def unionRowGen (c : R) (μ ν : YoungDiagram) (i : ℕ) : MvPolynomial (Fin 2) R :=
  X 0 ^ μ.rowLen i * (X 0 - C c) ^ ν.rowLen i * X 1 ^ i

private theorem planeEquiv_C' (r : R) : planeEquiv R (C r) = Polynomial.C (Polynomial.C r) := by
  have h := (planeEquiv R).commutes r
  rw [← MvPolynomial.algebraMap_eq, h, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]

private theorem planeEquiv_unionRowGen (c : R) (μ ν : YoungDiagram) (i : ℕ) :
    planeEquiv R (unionRowGen c μ ν i) = (productAtCentres R 0 c μ ν).generator i := by
  rw [unionRowGen, generator, productAtCentres_polynomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp [planeEquiv_X_zero, planeEquiv_X_one, planeEquiv_C']

/-- The ideal of the union of two monomial points at `0` and `c` is generated by the row
generators of the union. -/
theorem planeIdeal_productAtCentres (c : R) (μ ν : YoungDiagram) :
    (productAtCentres R 0 c μ ν).planeIdeal = Ideal.span (Set.range (unionRowGen c μ ν)) := by
  have hR : (productAtCentres R 0 c μ ν).planeIdeal =
      (productAtCentres R 0 c μ ν).ideal.map (planeEquiv R).symm.toRingHom :=
    (Ideal.map_symm (planeEquiv R).toRingEquiv).symm
  rw [hR, ideal_eq_span, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun i ↦ ?_))
  rw [Function.comp_apply, ← planeEquiv_unionRowGen]
  exact (planeEquiv R).symm_apply_apply _

/-- The row generators of the union commute with a change of the coefficients. -/
theorem map_unionRowGen {S : Type*} [CommRing S] (f : R →+* S) (c : R) (μ ν : YoungDiagram)
    (i : ℕ) : MvPolynomial.map f (unionRowGen c μ ν i) = unionRowGen (f c) μ ν i := by
  simp [unionRowGen]

theorem unionRowGen_zero (μ ν : YoungDiagram) (i : ℕ) :
    unionRowGen (0 : R) μ ν i = X 0 ^ (μ.rowLen i + ν.rowLen i) * X 1 ^ i := by
  rw [unionRowGen, C_0, sub_zero, pow_add]

/-- The row generators of the union at `c₀ ≠ 0` are scaled substitutions of those at `1`. -/
theorem unionRowGen_eq_scale {c₀ : ℂ} (hc : c₀ ≠ 0) (μ ν : YoungDiagram) (i : ℕ) :
    unionRowGen c₀ μ ν i =
      C (c₀ ^ (μ.rowLen i + ν.rowLen i)) * (xAffine c₀ 0 hc).symm (unionRowGen 1 μ ν i) := by
  have h1 : C c₀ * (C c₀⁻¹ * X 0 : P) = X 0 := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  have h2 : C c₀ * (C c₀⁻¹ * X 0 - C 1 : P) = X 0 - C c₀ := by
    rw [mul_sub, h1, ← C_mul, mul_one]
  simp only [unionRowGen, xAffine_symm_zero, map_mul, map_pow, map_sub, xAffine_C,
    xAffine_X_zero, xAffine_X_one, C_0, add_zero, pow_add]
  symm
  calc _ = (C c₀ * (C c₀⁻¹ * X 0 : P)) ^ μ.rowLen i * (C c₀ * (C c₀⁻¹ * X 0 - C 1 : P)) ^
        ν.rowLen i * X 1 ^ i := by
        rw [mul_pow (C c₀) _ (ν.rowLen i), mul_pow (C c₀) _ (μ.rowLen i)]; ring
    _ = _ := by rw [h1, h2]

theorem xAffine_unionRowGen_one (μ ν : YoungDiagram) (i : ℕ) :
    xAffine 1 1 one_ne_zero (unionRowGen 1 μ ν i) =
      (X 0 + 1) ^ μ.rowLen i * X 0 ^ ν.rowLen i * X 1 ^ i := by
  simp [unionRowGen]

end Generators

section Homogenization

/-- The homogenization `∑ a_d c ^ (e - d₀) x ^ d₀ y ^ d₁` of `∑ a_d x ^ d₀ y ^ d₁`. -/
def homog (e : ℤ) (p : P) : MvPolynomial (Fin 2) (Polynomial ℂ) :=
  ∑ d ∈ p.support, monomial d (Polynomial.C (p.coeff d) * Polynomial.X ^ (e - d 0).toNat)

private theorem coeff_homog (e : ℤ) (p : P) (d : Fin 2 →₀ ℕ) :
    (homog e p).coeff d = Polynomial.C (p.coeff d) * Polynomial.X ^ (e - d 0).toNat := by
  rw [homog, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [notMem_support_iff.mp hd, map_zero, zero_mul]

/-- The part of a polynomial of `x`-degree `b`. -/
def topPart (b : ℤ) (p : P) : P :=
  ∑ d ∈ p.support with (d 0 : ℤ) = b, monomial d (p.coeff d)

/-- The coefficients of the top part. -/
theorem coeff_topPart (b : ℤ) (p : P) (d : Fin 2 →₀ ℕ) :
    (topPart b p).coeff d = if (d 0 : ℤ) = b then p.coeff d else 0 := by
  rw [topPart, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter]
  by_cases hd : d ∈ p.support
  · simp [hd]
  · simp [hd, notMem_support_iff.mp hd]

variable {e : ℤ} {p : P}

/-- The fibre at `0` of the homogenization of a polynomial is its top part. -/
theorem map_homog_zero (hp : ∀ d ∈ p.support, (d 0 : ℤ) ≤ e) :
    MvPolynomial.map (Polynomial.evalRingHom 0) (homog e p) = topPart e p := by
  ext d
  rw [coeff_map, coeff_homog, coeff_topPart, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hd : d ∈ p.support
  · have := hp d hd
    by_cases hde : (d 0 : ℤ) = e
    · simp only [hde, ↓reduceIte, sub_self, Int.toNat_zero, pow_zero, mul_one]
    · simp only [hde, ↓reduceIte]
      rw [zero_pow (by omega), mul_zero]
  · simp [notMem_support_iff.mp hd]

/-- The fibre at `c₀ ≠ 0` of the homogenization of a polynomial is a scaled substitution. -/
theorem map_homog {c₀ : ℂ} (hc : c₀ ≠ 0) (hp : ∀ d ∈ p.support, (d 0 : ℤ) ≤ e) :
    MvPolynomial.map (Polynomial.evalRingHom c₀) (homog e p) =
      C (c₀ ^ e) * (xAffine c₀ 0 hc).symm p := by
  ext d
  rw [coeff_map, coeff_homog, coeff_C_mul, xAffine_symm_zero, coeff_xAffine_zero,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  by_cases hd : d ∈ p.support
  · have h := hp d hd
    rw [← zpow_natCast c₀, Int.toNat_of_nonneg (by omega), zpow_sub₀ hc, zpow_natCast,
      inv_pow, div_eq_mul_inv]
    ring
  · simp [notMem_support_iff.mp hd]

end Homogenization

section Split

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The ideal of a family over dual numbers, split into its two polynomial components. -/
def splitIdeal (F : AffineFamily (Fin 2) (DualNumber R) n) :
    Ideal (DualNumber (MvPolynomial (Fin 2) R)) :=
  F.ideal.map splitDualCoefficients

/-- Families over dual numbers are compared through their split ideals. -/
theorem ideal_le_of_splitIdeal_le {F : AffineFamily (Fin 2) (DualNumber R) n}
    {G : AffineFamily (Fin 2) (DualNumber R) m} (h : splitIdeal F ≤ splitIdeal G) :
    F.ideal ≤ G.ideal := by
  have hb : Function.Bijective (splitDualCoefficients (σ := Fin 2) (K := R)) :=
    ⟨splitDualCoefficients_injective, splitDualCoefficients_surjective⟩
  unfold splitIdeal at h
  rwa [Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective _ hb] at h

/-- A family over dual numbers is determined by its split ideal. -/
theorem ideal_eq_of_splitIdeal_eq {F : AffineFamily (Fin 2) (DualNumber R) n}
    {G : AffineFamily (Fin 2) (DualNumber R) m} (h : splitIdeal F = splitIdeal G) :
    F.ideal = G.ideal :=
  le_antisymm (ideal_le_of_splitIdeal_le h.le) (ideal_le_of_splitIdeal_le h.ge)

/-- The split ideal does not change under a cast of the length. -/
theorem splitIdeal_cast {a b : ℕ} (e : a = b) (F : AffineFamily (Fin 2) (DualNumber R) a) :
    splitIdeal (e ▸ F) = splitIdeal F := by
  rw [splitIdeal, splitIdeal, AffineFamily.cast_ideal]

/-- Split ideals commute with a change of the base. -/
theorem splitIdeal_baseChange {S : Type*} [CommRing S] (f : R →+* S)
    (F : AffineFamily (Fin 2) (DualNumber R) n) :
    splitIdeal (F.baseChange (mapDualRingHom f)) =
      (splitIdeal F).map (mapDualRingHom (MvPolynomial.map f)) := by
  rw [splitIdeal, splitIdeal, AffineFamily.baseChange_ideal, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext (split_map_mapDual f)

/-- Split ideals commute with the scaling of the first-order part. -/
theorem splitIdeal_dualScale (t : ℂ) (ht : t ≠ 0) (F : AffineFamily (Fin 2) (DualNumber ℂ) n) :
    splitIdeal (F.baseChange (dualScale ℂ t ht).toAlgHom.toRingHom) =
      (splitIdeal F).map (dualScale P t ht).toRingHom := by
  rw [splitIdeal, splitIdeal, AffineFamily.baseChange_ideal, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext (split_map_dualScale t ht)

/-- Split ideals commute with coordinate changes of the plane. -/
theorem splitIdeal_coordinateChange (e : P ≃ₐ[ℂ] P) (F : AffineFamily (Fin 2) (DualNumber ℂ) n) :
    splitIdeal (F.coordinateChange
        (PolynomialCoordinateChange.extend (algebraMap ℂ (DualNumber ℂ)) e)) =
      (splitIdeal F).map (dualNumberCongr e.toRingEquiv).toRingHom := by
  rw [splitIdeal, splitIdeal, AffineFamily.coordinateChange_ideal, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext (split_extend e)

/-- The split ideal of a disjoint union is the intersection of the split ideals. -/
theorem splitIdeal_disjointUnion (F : AffineFamily (Fin 2) (DualNumber R) n)
    (G : AffineFamily (Fin 2) (DualNumber R) m) (h : IsCoprime F.ideal G.ideal) :
    splitIdeal (F.disjointUnion G h) = splitIdeal F ⊓ splitIdeal G := by
  have hb : Function.Bijective (splitDualCoefficients (σ := Fin 2) (K := R)) :=
    ⟨splitDualCoefficients_injective, splitDualCoefficients_surjective⟩
  rw [splitIdeal, splitIdeal, splitIdeal, AffineFamily.disjointUnion_ideal]
  refine le_antisymm (Ideal.map_inf_le _) fun x hx ↦ ?_
  obtain ⟨p, rfl⟩ := splitDualCoefficients_surjective x
  have hF : p ∈ F.ideal := by
    rw [← Ideal.comap_map_of_bijective _ hb (I := F.ideal)]
    exact hx.1
  have hG : p ∈ G.ideal := by
    rw [← Ideal.comap_map_of_bijective _ hb (I := G.ideal)]
    exact hx.2
  exact Ideal.mem_map_of_mem _ ⟨hF, hG⟩

/-- The split ideal of the family of a tangent vector is the ideal of the tangent vector. -/
theorem splitIdeal_tangentAffineFamily (μ : YoungDiagram)
    (φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ) :
    splitIdeal (tangentAffineFamily ℂ μ φ) = idealOfHom (diagramIdeal ℂ μ) φ :=
  tangentAffineFamily_splitIdeal ℂ μ φ

/-- Two ideals of dual numbers are coprime if they contain elements with coprime reductions. -/
theorem isCoprime_of_fst {B : Type*} [CommRing B] {I J : Ideal (DualNumber B)} {a b : DualNumber B}
    (ha : a ∈ I) (hb : b ∈ J) (h : IsCoprime a.fst b.fst) : IsCoprime I J := by
  obtain ⟨u, v, huv⟩ := h
  rw [Ideal.isCoprime_iff_sup_eq]
  refine Ideal.eq_top_of_isUnit_mem _
    (Submodule.add_mem_sup (I.mul_mem_left (inl u) ha) (J.mul_mem_left (inl v) hb)) ?_
  rw [isUnit_iff_isUnit_fst]
  simp [huv]

end Split

end QtSelection.ContentRule
