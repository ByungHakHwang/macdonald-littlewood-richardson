import QtSelection.ContentRule.RowSumsInclusion
import QtSelection.ContentRule.RowSumsCoordinates
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The tangent spaces of a row sum in each degree in `y`

Gluing the first-order parts of the row generators of two tangent families at `0` and `1` by the
Chinese remainder theorem gives an injective linear map from pairs of tangent families to the
coordinates of the row sum. It preserves the degree in `y`, and the top part in `x` of the image of
a pair of tangent vectors is a tangent vector of the row sum. Hence in each degree in `y` the
tangent space of the row sum has the sum of the dimensions of those of the summands.
-/

noncomputable section

namespace QtSelection.ContentRule

open Module MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication RowPolynomials
  QtSelection.DualPolynomial Finset

local notation "P" => MvPolynomial (Fin 2) ℂ

section Lift

variable (μ : YoungDiagram)

/-- The standard representative of a class of the diagram quotient. -/
private def stdLift : (P ⧸ diagramIdeal ℂ μ) →ₗ[ℂ] P where
  toFun z := ∑ c : StandardCell μ, monomial (cellExponent c.1) (quotientCoefficients ℂ μ z c)
  map_add' z z' := by simp [Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, smul_monomial]

private theorem mk_stdLift (z : P ⧸ diagramIdeal ℂ μ) : Ideal.Quotient.mk _ (stdLift μ z) = z := by
  apply (quotientCoefficients ℂ μ).injective
  funext c
  rw [quotientCoefficients_mk]
  change (∑ c' : StandardCell μ, monomial (cellExponent c'.1)
    (quotientCoefficients ℂ μ z c')).coeff _ = _
  rw [MvPolynomial.coeff_sum, Fintype.sum_eq_single c fun c' hc' ↦ by
    rw [coeff_monomial, ite_eq_right fun h ↦ absurd (Subtype.ext (cellExponent_injective h)) hc']]
  rw [coeff_monomial]
  simp

private theorem rowPoly_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → Polynomial ℂ) :
    rowPoly k (∑ a ∈ s, f a) = ∑ a ∈ s, rowPoly k (f a) := by
  simp [rowPoly, map_sum, Finset.sum_mul]

private theorem X_pow_mul_rowPoly (t k : ℕ) (f : Polynomial ℂ) :
    X 1 ^ t * rowPoly k f = rowPoly (k + t) f := by
  simp only [rowPoly, pow_add]
  ring

/-- The rows of a value at an arbitrary row, from the value at a generator row. -/
private def unionLift (f : Polynomial ℂ) (φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ)
    (i : ℕ) : P :=
  Polynomial.aeval (X 0) f * (X 1 ^ (i - min i (μ.colLen 0)) *
    stdLift μ (φ ⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ (min i (μ.colLen 0))⟩))

private theorem mk_unionLift (f : Polynomial ℂ) (φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ)
    (i : ℕ) : Ideal.Quotient.mk _ (unionLift μ f φ i) =
      (Polynomial.aeval (X 0) f : P) • φ ⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ i⟩ := by
  have hm : (⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ i⟩ : diagramIdeal ℂ μ) =
      (X 1 ^ (i - min i (μ.colLen 0)) : P) •
        ⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ (min i (μ.colLen 0))⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul]
    simp only
    rcases le_total i (μ.colLen 0) with h | h
    · rw [min_eq_left h, Nat.sub_self, pow_zero, one_mul]
    · rw [min_eq_right h, YoungDiagram.rowLen_eq_zero_of_colLen_le h,
        YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl, ← mul_assoc, mul_comm (X 1 ^ _),
        mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [hm, map_smul, unionLift, ← smul_mk, ← smul_mk, mk_stdLift]

private theorem coeff_planeEquiv_stdLift (z : P ⧸ diagramIdeal ℂ μ) (t k : ℕ) :
    (planeEquiv ℂ (X 1 ^ t * stdLift μ z)).coeff k = ∑ c : StandardCell μ,
      if c.1.1 + t = k then Polynomial.C (quotientCoefficients ℂ μ z c) * Polynomial.X ^ c.1.2
      else 0 := by
  change (planeEquiv ℂ (X 1 ^ t * ∑ c : StandardCell μ, monomial (cellExponent c.1)
    (quotientCoefficients ℂ μ z c))).coeff k = _
  simp only [Finset.mul_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show c.1 = (c.1.1, c.1.2) from rfl, monomial_cellExponent, X_pow_mul_rowPoly,
    planeEquiv_rowPoly, Polynomial.coeff_monomial]

private theorem coeff_planeEquiv_unionLift (f : Polynomial ℂ)
    (φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ) (i k : ℕ) :
    (planeEquiv ℂ (unionLift μ f φ i)).coeff k = f * ∑ c : StandardCell μ,
      if c.1.1 + (i - min i (μ.colLen 0)) = k then Polynomial.C (quotientCoefficients ℂ μ
        (φ ⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ (min i (μ.colLen 0))⟩) c) *
          Polynomial.X ^ c.1.2 else 0 := by
  rw [unionLift, map_mul, planeEquiv_aeval, Polynomial.coeff_C_mul, coeff_planeEquiv_stdLift]

end Lift

section Remainders

private theorem mem_diagramIdeal_iff_rows (μ : YoungDiagram) (p : P) :
    p ∈ diagramIdeal ℂ μ ↔ ∀ k, Polynomial.X ^ μ.rowLen k ∣ (planeEquiv ℂ p).coeff k := by
  rw [← planeIdeal_atCentre_zero, mem_planeIdeal_iff]
  simp

private theorem dvd_sub_crt {M p₁ p₂ : ℕ} {Q : Polynomial ℂ}
    (hQ1 : Polynomial.X ^ M ∣ Q - 1) (hQ0 : (Polynomial.X - Polynomial.C 1) ^ M ∣ Q)
    (h₁ : p₁ ≤ M) (h₂ : p₂ ≤ M) (a b : Polynomial ℂ) :
    Polynomial.X ^ p₁ ∣ a - (Q * a + (1 - Q) * b) %ₘ
        (Polynomial.X ^ p₁ * (Polynomial.X - Polynomial.C 1) ^ p₂) ∧
      (Polynomial.X - Polynomial.C 1) ^ p₂ ∣ b - (Q * a + (1 - Q) * b) %ₘ
        (Polynomial.X ^ p₁ * (Polynomial.X - Polynomial.C 1) ^ p₂) := by
  set D := Polynomial.X ^ p₁ * (Polynomial.X - Polynomial.C (1 : ℂ)) ^ p₂
  have h := Polynomial.modByMonic_add_div (Q * a + (1 - Q) * b) D
  have hg : (Q * a + (1 - Q) * b) %ₘ D = Q * a + (1 - Q) * b - D * ((Q * a + (1 - Q) * b) /ₘ D) :=
    eq_sub_of_add_eq h
  rw [hg]
  constructor
  · have e : a - (Q * a + (1 - Q) * b - D * ((Q * a + (1 - Q) * b) /ₘ D)) =
        (Q - 1) * (b - a) + D * ((Q * a + (1 - Q) * b) /ₘ D) := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right ((pow_dvd_pow _ h₁).trans hQ1) _)
      (Dvd.dvd.mul_right (dvd_mul_right _ _) _)
  · have e : b - (Q * a + (1 - Q) * b - D * ((Q * a + (1 - Q) * b) /ₘ D)) =
        Q * (b - a) + D * ((Q * a + (1 - Q) * b) /ₘ D) := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right ((pow_dvd_pow _ h₂).trans hQ0) _)
      (Dvd.dvd.mul_right (dvd_mul_left _ _) _)

private theorem coeff_modByMonic_eq_zero {p₁ p₂ m : ℕ} (f : Polynomial ℂ) (hm : p₁ + p₂ ≤ m) :
    (f %ₘ (Polynomial.X ^ p₁ * (Polynomial.X - Polynomial.C 1) ^ p₂)).coeff m = 0 := by
  have hmon : (Polynomial.X ^ p₁ * (Polynomial.X - Polynomial.C (1 : ℂ)) ^ p₂).Monic :=
    (Polynomial.monic_X_pow p₁).mul ((Polynomial.monic_X_sub_C 1).pow p₂)
  have hdeg := natDegree_unionPoly_le 1 1 p₁ p₂
  rw [map_one, one_mul] at hdeg
  refine Polynomial.coeff_eq_zero_of_degree_lt
    ((Polynomial.degree_modByMonic_lt f hmon).trans_le ?_)
  rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
  exact_mod_cast hdeg.trans hm

private theorem eq_zero_of_aeval_smul_eq_zero {μ : YoungDiagram} {s : ℂ} (hs : s ≠ 0) (e : ℕ)
    {z : P ⧸ diagramIdeal ℂ μ}
    (h : (Polynomial.aeval (X 0) ((Polynomial.X - Polynomial.C s) ^ e) : P) • z = 0) : z = 0 := by
  obtain ⟨q, t, ht⟩ := exists_inv_mod (μ.rowLen 0) e hs
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [smul_mk, Ideal.Quotient.eq_zero_iff_mem] at h
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hx : (X 0 ^ μ.rowLen 0 : P) ∈ diagramIdeal ℂ μ := by
    simpa using X_pow_mul_X_pow_mem_diagramIdeal μ 0
  have e2 : w = Polynomial.aeval (X 0) q * (Polynomial.aeval (X 0)
      ((Polynomial.X - Polynomial.C s) ^ e) * w) - X 0 ^ μ.rowLen 0 *
        (Polynomial.aeval (X 0) t * w) := by
    have := congrArg (fun f ↦ (Polynomial.aeval (X 0) f : P) * w) ht
    simp only [map_sub, map_mul, map_one, Polynomial.aeval_X_pow] at this
    linear_combination -this
  rw [e2]
  exact sub_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hx)

private theorem components_mul_left (p a b : P) :
    components (p * a) (p * b) = TrivSqZeroExt.inl p * components a b := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [TrivSqZeroExt.fst_mul]
  · simp [TrivSqZeroExt.snd_mul]

variable {μ ν : YoungDiagram} {φμ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ}
  {φν : diagramIdeal ℂ ν →ₗ[P] P ⧸ diagramIdeal ℂ ν}

/-- Union data given up to a row beyond both diagrams. -/
private theorem UnionData.of_le {N : ℤ} {G : ℕ → P} (H : ℕ) (hμ : μ.rowLen H = 0)
    (hν : ν.rowLen H = 0)
    (hl : ∀ i ≤ H, components (unionRowGen 1 μ ν i) (G i) ∈ idealOfHom (diagramIdeal ℂ μ) φμ)
    (hr : ∀ i ≤ H, components (xAffine 1 1 one_ne_zero (unionRowGen 1 μ ν i))
      (xAffine 1 1 one_ne_zero (G i)) ∈ idealOfHom (diagramIdeal ℂ ν) φν)
    (hd : ∀ i ≤ H, ∀ d ∈ (G i).support, (d 0 : ℤ) ≤ μ.rowLen i + ν.rowLen i + N) :
    UnionData (φμ := φμ) (φν := φν) N (fun i ↦ if i ≤ H then G i else X 1 ^ (i - H) * G H) := by
  have hz (i : ℕ) (hi : ¬ i ≤ H) : μ.rowLen i = 0 ∧ ν.rowLen i = 0 := by
    have := μ.rowLen_anti H i (by omega)
    have := ν.rowLen_anti H i (by omega)
    omega
  have hrow (i : ℕ) (hi : ¬ i ≤ H) :
      unionRowGen (1 : ℂ) μ ν i = X 1 ^ (i - H) * unionRowGen (1 : ℂ) μ ν H := by
    rw [unionRowGen, unionRowGen, (hz i hi).1, (hz i hi).2, hμ, hν]
    simp only [pow_zero, one_mul]
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i ≤ H
    · simpa only [hi, ↓reduceIte] using hl i hi
    · simp only [hi, ↓reduceIte]
      rw [hrow i hi, components_mul_left]
      exact Ideal.mul_mem_left _ _ (hl H le_rfl)
  · by_cases hi : i ≤ H
    · simpa only [hi, ↓reduceIte] using hr i hi
    · simp only [hi, ↓reduceIte]
      rw [hrow i hi, map_mul, map_mul, map_pow, xAffine_X_one, components_mul_left]
      exact Ideal.mul_mem_left _ _ (hr H le_rfl)
  · by_cases hi : i ≤ H
    · simpa only [hi, ↓reduceIte] using hd i hi
    · simp only [hi, ↓reduceIte]
      intro d hd'
      classical
      have hs := MvPolynomial.support_mul (X 1 ^ (i - H)) (G H) hd'
      rw [MvPolynomial.support_X_pow, Finset.singleton_add, Finset.mem_vadd_finset] at hs
      obtain ⟨d', hd'', rfl⟩ := hs
      have := hd H le_rfl d' hd''
      rw [hμ, hν] at this
      rw [(hz i hi).1, (hz i hi).2]
      simpa using this

end Remainders

private theorem exists_crt (M : ℕ) : ∃ Q : Polynomial ℂ,
    Polynomial.X ^ M ∣ Q - 1 ∧ (Polynomial.X - Polynomial.C 1) ^ M ∣ Q := by
  obtain ⟨q, hq⟩ := exists_inv_mod M M (one_ne_zero : (1 : ℂ) ≠ 0)
  exact ⟨q * (Polynomial.X - Polynomial.C 1) ^ M, hq, dvd_mul_left _ _⟩

section Construction

variable {U V : DiagramTriple} (S : DiagramTriple) (Q : Polynomial ℂ)

/-- The pairs of tangent families of two triples. -/
private abbrev TangentPair (U V : DiagramTriple) :=
  DiagramTangentFamily ℂ U.diagram × DiagramTangentFamily ℂ V.diagram

/-- The row `k` of the first-order part at `0`. -/
private def aPoly (r : Role) (i k : ℕ) (ψ : TangentPair U V) : Polynomial ℂ :=
  (planeEquiv ℂ (unionLift (U.diagram r)
    ((Polynomial.X - Polynomial.C 1) ^ (V.diagram r).rowLen i) (ψ.1 r) i)).coeff k

/-- The row `k` of the first-order part at `1`, moved to `0`. -/
private def bPoly (r : Role) (i k : ℕ) (ψ : TangentPair U V) : Polynomial ℂ :=
  ((planeEquiv ℂ (unionLift (V.diagram r)
    ((Polynomial.X - Polynomial.C (-1)) ^ (U.diagram r).rowLen i) (ψ.2 r) i)).coeff k).comp
      (Polynomial.X - Polynomial.C 1)

/-- The row `k` of the glued first-order part. -/
private def gPoly (r : Role) (i k : ℕ) (ψ : TangentPair U V) : Polynomial ℂ :=
  (Q * aPoly r i k ψ + (1 - Q) * bPoly r i k ψ) %ₘ
    (Polynomial.X ^ (U.diagram r).rowLen k *
      (Polynomial.X - Polynomial.C 1) ^ (V.diagram r).rowLen k)

/-- The glued first-order part of the row generator `i`. -/
private def GPoly (r : Role) (i : ℕ) (ψ : TangentPair U V) : P :=
  -∑ k ∈ Finset.range ((S.diagram r).colLen 0), rowPoly k (gPoly Q r i k ψ)

private theorem planeEquiv_GPoly_coeff (r : Role) (i k : ℕ) (ψ : TangentPair U V) :
    (planeEquiv ℂ (GPoly S Q r i ψ)).coeff k =
      -if k < (S.diagram r).colLen 0 then gPoly Q r i k ψ else 0 := by
  simp only [GPoly, map_neg, map_sum, planeEquiv_rowPoly, Polynomial.coeff_neg,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]

private theorem GPoly_coeff_cell (r : Role) (i k m : ℕ) (ψ : TangentPair U V) :
    (GPoly S Q r i ψ).coeff (cellExponent (k, m)) =
      -if k < (S.diagram r).colLen 0 then (gPoly Q r i k ψ).coeff m else 0 := by
  rw [← planeEquiv_coeff_cellExponent, planeEquiv_GPoly_coeff]
  split_ifs <;> simp

private theorem rowPoly_smul (k : ℕ) (a : ℂ) (f : Polynomial ℂ) :
    rowPoly k (a • f) = a • rowPoly k f := by
  simp [rowPoly]

private theorem unionLift_add (μ : YoungDiagram) (f : Polynomial ℂ)
    (φ φ' : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ) (i : ℕ) :
    unionLift μ f (φ + φ') i = unionLift μ f φ i + unionLift μ f φ' i := by
  simp only [unionLift, LinearMap.add_apply, map_add, mul_add]

private theorem unionLift_smul (μ : YoungDiagram) (f : Polynomial ℂ) (a : ℂ)
    (φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ) (i : ℕ) :
    unionLift μ f (a • φ) i = a • unionLift μ f φ i := by
  simp only [unionLift, LinearMap.smul_apply, map_smul, mul_smul_comm]

private theorem gPoly_add (r : Role) (i k : ℕ) (ψ ψ' : TangentPair U V) :
    gPoly Q r i k (ψ + ψ') = gPoly Q r i k ψ + gPoly Q r i k ψ' := by
  rw [gPoly, gPoly, gPoly, ← Polynomial.add_modByMonic]
  congr 1
  simp only [aPoly, bPoly, Prod.fst_add, Prod.snd_add, Pi.add_apply, unionLift_add, map_add,
    Polynomial.coeff_add, Polynomial.add_comp]
  ring

private theorem gPoly_smul (r : Role) (i k : ℕ) (a : ℂ) (ψ : TangentPair U V) :
    gPoly Q r i k (a • ψ) = a • gPoly Q r i k ψ := by
  rw [gPoly, gPoly, ← Polynomial.smul_modByMonic]
  congr 1
  simp only [aPoly, bPoly, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, unionLift_smul,
    map_smul, Polynomial.coeff_smul, Polynomial.smul_comp]
  rw [smul_add, mul_smul_comm, mul_smul_comm]

private theorem GPoly_add (r : Role) (i : ℕ) (ψ ψ' : TangentPair U V) :
    GPoly S Q r i (ψ + ψ') = GPoly S Q r i ψ + GPoly S Q r i ψ' := by
  simp only [GPoly, gPoly_add, rowPoly_add, Finset.sum_add_distrib, neg_add]

private theorem GPoly_smul (r : Role) (i : ℕ) (a : ℂ) (ψ : TangentPair U V) :
    GPoly S Q r i (a • ψ) = a • GPoly S Q r i ψ := by
  simp only [GPoly, gPoly_smul, rowPoly_smul, ← Finset.smul_sum, smul_neg]

/-- The coordinates of the glued first-order parts. -/
private def unionCoords : TangentPair U V →ₗ[ℂ] (Coord S → ℂ) where
  toFun ψ ω := -(GPoly S Q ω.1 ω.2.1 ψ).coeff (cellExponent ω.2.2.1)
  map_add' ψ ψ' := funext fun ω ↦ by
    simp only [GPoly_add, Pi.add_apply]
    rw [← neg_add]
    rfl
  map_smul' a ψ := funext fun ω ↦ by
    simp only [GPoly_smul, MvPolynomial.coeff_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem unionCoords_apply (ψ : TangentPair U V) (ω : Coord S) :
    unionCoords S Q ψ ω = -(GPoly S Q ω.1 ω.2.1 ψ).coeff (cellExponent ω.2.2.1) := rfl

variable {S Q}
variable (hS : ∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i)
  {M : ℕ} (hM : ∀ r, (S.diagram r).rowLen 0 ≤ M)
  (hQ1 : Polynomial.X ^ M ∣ Q - 1) (hQ0 : (Polynomial.X - Polynomial.C 1) ^ M ∣ Q)

include hS hM in
private theorem rowLen_le_bound (r : Role) (k : ℕ) :
    (U.diagram r).rowLen k ≤ M ∧ (V.diagram r).rowLen k ≤ M := by
  have := (S.diagram r).rowLen_anti 0 k (Nat.zero_le k)
  have := hM r
  have := hS r k
  omega

include hS in
private theorem rowLen_eq_zero_of_height_le (r : Role) {k : ℕ} (hk : (S.diagram r).colLen 0 ≤ k) :
    (U.diagram r).rowLen k = 0 ∧ (V.diagram r).rowLen k = 0 := by
  have := YoungDiagram.rowLen_eq_zero_of_colLen_le hk
  have := hS r k
  omega

include hS hM hQ1 hQ0 in
private theorem mk_GPoly (r : Role) (i : ℕ) (ψ : TangentPair U V) :
    Ideal.Quotient.mk (diagramIdeal ℂ (U.diagram r)) (GPoly S Q r i ψ) =
      -((Polynomial.aeval (X 0) ((Polynomial.X - Polynomial.C (1 : ℂ)) ^ (V.diagram r).rowLen i) :
        P) •
        ψ.1 r ⟨_, X_pow_mul_X_pow_mem_diagramIdeal (U.diagram r) i⟩) := by
  rw [← mk_unionLift, ← map_neg, Ideal.Quotient.eq, sub_neg_eq_add, mem_diagramIdeal_iff_rows]
  intro k
  rw [map_add, Polynomial.coeff_add, planeEquiv_GPoly_coeff]
  split_ifs with hk
  · have hb := rowLen_le_bound hS hM r k
    rw [neg_add_eq_sub]
    exact (dvd_sub_crt hQ1 hQ0 hb.1 hb.2 (aPoly r i k ψ) (bPoly r i k ψ)).1
  · rw [(rowLen_eq_zero_of_height_le hS r (not_lt.mp hk)).1, pow_zero]
    exact one_dvd _

include hS hM hQ1 hQ0 in
private theorem mk_xAffine_GPoly (r : Role) (i : ℕ) (ψ : TangentPair U V) :
    Ideal.Quotient.mk (diagramIdeal ℂ (V.diagram r)) (xAffine 1 1 one_ne_zero (GPoly S Q r i ψ)) =
      -((Polynomial.aeval (X 0) ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ (U.diagram r).rowLen i) :
        P) •
        ψ.2 r ⟨_, X_pow_mul_X_pow_mem_diagramIdeal (V.diagram r) i⟩) := by
  rw [← mk_unionLift, ← map_neg, Ideal.Quotient.eq, sub_neg_eq_add, mem_diagramIdeal_iff_rows]
  intro k
  rw [map_add, Polynomial.coeff_add, planeEquiv_xAffine_coeff, planeEquiv_GPoly_coeff]
  split_ifs with hk
  · have hb := rowLen_le_bound hS hM r k
    obtain ⟨t, ht⟩ := (dvd_sub_crt hQ1 hQ0 hb.1 hb.2 (aPoly r i k ψ) (bPoly r i k ψ)).2
    change bPoly r i k ψ - gPoly Q r i k ψ = _ at ht
    have hx : (Polynomial.X - Polynomial.C (1 : ℂ)).comp
        (Polynomial.C 1 * Polynomial.X + Polynomial.C 1) = Polynomial.X := by simp
    have hb' : (bPoly r i k ψ).comp (Polynomial.C 1 * Polynomial.X + Polynomial.C 1) =
        (planeEquiv ℂ (unionLift (V.diagram r) ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^
          (U.diagram r).rowLen i) (ψ.2 r) i)).coeff k := by
      rw [bPoly, Polynomial.comp_assoc, hx, Polynomial.comp_X]
    have h := congrArg (·.comp (Polynomial.C 1 * Polynomial.X + Polynomial.C 1)) ht
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, hb', hx] at h
    refine ⟨t.comp (Polynomial.C 1 * Polynomial.X + Polynomial.C 1), ?_⟩
    rw [Polynomial.neg_comp]
    linear_combination h
  · rw [(rowLen_eq_zero_of_height_le hS r (not_lt.mp hk)).2, pow_zero]
    exact one_dvd _

include hS hM hQ1 hQ0 in
private theorem GPoly_left (r : Role) (i : ℕ) (ψ : TangentPair U V) :
    components (unionRowGen 1 (U.diagram r) (V.diagram r) i) (GPoly S Q r i ψ) ∈
      idealOfHom (diagramIdeal ℂ (U.diagram r)) (ψ.1 r) := by
  have hfst : unionRowGen (1 : ℂ) (U.diagram r) (V.diagram r) i =
      Polynomial.aeval (X 0) ((Polynomial.X - Polynomial.C (1 : ℂ)) ^ (V.diagram r).rowLen i) *
        (X 0 ^ (U.diagram r).rowLen i * X 1 ^ i) := by
    simp [unionRowGen]
    ring
  have hmem := hfst ▸ Ideal.mul_mem_left _ (Polynomial.aeval (X 0)
    ((Polynomial.X - Polynomial.C (1 : ℂ)) ^ (V.diagram r).rowLen i))
    (X_pow_mul_X_pow_mem_diagramIdeal (U.diagram r) i)
  refine ⟨hmem, ?_⟩
  change Ideal.Quotient.mk _ (GPoly S Q r i ψ) = -(ψ.1 r) ⟨_, hmem⟩
  rw [mk_GPoly hS hM hQ1 hQ0, ← map_smul]
  congr 2
  apply Subtype.ext
  rw [Submodule.coe_smul, smul_eq_mul]
  exact hfst.symm

include hS hM hQ1 hQ0 in
private theorem GPoly_right (r : Role) (i : ℕ) (ψ : TangentPair U V) :
    components (xAffine 1 1 one_ne_zero (unionRowGen 1 (U.diagram r) (V.diagram r) i))
      (xAffine 1 1 one_ne_zero (GPoly S Q r i ψ)) ∈
        idealOfHom (diagramIdeal ℂ (V.diagram r)) (ψ.2 r) := by
  have hfst : xAffine 1 1 one_ne_zero (unionRowGen (1 : ℂ) (U.diagram r) (V.diagram r) i) =
      Polynomial.aeval (X 0) ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ (U.diagram r).rowLen i) *
        (X 0 ^ (V.diagram r).rowLen i * X 1 ^ i) := by
    rw [xAffine_unionRowGen_one, map_neg, map_one, sub_neg_eq_add]
    simp only [map_pow, map_add, Polynomial.aeval_X, map_one]
    ring
  have hmem := hfst ▸ Ideal.mul_mem_left _ (Polynomial.aeval (X 0)
    ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ (U.diagram r).rowLen i))
    (X_pow_mul_X_pow_mem_diagramIdeal (V.diagram r) i)
  refine ⟨hmem, ?_⟩
  change Ideal.Quotient.mk _ (xAffine 1 1 one_ne_zero (GPoly S Q r i ψ)) = -(ψ.2 r) ⟨_, hmem⟩
  rw [mk_xAffine_GPoly hS hM hQ1 hQ0, ← map_smul]
  congr 2
  apply Subtype.ext
  rw [Submodule.coe_smul, smul_eq_mul]
  exact hfst.symm

include hS in
private theorem coeff_gPoly_eq_zero (r : Role) (i k m : ℕ) (ψ : TangentPair U V)
    (hm : (S.diagram r).rowLen k ≤ m) : (gPoly Q r i k ψ).coeff m = 0 :=
  coeff_modByMonic_eq_zero _ (by rw [← hS]; exact hm)

include hS in
private theorem GPoly_degree (r : Role) (i : ℕ) (ψ : TangentPair U V) {N : ℤ}
    (h : ∀ c : StandardCell (S.diagram r), N < (c.1.2 : ℤ) - (S.diagram r).rowLen i →
      (GPoly S Q r i ψ).coeff (cellExponent c.1) = 0) :
    ∀ d ∈ (GPoly S Q r i ψ).support,
      (d 0 : ℤ) ≤ (U.diagram r).rowLen i + (V.diagram r).rowLen i + N := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, ← cellExponent_roundTrip d, GPoly_coeff_cell] at hd
  split_ifs at hd with hk
  · have hm : d 0 < (S.diagram r).rowLen (d 1) := by
      by_contra hm
      exact hd (by rw [coeff_gPoly_eq_zero hS r i _ _ ψ (not_lt.mp hm), neg_zero])
    by_contra hlt
    have := h ⟨(d 1, d 0), YoungDiagram.mem_iff_lt_rowLen.mpr hm⟩ (by
      simp only
      rw [hS]
      push_cast
      omega)
    rw [GPoly_coeff_cell] at this
    simp only [hk, ↓reduceIte] at this
    exact hd this
  · exact absurd neg_zero hd

include hS in
private theorem GPoly_eq_zero (r : Role) (i : ℕ) (ψ : TangentPair U V)
    (h : ∀ c : StandardCell (S.diagram r), (GPoly S Q r i ψ).coeff (cellExponent c.1) = 0) :
    GPoly S Q r i ψ = 0 := by
  ext d
  rw [← cellExponent_roundTrip d, GPoly_coeff_cell]
  split_ifs with hk
  · by_cases hm : d 0 < (S.diagram r).rowLen (d 1)
    · have := h ⟨(d 1, d 0), YoungDiagram.mem_iff_lt_rowLen.mpr hm⟩
      rw [GPoly_coeff_cell] at this
      simp only [hk, ↓reduceIte] at this
      simpa using this
    · simp [coeff_gPoly_eq_zero hS r i _ _ ψ (not_lt.mp hm)]
  · simp

private theorem GPoly_coeff_eq_zero_of_ydeg {v : ℤ} {ψ : TangentPair U V}
    (hU : coords U ψ.1 ∈ blockSpace (ydeg U) v) (hV : coords V ψ.2 ∈ blockSpace (ydeg V) v)
    (r : Role) (i k m : ℕ) (hk : (k : ℤ) - i ≠ v) :
    (GPoly S Q r i ψ).coeff (cellExponent (k, m)) = 0 := by
  have hz (T : DiagramTriple) (φ : DiagramTangentFamily ℂ T.diagram)
      (hφ : coords T φ ∈ blockSpace (ydeg T) v) (f : Polynomial ℂ) :
      (planeEquiv ℂ (unionLift (T.diagram r) f (φ r) i)).coeff k = 0 := by
    rw [coeff_planeEquiv_unionLift]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
    split_ifs with hc
    · have h0 := hφ ⟨r, ⟨min i ((T.diagram r).colLen 0), Nat.lt_succ_of_le (min_le_right _ _)⟩,
        c⟩ (by
          simp only [ydeg, bideg, rowCellDegree]
          have := min_le_left i ((T.diagram r).colLen 0)
          omega)
      rw [show quotientCoefficients ℂ (T.diagram r) (φ r ⟨_, X_pow_mul_X_pow_mem_diagramIdeal
        (T.diagram r) (min i ((T.diagram r).colLen 0))⟩) c = 0 from h0, map_zero, zero_mul]
    · rfl
  have ha : aPoly r i k ψ = 0 := hz U ψ.1 hU _
  have hb : bPoly r i k ψ = 0 := by rw [bPoly, hz V ψ.2 hV _, Polynomial.zero_comp]
  rw [GPoly_coeff_cell]
  simp [gPoly, ha, hb]

private theorem unionCoords_mem_blockSpace {v : ℤ} {ψ : TangentPair U V}
    (hU : coords U ψ.1 ∈ blockSpace (ydeg U) v) (hV : coords V ψ.2 ∈ blockSpace (ydeg V) v) :
    unionCoords S Q ψ ∈ blockSpace (ydeg S) v := by
  rintro ⟨r, i, c⟩ hω
  rw [unionCoords_apply, show c.1 = (c.1.1, c.1.2) from rfl,
    GPoly_coeff_eq_zero_of_ydeg hU hV r i _ _ hω, neg_zero]

include hS hM hQ1 hQ0 in
private theorem unionCoords_injective : Function.Injective (unionCoords S Q (U := U) (V := V)) := by
  refine (injective_iff_map_eq_zero _).mpr fun ψ hψ ↦ ?_
  have hG (r : Role) (i : ℕ) (hi : i ≤ (S.diagram r).colLen 0) : GPoly S Q r i ψ = 0 :=
    GPoly_eq_zero hS r i ψ fun c ↦ by
      have := congrFun hψ ⟨r, ⟨i, Nat.lt_succ_of_le hi⟩, c⟩
      rw [unionCoords_apply] at this
      simpa using this
  have hle (r : Role) (T : DiagramTriple) (hT : ∀ k, (T.diagram r).rowLen k ≤
      (S.diagram r).rowLen k) (i : GeneratorRow (T.diagram r)) :
      (i : ℕ) ≤ (S.diagram r).colLen 0 :=
    (Nat.lt_succ_iff.mp i.2).trans (colLen_le_of_rowLen_le hT)
  have hU (r : Role) : ψ.1 r = 0 := hom_ext_rows ℂ _ fun i ↦ by
    have := mk_GPoly hS hM hQ1 hQ0 r i ψ
    rw [hG r i (hle r U (fun k ↦ by rw [hS]; omega) i), map_zero, eq_comm, neg_eq_zero] at this
    exact eq_zero_of_aeval_smul_eq_zero one_ne_zero _ this
  have hV (r : Role) : ψ.2 r = 0 := hom_ext_rows ℂ _ fun i ↦ by
    have := mk_xAffine_GPoly hS hM hQ1 hQ0 r i ψ
    rw [hG r i (hle r V (fun k ↦ by rw [hS]; omega) i), map_zero, map_zero, eq_comm,
      neg_eq_zero] at this
    exact eq_zero_of_aeval_smul_eq_zero (neg_ne_zero.mpr one_ne_zero) _ this
  exact Prod.ext (funext hU) (funext hV)

variable (hOneU : LR.coefficient U.left U.right U.output = 1)
  (hOneV : LR.coefficient V.left V.right V.output = 1)
  (hOne : LR.coefficient S.left S.right S.output = 1)

include hS hM hQ1 hQ0 hOneU hOneV hOne in
/-- The top part in `x` of the glued coordinates of two tangent vectors is tangent. -/
private theorem blockProj_unionCoords_mem {ψ : TangentPair U V} (hψU : ψ.1 ∈ graphTangentSpace U)
    (hψV : ψ.2 ∈ graphTangentSpace V) {N : ℤ}
    (hN : ∀ ω, N < xdeg S ω → unionCoords S Q ψ ω = 0) :
    blockProj (xdeg S) N (unionCoords S Q ψ) ∈ coordSpace S := by
  let G' (r : Role) (i : ℕ) : P := if i ≤ (S.diagram r).colLen 0 then GPoly S Q r i ψ else
    X 1 ^ (i - (S.diagram r).colLen 0) * GPoly S Q r ((S.diagram r).colLen 0) ψ
  have hUD (r : Role) : UnionData (φμ := ψ.1 r) (φν := ψ.2 r) N (G' r) :=
    UnionData.of_le _ (rowLen_eq_zero_of_height_le hS r le_rfl).1
      (rowLen_eq_zero_of_height_le hS r le_rfl).2 (fun i _ ↦ GPoly_left hS hM hQ1 hQ0 r i ψ)
      (fun i _ ↦ GPoly_right hS hM hQ1 hQ0 r i ψ) fun i hi ↦ GPoly_degree hS r i ψ fun c hc ↦ by
        have := hN ⟨r, ⟨i, Nat.lt_succ_of_le hi⟩, c⟩ hc
        rw [unionCoords_apply, neg_eq_zero] at this
        exact this
  obtain ⟨φS, hφS, hcomp⟩ := exists_graphTangent_of_rowSum hS
    ((mem_graphTangentSpace hOneU).mp hψU) ((mem_graphTangentSpace hOneV).mp hψV) hUD
  refine ⟨φS, (mem_graphTangentSpace hOne).mpr hφS, funext fun ω ↦ ?_⟩
  obtain ⟨r, i, c⟩ := ω
  obtain ⟨hm, hmk⟩ := hcomp r i
  rw [components_snd] at hmk
  have h2 : φS r (rowGenerator ℂ _ i) =
      -Ideal.Quotient.mk _ (topPart ((S.diagram r).rowLen i + N) (G' r i)) := by
    rw [hmk, neg_neg]
    rfl
  have hi : (i : ℕ) ≤ (S.diagram r).colLen 0 := Nat.lt_succ_iff.mp i.2
  rw [coords_apply, blockProj_apply, unionCoords_apply, h2, map_neg, Pi.neg_apply,
    quotientCoefficients_mk, coeff_topPart, cellExponent_zero]
  simp only [G', hi, ↓reduceIte, xdeg, bideg, rowCellDegree]
  by_cases h : (c.1.2 : ℤ) - (S.diagram r).rowLen i = N
  · have h' : (c.1.2 : ℤ) = (S.diagram r).rowLen i + N := by omega
    simp [h']
  · have h' : ¬ (c.1.2 : ℤ) = (S.diagram r).rowLen i + N := by omega
    simp only [h, h', ↓reduceIte, neg_zero]

end Construction

section Dimensions

variable {U V S : DiagramTriple}
  (hS : ∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i)
  (hOneU : LR.coefficient U.left U.right U.output = 1)
  (hOneV : LR.coefficient V.left V.right V.output = 1)
  (hOne : LR.coefficient S.left S.right S.output = 1)

include hS hOneU hOneV hOne in
/-- In each degree in `y`, the tangent space of a row sum is at least as large as the sum of
those of the summands. -/
private theorem finrank_ydeg_add_le (v : ℤ) :
    finrank ℂ (coordSpace U ⊓ blockSpace (ydeg U) v : Submodule ℂ (Coord U → ℂ)) +
      finrank ℂ (coordSpace V ⊓ blockSpace (ydeg V) v : Submodule ℂ (Coord V → ℂ)) ≤
        finrank ℂ (coordSpace S ⊓ blockSpace (ydeg S) v : Submodule ℂ (Coord S → ℂ)) := by
  set M := ∑ r, (S.diagram r).rowLen 0
  have hM (r : Role) : (S.diagram r).rowLen 0 ≤ M :=
    Finset.single_le_sum (f := fun r ↦ (S.diagram r).rowLen 0) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ r)
  obtain ⟨Q, hQ1, hQ0⟩ := exists_crt M
  set A := coordSpace U ⊓ blockSpace (ydeg U) v
  set B := coordSpace V ⊓ blockSpace (ydeg V) v
  let gU : A →ₗ[ℂ] DiagramTangentFamily ℂ U.diagram := (graphTangentSpace U).subtype ∘ₗ
    (Submodule.equivMapOfInjective _ (coords_injective U) _).symm.toLinearMap ∘ₗ
      Submodule.inclusion inf_le_left
  let gV : B →ₗ[ℂ] DiagramTangentFamily ℂ V.diagram := (graphTangentSpace V).subtype ∘ₗ
    (Submodule.equivMapOfInjective _ (coords_injective V) _).symm.toLinearMap ∘ₗ
      Submodule.inclusion inf_le_left
  have hgU (a : A) : coords U (gU a) = a ∧ gU a ∈ graphTangentSpace U := by
    refine ⟨?_, Submodule.coe_mem _⟩
    exact (Submodule.map_equivMapOfInjective_symm_apply (coords U)
      (coords_injective U) (graphTangentSpace U) (Submodule.inclusion inf_le_left a))
  have hgV (b : B) : coords V (gV b) = b ∧ gV b ∈ graphTangentSpace V := by
    refine ⟨?_, Submodule.coe_mem _⟩
    exact (Submodule.map_equivMapOfInjective_symm_apply (coords V)
      (coords_injective V) (graphTangentSpace V) (Submodule.inclusion inf_le_left b))
  rw [← Module.finrank_prod]
  let f := unionCoords S Q ∘ₗ LinearMap.prodMap gU gV
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun ⟨a, b⟩ h ↦ ?_
    have h0 := unionCoords_injective hS hM hQ1 hQ0 (h.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero, LinearMap.prodMap_apply] at h0 ⊢
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [Submodule.coe_zero, ← (hgU a).1, h0.1, map_zero]
    · rw [Submodule.coe_zero, ← (hgV b).1, h0.2, map_zero]
  rw [← LinearMap.finrank_range_of_inj hf]
  refine finrank_le_of_initial (xdeg S) ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩ N hN
  have hψ := unionCoords_mem_blockSpace (S := S) (Q := Q) (ψ := (gU a, gV b))
    (by rw [(hgU a).1]; exact a.2.2) (by rw [(hgV b).1]; exact b.2.2)
  refine ⟨blockProj_unionCoords_mem hS hM hQ1 hQ0 hOneU hOneV hOne (hgU a).2 (hgV b).2 hN,
    fun ω hω ↦ ?_⟩
  rw [blockProj_apply]
  split_ifs
  · exact hψ ω hω
  · rfl

include hS in
private theorem sum_card_rowSum :
    ∑ r, (S.diagram r).cells.card =
      ∑ r, (U.diagram r).cells.card + ∑ r, (V.diagram r).cells.card := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hU := colLen_le_of_rowLen_le (μ := U.diagram r) (η := S.diagram r) fun k ↦ by
    rw [hS]; omega
  have hV := colLen_le_of_rowLen_le (μ := V.diagram r) (η := S.diagram r) fun k ↦ by
    rw [hS]; omega
  change (S.diagram r).card = (U.diagram r).card + (V.diagram r).card
  rw [YoungDiagram.card_eq_sum_range_rowLen _ le_rfl, YoungDiagram.card_eq_sum_range_rowLen _ hU,
    YoungDiagram.card_eq_sum_range_rowLen _ hV, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hS r k

include hS hOneU hOneV hOne in
/-- In each degree in `y`, the tangent space of a row sum has the sum of the dimensions of those
of the summands. -/
theorem finrank_ydeg_add (v : ℤ) :
    finrank ℂ (coordSpace U ⊓ blockSpace (ydeg U) v : Submodule ℂ (Coord U → ℂ)) +
      finrank ℂ (coordSpace V ⊓ blockSpace (ydeg V) v : Submodule ℂ (Coord V → ℂ)) =
        finrank ℂ (coordSpace S ⊓ blockSpace (ydeg S) v : Submodule ℂ (Coord S → ℂ)) := by
  set B := ∑ r, (S.diagram r).colLen 0 + v.natAbs
  have hB (T : DiagramTriple) (hT : ∀ r k, (T.diagram r).rowLen k ≤ (S.diagram r).rowLen k)
      (r : Role) : (T.diagram r).colLen 0 ≤ B :=
    (colLen_le_of_rowLen_le (hT r)).trans ((Finset.single_le_sum
      (f := fun r ↦ (S.diagram r).colLen 0) (fun _ _ ↦ Nat.zero_le _) (mem_univ r)).trans
        (Nat.le_add_right _ _))
  have hsum := sum_finrank_ydeg hOne (hB S fun _ _ ↦ le_rfl)
  have hsumU := sum_finrank_ydeg hOneU (hB U fun r k ↦ by rw [hS]; omega)
  have hsumV := sum_finrank_ydeg hOneV (hB V fun r k ↦ by rw [hS]; omega)
  have h := (Finset.sum_eq_sum_iff_of_le fun v _ ↦ finrank_ydeg_add_le hS hOneU hOneV hOne v).mp
    (by rw [Finset.sum_add_distrib, hsum, hsumU, hsumV, sum_card_rowSum hS])
  exact h v (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

end Dimensions

end QtSelection.ContentRule
