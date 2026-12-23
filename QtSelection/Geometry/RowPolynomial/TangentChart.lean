import QtSelection.Algebra.DualPolynomial
import QtSelection.Geometry.RowPolynomial.TangentDivisibility
import QtSelection.Geometry.MonomialTangent.Lower
import QtSelection.Geometry.IdealTangent

/-!
# Row charts and the tangent homomorphism at a monomial ideal

An ideal defined by a chain of monic row polynomials over the dual numbers
is an ideal lift of its monomial special fibre. The infinitesimal coefficient
of each row polynomial becomes the corresponding row reading of the tangent
homomorphism, with the sign from the ideal-lift convention.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MonomialTangent QtSelection.DualPolynomial

variable {R : Type*} [CommRing R]

private theorem cellExponent_mapDomain_swap (i j : ℕ) :
    (cellExponent (i, j)).mapDomain (Equiv.swap (0 : Fin 2) 1) =
      (Finsupp.single (0 : Fin 1) j).cons i := by
  ext a
  fin_cases a
  · have h := Finsupp.mapDomain_apply_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective (cellExponent (i, j)) (1 : Fin 2)
    rw [Equiv.swap_apply_right, cellExponent_one] at h
    exact h.trans (Finsupp.cons_zero _ _).symm
  · have h := Finsupp.mapDomain_apply_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective (cellExponent (i, j)) (0 : Fin 2)
    rw [Equiv.swap_apply_left, cellExponent_zero] at h
    change (cellExponent (i, j)).mapDomain (Equiv.swap (0 : Fin 2) 1) (1 : Fin 2) =
      (Finsupp.single (0 : Fin 1) j).cons i (Fin.succ (0 : Fin 1))
    rw [Finsupp.cons_succ, Finsupp.single_eq_same]
    exact h

/-- Change from plane coordinates to iterated polynomials without changing the individual
coefficient of a monomial. -/
theorem planeEquiv_coeff_cellExponent (p : MvPolynomial (Fin 2) R) (i j : ℕ) :
    ((planeEquiv R p).coeff i).coeff j = p.coeff (cellExponent (i, j)) := by
  rw [planeEquiv_coeff_coeff, ← cellExponent_mapDomain_swap,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]

variable {height : ℕ} {μ : YoungDiagram} (D : RowPolynomials (DualNumber R) height)
  (hD : ∀ i, (D.polynomial i).map dualResidue = Polynomial.X ^ μ.rowLen i)

include hD in
/-- Reducing a monomial-fibre row chart gives the plane monomial ideal of the diagram. -/
theorem planeIdeal_map_dualResidue :
    D.planeIdeal.map (MvPolynomial.map dualResidue) = diagramIdeal R μ := by
  rw [D.planeIdeal_map]
  ext p
  rw [mem_diagramIdeal_iff]
  change (∀ i, ((D.polynomial i).map dualResidue) ∣ (planeEquiv R p).coeff i) ↔ _
  simp_rw [hD, Polynomial.X_pow_dvd_iff, planeEquiv_coeff_cellExponent]
  constructor
  · intro h d hd
    simpa only [cellExponent_roundTrip] using h (d 1) (d 0)
      (YoungDiagram.mem_iff_lt_rowLen.mp hd)
  · intro h i j hj
    apply h
    simpa only [cellExponent_one, cellExponent_zero] using
      (YoungDiagram.mem_iff_lt_rowLen.mpr hj : (i, j) ∈ μ)

open TrivSqZeroExt

private theorem eps_smul_poly_eq_zero_iff (p : Polynomial (DualNumber R)) :
    (DualNumber.eps : DualNumber R) • p = 0 ↔ p.map dualResidue = 0 := by
  constructor
  · intro h
    ext n
    have hn := congrArg (fun q : Polynomial (DualNumber R) ↦ (q.coeff n).snd) h
    simpa [Polynomial.coeff_smul, smul_eq_mul, dualResidue] using hn
  · intro h
    apply Polynomial.ext
    intro n
    have hn := congrArg (fun q : Polynomial R ↦ q.coeff n) h
    simp only [Polynomial.coeff_map, dualResidue, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      fstHom_apply, Polynomial.coeff_zero] at hn
    simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero]
    apply TrivSqZeroExt.ext <;> simp [hn]

private theorem monic_dvd_eps_mul_map_iff (F : Polynomial (DualNumber R)) (hF : F.Monic)
    (p : Polynomial R) :
    F ∣ Polynomial.C (DualNumber.eps : DualNumber R) * p.map (inlHom R R) ↔
        F.map dualResidue ∣ p := by
  have hinl : (p.map (inlHom R R)).map dualResidue = p := by
    ext n
    simp [dualResidue]
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hF, ← Polynomial.smul_eq_C_mul,
    Polynomial.smul_modByMonic, eps_smul_poly_eq_zero_iff, Polynomial.map_modByMonic _ hF,
    hinl, Polynomial.modByMonic_eq_zero_iff_dvd (hF.map dualResidue)]

/-- The row ideal, with its dual coefficients collected in the ambient plane ring. -/
def tangentPlaneIdeal : Ideal (DualNumber (MvPolynomial (Fin 2) R)) :=
  D.planeIdeal.map (polynomialDualEquiv (σ := Fin 2) (K := R)).toRingHom

include hD in
private theorem tangentPlaneIdeal_map_fst :
    D.tangentPlaneIdeal.map
      (fstHom (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R)).toRingHom =
      diagramIdeal R μ := by
  rw [tangentPlaneIdeal, Ideal.map_map]
  have h : (fstHom (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R)
        (MvPolynomial (Fin 2) R)).toRingHom.comp
        (polynomialDualEquiv (σ := Fin 2) (K := R)).toRingHom =
      MvPolynomial.map (dualResidue (R := R)) := by
    apply RingHom.ext
    intro p
    exact splitDualCoefficients_fst p
  rw [h, D.planeIdeal_map_dualResidue hD]

private theorem inr_mem_tangentPlaneIdeal_iff (p : MvPolynomial (Fin 2) R) :
    (inr p : DualNumber (MvPolynomial (Fin 2) R)) ∈ D.tangentPlaneIdeal ↔
      p ∈ (D.map dualResidue).planeIdeal := by
  let e := polynomialDualEquiv (σ := Fin 2) (K := R)
  let q := e.symm (inr p)
  have hq : splitDualCoefficients q = inr p := e.apply_symm_apply _
  have hm : (inr p : DualNumber (MvPolynomial (Fin 2) R)) ∈ D.tangentPlaneIdeal ↔
      q ∈ D.planeIdeal := by
    change (inr p : DualNumber (MvPolynomial (Fin 2) R)) ∈ D.planeIdeal.map e.toRingHom ↔ _
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    constructor
    · rintro ⟨x, hx, he⟩
      have : x = q := e.injective (he.trans (e.apply_symm_apply _).symm)
      exact this ▸ hx
    · intro hx
      exact ⟨q, hx, e.apply_symm_apply _⟩
  have hcoeff (i : ℕ) : (planeEquiv (DualNumber R) q).coeff i =
      Polynomial.C (DualNumber.eps : DualNumber R) *
        ((planeEquiv R p).coeff i).map (inlHom R R) := by
    apply Polynomial.ext
    intro j
    rw [planeEquiv_coeff_cellExponent, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      planeEquiv_coeff_cellExponent]
    apply TrivSqZeroExt.ext
    · have hh := congrArg (fun z : DualNumber (MvPolynomial (Fin 2) R) ↦
        z.fst.coeff (cellExponent (i, j))) hq
      simpa only [splitDualCoefficients_fst_coeff, fst_inr, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, fst_mul,
        DualNumber.fst_eps, zero_mul] using hh
    · have hh := congrArg (fun z : DualNumber (MvPolynomial (Fin 2) R) ↦
        z.snd.coeff (cellExponent (i, j))) hq
      simpa only [splitDualCoefficients_snd_coeff, snd_inr, DualNumber.snd_mul,
        DualNumber.fst_eps, DualNumber.snd_eps, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        inlHom_apply, fst_inl, zero_mul, one_mul, zero_add] using hh
  rw [hm]
  change (∀ i, D.polynomial i ∣ (planeEquiv (DualNumber R) q).coeff i) ↔
    ∀ i, (D.polynomial i).map dualResidue ∣ (planeEquiv R p).coeff i
  simp_rw [hcoeff, monic_dvd_eps_mul_map_iff _ (D.monic _)]

include hD in
/-- The dual-number point defined by row polynomials is a tangent lift of its
monomial special-fibre ideal. -/
theorem tangentPlaneIdeal_isTangentLift :
    IsTangentLift (diagramIdeal R μ) D.tangentPlaneIdeal where
  exists_mem_iff p := by
    rw [← D.tangentPlaneIdeal_map_fst hD, Ideal.mem_map_iff_of_surjective _ fst_surjective]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨⟨p, q⟩, hq, rfl⟩
    · rintro ⟨⟨p', q⟩, hq, rfl⟩
      exact ⟨q, hq⟩
  inr_mem_iff p := by
    rw [D.inr_mem_tangentPlaneIdeal_iff, ← D.planeIdeal_map,
      D.planeIdeal_map_dualResidue hD]

/-- The ideal-to-quotient homomorphism carried by the row chart. -/
def tangentHom : diagramIdeal R μ →ₗ[MvPolynomial (Fin 2) R]
    MvPolynomial (Fin 2) R ⧸ diagramIdeal R μ :=
  homOfLift (D.tangentPlaneIdeal_isTangentLift hD)

private def liftedRowGenerator (i : ℕ) : MvPolynomial (Fin 2) (DualNumber R) :=
  (planeEquiv (DualNumber R)).symm (D.generator i)

private theorem liftedRowGenerator_mem (i : ℕ) :
    D.liftedRowGenerator i ∈ D.planeIdeal := by
  change planeEquiv (DualNumber R) (D.liftedRowGenerator i) ∈ D.ideal
  rw [liftedRowGenerator, AlgEquiv.apply_symm_apply]
  exact D.generator_mem_ideal i

include hD in
private theorem splitDualCoefficients_liftedRowGenerator_fst (i : GeneratorRow μ) :
    (splitDualCoefficients (D.liftedRowGenerator i)).fst = (rowGenerator R μ i).val := by
  rw [splitDualCoefficients_fst]
  apply (planeEquiv R).injective
  rw [planeEquiv_map, liftedRowGenerator, AlgEquiv.apply_symm_apply, generator, Polynomial.map_monomial]
  change Polynomial.monomial i ((D.polynomial i).map dualResidue) =
    planeEquiv R (rowPolynomial R (diagramRowLengths μ) i)
  rw [hD, rowPolynomial, map_mul, map_pow (planeEquiv R), map_pow (planeEquiv R), planeEquiv_X_zero,
    planeEquiv_X_one, ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial]
  rfl

private theorem splitDualCoefficients_liftedRowGenerator_snd_coeff (i j a : ℕ) :
    ((splitDualCoefficients (D.liftedRowGenerator i)).snd).coeff (cellExponent (j, a)) =
      if i = j then ((D.polynomial i).coeff a).snd else 0 := by
  rw [splitDualCoefficients_snd_coeff, ← planeEquiv_coeff_cellExponent,
    liftedRowGenerator, AlgEquiv.apply_symm_apply, generator,
    Polynomial.coeff_monomial]
  split <;> simp

private theorem tangentHom_rowGenerator (i : GeneratorRow μ) :
    D.tangentHom hD (rowGenerator R μ i) = -Ideal.Quotient.mk (diagramIdeal R μ)
      (splitDualCoefficients (D.liftedRowGenerator i)).snd := by
  apply homOfLift_apply_of_mem (D.tangentPlaneIdeal_isTangentLift hD)
  have hm := Ideal.mem_map_of_mem (polynomialDualEquiv (σ := Fin 2) (K := R)).toRingHom
    (D.liftedRowGenerator_mem i)
  change splitDualCoefficients (D.liftedRowGenerator i) ∈ D.tangentPlaneIdeal at hm
  have h : splitDualCoefficients (D.liftedRowGenerator i) =
      ⟨(rowGenerator R μ i).val, (splitDualCoefficients (D.liftedRowGenerator i)).snd⟩ :=
    TrivSqZeroExt.ext (D.splitDualCoefficients_liftedRowGenerator_fst hD i) rfl
  rwa [h] at hm

/-- The tangent image of a row generator has support in that row, and its standard
coefficients are the signed infinitesimal coefficients of the row polynomial. -/
theorem quotientCoefficients_tangentHom_rowGenerator (i : GeneratorRow μ) (c : StandardCell μ) :
    quotientCoefficients R μ (D.tangentHom hD (rowGenerator R μ i)) c =
      if (i : ℕ) = c.val.1 then -((D.polynomial i).coeff c.val.2).snd else 0 := by
  rw [D.tangentHom_rowGenerator hD]
  simp only [map_neg, Pi.neg_apply, quotientCoefficients_mk,
    D.splitDualCoefficients_liftedRowGenerator_snd_coeff]
  split <;> simp

/-- The row reading in the monomial tangent model is exactly the negative
infinitesimal coefficient next to the leading coefficient of the row polynomial. -/
theorem rowReading_tangentHom [Nontrivial R] (i : ℕ) :
    rowReading R μ 1 0 (D.tangentHom hD) i = tangentReading (D.polynomial i) := by
  by_cases hi : Eligible μ 1 0 i
  · have hdegree := natDegree_eq_of_reduction (D.monic i) (hD i)
    have hpos : 0 < (D.polynomial i).natDegree := by
      rw [hdegree]
      exact hi.1
    rw [rowReading, dite_eq_left hi, D.quotientCoefficients_tangentHom_rowGenerator hD,
      tangentReading_of_natDegree_pos hpos, hdegree]
    simp [lowerTarget]
  · rw [rowReading_of_not_eligible R μ 1 0 _ hi]
    have hz := reading_zero_off_eligible R (cornerReadings D hD) hi
    exact hz.symm

/-- If the perturbations only occur next to the leading coefficients, the
actual tangent homomorphism belongs to the corner degree (−1,0). -/
theorem tangentHom_mem_cornerSector
    (hrow : ∀ i a, a ≠ μ.rowLen i - 1 → ((D.polynomial i).coeff a).snd = 0) :
    D.tangentHom hD ∈ lowerSector R μ 1 0 := by
  intro i c hc
  rw [D.quotientCoefficients_tangentHom_rowGenerator hD]
  split
  · rename_i hrowIndex
    have hcell := YoungDiagram.mem_iff_lt_rowLen.mp c.prop
    have hlen : 1 ≤ μ.rowLen i := by
      rw [← hrowIndex] at hcell
      omega
    have hcol : c.val.2 ≠ μ.rowLen i - 1 := by
      intro he
      apply hc.elim (fun h => (Nat.not_lt_of_ge hlen h).elim)
      intro h
      exact (h (Prod.ext (by simpa [lowerTarget] using hrowIndex.symm) he)).elim
    rw [hrow _ _ hcol, neg_zero]
  · rfl

/-- An active row divisibility imposes the corresponding equation on the actual
ideal-to-quotient tangent homomorphisms of the three row charts. -/
theorem sum_rowReadings_tangentHom_eq_of_active_dvd [Nontrivial R]
    {lam mu nu : YoungDiagram} {heightL heightM heightN : ℕ}
    (L : RowPolynomials (DualNumber R) heightL) (M : RowPolynomials (DualNumber R) heightM)
    (N : RowPolynomials (DualNumber R) heightN) (I J K : Finset ℕ)
    (hL : ∀ i, (L.polynomial i).map dualResidue = Polynomial.X ^ lam.rowLen i)
    (hM : ∀ j, (M.polynomial j).map dualResidue = Polynomial.X ^ mu.rowLen j)
    (hN : ∀ k, (N.polynomial k).map dualResidue = Polynomial.X ^ nu.rowLen k)
    (hdiv : L.rowProduct I * M.rowProduct J ∣ N.rowProduct K)
    (hactive : (∑ i ∈ I, lam.rowLen i) + (∑ j ∈ J, mu.rowLen j) = ∑ k ∈ K, nu.rowLen k) :
    (∑ i ∈ I, rowReading R lam 1 0 (L.tangentHom hL) i) +
      (∑ j ∈ J, rowReading R mu 1 0 (M.tangentHom hM) j) =
        ∑ k ∈ K, rowReading R nu 1 0 (N.tangentHom hN) k := by
  simp_rw [L.rowReading_tangentHom hL, M.rowReading_tangentHom hM, N.rowReading_tangentHom hN]
  exact sum_tangentReadings_eq_of_active_dvd (fun i _ ↦ hL i) (fun j _ ↦ hM j)
    (fun k _ ↦ hN k) hdiv hactive

end QtSelection.Geometry.RowPolynomials
