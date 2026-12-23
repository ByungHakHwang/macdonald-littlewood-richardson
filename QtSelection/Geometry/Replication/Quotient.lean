import QtSelection.Geometry.Replication.Ideal

/-!
# Residue decomposition of a stretched diagram quotient

The column of a standard monomial in the stretched diagram has a quotient
and a remainder modulo the stretching factor. Its row and column quotient
give the original standard monomial.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

/-- A standard cell after stretching, indexed by its column residue first. -/
def residueCellEquiv (μ : YoungDiagram) {N : ℕ} (hN : 0 < N) :
    Fin N × StandardCell μ ≃ StandardCell (stretch N μ) :=
  (Equiv.prodComm (Fin N) (StandardCell μ)).trans (stretchCellEquiv μ hN)

@[simp] theorem residueCellEquiv_val (μ : YoungDiagram) {N : ℕ} (hN : 0 < N)
    (r : Fin N) (c : StandardCell μ) :
    (residueCellEquiv μ hN (r, c)).val = (c.val.1, N * c.val.2 + r.val) :=
  rfl

variable (k : Type*) [CommRing k] (μ : YoungDiagram) {N : ℕ} (hN : 0 < N)

local notation "Q" => Plane k ⧸ diagramIdeal k μ
local notation "Qₙ" => Plane k ⧸ diagramIdeal k (stretch N μ)

/-- The stretched quotient is the sum of the original quotient over all column residues. -/
def quotientResidueEquiv : (Fin N → Q) ≃ₗ[k] Qₙ :=
  LinearEquiv.piCongrRight (fun _ => quotientCoefficients k μ) ≪≫ₗ
    (LinearEquiv.curry k k (Fin N) (StandardCell μ)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft k k (residueCellEquiv μ hN).symm ≪≫ₗ
    (quotientCoefficients k (stretch N μ)).symm

@[simp] theorem quotientCoefficients_residue (f : Fin N → Q) (r : Fin N)
    (c : StandardCell μ) :
    quotientCoefficients k (stretch N μ) (quotientResidueEquiv k μ hN f)
      (residueCellEquiv μ hN (r, c)) = quotientCoefficients k μ (f r) c := by
  simp [quotientResidueEquiv]

@[simp] theorem quotientCoefficients_residue_symm (p : Qₙ) (r : Fin N)
    (c : StandardCell μ) :
    quotientCoefficients k μ ((quotientResidueEquiv k μ hN).symm p r) c =
      quotientCoefficients k (stretch N μ) p (residueCellEquiv μ hN (r, c)) := by
  simp [quotientResidueEquiv]

/-- An input supported at one residue sends each monomial to the corresponding
stretched standard monomial. -/
theorem quotientResidueEquiv_single_monomial (r : Fin N) (c : StandardCell μ) (a : k) :
    quotientResidueEquiv k μ hN
      (Pi.single r (Ideal.Quotient.mk (diagramIdeal k μ) (monomial (cellExponent c.val) a))) =
    Ideal.Quotient.mk (diagramIdeal k (stretch N μ))
      (monomial (cellExponent (residueCellEquiv μ hN (r, c)).val) a) := by
  apply (quotientCoefficients k (stretch N μ)).injective
  funext d
  obtain ⟨⟨s, e⟩, rfl⟩ := (residueCellEquiv μ hN).surjective d
  simp only [quotientCoefficients_residue, quotientCoefficients_monomial,
    cellExponent_injective.eq_iff, Subtype.coe_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : r = s
  · subst s
    simp [cellExponent_injective.eq_iff]
  · simp [h]

/-- The residue-`r` summand is the quotient pullback multiplied by `x^r`. -/
theorem quotientResidueEquiv_single (r : Fin N) (p : Q) :
    quotientResidueEquiv k μ hN (Pi.single r p) =
      (X (0 : Fin 2) : Plane k) ^ (r : ℕ) • horizontalQuotientMap k N μ p := by
  let lhs : Q →ₗ[k] Qₙ :=
    (quotientResidueEquiv k μ hN).toLinearMap.comp (LinearMap.single k (fun _ : Fin N => Q) r)
  let rhs : Q →ₗ[k] Qₙ :=
    (Algebra.lsmul k k Qₙ ((X (0 : Fin 2) : Plane k) ^ (r : ℕ))).comp
      (horizontalQuotientMap k N μ).toLinearMap
  have he : lhs = rhs := by
    apply (standardMonomialBasis k μ).ext
    intro c
    change quotientResidueEquiv k μ hN (Pi.single r (standardMonomialBasis k μ c)) =
      (X (0 : Fin 2) : Plane k) ^ (r : ℕ) •
        horizontalQuotientMap k N μ (standardMonomialBasis k μ c)
    rw [standardMonomialBasis_apply, quotientResidueEquiv_single_monomial,
      horizontalQuotientMap_monomial, X_pow_eq_monomial, smul_quotient_monomial, one_mul]
    have hexp :
        cellExponent (residueCellEquiv μ hN (r, c)).val =
          Finsupp.single (0 : Fin 2) (r : ℕ) +
            cellExponent (cellExponent c.val 1, N * cellExponent c.val 0) := by
      ext i
      fin_cases i <;> simp [Finsupp.add_apply, Nat.add_comm]
    rw [hexp]
  exact congrArg (fun f : Q →ₗ[k] Qₙ => f p) he

/-- The residue product is sent to the sum of the corresponding shifted pullbacks. -/
theorem quotientResidueEquiv_sum (f : Fin N → Q) :
    quotientResidueEquiv k μ hN f =
      ∑ r : Fin N, (X (0 : Fin 2) : Plane k) ^ (r : ℕ) • horizontalQuotientMap k N μ (f r) := by
  have hsum : (∑ r : Fin N, Pi.single r (f r)) = f := by
    funext r
    simp [Pi.single_apply]
  calc
    quotientResidueEquiv k μ hN f =
        quotientResidueEquiv k μ hN (∑ r : Fin N, Pi.single r (f r)) := by rw [hsum]
    _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun r _ => quotientResidueEquiv_single k μ hN r (f r)

/-- The quotient map intertwines scalar multiplication with horizontal pullback. -/
theorem horizontalQuotientMap_smul (a : Plane k) (p : Q) :
    horizontalQuotientMap k N μ (a • p) =
      horizontalMap k N a • horizontalQuotientMap k N μ p := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective p
  change horizontalQuotientMap k N μ (Ideal.Quotient.mk (diagramIdeal k μ) (a * f)) =
    horizontalMap k N a • horizontalQuotientMap k N μ (Ideal.Quotient.mk (diagramIdeal k μ) f)
  rw [horizontalQuotientMap_mk, map_mul, horizontalQuotientMap_mk]
  rfl

/-- Multiplication by a pulled-back polynomial acts componentwise in the residue decomposition. -/
theorem quotientResidueEquiv_smul (a : Plane k) (f : Fin N → Q) :
    quotientResidueEquiv k μ hN (a • f) =
      horizontalMap k N a • quotientResidueEquiv k μ hN f := by
  rw [quotientResidueEquiv_sum, quotientResidueEquiv_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Pi.smul_apply, horizontalQuotientMap_smul, smul_comm]

end QtSelection.Geometry.Replication
