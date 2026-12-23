import QtSelection.FirstOrder.HookProducts
import QtSelection.Macdonald.KernelJet.Generating
import PartitionDivision.Macdonald.Pairing

/-!
# Macdonald pairings on the diagonal local ring and its jet

The transition determinant of the generating basis is a unit on the diagonal.
The defining duality between the generating and monomial bases proves compatibility
of the pairing with both the generic coefficient field and the dual-number jet.
-/

noncomputable section

namespace QtSelection.Macdonald.KernelJet

open MvPolynomial FirstOrder TauCeti TrivSqZeroExt

section Local

/-- The parameter q in the diagonal local ring. -/
def localQ : DiagonalLocal := algebraMap ParameterPolynomial DiagonalLocal (X 0)

/-- The parameter t in the diagonal local ring. -/
def localT : DiagonalLocal := algebraMap ParameterPolynomial DiagonalLocal (X 1)

@[simp]
theorem jet_localQ : jet localQ = parts RatFunc.X 0 := by
  simp [localQ]

@[simp]
theorem jet_localT : jet localT = parts RatFunc.X RatFunc.X := by
  simp [localT]

@[simp]
theorem toParameterField_localQ : toParameterField localQ = algebraMap ParameterPolynomial QTField (X 0) := by
  rw [localQ, toParameterField, IsLocalization.lift_eq]

@[simp]
theorem toParameterField_localT : toParameterField localT = algebraMap ParameterPolynomial QTField (X 1) := by
  rw [localT, toParameterField, IsLocalization.lift_eq]

@[simp]
theorem residue_algebraMap (p : ParameterPolynomial) :
    residue (algebraMap ParameterPolynomial DiagonalLocal p) = polynomialResidue p := by
  simp [residue, polynomialResidue]

@[simp]
theorem residue_localQ : residue localQ = RatFunc.X := by simp [localQ]
@[simp]
theorem residue_localT : residue localT = RatFunc.X := by simp [localT]

/-- Denominators of the Macdonald generating functions are units along the diagonal. -/
theorem isUnit_localQ_deformation (k : ℕ) : IsUnit (1 - localQ ^ (k + 1)) := by
  have hd : (1 - (X 0 : ParameterPolynomial) ^ (k + 1)) ∈ diagonalDenominators := by
    rw [mem_diagonalDenominators, map_sub, map_pow, map_one, polynomialResidue_X]
    exact one_sub_x_pow_ne_zero _ (Nat.succ_pos _)
  simpa [localQ] using IsLocalization.map_units DiagonalLocal
    (⟨_, hd⟩ : diagonalDenominators)

/-- A regular fraction whose residue is nonzero is a unit in the diagonal localization. -/
theorem isUnit_of_residue_ne_zero (v : DiagonalLocal) (hv : residue v ≠ 0) :
    IsUnit v := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj diagonalDenominators v
  have hne : polynomialResidue a ≠ 0 := by
    intro ha
    have h := congrArg residue hab
    simp only [map_mul, residue_algebraMap, ha] at h
    exact mul_ne_zero hv ((mem_diagonalDenominators _).mp b.2) h
  have hu := IsLocalization.map_units DiagonalLocal
    (⟨a, (mem_diagonalDenominators _).mpr hne⟩ : diagonalDenominators)
  have hm : IsUnit (v * algebraMap ParameterPolynomial DiagonalLocal b.1) := hab ▸ hu
  exact isUnit_of_mul_isUnit_left hm

private theorem macdonaldGCoeff_diag (k : ℕ) :
    macdonaldGCoeff (RatFunc.X : DiagonalField) RatFunc.X k = 1 := by
  rw [macdonaldGCoeff]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← pow_succ', Ring.mul_inverse_cancel]
  exact isUnit_iff_ne_zero.mpr (one_sub_x_pow_ne_zero _ (Nat.succ_pos _))

private theorem macdonaldGPart_diag {d : ℕ} (N : ℕ) (μ : d.Partition) :
    macdonaldGPart (Fin N) (RatFunc.X : DiagonalField) RatFunc.X μ =
      macdonaldGPart (Fin N) (0 : DiagonalField) 0 μ := by
  have hg (n : ℕ) : macdonaldG (Fin N) (RatFunc.X : DiagonalField) RatFunc.X n =
      macdonaldG (Fin N) (0 : DiagonalField) 0 n := by
    apply MvPolynomial.ext
    intro a
    simp only [coeff_macdonaldG, macdonaldGCoeff_diag, macdonaldGCoeff_zero_zero]
  simp only [macdonaldGPart, hg]

private theorem macdonaldGFamily_diag (N d : ℕ) :
    macdonaldGFamily (Fin N) (RatFunc.X : DiagonalField) RatFunc.X d =
      macdonaldGFamily (Fin N) (0 : DiagonalField) 0 d := by
  funext i
  exact Subtype.ext (macdonaldGPart_diag N i.1)

/-- The generating-basis transition is invertible on the diagonal local ring. -/
theorem isUnit_det_macdonaldGFamily_local (N d : ℕ) :
    IsUnit ((msymmBasis (Fin N) DiagonalLocal d).det
      (macdonaldGFamily (Fin N) localQ localT d)) := by
  apply isUnit_of_residue_ne_zero
  rw [map_det_macdonaldGFamily residue isUnit_localQ_deformation, residue_localQ,
    residue_localT, macdonaldGFamily_diag]
  exact (isUnit_iff_ne_zero.mp isUnit_det_macdonaldGFamily_zero_zero)

/-- The generating-basis transition stays invertible under first-order specialization. -/
theorem isUnit_det_macdonaldGFamily_jet (N d : ℕ) :
    IsUnit ((msymmBasis (Fin N) (DualNumber DiagonalField) d).det
      (macdonaldGFamily (Fin N) (parts RatFunc.X 0) (parts RatFunc.X RatFunc.X) d)) := by
  have hu := (isUnit_det_macdonaldGFamily_local N d).map jet
  rw [map_det_macdonaldGFamily jet isUnit_localQ_deformation, jet_localQ, jet_localT] at hu
  exact hu

end Local

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Apply a coefficient homomorphism to a symmetric homogeneous polynomial. -/
def mapHomogeneous (N d : ℕ) (f : R →+* S) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) R d →ₛₗ[f]
      TauCeti.symmetricHomogeneousSubmodule (Fin N) S d where
  toFun p := ⟨MvPolynomial.map f p.1, by
    have h := TauCeti.mem_symmetricHomogeneousSubmodule.mp p.2
    exact TauCeti.mem_symmetricHomogeneousSubmodule.mpr ⟨h.1.map f, h.2.map f⟩⟩
  map_add' x y := Subtype.ext (map_add (MvPolynomial.map f) x.1 y.1)
  map_smul' c f' := Subtype.ext (by simp [smul_eq_C_mul, map_mul, map_C])

/-- Basis coordinates commute with semilinear maps that transport all basis vectors. -/
theorem repr_map_of_basis {ι V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module S W] (b : Module.Basis ι R V)
    (c : Module.Basis ι S W) (f : R →+* S) (e : V →ₛₗ[f] W)
    (h : ∀ i, e (b i) = c i) (x : V) (i : ι) :
    c.repr (e x) i = f (b.repr x i) := by
  have hlin : (c.coord i).comp e = f.toSemilinearMap.comp (b.coord i) := by
    apply b.ext
    intro j
    change c.repr (e (b j)) i = f (b.repr (b j) i)
    rw [h j, Module.Basis.repr_self, Module.Basis.repr_self]
    classical
    by_cases hij : j = i <;> simp [hij]
  exact DFunLike.congr_fun hlin x

/-- The Macdonald pairing commutes with base change when the generating-basis determinants
and the generating-function denominators are units. -/
theorem map_macdonaldPairing (N d : ℕ) (f : R →+* S) {q t : R}
    (hq : ∀ k, IsUnit (1 - q ^ (k + 1)))
    (hs : IsUnit ((msymmBasis (Fin N) R d).det (macdonaldGFamily (Fin N) q t d)))
    (ht : IsUnit ((msymmBasis (Fin N) S d).det (macdonaldGFamily (Fin N) (f q) (f t) d)))
    (p p' : TauCeti.symmetricHomogeneousSubmodule (Fin N) R d) :
    f (macdonaldPairing hs p p') =
      macdonaldPairing ht (mapHomogeneous N d f p) (mapHomogeneous N d f p') := by
  classical
  rw [macdonaldPairing_apply, macdonaldPairing_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, ← repr_map_of_basis (macdonaldGBasisOfIsUnit hs)
      (macdonaldGBasisOfIsUnit ht) f (mapHomogeneous N d f) _ p,
    ← repr_map_of_basis (msymmBasis (Fin N) R d)
      (msymmBasis (Fin N) S d) f (mapHomogeneous N d f) _ p']
  · intro j
    apply Subtype.ext
    change MvPolynomial.map f ((msymmBasis (Fin N) R d j : MvPolynomial (Fin N) R)) = _
    simp only [coe_msymmBasis, msymm, map_sum, map_multiset_prod, Multiset.map_map,
      Function.comp_apply, map_X]
  · intro j
    apply Subtype.ext
    change MvPolynomial.map f ((macdonaldGBasisOfIsUnit hs j : MvPolynomial (Fin N) R)) = _
    simp only [coe_macdonaldGBasisOfIsUnit, coe_macdonaldGFamily, map_macdonaldGPart f hq]

end BaseChange

abbrev localPairing (N d : ℕ) :=
  macdonaldPairing (isUnit_det_macdonaldGFamily_local N d)
abbrev jetPairing (N d : ℕ) :=
  macdonaldPairing (isUnit_det_macdonaldGFamily_jet N d)

theorem jet_localPairing (N d : ℕ)
    (p p' : TauCeti.symmetricHomogeneousSubmodule (Fin N) DiagonalLocal d) :
    jet (localPairing N d p p') =
      jetPairing N d (mapHomogeneous N d jet p) (mapHomogeneous N d jet p') := by
  have h := (isUnit_det_macdonaldGFamily_local N d).map jet
  rw [map_det_macdonaldGFamily jet isUnit_localQ_deformation] at h
  have hm := map_macdonaldPairing N d jet isUnit_localQ_deformation
    (isUnit_det_macdonaldGFamily_local N d) h p p'
  simpa only [jet_localQ, jet_localT] using hm

/-- The generic pairing over the fraction field of the two parameters. -/
abbrev genericPairing (N d : ℕ) :=
  macdonaldPairing (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := d))

theorem toParameterField_localPairing (N d : ℕ)
    (p p' : TauCeti.symmetricHomogeneousSubmodule (Fin N) DiagonalLocal d) :
    toParameterField (localPairing N d p p') =
      genericPairing N d
        (mapHomogeneous N d toParameterField p) (mapHomogeneous N d toParameterField p') := by
  have h := (isUnit_det_macdonaldGFamily_local N d).map toParameterField
  rw [map_det_macdonaldGFamily toParameterField isUnit_localQ_deformation] at h
  have hm := map_macdonaldPairing N d toParameterField isUnit_localQ_deformation
    (isUnit_det_macdonaldGFamily_local N d) h p p'
  simpa only [toParameterField_localQ, toParameterField_localT] using hm

end QtSelection.Macdonald.KernelJet
