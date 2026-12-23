import QtSelection.Geometry.Character.GradedRegularTrace
import QtSelection.Geometry.Column.ElementaryRegular
import QtSelection.Geometry.Column.PolynomialTraceCycleType

/-!
# The graded trace of the ordinary coinvariant algebra

The degree factors of the elementary symmetric polynomials multiply the graded
trace of polynomial relabelling. Its cycle factors cancel those of the
polynomial representation.
-/

noncomputable section

open QtSelection.Geometry.Character

namespace QtSelection.Geometry.Column

variable (K : Type*) [Field K] (n : ℕ)

/-- Permuting the variables preserves the ideal of positive elementary symmetric polynomials. -/
theorem coinvariantIdeal_mapsTo_rename (σ : Equiv.Perm (Fin n)) :
    Set.MapsTo (MvPolynomial.rename (R := K) σ) (coinvariantIdeal K n) (coinvariantIdeal K n) := by
  change coinvariantIdeal K n ≤ (coinvariantIdeal K n).comap (MvPolynomial.rename σ).toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change MvPolynomial.rename σ (MvPolynomial.esymm (Fin n) K (i.val + 1)) ∈ coinvariantIdeal K n
  rw [MvPolynomial.rename_esymm (Fin n) K (i.val + 1) σ]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The degree-`d` subspace of the coinvariant algebra. -/
abbrev coinvariantHomogeneousPiece (d : ℕ) : Submodule K (Coinvariant K n) :=
  gradedQuotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) K) (coinvariantIdeal K n) d

private theorem rename_mapsTo_homogeneous (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    Set.MapsTo (MvPolynomial.rename (R := K) σ) (MvPolynomial.homogeneousSubmodule (Fin n) K d)
      (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
  fun _ hp ↦ MvPolynomial.IsHomogeneous.rename_isHomogeneous hp

/-- The permutation action induced on each degree of the coinvariant algebra. -/
def coinvariantHomogeneousRename (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    Module.End K (coinvariantHomogeneousPiece K n d) :=
  gradedQuotientPieceAction (MvPolynomial.homogeneousSubmodule (Fin n) K) (MvPolynomial.rename σ)
    (rename_mapsTo_homogeneous K n σ) (coinvariantIdeal K n)
    (coinvariantIdeal_mapsTo_rename K n σ) d

/-- The series of degreewise traces on the coinvariant algebra. -/
def coinvariantTraceSeries (σ : Equiv.Perm (Fin n)) : PowerSeries K :=
  PowerSeries.mk fun d ↦ LinearMap.trace K _ (coinvariantHomogeneousRename K n σ d)

@[simp]
theorem coeff_coinvariantTraceSeries (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    PowerSeries.coeff d (coinvariantTraceSeries K n σ) =
      LinearMap.trace K _ (coinvariantHomogeneousRename K n σ d) :=
  PowerSeries.coeff_mk _ _

private theorem esymm_mem_homogeneousSubmodule (d : ℕ) :
    MvPolynomial.esymm (Fin n) K d ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d := by
  unfold MvPolynomial.esymm
  apply Submodule.sum_mem
  intro s hs
  have hc := (Finset.mem_powersetCard.mp hs).2
  have hprod := MvPolynomial.IsHomogeneous.prod s (MvPolynomial.X (R := K)) (fun _ ↦ 1)
    (fun i _ ↦ MvPolynomial.isHomogeneous_X K i)
  simpa [hc] using hprod

/-- Invariant regular homogeneous elementary equations give the coinvariant
trace by multiplying the polynomial trace by their degree factors. -/
theorem coinvariantTraceSeries_eq (σ : Equiv.Perm (Fin n)) :
    coinvariantTraceSeries K n σ =
      (∏ i : Fin n, (1 - PowerSeries.X ^ (i.val + 1))) *
        homogeneousRenameTraceSeries σ K := by
  let P := MvPolynomial.homogeneousSubmodule (Fin n) K
  let L := List.ofFn fun i : Fin n ↦ (i.val + 1, MvPolynomial.esymm (Fin n) K (i.val + 1))
  let : GradedAlgebra P := MvPolynomial.gradedAlgebra
  let (d : ℕ) : FiniteDimensional K (P d) := Module.Finite.of_basis (homogeneousMonomialBasis K d)
  have hmap : L.map Prod.snd = List.ofFn (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) K (i.val + 1)) :=
    List.map_ofFn
  have hideal : coinvariantIdeal K n = Ideal.ofList (L.map Prod.snd) := by
    rw [hmap]
    exact coinvariantIdeal_eq_ofList K n
  have hhom : ∀ a ∈ L, a.2 ∈ P a.1 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact esymm_mem_homogeneousSubmodule K n (i.val + 1)
  have hfix : ∀ a ∈ L, MvPolynomial.rename σ a.2 = a.2 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact MvPolynomial.rename_esymm (Fin n) K (i.val + 1) σ
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) K) (L.map Prod.snd) := by
    rw [hmap]
    exact coinvariantElementary_isWeaklyRegular K n
  let hf := rename_mapsTo_homogeneous K n σ
  let hI := coinvariantIdeal_mapsTo_rename K n σ
  change gradedQuotientTraceSeries P (MvPolynomial.rename σ) hf (coinvariantIdeal K n) hI = _
  rw [gradedQuotientTraceSeries_congr P (MvPolynomial.rename σ) hf hideal hI
    (mapsTo_idealOfList_of_fixed (MvPolynomial.rename σ) L hfix)]
  rw [gradedQuotientTraceSeries_ofList P (MvPolynomial.rename σ) hf L hhom hfix hreg]
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- The permutation cycle denominator times the graded coinvariant trace is
the product of the elementary degree factors. -/
theorem cycleFactors_mul_coinvariantTraceSeries (σ : Equiv.Perm (Fin n)) :
    (∏ c, (1 - PowerSeries.X ^ permutationCycleLength σ c)) * coinvariantTraceSeries K n σ =
      ∏ i : Fin n, (1 - PowerSeries.X ^ (i.val + 1)) := by
  rw [coinvariantTraceSeries_eq, mul_left_comm, cycleFactors_mul_homogeneousRenameTraceSeries, mul_one]

end QtSelection.Geometry.Column
