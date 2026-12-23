import QtSelection.Macdonald.FirstOrder
import QtSelection.Macdonald.Stability
import QtSelection.Macdonald.StructureDerivative.CoefficientJet
import QtSelection.FirstOrder.Phi

/-!
# First-order evaluation of the Macdonald basis

The regular Macdonald lift has its Schur polynomial as constant term.
Its actual product expansion survives first-order diagonal evaluation.
The degree indexing used here includes every partition in the stable range.
-/

noncomputable section

namespace QtSelection.Macdonald

open PartitionDivision.Macdonald FirstOrder MvPolynomial YoungDiagram
open TrivSqZeroExt (fstHom fst)

attribute [local instance] RingHom.ker_isPrime

variable {N d e : ℕ}

/-- The fixed-variable vector associated to a partition. -/
def partitionIndex (N : ℕ) (p : d.Partition) : Nat.PartitionVector N :=
  partitionVectorOfDiagram N (ofPartition p)

theorem colLen_zero_le_card (D : YoungDiagram) : D.colLen 0 ≤ D.card := by
  rw [YoungDiagram.colLen_eq_card, YoungDiagram.card, YoungDiagram.col]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem youngDiagram_partitionIndex (h : d ≤ N) (p : d.Partition) :
    youngDiagram (partitionIndex N p) = ofPartition p := by
  apply youngDiagram_partitionVectorOfDiagram
  exact (colLen_zero_le_card _).trans ((card_ofPartition p).le.trans h)

/-- The size of the diagram represented by a finite row vector is its degree. -/
theorem card_youngDiagram_eq_partitionVectorDegree (v : Nat.PartitionVector N) :
    (youngDiagram v).card = partitionVectorDegree v := by
  let D := youngDiagram v
  have hrows : ∀ c ∈ D.cells, c.1 ∈ Finset.range N := by
    intro c hc
    have hpos : c.1 < D.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (D.up_left_mem (le_refl _) (Nat.zero_le _) hc)
    exact Finset.mem_range.mpr (hpos.trans_le (colLen_zero_youngDiagram_le v))
  change D.cells.card = _
  rw [Finset.card_eq_sum_card_fiberwise hrows, partitionVectorDegree]
  calc
    _ = ∑ i ∈ Finset.range N, D.rowLen i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun i _ => rowLen_youngDiagram v i)

theorem degree_partitionIndex (h : d ≤ N) (p : d.Partition) :
    partitionVectorDegree (partitionIndex N p) = d := by
  rw [← card_youngDiagram_eq_partitionVectorDegree, youngDiagram_partitionIndex h,
    card_ofPartition]

theorem partitionIndex_youngDiagram (v : Nat.PartitionVector N) :
    partitionVectorOfDiagram N (youngDiagram v) = v := by
  apply Nat.PartitionVector.ext
  intro i
  exact rowLen_youngDiagram v i

theorem partitionIndex_injective (h : d ≤ N) :
    Function.Injective (partitionIndex N (d := d)) := by
  intro x y hxy
  apply ofPartition_injective
  rw [← youngDiagram_partitionIndex h x, ← youngDiagram_partitionIndex h y, hxy]

/-- The degree-bounded alphabet records every fixed-size partition as a padded row vector. -/
def stablePartitionVectorEquiv (h : d ≤ N) :
    d.Partition ≃ {v : Nat.PartitionVector N // partitionVectorDegree v = d} where
  toFun p := ⟨partitionIndex N p, degree_partitionIndex h p⟩
  invFun v := (youngDiagram v.1).toPartition
    ((card_youngDiagram_eq_partitionVectorDegree v.1).trans v.2)
  left_inv p := by
    apply ofPartition_injective
    rw [ofPartition_toPartition, youngDiagram_partitionIndex h]
  right_inv v := by
    apply Subtype.ext
    change partitionVectorOfDiagram N (ofPartition _) = v.1
    rw [ofPartition_toPartition, partitionIndex_youngDiagram]

/-- Macdonald's rationally regular lift, after first-order diagonal evaluation. -/
def macdonaldJet (v : Nat.PartitionVector N) : DualNumber (MvPolynomial (Fin N) DiagonalField) :=
  splitDualCoefficients <|
    MvPolynomial.map (jet.comp diagonalLocalEquiv.toRingEquiv.toRingHom)
      (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero v :
        MvPolynomial (Fin N) DiagonalLocalRing)

theorem macdonaldJet_fst (v : Nat.PartitionVector N) :
    (macdonaldJet v).fst = schurVec DiagonalField v := by
  rw [macdonaldJet, splitDualCoefficients_fst, MvPolynomial.map_map]
  have h : (fstHom DiagonalField DiagonalField DiagonalField).toRingHom.comp
      (jet.comp diagonalLocalEquiv.toRingEquiv.toRingHom) =
        residueFieldEquiv.toRingEquiv.toRingHom.comp (specializationHom diagonalSpecialization) :=
    RingHom.ext residue_diagonalLocalEquiv
  rw [h, ← MvPolynomial.map_map, specialize_liftBasis_diagonal, map_schurVec]

/-- The Schur polynomial of a partition in the chosen finite alphabet. -/
def schurAt (N : ℕ) (p : d.Partition) : MvPolynomial (Fin N) DiagonalField :=
  TauCeti.diagramSchurPoly N DiagonalField (ofPartition p)

theorem schurVec_partitionIndex (h : d ≤ N) (p : d.Partition) :
    schurVec DiagonalField (partitionIndex N p) = schurAt N p := by
  rw [schurVec, schurAt, youngDiagram_partitionIndex h]

private theorem liftBasis_mul_sum {lam mu : Nat.PartitionVector N}
    (h : partitionVectorDegree lam + partitionVectorDegree mu ≤ N) :
    (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero lam :
      MvPolynomial (Fin N) DiagonalLocalRing) *
      (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero mu :
        MvPolynomial (Fin N) DiagonalLocalRing) =
      ∑ κ : (partitionVectorDegree lam + partitionVectorDegree mu).Partition,
        liftCoeff diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero
          lam mu (partitionIndex N κ) •
        (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero
          (partitionIndex N κ) : MvPolynomial (Fin N) DiagonalLocalRing) := by
  classical
  let deg := partitionVectorDegree lam + partitionVectorDegree mu
  let I := {v : Nat.PartitionVector N // partitionVectorDegree v = deg}
  let _ : Fintype I := Fintype.ofFinite I
  let E := stablePartitionVectorEquiv (N := N) (d := deg) h
  apply MvPolynomial.map_injective (algebraMap DiagonalLocalRing CoefficientField)
    (algebraMap_localization_fractionRing_injective diagonalSpecialization)
  simp only [map_mul, map_liftBasis, coe_basis, map_sum, map_smul_eq_smul_map, algebraMap_liftCoeff]
  have hsum :
      (∑ i : I, structureCoeff lam mu i.1 • macdonaldP i.1) =
        macdonaldP lam * macdonaldP mu := by
    have hb := (macdonaldPBasis N deg).sum_repr (homogeneousProduct lam mu)
    have hval := congrArg (fun p : symmetricHomogeneousSubmodule CoefficientField (Fin N) deg =>
      (p : MvPolynomial (Fin N) CoefficientField)) hb
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, coe_macdonaldPBasis] at hval
    change _ = macdonaldP lam * macdonaldP mu at hval
    rw [← hval]
    apply Finset.sum_congr rfl
    intro i _
    rw [structureCoeff_eq_homogeneous_coord lam mu i]
  exact (Equiv.sum_comp E (fun i => structureCoeff lam mu i.1 • macdonaldP i.1)).trans hsum |>.symm

/-- The actual regular structure coefficients occur in the first-order product expansion. -/
theorem macdonaldJet_mul_sum (h : d + e ≤ N) (lam : d.Partition) (mu : e.Partition) :
    macdonaldJet (partitionIndex N lam) * macdonaldJet (partitionIndex N mu) =
      ∑ κ : (d + e).Partition,
        mapCoefficients (A := MvPolynomial (Fin N) DiagonalField)
          (jet (structureCoeffDiagonal (partitionIndex N lam) (partitionIndex N mu)
            (partitionIndex N κ))) * macdonaldJet (partitionIndex N κ) := by
  have hd : d ≤ N := (Nat.le_add_right _ _).trans h
  have he : e ≤ N := (Nat.le_add_left _ _).trans h
  let vl := partitionIndex N lam
  let vm := partitionIndex N mu
  have hdeg : partitionVectorDegree vl + partitionVectorDegree vm = d + e := by
    rw [degree_partitionIndex hd lam, degree_partitionIndex he mu]
  have hraw := liftBasis_mul_sum (lam := vl) (mu := vm) (hdeg ▸ h)
  rw [hdeg] at hraw
  let F := splitDualCoefficients.comp
    (MvPolynomial.map (jet.comp diagonalLocalEquiv.toRingEquiv.toRingHom) :
      MvPolynomial (Fin N) DiagonalLocalRing →+* MvPolynomial (Fin N) (DualNumber DiagonalField))
  have hFC (c : DiagonalLocalRing) :
      F (C c) = mapCoefficients (A := MvPolynomial (Fin N) DiagonalField)
        (jet (diagonalLocalEquiv c)) := by
    change splitDualCoefficients ((MvPolynomial.map
      (jet.comp diagonalLocalEquiv.toRingEquiv.toRingHom)) (C c)) = _
    rw [map_C, splitDualCoefficients_C]
    apply TrivSqZeroExt.ext <;>
      simp [mapCoefficients, MvPolynomial.algebraMap_eq]
  have hjet := congrArg F hraw
  simp only [map_mul, map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, hFC] at hjet
  exact hjet

end QtSelection.Macdonald
