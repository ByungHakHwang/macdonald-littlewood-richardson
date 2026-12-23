import QtSelection.Upstream.TauCeti.LittlewoodRichardson
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Littlewood–Richardson coefficients in the finite Schur basis
-/

open MvPolynomial TauCeti YoungDiagram

namespace QtSelection.LR

/-- Littlewood–Richardson coefficients as cardinalities of the skew lattice-word tableaux. -/
noncomputable def coefficient (lam mu nu : YoungDiagram) : ℕ :=
  Nat.card (LRTableau lam nu mu)

/-- The output degree of any nonzero classical structure coefficient is the sum of the inputs. -/
theorem coefficient_eq_zero_of_card_ne {lam mu nu : YoungDiagram}
    (h : nu.card ≠ lam.card + mu.card) : coefficient lam mu nu = 0 := by
  let : IsEmpty (LRTableau lam nu mu) := ⟨fun T => h T.card_eq⟩

  exact Nat.card_of_isEmpty

/-- The coefficient vanishes unless the first input lies in the output. -/
theorem coefficient_eq_zero_of_not_le {lam mu nu : YoungDiagram} (h : ¬ lam ≤ nu) :
    coefficient lam mu nu = 0 :=
  @Nat.card_of_isEmpty _ (isEmpty_lrTableau_of_not_le h)

/-- Only output partitions that fit in the finite alphabet contribute to a product. -/
theorem diagramSchurPoly_mul_eq_sum {N : ℕ} {R : Type*} [CommSemiring R]
    (lam mu : YoungDiagram) :
    diagramSchurPoly N R lam * diagramSchurPoly N R mu =
      ∑ nu : {p : (lam.card + mu.card).Partition // (ofPartition p).colLen 0 ≤ N},
        coefficient lam mu (ofPartition nu.1) • diagramSchurPoly N R (ofPartition nu.1) := by
  classical
  change _ = ∑ nu : {p : (lam.card + mu.card).Partition // (ofPartition p).colLen 0 ≤ N},
    Nat.card (LRTableau lam (ofPartition nu.1) mu) • diagramSchurPoly N R (ofPartition nu.1)
  rw [diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau,
    ← Fintype.sum_subtype_add_sum_subtype
      (fun p : (lam.card + mu.card).Partition => (ofPartition p).colLen 0 ≤ N)]
  have hzero : (∑ i : {p : (lam.card + mu.card).Partition // ¬(ofPartition p).colLen 0 ≤ N},
      Nat.card (LRTableau lam (ofPartition i.1) mu) • diagramSchurPoly N R (ofPartition i.1)) = 0 :=
    Fintype.sum_eq_zero _ fun i => by
      rw [diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp i.2), smul_zero]
  rw [hzero, add_zero]

/-- Schur polynomials multiply with Littlewood–Richardson coefficients in any finite alphabet. -/
theorem schurPoly_mul_eq_sum {σ R : Type*} [Fintype σ] [CommSemiring R]
    {m n : ℕ} (lam : m.Partition) (mu : n.Partition) :
    schurPoly σ R lam * schurPoly σ R mu =
      ∑ nu : (m + n).Partition,
        coefficient (ofPartition lam) (ofPartition mu) (ofPartition nu) • schurPoly σ R nu := by
  have h := diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
    (N := Fintype.card σ) (R := R) (ofPartition lam) (ofPartition mu)
  rw [card_ofPartition lam, card_ofPartition mu] at h

  have h' := congrArg (rename (Fintype.equivFin σ).symm) h
  simpa only [map_mul, map_sum, map_nsmul, ← schurPoly_eq_rename, coefficient] using h'

private theorem ofPartition_degree_cast {a b : ℕ} (h : a = b) (p : a.Partition) :
    ofPartition (Equiv.cast (congrArg Nat.Partition h) p) = ofPartition p := by
  subst b
  rfl

private theorem schurPoly_degree_cast {σ : Type*} [Fintype σ] {a b : ℕ} (h : a = b)
    (p : a.Partition) : schurPoly σ ℤ (Equiv.cast (congrArg Nat.Partition h) p) = schurPoly σ ℤ p := by
  subst b
  rfl

/-- The two input diagrams can be exchanged in a classical LR coefficient. -/
theorem coefficient_comm (D E F : YoungDiagram) : coefficient D E F = coefficient E D F := by
  classical
  by_cases hSize : F.card = D.card + E.card
  · let n := D.card + E.card
    let w : n.Partition ≃ (E.card + D.card).Partition :=
      Equiv.cast (congrArg Nat.Partition (Nat.add_comm D.card E.card))
    have hW (p : n.Partition) : ofPartition (w p) = ofPartition p :=
      ofPartition_degree_cast (Nat.add_comm D.card E.card) p
    have hSchur (p : n.Partition) : schurPoly (Fin n) ℤ (w p) = schurPoly (Fin n) ℤ p :=
      schurPoly_degree_cast (Nat.add_comm D.card E.card) p
    have hLeft := schurPoly_mul_eq_sum (σ := Fin n) (R := ℤ) (D.toPartition rfl) (E.toPartition rfl)
    have hRight := schurPoly_mul_eq_sum (σ := Fin n) (R := ℤ) (E.toPartition rfl) (D.toPartition rfl)
    simp only [ofPartition_toPartition] at hLeft hRight
    have hReindex := w.sum_comp (fun p ↦ coefficient E D (ofPartition p) • schurPoly (Fin n) ℤ p)
    simp only [hW, hSchur] at hReindex
    have hEq :
        (∑ p : n.Partition, coefficient D E (ofPartition p) • schurPoly (Fin n) ℤ p) =
        ∑ p : n.Partition, coefficient E D (ofPartition p) • schurPoly (Fin n) ℤ p :=
      hLeft.symm.trans ((mul_comm _ _).trans (hRight.trans hReindex.symm))
    have hLI : LinearIndependent ℤ (schurPoly (Fin n) ℤ : n.Partition → _) :=
      linearIndependent_schurPoly (by simp)
    let p : n.Partition := F.toPartition hSize
    have hp : ofPartition p = F := ofPartition_toPartition hSize
    have h := Fintype.linearIndependent_iffₛ.mp hLI
      (fun p ↦ (coefficient D E (ofPartition p) : ℤ)) (fun p ↦ (coefficient E D (ofPartition p) : ℤ))
      (by simpa only [Nat.cast_smul_eq_nsmul] using hEq) p
    rw [hp] at h
    exact_mod_cast h
  · rw [coefficient_eq_zero_of_card_ne hSize, coefficient_eq_zero_of_card_ne (by rwa [Nat.add_comm])]


end QtSelection.LR
