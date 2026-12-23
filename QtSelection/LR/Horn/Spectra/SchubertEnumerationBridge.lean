import QtSelection.LR.Horn.Spectra.SchubertHornGenericFiniteness
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# From Schubert intersection numbers to the Horn criterion

This states the enumerative comparison with the tableau convention.
Generic finiteness and the already established globalization turn an
enumerative formula into the top-degree Schubert support comparison.
-/

noncomputable section

open Set

namespace QtSelection.LR.Horn

variable {n p q : ℕ}

/-- The set of common planes in three matrix frames for a split test. -/
def splitMatrixFlagPlanes (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (x : Fin 3 × Fin n × Fin n → ℂ) : Set (Submodule ℂ (Fin n → ℂ)) :=
  {W | Module.finrank ℂ W = p ∧ ∀ (j : Fin 3) (i : Fin p),
    splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
      ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA eB eC j i) (schubertFrameMatrix x j))}

/-- The top-degree enumerative formula in the upper Horn convention. -/
def TopDegreeSchubertIntersectionFormula (n : ℕ) : Prop :=
  ∀ {p q : ℕ} (eA eB eC : Fin p ⊕ Fin q ≃ Fin n), 0 < p → 0 < q →
    StrictMono (fun i ↦ eA (.inl i)) → StrictMono (fun i ↦ eB (.inl i)) →
    StrictMono (fun i ↦ eC (.inl i)) →
    (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card →
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : Fin 3 × Fin n × Fin n → ℂ, MvPolynomial.eval x f ≠ 0 →
        Nat.card (splitMatrixFlagPlanes eA eB eC x) =
          coefficient (pi (selectedSpectralSlots eA)) (pi (selectedSpectralSlots eB))
            (pi (selectedSpectralSlots eC))

private theorem matrixFlagKernel_eq_comap (S : Finset (Fin n)) (F : Matrix (Fin n) (Fin n) ℂ) :
    matrixFlagKernel S F = (flagCoordinateSubspace S).comap F.mulVecLin := by
  ext v
  rw [mem_matrixFlagKernel, Submodule.mem_comap, mem_flagCoordinateSubspace]
  rfl

private theorem nonempty_splitMatrixFlagPlanes_of_all_frames (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hInc : ∀ T : Fin 3 → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
      CoordinateFlagIncidence p (splitCoordinateFlagSteps eA eB eC) (splitCoordinateFlagDimensions p) T)
    (x : Fin 3 × Fin n × Fin n → ℂ) : (splitMatrixFlagPlanes eA eB eC x).Nonempty := by
  obtain ⟨W, hW, hBound⟩ := hInc (fun j ↦ (schubertFrameMatrix x j).mulVecLin)
  refine ⟨W, hW, fun j i ↦ ?_⟩
  rw [matrixFlagKernel_eq_comap]
  exact hBound j i

private theorem all_frames_of_positive_generic_count (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ) (hf : f ≠ 0)
    (hCount : ∀ x : Fin 3 × Fin n × Fin n → ℂ, MvPolynomial.eval x f ≠ 0 →
      0 < Nat.card (splitMatrixFlagPlanes eA eB eC x))
    (T : Fin 3 → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    CoordinateFlagIncidence p (splitCoordinateFlagSteps eA eB eC) (splitCoordinateFlagDimensions p) T := by
  let O := {x : Fin 3 × Fin n × Fin n → ℂ | MvPolynomial.eval x f ≠ 0}
  have hOpen : IsOpen O := isOpen_ne_fun (MvPolynomial.continuous_eval (p := f)) continuous_const
  have hNonempty : O.Nonempty := (dense_eval_ne_zero hf).nonempty
  apply coordinateFlagIncidence_of_open_matrix p _ _ hOpen hNonempty _ T
  intro x hx
  obtain ⟨W⟩ := (Nat.card_pos_iff.mp (hCount x hx)).1
  have hW := W.property
  refine ⟨W.val, hW.1, fun j i ↦ ?_⟩
  rw [← matrixFlagKernel_eq_comap]
  exact hW.2 j i

/-- The enumerative Schubert formula implies the top-degree Horn support
comparison for every proper index triple. -/
theorem topDegreeSchubertLR_of_intersectionFormula (hFormula : TopDegreeSchubertIntersectionFormula n) :
    TopDegreeSchubertLR n := by
  intro I J K hI hJ hp hProper hDegree
  constructor
  · intro hGeo
    obtain ⟨p, q, eA, eB, eC, hp₀, hq₀, hA, hB, hC, rfl, rfl, rfl, hInc⟩ := hGeo
    obtain ⟨f, hf, hF⟩ := hFormula eA eB eC hp₀ hq₀ hA hB hC hDegree
    obtain ⟨g, hg, hG⟩ := exists_principal_open_finite_splitCoordinateFlagPlanes eA eB eC hA hB hC hDegree
    obtain ⟨x, hx⟩ := (dense_eval_ne_zero (mul_ne_zero hf hg)).nonempty
    have hfg : MvPolynomial.eval x f * MvPolynomial.eval x g ≠ 0 := by
      change MvPolynomial.eval x (f*g) ≠ 0 at hx
      rwa [map_mul] at hx
    have hCount : 0 < Nat.card (splitMatrixFlagPlanes eA eB eC x) := by
      obtain ⟨W, hW⟩ := nonempty_splitMatrixFlagPlanes_of_all_frames eA eB eC hInc x
      exact Nat.card_pos_iff.mpr ⟨⟨⟨W, hW⟩⟩, hG x (mul_ne_zero_iff.mp hfg).2⟩
    rwa [hF x (mul_ne_zero_iff.mp hfg).1] at hCount
  · intro hCoeff
    let p := K.card
    let q := n-p
    have hq : 0 < q := Nat.sub_pos_of_lt hProper
    have hIc : Iᶜ.card = q := by simp only [Finset.card_compl, Fintype.card_fin, hI]; rfl
    have hJc : Jᶜ.card = q := by simp only [Finset.card_compl, Fintype.card_fin, hJ]; rfl
    have hKc : Kᶜ.card = q := by simp only [Finset.card_compl, Fintype.card_fin]; rfl
    let eA := orderedSplit I p q hI hIc
    let eB := orderedSplit J p q hJ hJc
    let eC := orderedSplit K p q rfl hKc
    have hA := strictMono_orderedSplit_inl I hI hIc
    have hB := strictMono_orderedSplit_inl J hJ hJc
    have hC := strictMono_orderedSplit_inl K rfl hKc
    have hSlotsA : selectedSpectralSlots eA = I := selectedSpectralSlots_orderedSplit I hI hIc
    have hSlotsB : selectedSpectralSlots eB = J := selectedSpectralSlots_orderedSplit J hJ hJc
    have hSlotsC : selectedSpectralSlots eC = K := selectedSpectralSlots_orderedSplit K rfl hKc
    have hD : (pi (selectedSpectralSlots eC)).card =
        (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card := by
      rwa [hSlotsA, hSlotsB, hSlotsC]
    obtain ⟨f, hf, hF⟩ := hFormula eA eB eC hp hq hA hB hC hD
    refine ⟨p, q, eA, eB, eC, hp, hq, hA, hB, hC, hSlotsA.symm, hSlotsB.symm, hSlotsC.symm, ?_⟩
    apply all_frames_of_positive_generic_count eA eB eC f hf
    intro x hx
    rwa [hF x hx, hSlotsA, hSlotsB, hSlotsC]

end QtSelection.LR.Horn
