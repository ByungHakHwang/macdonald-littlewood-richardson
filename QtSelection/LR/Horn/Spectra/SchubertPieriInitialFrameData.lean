import QtSelection.LR.Horn.Spectra.SchubertPieriInitialRowCoordinates
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialFiber

/-!
# A common coordinate frame for the initial specialization

One row permutation works at every retained frame in the family.
Column orderings can be chosen separately for all its candidate
branches while keeping this same row frame.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The rightmost column of a reordered block can be any prescribed pivot. -/
theorem exists_initialPieriColumnOrder (k : Fin p) :
    ∃ c : Fin (p-1) ⊕ Unit ≃ Fin p, c (.inr ()) = k := by
  classical
  let c₀ : Fin (p-1) ⊕ Unit ≃ Fin p := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    exact Nat.sub_add_cancel (Nat.zero_lt_of_lt k.isLt))
  refine ⟨c₀.trans (Equiv.swap (c₀ (.inr ())) k),?_⟩
  exact Equiv.swap_apply_left _ _

/-- With the original pivots and extra omitted rows fixed, one
permutation realizes the correct initial row subspace simultaneously
for every invertible retained frame. -/
theorem exists_initialPieriPermutedFrame (hp : p ≤ n) (hd : 0 < d) (hdN : d ≤ n-p)
    (a : Fin p → Fin n) (ha : StrictAnti a) (O : Finset (Fin n))
    (hO : Disjoint (Finset.univ.image a) O) (hCard : O.card = d-1) :
    let D := ((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding
    let q := n-p+1-d
    ∃ σ : Equiv.Perm (Fin n), (∀ i, σ i ∈ D ↔ i ∉ spectralPrefix n q) ∧
      ∀ F : Square n, F.det ≠ 0 →
        let G := σ.permMatrix ℂ * F
        G.det ≠ 0 ∧ (coordinateHead n q).comap G.mulVecLin =
          (flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ).comap
            ((pieriReverseRead n).comp F.mulVecLin) := by
  dsimp only
  let U := (Finset.univ.image a) ∪ O
  let D := U.map Fin.revPerm.toEmbedding
  let q := n-p+1-d
  have hD : D.card = n-q := by
    change (U.map Fin.revPerm.toEmbedding).card = _
    rw [Finset.card_map, show U = (Finset.univ.image a) ∪ O from rfl,
      Finset.card_union_of_disjoint hO, Finset.card_image_of_injective _ ha.injective,
      Finset.card_univ,Fintype.card_fin,hCard]
    dsimp only [q]
    omega
  obtain ⟨σ,hσ⟩ := exists_pieriInitialOmissionPermutation (q := q) (by dsimp only [q]; omega) D hD
  refine ⟨σ,hσ,fun F hF ↦ ⟨?_,?_⟩⟩
  · rw [Matrix.det_mul]
    have hP : IsUnit (σ.permMatrix ℂ) := by
      have h := (Group.isUnit σ⁻¹).map (Matrix.permMatrixHom (R := ℂ))
      simpa only [Matrix.permMatrixHom_apply,inv_inv] using h
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hP).ne_zero hF
  · change (coordinateHead n q).comap (σ.permMatrix ℂ * F).mulVecLin =
      (flagCoordinateSubspace Uᶜ).comap ((pieriReverseRead n).comp F.mulVecLin)
    rw [coordinateHead_comap_permutedFrame D σ hσ]
    ext v
    change (F.mulVecLin v ∈ flagCoordinateSubspace Dᶜ) ↔
      (pieriReverseRead n (F.mulVecLin v) ∈ flagCoordinateSubspace Uᶜ)
    rw [mem_flagCoordinateSubspace,mem_flagCoordinateSubspace]
    have hMem (i : Fin n) : i ∈ D ↔ i.rev ∈ U := by
      constructor
      · intro h
        obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
        have hEq : j.rev = i := he
        rwa [← hEq, Fin.rev_rev]
      · intro h
        exact Finset.mem_map.mpr ⟨i.rev,h,Fin.rev_rev i⟩
    constructor
    · intro h i hi
      rw [pieriReverseRead_apply]
      exact h i.rev (Finset.notMem_compl.mpr ((hMem i.rev).mpr
        (by simpa only [Fin.rev_rev] using Finset.notMem_compl.mp hi)))
    · intro h i hi
      have hm : i.rev ∈ U := (hMem i).mp (Finset.notMem_compl.mp hi)
      simpa only [pieriReverseRead_apply,Fin.rev_rev] using h i.rev (Finset.notMem_compl.mpr hm)

end QtSelection.LR.Horn
