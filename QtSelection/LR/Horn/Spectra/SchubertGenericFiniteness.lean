import QtSelection.LR.Horn.Spectra.SchubertCellIncidenceClosure
import QtSelection.LR.Horn.Spectra.SchubertFramePolynomial

/-!
# Generic finite fibers of top-degree head flag incidence

Each exact-position stratum of the incidence is covered by a polynomial
map. At the expected degree the number of parameters is at most the
dimension of matrix-frame space, so its generic fibers are finite.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)
variable {n r : ℕ}

/-- Prefix intersection inequalities give containment of the corresponding index diagrams. -/
theorem pi_le_of_prefix_card_le {I K : Finset (Fin n)} (hIK : I.card = K.card)
    (h : ∀ a ≤ n, (K ∩ spectralPrefix n a).card ≤ (I ∩ spectralPrefix n a).card) :
    pi I ≤ pi K := by
  let s := I.orderEmbOfFin rfl
  let t := K.orderEmbOfFin hIK.symm
  have hLe := slotwise_le_of_prefix_card_le s t s.strictMono t.strictMono fun a ha ↦ by
    rw [image_orderEmbOfFin_univ, image_orderEmbOfFin_univ]
    exact h a ha
  intro c hc
  obtain ⟨a, b⟩ := c
  change (a,b) ∈ pi I at hc
  rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
  have ha : a < I.card := by
    by_contra! he
    rw [rowLen_pi_eq_zero _ he] at hc
    omega
  let i : Fin I.card := ⟨a, ha⟩
  let j : Fin K.card := Fin.cast hIK i
  have he : j.rev = Fin.cast hIK i.rev := Fin.ext (by simp [j, Fin.val_rev, hIK])
  have hPos : position K j.rev = t i.rev := by
    rw [he]
    apply Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr
    rfl
  have hRow : (pi I).rowLen a ≤ (pi K).rowLen a := by
    change (pi I).rowLen i.val ≤ (pi K).rowLen j.val
    rw [rowLen_pi _ i, rowLen_pi _ j, hPos]
    change (s i.rev).val - i.rev.val ≤ (t i.rev).val - j.rev.val
    rw [he, Fin.val_cast]
    exact Nat.sub_le_sub_right (hLe _) _
  exact hc.trans_le hRow

theorem degree_le_of_prefix_card_le {I K : Finset (Fin n)} (hIK : I.card = K.card)
    (h : ∀ a ≤ n, (K ∩ spectralPrefix n a).card ≤ (I ∩ spectralPrefix n a).card) :
    (pi I).card ≤ (pi K).card :=
  Finset.card_le_card (pi_le_of_prefix_card_le hIK h)

theorem finrank_inf_comap_frame_of_det (F : Square n) (hF : F.det ≠ 0)
    (W P : Plane n) :
    Module.finrank ℂ ↥(W ⊓ P.comap F.mulVecLin) = Module.finrank ℂ ↥(W.map F.mulVecLin ⊓ P) := by
  let e := LinearEquiv.ofInjectiveEndo F.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hF)
  change Module.finrank ℂ ↥(W ⊓ P.comap e.toLinearMap) = _
  rw [← LinearEquiv.finrank_map_eq e, Submodule.map_inf _ e.injective,
    Submodule.map_comap_eq_of_surjective e.surjective]
  rfl

def parameterFrameMatrix {ρ : Type*} (x : ρ × Fin n × Fin n → ℂ) (j : ρ) : Square n :=
  Matrix.of fun i k ↦ x (j,i,k)

def frameDetPolynomial {ρ : Type*} (j : ρ) : MvPolynomial (ρ × Fin n × Fin n) ℂ :=
  (Matrix.of fun i k : Fin n ↦ (MvPolynomial.X (j,i,k) : MvPolynomial (ρ × Fin n × Fin n) ℂ)).det

theorem eval_frameDetPolynomial {ρ : Type*} (x : ρ × Fin n × Fin n → ℂ) (j : ρ) :
    MvPolynomial.eval x (frameDetPolynomial j) = (parameterFrameMatrix x j).det := by
  unfold frameDetPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i k
  simp [parameterFrameMatrix]

/-- Given head incidence indices of the expected total degree, on a
principal open all matrix frames are invertible and their common planes
form a finite set. -/
theorem exists_principal_open_finite_headFlagIncidence {ρ : Type*} [Fintype ρ]
    (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (r*(n-r))) :
    ∃ f : MvPolynomial (ρ × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : ρ × Fin n × Fin n → ℂ, MvPolynomial.eval x f ≠ 0 →
        (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
          {W : Plane n | Module.finrank ℂ W = r ∧ ∀ j a, a ≤ n →
            (K j ∩ spectralPrefix n a).card ≤ Module.finrank ℂ
              ↥(W ⊓ (coordinateHead n a).comap (parameterFrameMatrix x j).mulVecLin)}.Finite := by
  classical
  let Label := Finset (Fin n) × (ρ → Finset (Fin n))
  let Pattern := {p : Label // Fintype.card (SchubertFrameVariable p.1 p.2) ≤ Fintype.card (ρ × Fin n × Fin n)}
  let xId : ρ × Fin n × Fin n → ℂ := fun u ↦ (1 : Square n) u.2.1 u.2.2
  let G := ∏ j : ρ, frameDetPolynomial (n := n) j
  have hG : G ≠ 0 := by
    intro h
    have he : MvPolynomial.eval xId G = 1 := by
      simp only [G, map_prod, eval_frameDetPolynomial]
      have hId (j : ρ) : parameterFrameMatrix xId j = 1 := rfl
      simp [hId]
    simp [h] at he
  have hEach (p : Pattern) := exists_principal_open_finite_schubertPositionPlanes p.val.1 p.val.2 p.property
  choose f hf hF using hEach
  let H := ∏ p : Pattern, f p
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ ↦ hf p)
  refine ⟨G*H, mul_ne_zero hG hH, fun x hx ↦ ?_⟩
  rw [map_mul] at hx
  have hDet (j : ρ) : (parameterFrameMatrix x j).det ≠ 0 := by
    have h := (mul_ne_zero_iff.mp hx).1
    simp only [G, map_prod, eval_frameDetPolynomial] at h
    exact Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
  have hEval (p : Pattern) : MvPolynomial.eval x (f p) ≠ 0 := by
    have h := (mul_ne_zero_iff.mp hx).2
    simp only [H, map_prod] at h
    exact Finset.prod_ne_zero_iff.mp h p (Finset.mem_univ p)
  refine ⟨hDet, ?_⟩
  let U (p : Pattern) : Set (Plane n) := {W | flagPosition W (coordinateHead n) = p.val.1 ∧ ∀ j,
    flagPosition (W.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n) = p.val.2 j}
  have hFinite : (⋃ p, U p).Finite := Set.finite_iUnion (fun p ↦ hF p x (hEval p))
  apply hFinite.subset
  rintro W ⟨hW, hInc⟩
  let S := flagPosition (n := n) W (coordinateHead n)
  let T (j : ρ) := flagPosition (n := n) (W.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n)
  have hRank (W : Plane n) : (flagPosition (n := n) W (coordinateHead n)).card = Module.finrank ℂ W :=
    card_flagPosition W (coordinateHead n) (Module.finrank_fin_fun ℂ)
      (monotone_coordinateHead n) finrank_coordinateHead
  have hS : S.card = r := (hRank W).trans hW
  have hT : ∀ j, (T j).card = r := by
    intro j
    change (flagPosition (n := n) (W.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n)).card = r
    rw [hRank]
    exact ((Submodule.equivMapOfInjective _ (Matrix.mulVec_injective_of_det_ne_zero (hDet j)) W).finrank_eq).symm.trans hW
  have hDegreeS : (pi S).card ≤ r*(n-r) := by
    have h := card_pi_add_compl S
    rw [Finset.card_compl, Fintype.card_fin, hS] at h
    omega
  have hDegreeT (j : ρ) : (pi (T j)).card ≤ (pi (K j)).card := by
    apply degree_le_of_prefix_card_le ((hT j).trans (hK j).symm)
    intro a ha
    rw [show T j = flagPosition (W.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n) from rfl,
      ← finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead a ha,
      ← finrank_inf_comap_frame_of_det _ (hDet j)]
    exact hInc j a ha
  have hDim : Fintype.card (SchubertFrameVariable S T) ≤ Fintype.card (ρ × Fin n × Fin n) := by
    simp only [card_schubertFrameVariable, Fintype.card_prod, Finset.card_compl, Fintype.card_fin,
      hS, hT, mul_comm (n-r) r, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (pi S).card + ((∑ j, (pi (T j)).card) + Fintype.card ρ * (n*n-r*(n-r))) ≤
      Fintype.card ρ * (n*n)
    have hCap : r*(n-r) ≤ n*n := Nat.mul_le_mul hr (Nat.sub_le _ _)
    have hSum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ρ)) ↦ hDegreeT j)
    have hNat : Fintype.card ρ * (r*(n-r)) + Fintype.card ρ * (n*n-r*(n-r)) = Fintype.card ρ * (n*n) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hCap]
    omega
  exact mem_iUnion.mpr ⟨⟨(S,T), hDim⟩, rfl, fun _ ↦ rfl⟩

end QtSelection.LR.Horn
