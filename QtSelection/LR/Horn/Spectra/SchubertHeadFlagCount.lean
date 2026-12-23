import QtSelection.LR.Horn.Spectra.SchubertFramePositionCount
import QtSelection.LR.Horn.Spectra.SchubertGenericFiniteness

/-!
# Generic counts for weak head flag incidences

Exact positions record the prefix intersection dimensions. They
partition the weak incidence fibre into finitely many polynomial frame
fibres, so the individual generic counts add to a single generic count.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)
private abbrev Parameters (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

variable {n r : ℕ} {ρ : Type*}

private abbrev ExactPositionFiber (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (x : Parameters ρ n) := {W : Plane n // flagPosition W (coordinateHead n) = S ∧ ∀ j,
      flagPosition (W.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n) = T j}

/-- The weak head flag incidence fibre at a tuple of matrix frames. -/
abbrev HeadFlagIncidenceFiber (K : ρ → Finset (Fin n)) (r : ℕ) (x : Parameters ρ n) :=
    {W : Plane n // Module.finrank ℂ W = r ∧ ∀ j a, a ≤ n →
      (K j ∩ spectralPrefix n a).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n a).comap (parameterFrameMatrix x j).mulVecLin)}

private abbrev PositionPattern (K : ρ → Finset (Fin n)) (r : ℕ) :=
    {p : Finset (Fin n) × (ρ → Finset (Fin n)) // p.1.card = r ∧
      (∀ j, (p.2 j).card = r) ∧ ∀ j a, a ≤ n →
        (K j ∩ spectralPrefix n a).card ≤ (p.2 j ∩ spectralPrefix n a).card}

private theorem card_coordinatePosition (W : Plane n) :
    (flagPosition (n := n) W (coordinateHead n)).card = Module.finrank ℂ W :=
  card_flagPosition W (coordinateHead n) (Module.finrank_fin_fun ℂ)
    (monotone_coordinateHead n) finrank_coordinateHead

private theorem finrank_head_intersection_eq_prefix_card (W : Plane n) (F : Square n) (hF : F.det ≠ 0)
    {a : ℕ} (ha : a ≤ n) : Module.finrank ℂ ↥(W ⊓ (coordinateHead n a).comap F.mulVecLin) =
      (flagPosition (W.map F.mulVecLin) (coordinateHead n) ∩ spectralPrefix n a).card := by
  rw [finrank_inf_comap_frame_of_det F hF,
    finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead a ha]

private theorem card_mapped_coordinatePosition (W : Plane n) (F : Square n) (hF : F.det ≠ 0) :
    (flagPosition (n := n) (W.map F.mulVecLin) (coordinateHead n)).card = Module.finrank ℂ W :=
  (card_coordinatePosition _).trans
    ((Submodule.equivMapOfInjective _ (Matrix.mulVec_injective_of_det_ne_zero hF) W).finrank_eq).symm

private def positionPartitionEquiv (K : ρ → Finset (Fin n)) (r : ℕ) (x : Parameters ρ n)
    (hDet : ∀ j, (parameterFrameMatrix x j).det ≠ 0) :
    (Σ p : PositionPattern K r, ExactPositionFiber p.val.1 p.val.2 x) ≃ HeadFlagIncidenceFiber K r x := by
  let X := (Σ p : PositionPattern K r, ExactPositionFiber p.val.1 p.val.2 x)
  let f (v : X) : HeadFlagIncidenceFiber K r x := by
    refine ⟨v.2.val, ?_, ?_⟩
    · exact ((card_coordinatePosition _).symm.trans (congrArg Finset.card v.2.property.1)).trans v.1.property.1
    · intro j a ha
      rw [finrank_head_intersection_eq_prefix_card _ _ (hDet j) ha, v.2.property.2 j]
      exact v.1.property.2.2 j a ha
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p, V⟩ ⟨q, W⟩ he
    have hVW : V.val = W.val := congrArg (fun u : HeadFlagIncidenceFiber K r x ↦ u.val) he
    have hP : p = q := by
      apply Subtype.ext
      refine Prod.ext (V.property.1.symm.trans (hVW ▸ W.property.1)) ?_
      funext j
      exact (V.property.2 j).symm.trans (hVW ▸ W.property.2 j)
    subst q
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hVW))
  · intro W
    let S := flagPosition (n := n) W.val (coordinateHead n)
    let T (j : ρ) := flagPosition (n := n) (W.val.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n)
    let p : PositionPattern K r := ⟨(S, T), (card_coordinatePosition _).trans W.property.1,
      fun j ↦ (card_mapped_coordinatePosition _ _ (hDet j)).trans W.property.1,
      fun j a ha ↦ (W.property.2 j a ha).trans (finrank_head_intersection_eq_prefix_card _ _ (hDet j) ha).le⟩
    exact ⟨⟨p, ⟨W.val, rfl, fun _ ↦ rfl⟩⟩, Subtype.ext rfl⟩

variable [Fintype ρ]

private theorem card_positionParameters_le (K : ρ → Finset (Fin n))
    (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (r*(n-r)))
    (p : PositionPattern K r) :
    Fintype.card (SchubertFrameVariable p.val.1 p.val.2) ≤ Fintype.card (ρ × Fin n × Fin n) := by
  let S := p.val.1
  let T := p.val.2
  have hS : S.card = r := p.property.1
  have hT : ∀ j, (T j).card = r := p.property.2.1
  have hDegreeS : (pi S).card ≤ r*(n-r) := by
    have h := card_pi_add_compl S
    rw [Finset.card_compl, Fintype.card_fin, hS] at h
    omega
  have hDegreeT (j : ρ) : (pi (T j)).card ≤ (pi (K j)).card :=
    degree_le_of_prefix_card_le ((hT j).trans (hK j).symm) (p.property.2.2 j)
  change Fintype.card (SchubertFrameVariable S T) ≤ _
  simp only [card_schubertFrameVariable, Fintype.card_prod, Finset.card_compl, Fintype.card_fin,
    hS, hT, mul_comm (n-r) r, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (pi S).card + ((∑ j, (pi (T j)).card) + Fintype.card ρ * (n*n-r*(n-r))) ≤
    Fintype.card ρ * (n*n)
  have hCap : r*(n-r) ≤ n*n := Nat.mul_le_mul hr (Nat.sub_le _ _)
  have hSum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ρ)) ↦ hDegreeT j)
  have hNat : Fintype.card ρ * (r*(n-r)) + Fintype.card ρ * (n*n-r*(n-r)) = Fintype.card ρ * (n*n) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hCap]
  omega

/-- In the expected degree, the weak head flag incidence has constant
finite cardinality on a principal open of invertible frame tuples. -/
theorem exists_principal_open_const_card_headFlagIncidence
    (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (r*(n-r))) :
    ∃ (f : MvPolynomial (ρ × Fin n × Fin n) ℂ) (m : ℕ), f ≠ 0 ∧
      ∀ x : Parameters ρ n, MvPolynomial.eval x f ≠ 0 →
        (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
          Finite (HeadFlagIncidenceFiber K r x) ∧ Nat.card (HeadFlagIncidenceFiber K r x) = m := by
  classical
  let : Fintype (PositionPattern K r) := Fintype.ofFinite _
  let Family (p : PositionPattern K r) (x : Parameters ρ n) := ExactPositionFiber p.val.1 p.val.2 x
  let Good (x : Parameters ρ n) := ∀ j, (parameterFrameMatrix x j).det ≠ 0
  have hEach (p : PositionPattern K r) : ∃ (g : MvPolynomial (ρ × Fin n × Fin n) ℂ) (m : ℕ), g ≠ 0 ∧
      ∀ x, MvPolynomial.eval x g ≠ 0 → Good x → Finite (Family p x) ∧ Nat.card (Family p x) = m :=
    exists_principal_open_const_card_schubertPositionFiber p.val.1 p.val.2
      (fun j ↦ (p.property.2.1 j).trans p.property.1.symm) (card_positionParameters_le K hK hr hDeg p)
  obtain ⟨g, m, hg, hCount⟩ := exists_principal_open_const_card_sigma Family Good hEach
  let G := ∏ j : ρ, frameDetPolynomial (n := n) j
  have hG : G ≠ 0 := by
    intro h
    let idFrames : Parameters ρ n := fun i ↦ (1 : Square n) i.2.1 i.2.2
    have hEval : MvPolynomial.eval idFrames G = 1 := by
      simp only [G, map_prod, eval_frameDetPolynomial]
      have hId (j : ρ) : parameterFrameMatrix idFrames j = 1 := rfl
      simp [hId]
    simp [h] at hEval
  refine ⟨G * g, m, mul_ne_zero hG hg, fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  have hDet : Good x := by
    have h := hx.1
    simp only [G, map_prod, eval_frameDetPolynomial] at h
    exact fun j ↦ Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
  obtain ⟨hFin, hEq⟩ := hCount x hx.2 hDet
  let : Finite (Σ p, Family p x) := hFin
  let e := positionPartitionEquiv K r x hDet
  exact ⟨hDet, Finite.of_equiv _ e, (Nat.card_congr e).symm.trans hEq⟩

end QtSelection.LR.Horn
