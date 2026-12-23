import QtSelection.LR.Horn.Spectra.PolynomialMapLocalInversion
import QtSelection.LR.Horn.Spectra.SchubertHeadFlagCount

/-!
# Generic local inverses for top-degree head flag incidence

Fewer parameters than frame entries force an exact-position stratum
to miss a principal open. The remaining parameters give local inverses
at every generic incidence plane, where every imposed position is exact.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n r : ℕ} {ρ : Type*} [Fintype ρ]

private abbrev FrameIndex (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n

private abbrev FrameProjection (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) :=
  fun z : SchubertFrameVariable S T → ℂ ↦ fun i ↦ MvPolynomial.eval z (schubertFrameParameterPolynomial S T i)

private abbrev LocalFrameInverse (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (z : SchubertFrameVariable S T → ℂ) (x : FrameIndex ρ n → ℂ) :=
  ∃ U : OpenPartialHomeomorph (SchubertFrameVariable S T → ℂ) (FrameIndex ρ n → ℂ),
    z ∈ U.source ∧ x ∈ U.target ∧ (U : (SchubertFrameVariable S T → ℂ) → FrameIndex ρ n → ℂ) =
    FrameProjection S T

private theorem exists_principal_open_regular_frameProjection :
    ∃ f : MvPolynomial (FrameIndex ρ n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      ∀ (S : Finset (Fin n)) (T : ρ → Finset (Fin n)),
        Fintype.card (SchubertFrameVariable S T) ≤ Fintype.card (FrameIndex ρ n) →
        ∀ z, FrameProjection S T z = x →
          Fintype.card (SchubertFrameVariable S T) = Fintype.card (FrameIndex ρ n) ∧ LocalFrameInverse S T z x := by
  classical
  let Pattern := {p : Finset (Fin n) × (ρ → Finset (Fin n)) //
    Fintype.card (SchubertFrameVariable p.1 p.2) ≤ Fintype.card (FrameIndex ρ n)}
  let : Fintype Pattern := Fintype.ofFinite _
  have hEach (p : Pattern) : ∃ f : MvPolynomial (FrameIndex ρ n) ℂ, f ≠ 0 ∧
      ∀ x, MvPolynomial.eval x f ≠ 0 → ∀ z, FrameProjection p.val.1 p.val.2 z = x →
        Fintype.card (SchubertFrameVariable p.val.1 p.val.2) = Fintype.card (FrameIndex ρ n) ∧
          LocalFrameInverse p.val.1 p.val.2 z x := by
    let P := schubertFrameParameterPolynomial p.val.1 p.val.2
    rcases lt_or_eq_of_le p.property with hLt | hEq
    · obtain ⟨f, hf, hF⟩ := exists_polynomial_vanishing_on_image_of_card_lt P hLt
      exact ⟨f, hf, fun x hx z hz ↦ (hx (hz ▸ hF z)).elim⟩
    · obtain ⟨f, hf, hF⟩ := exists_principal_open_locally_invertible_polynomial P hEq
      exact ⟨f, hf, fun x hx z hz ↦ ⟨hEq, hF z x hx hz⟩⟩
  choose f hf hF using hEach
  refine ⟨∏ p : Pattern, f p, Finset.prod_ne_zero_iff.mpr (fun p _ ↦ hf p), ?_⟩
  intro x hx S T hDim z hz
  rw [map_prod] at hx
  let p : Pattern := ⟨(S,T), hDim⟩
  exact hF p x (Finset.prod_ne_zero_iff.mp hx p (Finset.mem_univ p)) z hz

private theorem frameVariableCard_le_and_eq_positions (K : ρ → Finset (Fin n))
    (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (r*(n-r)))
    (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) (hS : S.card = r) (hT : ∀ j, (T j).card = r)
    (hPos : ∀ j, pi (T j) ≤ pi (K j)) :
    Fintype.card (SchubertFrameVariable S T) ≤ Fintype.card (FrameIndex ρ n) ∧
    (Fintype.card (SchubertFrameVariable S T) = Fintype.card (FrameIndex ρ n) →
      (pi S).card = r*(n-r) ∧ T = K) := by
  have hDegreeS : (pi S).card ≤ r*(n-r) := by
    have h := card_pi_add_compl S
    rw [Finset.card_compl, Fintype.card_fin, hS] at h
    omega
  have hDegreeT (j : ρ) : (pi (T j)).card ≤ (pi (K j)).card := Finset.card_le_card (hPos j)
  have hCap : r*(n-r) ≤ n*n := Nat.mul_le_mul hr (Nat.sub_le _ _)
  have hSum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ρ)) ↦ hDegreeT j)
  have hNat : Fintype.card ρ * (r*(n-r)) + Fintype.card ρ * (n*n-r*(n-r)) = Fintype.card ρ * (n*n) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hCap]
  simp only [card_schubertFrameVariable, Fintype.card_prod, Finset.card_compl, Fintype.card_fin,
    hS, hT, mul_comm (n-r) r, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (pi S).card + ((∑ j, (pi (T j)).card) + Fintype.card ρ * (n*n-r*(n-r))) ≤
      Fintype.card ρ * (n*n) ∧
    ((pi S).card + ((∑ j, (pi (T j)).card) + Fintype.card ρ * (n*n-r*(n-r))) =
      Fintype.card ρ * (n*n) → (pi S).card = r*(n-r) ∧ T = K)
  refine ⟨by omega, fun hEq ↦ ?_⟩
  have hSumEq : ∑ j, (pi (T j)).card = ∑ j, (pi (K j)).card := by omega
  refine ⟨by omega, ?_⟩
  funext j
  have hEqj : (pi (T j)).card = (pi (K j)).card := by
    by_contra hj
    have hlt := Finset.sum_lt_sum (fun l (_ : l ∈ (Finset.univ : Finset ρ)) ↦ hDegreeT l)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hDegreeT j) hj⟩
    exact (ne_of_lt hlt) hSumEq
  apply eq_of_pi_eq_of_card_eq _ ((hT j).trans (hK j).symm)
  apply SetLike.coe_injective
  have hc := Finset.eq_of_subset_of_card_le (hPos j) hEqj.ge
  exact congrArg (fun c : Finset (ℕ × ℕ) ↦ (c : Set (ℕ × ℕ))) hc

/-- At the generic weak head flag intersections, the reference position
has maximal degree and the frame projection has local inverses. -/
theorem exists_principal_open_regular_headFlagIncidence_and_reference_degree
    (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (r*(n-r))) :
    ∃ (f : MvPolynomial (FrameIndex ρ n) ℂ) (m : ℕ), f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
        Finite (HeadFlagIncidenceFiber K r x) ∧ Nat.card (HeadFlagIncidenceFiber K r x) = m ∧
        ∀ W : HeadFlagIncidenceFiber K r x,
          let S := flagPosition W.val (coordinateHead n)
          (pi S).card = r*(n-r) ∧
            (∀ j, flagPosition (W.val.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n) = K j) ∧
            ∀ z, FrameProjection S K z = x → LocalFrameInverse S K z x := by
  obtain ⟨g, m, hg, hgOpen⟩ := exists_principal_open_const_card_headFlagIncidence K hK hr hDeg
  obtain ⟨f, hf, hfOpen⟩ := exists_principal_open_regular_frameProjection (ρ := ρ) (n := n)
  refine ⟨g * f, m, mul_ne_zero hg hf, fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hDet, hFin, hCount⟩ := hgOpen x hx.1
  refine ⟨hDet, hFin, hCount, fun W ↦ ?_⟩
  let S := flagPosition (n := n) W.val (coordinateHead n)
  let T (j : ρ) := flagPosition (n := n) (W.val.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n)
  have hRank (V : Submodule ℂ (Fin n → ℂ)) :
      (flagPosition (n := n) V (coordinateHead n)).card = Module.finrank ℂ V :=
    card_flagPosition V (coordinateHead n) (Module.finrank_fin_fun ℂ)
      (monotone_coordinateHead n) finrank_coordinateHead
  have hS : S.card = r := (hRank W.val).trans W.property.1
  have hT (j : ρ) : (T j).card = r :=
    (hRank _).trans (((Submodule.equivMapOfInjective _ (Matrix.mulVec_injective_of_det_ne_zero (hDet j))
      W.val).finrank_eq).symm.trans W.property.1)
  have hPos (j : ρ) : pi (T j) ≤ pi (K j) := by
    apply pi_le_of_prefix_card_le ((hT j).trans (hK j).symm)
    intro a ha
    dsimp only [T]
    rw [← finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead a ha,
      ← finrank_inf_comap_frame_of_det _ (hDet j)]
    exact W.property.2 j a ha
  obtain ⟨hDim, hExact⟩ := frameVariableCard_le_and_eq_positions K hK hr hDeg S T hS hT hPos
  let E := schubertFramePositionFiberEquiv S T (fun j ↦ (hT j).trans hS.symm) x hDet
  let z := E.symm ⟨W.val, rfl, fun _ ↦ rfl⟩
  obtain ⟨hReference, hTK⟩ := hExact (hfOpen x hx.2 S T hDim z.val z.property).1
  change (pi S).card = r*(n-r) ∧ (∀ j, T j = K j) ∧ _
  refine ⟨hReference, congrFun hTK, ?_⟩
  let Local (A : ρ → Finset (Fin n)) := ∀ v, FrameProjection S A v = x → LocalFrameInverse S A v x
  have hLocal : Local T := fun v hv ↦ (hfOpen x hx.2 S T hDim v hv).2
  exact Eq.mp (congrArg Local hTK) hLocal

end QtSelection.LR.Horn
