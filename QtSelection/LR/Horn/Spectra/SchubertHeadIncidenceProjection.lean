import QtSelection.LR.Horn.Spectra.SchubertExactIncidenceHomeomorph
import QtSelection.LR.Horn.Spectra.SchubertHeadFlagLocalInversion
import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceTopology
import QtSelection.LR.Horn.Spectra.CompactIncidenceLocalConservation

/-!
# Local inversion of the Grassmannian incidence projection

The terminal reference position makes the exact stratum an open subset
of the weak incidence. An inverse chart for the polynomial parameters
therefore transfers to a chart on the total incidence relation.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n r : ℕ} {ρ : Type*} [Finite ρ]

private abbrev FrameTuple (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

private def exactToHeadIncidence (S : Finset (Fin n)) (K : ρ → Finset (Fin n))
    (p : SchubertExactIncidence S K r) : exactHeadFlagIncidenceSet S K r := by
  have hWeak : p.val ∈ headFlagIncidenceSet K r := by
    intro j a ha
    rw [finrank_inf_comap_frame_of_det _ (p.property.1 j),
      finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead a ha,
      p.property.2.2 j]
  exact ⟨⟨p.val, hWeak⟩, p.property.2.1, p.property.1, p.property.2.2⟩

private def exactHeadIncidenceHomeomorph (S : Finset (Fin n)) (K : ρ → Finset (Fin n)) :
    SchubertExactIncidence S K r ≃ₜ exactHeadFlagIncidenceSet S K r where
  toFun := exactToHeadIncidence S K
  invFun p := ⟨p.val.val, p.property.2.1, p.property.1, p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- At an exact point in the terminal reference cell, a local inverse of
the frame polynomials is a local inverse of the actual incidence projection. -/
theorem exists_openPartialHomeomorph_headIncidenceProjection
    (S : Finset (Fin n)) (K : ρ → Finset (Fin n)) (hr : r ≤ n)
    (hS : S.card = r) (hK : ∀ j, (K j).card = r)
    (hTerminal : S = (spectralPrefix n (n-r))ᶜ)
    (p : headFlagIncidenceSet K r) (hp : p ∈ exactHeadFlagIncidenceSet S K r)
    (hLocal : ∀ z : SchubertFrameVariable S K → ℂ, schubertFrameProjection S K z = p.val.2 →
      ∃ U : OpenPartialHomeomorph (SchubertFrameVariable S K → ℂ) (FrameTuple ρ n),
        z ∈ U.source ∧ (U : (SchubertFrameVariable S K → ℂ) → FrameTuple ρ n) = schubertFrameProjection S K) :
    ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K r) (FrameTuple ρ n),
      p ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K r ↦ w.val.2) U.source := by
  let P := SchubertInvertibleParameters S K
  let Q := exactHeadFlagIncidenceSet S K r
  let H : P ≃ₜ Q := (schubertExactIncidenceHomeomorph S K hS (fun j ↦ (hK j).trans hS.symm)).trans
    (exactHeadIncidenceHomeomorph S K)
  let q : Q := ⟨p, hp⟩
  let z : P := H.symm q
  have hH (u : P) : (H u).val.val.2 = schubertFrameProjection S K u.val := rfl
  have hz : schubertFrameProjection S K z.val = p.val.2 := (hH z).symm.trans
    (congrArg (fun w : Q ↦ w.val.val.2) (H.apply_symm_apply q))
  obtain ⟨U, hzU, hU⟩ := hLocal z.val hz
  let _ : Nonempty P := ⟨z⟩
  let _ : Nonempty Q := ⟨q⟩
  let I := (isOpen_exactHeadFlagIncidenceSet S K hr hTerminal).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (fun t : Q ↦ t.val)
  let J := (isOpen_schubertInvertibleParameters S K).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (fun t : P ↦ t.val)
  let V := ((I.symm.trans H.symm.toOpenPartialHomeomorph).trans J).trans U
  have hSrc : q ∈ I.source := by simp [I]
  have hI : p ∈ I.target := I.map_source hSrc
  have hIq : I.symm p = q := I.left_inv hSrc
  refine ⟨V, ?_, ?_⟩
  · simpa [V, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_apply,
      hI, hIq, J, z] using hzU
  · intro w hw
    have hwI : w ∈ I.target := by
      have hw' := hw
      simp only [V, OpenPartialHomeomorph.trans_source, mem_inter_iff, OpenPartialHomeomorph.symm_source] at hw'
      exact hw'.1.1.1
    have hIw : (I.symm w).val = w := I.right_inv hwI
    have hProj := hH (H.symm (I.symm w))
    rw [H.apply_symm_apply] at hProj
    change U (H.symm (I.symm w)).val = w.val.2
    rw [hU, ← hProj, hIw]

/-- The closed Grassmannian incidence has constant finite fibre size on
a principal open, where its projection is locally a homeomorphism. -/
theorem exists_principal_open_count_and_charts_headFlagIncidence
    (K : ρ → Finset (Fin n)) [Fintype ρ] (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (r*(n-r))) :
    ∃ (f : MvPolynomial (ρ × Fin n × Fin n) ℂ) (m : ℕ), f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
      Finite (CompactIncidenceFiber (headFlagIncidenceSet K r) x) ∧
      Nat.card (CompactIncidenceFiber (headFlagIncidenceSet K r) x) = m ∧
      ∀ p : headFlagIncidenceSet K r, p.val.2 = x →
        ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K r) (FrameTuple ρ n),
          p ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K r ↦ w.val.2) U.source := by
  obtain ⟨f, m, hf, hOpen⟩ := exists_principal_open_regular_headFlagIncidence_and_reference_degree K hK hr hDeg
  refine ⟨f, m, hf, fun x hx ↦ ?_⟩
  obtain ⟨hDet, hFin, hCount, hReg⟩ := hOpen x hx
  let E := headFlagIncidenceFiberEquiv K r x
  refine ⟨hDet, Finite.of_equiv _ E.symm, (Nat.card_congr E).trans hCount, fun p hp ↦ ?_⟩
  let W := grassmannianCoordinatePlane p.val.1
  have hW : Module.finrank ℂ W = r :=
    ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).finrank_map_eq p.val.1.val).trans p.val.1.property
  let S := flagPosition (n := n) W (coordinateHead n)
  have hS : S.card = r := (card_flagPosition W (coordinateHead n) (Module.finrank_fin_fun ℂ)
    (monotone_coordinateHead n) finrank_coordinateHead).trans hW
  have hWeak : ∀ j a, a ≤ n →
      (K j ∩ spectralPrefix n a).card ≤ Module.finrank ℂ ↥(W ⊓ (coordinateHead n a).comap
        (parameterFrameMatrix x j).mulVecLin) := hp ▸ p.property
  obtain ⟨hDegree, hExact, hLocal⟩ := hReg ⟨W, hW, hWeak⟩
  have hTerminal := eq_terminalCoordinatePosition_of_card_pi_eq S hS hDegree
  have hPos : p ∈ exactHeadFlagIncidenceSet S K r := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [hp]
      exact hDet
    · rw [hp]
      exact hExact
  apply exists_openPartialHomeomorph_headIncidenceProjection S K hr hS hK hTerminal p hPos
  intro z hz
  obtain ⟨U, hU, _, hEq⟩ := hLocal z (hz.trans hp)
  exact ⟨U, hU, hEq⟩

end QtSelection.LR.Horn
