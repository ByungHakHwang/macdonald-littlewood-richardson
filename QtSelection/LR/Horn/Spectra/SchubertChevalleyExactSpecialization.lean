import QtSelection.LR.Horn.Spectra.SchubertChevalleyRegularSpecialization

/-!
# Exact positions of the retained Chevalley cover incidences

On a common principal open, the planes of every covering triple are in
the terminal reference cell and have the prescribed exact position in
all three moving frames.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev FrameTuple (m n : ℕ) := Fin m × Fin n × Fin n → ℂ

/-- The covering triple has exact positions in the reference flag and
all the retained moving frames at every plane in its fibre. -/
abbrev SchubertCoverExactReferenceCertificate (hp : p ≤ n) (A M C : SchubertLabel n p)
    (x : FrameTuple 3 n) : Prop :=
  let K := schubertTripleHeadIndices hp A M C
  ∀ W : HeadFlagIncidenceFiber K p x,
    flagPosition W.val (coordinateHead n) = terminalSchubertReference n p ∧
    ∀ j, flagPosition (W.val.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n) = K j

/-- Choose one open set of retained frames where all the covering
triples have exact reference and moving flag positions. -/
theorem exists_principal_open_chevalleyCoverExactReference [Finite (SchubertLabel n p)]
    (hp : p ≤ n) (A B C : SchubertLabel n p) (hD : C.val.card = A.val.card + B.val.card + 1) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      ∀ M : SchubertOneBoxCover B, SchubertCoverExactReferenceCertificate hp A M.val C x := by
  classical
  let _ : Fintype (SchubertOneBoxCover B) := Fintype.ofFinite _
  have hEach (M : SchubertOneBoxCover B) :
      ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
        SchubertCoverExactReferenceCertificate hp A M.val C x := by
    let K := schubertTripleHeadIndices hp A M.val C
    have hDeg : C.val.card = A.val.card + M.val.val.card := by
      rw [M.property.2, ← Nat.add_assoc, ← hD]
    obtain ⟨f, _, hf, hF⟩ := exists_principal_open_regular_headFlagIncidence_and_reference_degree K
      (card_schubertTripleHeadIndices hp A M.val C) hp
      (schubertTripleHeadIndices_degree_bound hp A M.val C hDeg)
    refine ⟨f, hf, fun x hx W ↦ ?_⟩
    obtain ⟨hDegree, hPositions, _⟩ := (hF x hx).2.2.2 W
    have hS : (flagPosition (n := n) W.val (coordinateHead n)).card = p :=
      (card_flagPosition W.val (coordinateHead n) (Module.finrank_fin_fun ℂ)
        (monotone_coordinateHead n) finrank_coordinateHead).trans W.property.1
    exact ⟨eq_terminalCoordinatePosition_of_card_pi_eq _ hS hDegree, hPositions⟩
  choose f hf hF using hEach
  refine ⟨∏ M, f M, Finset.prod_ne_zero_iff.mpr (fun M _ ↦ hf M), fun x hx M ↦ ?_⟩
  rw [map_prod] at hx
  exact hF M x (Finset.prod_ne_zero_iff.mp hx M (Finset.mem_univ M))

/-- The Chevalley specialization computes the projection formula once
local inverse charts are constructed using the exact cover positions
and the cover derivative certificates. -/
theorem schubertRowProjection_one_of_chevalleyExactRegularLocal [Fintype (SchubertLabel n p)]
    (hp : p ≤ n) (hp₀ : 0 < p) (hq : p < n) (A B R C : SchubertLabel n p) (hR : R.val = rowShape 1)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card)
    (hLocal : ∀ x : FrameTuple 3 n, (∀ j, (parameterFrameMatrix x j).det ≠ 0) →
      (∀ M : SchubertOneBoxCover B,
        let K := schubertTripleHeadIndices hp A M.val C
        (∀ W : HeadFlagIncidenceFiber K p x,
          flagPosition (W.val.map (parameterFrameMatrix x 1).mulVecLin) (coordinateHead n) =
            schubertLabelSlots hp (schubertLabelDual hp M.val)) ∧
        ∀ z : headFlagIncidenceSet K p, z.val.2 = x →
          ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K p) (FrameTuple 3 n),
            z ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K p ↦ w.val.2) U.source) →
      (∀ M : SchubertOneBoxCover B, SchubertCoverStrictDerivativeCertificate hp A M.val C x) →
      (∀ M : SchubertOneBoxCover B, SchubertCoverExactReferenceCertificate hp A M.val C x) →
      ∀ G : Matrix (Fin n) (Fin n) ℂ, G.det ≠ 0 →
        (coordinateHead n (n-p)).comap G.mulVecLin =
          (flagCoordinateSubspace (schubertLabelSlots hp (schubertLabelDual hp B))ᶜ).comap
            (parameterFrameMatrix x 1).mulVecLin →
        let K := schubertQuadrupleHeadIndices hp A B R C
        ∀ z : headFlagIncidenceSet K p, z.val.2 = insertThirdIncidenceFrame x G →
          ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K p) (FrameTuple 4 n),
            z ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K p ↦ w.val.2) U.source) :
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  obtain ⟨f, hf, hF⟩ := exists_principal_open_chevalleyRegularSpecialCount hp hp₀ hq A B R C hR hD
  have hDC : C.val.card = A.val.card + B.val.card + 1 := by
    simpa only [hR, rowShape_card] using hD
  obtain ⟨g, hg, hG⟩ := exists_principal_open_chevalleyCoverExactReference hp A B C hDC
  obtain ⟨x, hx⟩ := (dense_eval_ne_zero (mul_ne_zero hf hg)).nonempty
  change MvPolynomial.eval x (f*g) ≠ 0 at hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hDet, hTriple, hDeriv, hCount⟩ := hF x hx.1
  obtain ⟨G, hDetG, hSpec⟩ := exists_chevalleySpecialFrame hp B _ (hDet 1)
  obtain ⟨hFin, hCard⟩ := hCount G hDetG hSpec
  exact (card_compactHeadFlagIncidence_eq_headFlagIntersectionNumber _ _ hp
    (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) _ hFin
    (hLocal x hDet hTriple hDeriv (hG x hx.2) G hDetG hSpec)).symm.trans hCard

end QtSelection.LR.Horn
