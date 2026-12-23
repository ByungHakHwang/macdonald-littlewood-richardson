import QtSelection.LR.Horn.Spectra.SchubertChevalleySpecialCount
import QtSelection.LR.Horn.Spectra.SchubertFrameStrictDerivative

/-!
# Common regular frames for the Chevalley specialization

Choose the retained frames so that the special fibre has its enumerated
size and the frame projection of each covering triple has an invertible
strict derivative at every parameter preimage.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev FrameTuple (m n : ℕ) := Fin m × Fin n × Fin n → ℂ

/-- Strict derivative regularity of the retained frame tuple in every
exact polynomial parameter over it for a covering triple. -/
abbrev SchubertCoverStrictDerivativeCertificate (hp : p ≤ n) (A M C : SchubertLabel n p)
    (x : FrameTuple 3 n) : Prop :=
  let S := terminalSchubertReference n p
  let K := schubertTripleHeadIndices hp A M C
  ∀ z : SchubertFrameVariable S K → ℂ, schubertFrameProjection S K z = x →
    ∃ D : (SchubertFrameVariable S K → ℂ) ≃L[ℂ] FrameTuple 3 n,
      HasStrictFDerivAt (schubertFrameProjection S K)
        (D : (SchubertFrameVariable S K → ℂ) →L[ℂ] FrameTuple 3 n) z

private theorem degree_chevalleyCover_top (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hD : C.val.card = A.val.card + B.val.card + 1) (M : SchubertOneBoxCover B) :
    p*(n-p) + ∑ j, (pi (schubertTripleHeadIndices hp A M.val C j)).card =
      Fintype.card (Fin 3) * (p*(n-p)) := by
  rw [Fin.sum_univ_three, Fintype.card_fin]
  change p*(n-p) + ((pi (schubertLabelSlots hp (schubertLabelDual hp A))).card +
      (pi (schubertLabelSlots hp (schubertLabelDual hp M.val))).card +
      (pi (schubertLabelSlots hp C)).card) = 3 * (p*(n-p))
  simp only [pi_schubertLabelSlots]
  have hA := card_schubertLabel_add_dual hp A
  have hM := card_schubertLabel_add_dual hp M.val
  have hCover := M.property.2
  omega

/-- A principal open of retained frames certifies regularity
simultaneously for all one-box covers. -/
theorem exists_principal_open_chevalleyCoverStrictDerivatives [Finite (SchubertLabel n p)]
    (hp : p ≤ n) (A B C : SchubertLabel n p) (hD : C.val.card = A.val.card + B.val.card + 1) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      ∀ M : SchubertOneBoxCover B, SchubertCoverStrictDerivativeCertificate hp A M.val C x := by
  classical
  let _ : Fintype (SchubertOneBoxCover B) := Fintype.ofFinite _
  have hEach (M : SchubertOneBoxCover B) := exists_principal_open_invertible_strictFDeriv_schubertFrameProjection
    (schubertTripleHeadIndices hp A M.val C) (card_schubertTripleHeadIndices hp A M.val C)
    hp (degree_chevalleyCover_top hp A B C hD M)
  choose f hf hF using hEach
  refine ⟨∏ M, f M, Finset.prod_ne_zero_iff.mpr (fun M _ ↦ hf M), fun x hx M ↦ ?_⟩
  rw [map_prod] at hx
  exact hF M x (Finset.prod_ne_zero_iff.mp hx M (Finset.mem_univ M))

/-- The same retained frames give the special Chevalley count and
strict derivative certificates for every triple from a one-box cover. -/
theorem exists_principal_open_chevalleyRegularSpecialCount [Fintype (SchubertLabel n p)]
    (hp : p ≤ n) (hp₀ : 0 < p) (hq : p < n) (A B R C : SchubertLabel n p) (hR : R.val = rowShape 1)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
      (∀ M : SchubertOneBoxCover B,
        let K := schubertTripleHeadIndices hp A M.val C
        (∀ W : HeadFlagIncidenceFiber K p x,
          flagPosition (W.val.map (parameterFrameMatrix x 1).mulVecLin) (coordinateHead n) =
            schubertLabelSlots hp (schubertLabelDual hp M.val)) ∧
        ∀ z : headFlagIncidenceSet K p, z.val.2 = x →
          ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K p) (FrameTuple 3 n),
            z ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K p ↦ w.val.2) U.source) ∧
      (∀ M : SchubertOneBoxCover B, SchubertCoverStrictDerivativeCertificate hp A M.val C x) ∧
      ∀ G : Matrix (Fin n) (Fin n) ℂ, G.det ≠ 0 →
        (coordinateHead n (n-p)).comap G.mulVecLin =
          (flagCoordinateSubspace (schubertLabelSlots hp (schubertLabelDual hp B))ᶜ).comap
            (parameterFrameMatrix x 1).mulVecLin →
        let K := schubertQuadrupleHeadIndices hp A B R C
        let X := CompactIncidenceFiber (headFlagIncidenceSet K p) (insertThirdIncidenceFrame x G)
        Finite X ∧ Nat.card X = ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  obtain ⟨f, hf, hF⟩ := exists_principal_open_chevalleySpecialCount hp hp₀ hq A B R C hR hD
  have hDC : C.val.card = A.val.card + B.val.card + 1 := by
    simpa only [hR, rowShape_card] using hD
  obtain ⟨g, hg, hG⟩ := exists_principal_open_chevalleyCoverStrictDerivatives hp A B C hDC
  refine ⟨f*g, mul_ne_zero hf hg, fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hDet, hLocal, hCount⟩ := hF x hx.1
  exact ⟨hDet, hLocal, hG x hx.2, hCount⟩

end QtSelection.LR.Horn
