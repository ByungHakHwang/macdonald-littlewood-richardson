import QtSelection.LR.Horn.Spectra.SchubertHeadFrameDuality

/-!
# Orthogonal complementation of actual Schubert fibres

Complementation gives a bijection of the common planes, with each
inverse frame replaced by its reversed adjoint inverse.
-/

noncomputable section

open scoped InnerProductSpace

namespace QtSelection.LR.Horn

variable {n p : ℕ} {ρ : Type*}

private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Params (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ
private abbrev coord (n : ℕ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)

/-- Orthogonal complement exchanges the rank and codimension of a plane. -/
def grassmannianOrthogonalEquiv (hp : p ≤ n) :
    GrassmannianSpace (Space n) p ≃ GrassmannianSpace (Space n) (n-p) where
  toFun W := ⟨W.valᗮ, by
    have h := W.val.finrank_add_finrank_orthogonal
    rw [W.property, finrank_euclideanSpace_fin] at h
    omega⟩
  invFun W := ⟨W.valᗮ, by
    have h := W.val.finrank_add_finrank_orthogonal
    rw [W.property, finrank_euclideanSpace_fin] at h
    omega⟩
  left_inv W := Subtype.ext W.val.orthogonal_orthogonal
  right_inv W := Subtype.ext W.val.orthogonal_orthogonal

private theorem headFlagIncidenceSet_iff_euclidean (K : ρ → Finset (Fin n))
    (W : GrassmannianSpace (Space n) p) (x : Params ρ n) :
    (W,x) ∈ headFlagIncidenceSet K p ↔ ∀ j, FlagIncidence W.val (euclideanHeadFrameStep (parameterFrameMatrix x j)) (K j) := by
  have hEq (j : ρ) (a : ℕ) : Module.finrank ℂ ↥(W.val ⊓ euclideanHeadFrameStep (parameterFrameMatrix x j) a) =
      Module.finrank ℂ ↥(grassmannianCoordinatePlane W ⊓ (coordinateHead n a).comap (parameterFrameMatrix x j).mulVecLin) := by
    rw [euclideanHeadFrameStep_eq_comap, ← (coord n).finrank_map_eq, Submodule.map_inf _ (coord n).injective,
      Submodule.map_comap_eq_of_surjective (coord n).surjective]
    rfl
  simp only [headFlagIncidenceSet, FlagIncidence, Set.mem_ofPred_eq, hEq]

/-- The tuple of inverse matrices for the complementary head flags. -/
def dualHeadFrameParameters (x : Params ρ n) : Params ρ n := fun (j,i,k) ↦
  dualHeadFrameMatrix (parameterFrameMatrix x j) i k

@[simp] theorem parameterFrameMatrix_dualHeadFrameParameters (x : Params ρ n) (j : ρ) :
    parameterFrameMatrix (dualHeadFrameParameters x) j = dualHeadFrameMatrix (parameterFrameMatrix x j) := rfl

/-- The actual weak common-plane fibres are in bijection under reflected
complementation of the indices and orthogonal complementation of planes. -/
def headFlagIncidenceFiberEquivOrthogonal (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
    (hp : p ≤ n) (x : Params ρ n) (hF : ∀ j, (parameterFrameMatrix x j).det ≠ 0) :
    HeadFlagIncidenceFiber K p x ≃
      HeadFlagIncidenceFiber (fun j ↦ reflectedComplement (K j)) (n-p) (dualHeadFrameParameters x) := by
  let e := grassmannianOrthogonalEquiv (p := p) hp
  have hIff (W : GrassmannianSpace (Space n) p) : (W,x) ∈ headFlagIncidenceSet K p ↔
      (e W, dualHeadFrameParameters x) ∈ headFlagIncidenceSet (fun j ↦ reflectedComplement (K j)) (n-p) := by
    rw [headFlagIncidenceSet_iff_euclidean, headFlagIncidenceSet_iff_euclidean]
    have hStep (j : ρ) : FlagIncidence W.val (euclideanHeadFrameStep (parameterFrameMatrix x j)) (K j) ↔
        FlagIncidence (e W).val (euclideanHeadFrameStep (parameterFrameMatrix (dualHeadFrameParameters x) j))
          (reflectedComplement (K j)) := by
      let F := euclideanHeadFrameStep (parameterFrameMatrix x j)
      let S := K j
      have hW : Module.finrank ℂ W.val = S.card := W.property.trans (hK j).symm
      have hFlag := flagIncidence_orthogonal_iff W.val F S finrank_euclideanSpace_fin hW
        (fun a ha ↦ finrank_euclideanHeadFrameStep _ (hF j) ha)
      have hStepEq (a : ℕ) (ha : a ≤ n) : (F (n-a))ᗮ = euclideanHeadFrameStep (parameterFrameMatrix (dualHeadFrameParameters x) j) a := by
        rw [parameterFrameMatrix_dualHeadFrameParameters]
        exact euclideanHeadFrameStep_orthogonal_eq_dual _ (hF j) ha
      constructor
      · intro h a ha
        have h' : (reflectedComplement S ∩ spectralPrefix n a).card ≤
            Module.finrank ℂ ↥(W.valᗮ ⊓ (F (n-a))ᗮ) := hFlag.mpr h a ha
        rw [hStepEq a ha] at h'
        exact h'
      · intro h
        apply hFlag.mp
        intro a ha
        change (reflectedComplement S ∩ spectralPrefix n a).card ≤
          Module.finrank ℂ ↥(W.valᗮ ⊓ (F (n-a))ᗮ)
        rw [hStepEq a ha]
        exact h a ha
    exact forall_congr' hStep
  exact (headFlagIncidenceFiberEquiv K p x).symm.trans ((e.subtypeEquiv hIff).trans
    (headFlagIncidenceFiberEquiv (fun j ↦ reflectedComplement (K j)) (n-p) (dualHeadFrameParameters x)))

end QtSelection.LR.Horn
