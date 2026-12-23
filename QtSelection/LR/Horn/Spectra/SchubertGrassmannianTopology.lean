import QtSelection.LR.Horn.Spectra.SchubertIncidenceConfinement

/-!
# The compact Grassmannian of complex planes

The orthogonal projector determines the plane and gives the
Grassmannian its topology. Compactness follows from orthonormal frames.
-/

noncomputable section

open Set Topology

namespace QtSelection.LR.Horn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The finite-dimensional complex Grassmannian of planes of rank `r`. -/
def GrassmannianSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℕ) : Type _ := {W : Submodule ℂ E // Module.finrank ℂ W = r}

/-- The orthogonal projector representing a Grassmannian point. -/
def GrassmannianSpace.projector {r : ℕ} (W : GrassmannianSpace E r) : E →L[ℂ] E :=
  W.val.starProjection

instance {r : ℕ} : TopologicalSpace (GrassmannianSpace E r) :=
  TopologicalSpace.induced GrassmannianSpace.projector inferInstance

theorem GrassmannianSpace.projector_injective {r : ℕ} :
    Function.Injective (GrassmannianSpace.projector (E := E) (r := r)) := by
  intro W Z h
  apply Subtype.ext
  ext x
  rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff]
  exact congrArg (fun P : E →L[ℂ] E ↦ P x = x) h |>.to_iff

theorem GrassmannianSpace.isEmbedding_projector {r : ℕ} :
    IsEmbedding (GrassmannianSpace.projector (E := E) (r := r)) :=
  GrassmannianSpace.projector_injective.isEmbedding_induced

instance {r : ℕ} : T2Space (GrassmannianSpace E r) :=
  GrassmannianSpace.isEmbedding_projector.t2Space

theorem GrassmannianSpace.continuous_projector {r : ℕ} :
    Continuous (GrassmannianSpace.projector (E := E) (r := r)) :=
  GrassmannianSpace.isEmbedding_projector.continuous

/-- Span of an orthonormal frame as a point of the Grassmannian. -/
def GrassmannianSpace.ofOrthonormalFrame {r : ℕ} (v : OrthonormalFrame E r) : GrassmannianSpace E r :=
  ⟨Submodule.span ℂ (Set.range v.val),
    (finrank_span_eq_card v.property.linearIndependent).trans (Fintype.card_fin r)⟩

theorem GrassmannianSpace.continuous_ofOrthonormalFrame (r : ℕ) :
    Continuous (GrassmannianSpace.ofOrthonormalFrame (E := E) (r := r)) :=
  continuous_induced_rng.mpr (continuous_starProjection_span_orthonormalFrame r)

theorem GrassmannianSpace.surjective_ofOrthonormalFrame (r : ℕ) :
    Function.Surjective (GrassmannianSpace.ofOrthonormalFrame (E := E) (r := r)) := by
  intro W
  let b := (stdOrthonormalBasis ℂ W.val).reindex (finCongr W.property)
  let v (i : Fin r) : E := (b i).val
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp b.orthonormal
  refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
  change Submodule.span ℂ (Set.range v) = W.val
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b i).property
  · rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, W.property]

instance {r : ℕ} : CompactSpace (GrassmannianSpace E r) := by
  let _ : CompactSpace (OrthonormalFrame E r) := compactSpace_orthonormalFrame r
  exact (GrassmannianSpace.surjective_ofOrthonormalFrame r).compactSpace
    (GrassmannianSpace.continuous_ofOrthonormalFrame r)

end QtSelection.LR.Horn
