import QtSelection.LR.Horn.Spectra.SchubertPaddedGraphChart

/-!
# Ordered spectral frames and flag perturbations

The split spectral flags are coordinate flags in the combined ordered
eigenvector frame. Arbitrary perturbations of the inverse frame can be
expressed continuously by the graph chart's block perturbations.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ}

/-- The ambient coordinate vectors supported on a flag step. -/
def flagCoordinateSubspace (s : Finset (Fin n)) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.pi (↑s : Set (Fin n))ᶜ fun _ ↦ ⊥

@[simp] theorem mem_flagCoordinateSubspace (s : Finset (Fin n)) (v : Fin n → ℂ) :
    v ∈ flagCoordinateSubspace s ↔ ∀ i ∉ s, v i = 0 := by
  simp only [flagCoordinateSubspace, Submodule.mem_pi, Set.mem_compl_iff, Finset.mem_coe,
    Submodule.mem_bot]

private def splitCoordinates (e : Fin p ⊕ Fin q ≃ Fin n) :
    ((Fin p → ℂ) × (Fin q → ℂ)) ≃ₗ[ℂ] (Fin n → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm ≪≫ₗ LinearEquiv.funCongrLeft ℂ ℂ e.symm

variable {A : Square p} {B : Square q}

/-- The two ordered eigenbases, interleaved according to the ambient
spectral slots, give an inverse frame on the product. -/
def splitSpectralFrame (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) :
    (Vectors p × Vectors q) ≃L[ℂ] (Fin n → ℂ) :=
  ((((sortedEigenbasis hA).repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)).prodCongr
    ((sortedEigenbasis hB).repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _))).trans
      (splitCoordinates e)).toContinuousLinearEquiv

@[simp] theorem splitSpectralFrame_inl (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) (v : Vectors p × Vectors q) (i : Fin p) :
    splitSpectralFrame hA hB e v (e (.inl i)) = (sortedEigenbasis hA).repr v.1 i := by
  change Sum.elim (fun i ↦ (sortedEigenbasis hA).repr v.1 i)
    (fun j ↦ (sortedEigenbasis hB).repr v.2 j) (e.symm (e (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem splitSpectralFrame_inr (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) (v : Vectors p × Vectors q) (j : Fin q) :
    splitSpectralFrame hA hB e v (e (.inr j)) = (sortedEigenbasis hB).repr v.2 j := by
  change Sum.elim (fun i ↦ (sortedEigenbasis hA).repr v.1 i)
    (fun j ↦ (sortedEigenbasis hB).repr v.2 j) (e.symm (e (.inr j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem mem_spectralSubspace_iff_support {m : ℕ} {C : Square m}
    (hC : C.IsHermitian) (s : Finset (Fin m)) (v : Vectors m) :
    v ∈ spectralSubspace hC s ↔ ∀ i ∉ s, (sortedEigenbasis hC).repr v i = 0 := by
  classical
  let e := sortedEigenbasis hC
  change v ∈ Submodule.span ℂ (e.toBasis '' (s : Set (Fin m))) ↔ _
  rw [e.toBasis.mem_span_image]
  exact ⟨fun h i hi ↦ Finsupp.notMem_support_iff.mp (fun hn ↦ hi (h hn)),
    fun h i hi ↦ by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hi) (h i hn)⟩

/-- A split spectral flag becomes an ordinary coordinate flag in its
ordered inverse frame. -/
theorem splitSpectralFlag_eq_comap_frame (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) (s : Finset (Fin n)) :
    splitSpectralFlag hA hB e s =
      (flagCoordinateSubspace s).comap (splitSpectralFrame hA hB e).toLinearEquiv.toLinearMap := by
  ext v
  simp only [splitSpectralFlag, Submodule.mem_prod, splitSpectralFlagLeft, splitSpectralFlagRight,
    mem_spectralSubspace_iff_support, Finset.mem_filter, Finset.mem_univ, true_and,
    Submodule.mem_comap, flagCoordinateSubspace, Submodule.mem_pi, Set.mem_compl_iff,
    Finset.mem_coe, Submodule.mem_bot]
  constructor
  · rintro ⟨hA', hB'⟩ i hi
    obtain ⟨k, rfl⟩ := e.surjective i
    cases k with
    | inl j => simpa only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        splitSpectralFrame_inl] using hA' j hi
    | inr j => simpa only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        splitSpectralFrame_inr] using hB' j hi
  · intro h
    exact ⟨fun i hi ↦ by
      simpa only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        splitSpectralFrame_inl] using h (e (.inl i)) hi, fun j hj ↦ by
      simpa only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        splitSpectralFrame_inr] using h (e (.inr j)) hj⟩

section Perturbation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Recover the four perturbation blocks of an arbitrary operator. -/
def flagPerturbationOfOperator (T : (E × F) →L[ℂ] (E × F)) : FlagPerturbation E F :=
  ((ContinuousLinearMap.fst ℂ E F).comp (T.comp (ContinuousLinearMap.inl ℂ E F)) -
    ContinuousLinearMap.id ℂ E,
   (ContinuousLinearMap.fst ℂ E F).comp (T.comp (ContinuousLinearMap.inr ℂ E F)),
   (ContinuousLinearMap.snd ℂ E F).comp (T.comp (ContinuousLinearMap.inl ℂ E F)),
   (ContinuousLinearMap.snd ℂ E F).comp (T.comp (ContinuousLinearMap.inr ℂ E F)) -
    ContinuousLinearMap.id ℂ F)

@[simp] theorem flagPerturbationOfOperator_id :
    flagPerturbationOfOperator (ContinuousLinearMap.id ℂ (E × F)) = 0 := by
  simp [flagPerturbationOfOperator]

@[simp] theorem flagPerturbationOperator_ofOperator (T : (E × F) →L[ℂ] (E × F)) :
    flagPerturbationOperator (flagPerturbationOfOperator T) = T := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : T (z.1, 0) + T (0, z.2) = T z := by
    rw [← map_add]
    congr 1
    ext <;> simp
  apply Prod.ext
  · calc
      _ = (T (z.1, 0) + T (0, z.2)).1 := by
        simp only [flagPerturbationOperator, flagPerturbationOfOperator,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
          add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.coe_fst', Prod.fst_add]
        abel
      _ = _ := congrArg Prod.fst hz
  · calc
      _ = (T (z.1, 0) + T (0, z.2)).2 := by
        simp only [flagPerturbationOperator, flagPerturbationOfOperator,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
          add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.coe_snd', Prod.snd_add]
        abel
      _ = _ := congrArg Prod.snd hz

theorem continuous_flagPerturbationOfOperator :
    Continuous (flagPerturbationOfOperator (E := E) (F := F)) := by
  unfold flagPerturbationOfOperator
  fun_prop

end Perturbation

end QtSelection.LR.Horn
