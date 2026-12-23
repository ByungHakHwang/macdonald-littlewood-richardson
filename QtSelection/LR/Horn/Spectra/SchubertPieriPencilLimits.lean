import QtSelection.LR.Horn.Spectra.SchubertPieriPencil
import QtSelection.LR.Horn.Spectra.SchubertProjectorIncidence

/-!
# Limits of incidences with normalized pencil sections

The affine section is a continuously varying kernel on the whole
ambient space, including when the pencil is defined inside a fixed
proper subspace. This gives the upper inclusion for limits of its
incident planes.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private abbrev OmittedCoordinates (n i : ℕ) := ({j : Fin n // j.val < i} → ℂ)

private def pieriSectionKernelMap {n : ℕ} (i l : ℕ) (b : E ≃ₗ[ℂ] (Fin n → ℂ))
    (t : ℂ) : E →ₗ[ℂ] OmittedCoordinates n i × ℂ :=
  (LinearMap.pi fun j : {j : Fin n // j.val < i} ↦ (LinearMap.proj j.val).comp b.toLinearMap).prod
    ((pieriPencilCovector ℂ i l t 1).comp b.toLinearMap)

omit [FiniteDimensional ℂ E] in
private theorem ker_pieriSectionKernelMap {n : ℕ} (i l : ℕ)
    (b : E ≃ₗ[ℂ] (Fin n → ℂ)) (t : ℂ) :
    (pieriSectionKernelMap i l b t).ker = (pieriPencilSection ℂ n i l t 1).comap b.toLinearMap := by
  ext v
  change ((fun j : {j : Fin n // j.val < i} ↦ b v j.val), pieriPencilCovector ℂ i l t 1 (b v)) = 0 ↔
    b v ∈ pieriTail ℂ n i ∧ pieriPencilCovector ℂ i l t 1 (b v) = 0
  constructor
  · intro h
    refine ⟨(mem_pieriTail ℂ).mpr fun j hj ↦ ?_, congrArg Prod.snd h⟩
    exact congrFun (congrArg Prod.fst h) ⟨j, hj⟩
  · rintro ⟨hTail, hCov⟩
    exact Prod.ext (funext fun j ↦ (mem_pieriTail ℂ).mp hTail j.val j.property) hCov

private theorem continuous_pieriSectionKernelMap_eval {n : ℕ} (i l : ℕ)
    (b : E ≃ₗ[ℂ] (Fin n → ℂ)) :
    Continuous (fun z : ℂ × E ↦ pieriSectionKernelMap i l b z.1 z.2) := by
  have hb : Continuous (fun z : ℂ × E ↦ b z.2) :=
    b.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
  have hCov : Continuous (fun z : ℂ × E ↦ pieriPencilCovector ℂ i l z.1 1 (b z.2)) := by
    simp_rw [pieriPencilCovector_apply]
    apply continuous_finsetSum
    intro j _
    by_cases h : i ≤ j.val ∧ j.val < l
    · simp only [ite_eq_left h, one_pow, mul_one]
      exact (continuous_fst.pow _).mul ((continuous_apply j).comp hb)
    · simp only [ite_eq_right h, zero_mul]
      exact continuous_const
  exact (continuous_pi (fun j : {j : Fin n // j.val < i} ↦ (continuous_apply j.val).comp hb)).prodMk hCov

variable (M : Submodule ℂ E)

private def relativePieriSectionKernelMap {n : ℕ} (i l : ℕ)
    (b : M ≃ₗ[ℂ] (Fin n → ℂ)) (t : ℂ) :
    E →ₗ[ℂ] E × (OmittedCoordinates n i × ℂ) :=
  (LinearMap.id - M.starProjection.toLinearMap).prod
    ((pieriSectionKernelMap i l b t).comp M.orthogonalProjectionOnto.toLinearMap)

private theorem ker_relativePieriSectionKernelMap {n : ℕ} (i l : ℕ)
    (b : M ≃ₗ[ℂ] (Fin n → ℂ)) (t : ℂ) :
    (relativePieriSectionKernelMap M i l b t).ker =
      ((pieriPencilSection ℂ n i l t 1).comap b.toLinearMap).map M.subtype := by
  ext v
  change (v - M.starProjection v,
    pieriSectionKernelMap i l b t (M.orthogonalProjectionOnto v)) = 0 ↔ _
  constructor
  · intro h
    have hM : v ∈ M := Submodule.starProjection_eq_self_iff.mp
      (sub_eq_zero.mp (congrArg Prod.fst h)).symm
    have hz := congrArg Prod.snd h
    have hKer : M.orthogonalProjectionOnto v ∈ (pieriSectionKernelMap i l b t).ker := hz
    rw [ker_pieriSectionKernelMap] at hKer
    exact ⟨M.orthogonalProjectionOnto v, hKer, Submodule.starProjection_eq_self_iff.mpr hM⟩
  · rintro ⟨w, hw, rfl⟩
    have hStar : M.starProjection (w : E) = w := Submodule.starProjection_eq_self_iff.mpr w.property
    have hOnto : M.orthogonalProjectionOnto (w : E) = w := Subtype.ext hStar
    rw [← ker_pieriSectionKernelMap] at hw
    exact Prod.ext (by change (w : E) - M.starProjection w = 0; rw [hStar, sub_self])
      (by change pieriSectionKernelMap i l b t (M.orthogonalProjectionOnto (w : E)) = 0
          rw [hOnto]
          exact hw)

private theorem continuous_relativePieriSectionKernelMap_eval {n : ℕ} (i l : ℕ)
    (b : M ≃ₗ[ℂ] (Fin n → ℂ)) :
    Continuous (fun z : ℂ × E ↦ relativePieriSectionKernelMap M i l b z.1 z.2) := by
  have hFirst : Continuous (fun z : ℂ × E ↦ z.2 - M.starProjection z.2) :=
    continuous_snd.sub (M.starProjection.continuous.comp continuous_snd)
  let f (z : ℂ × E) : ℂ × M := (z.1, M.orthogonalProjectionOnto z.2)
  have hf : Continuous f := continuous_fst.prodMk (M.orthogonalProjectionOnto.continuous.comp continuous_snd)
  have hSecond := (continuous_pieriSectionKernelMap_eval (E := M) i l b).comp hf
  exact hFirst.prodMk hSecond

/-- Moving planes incident to the punctured relative section can only
limit to planes incident to the next tail, with the same lower bound
on the intersection dimension. -/
theorem pieri_incidence_of_tendsto_relativePencil {n i l r d : ℕ} (hi : i < l) (hl : l ≤ n)
    (b : M ≃ₗ[ℂ] (Fin n → ℂ)) {A : Type*} {f : Filter A} [f.NeBot] {t : A → ℂ}
    {W : A → Submodule ℂ E} {W₀ : Submodule ℂ E}
    (hRank₀ : Module.finrank ℂ W₀ = r) (ht : Tendsto t f (𝓝 0))
    (hLim : Tendsto (fun a ↦ (W a).starProjection) f (𝓝 W₀.starProjection))
    (hInc : ∀ᶠ a in f, t a ≠ 0 ∧ Module.finrank ℂ (W a) = r ∧
      d ≤ Module.finrank ℂ ↥(W a ⊓
        ((pieriTail ℂ n i ⊓ pieriPencilSection ℂ n 0 l (t a) 1).comap b.toLinearMap).map M.subtype)) :
    d ≤ Module.finrank ℂ ↥(W₀ ⊓ ((pieriTail ℂ n (i+1)).comap b.toLinearMap).map M.subtype) := by
  have hNear : ∀ᶠ a in f, Module.finrank ℂ (W a) = r ∧ ∀ _j : Unit,
      d ≤ Module.finrank ℂ ↥(W a ⊓ (relativePieriSectionKernelMap M i l b (t a)).ker) := by
    filter_upwards [hInc] with a ha
    refine ⟨ha.2.1, fun _ ↦ ?_⟩
    rw [ker_relativePieriSectionKernelMap, pieriPencilSection_eq_inf_of_ne_zero ℂ i l 1 ha.1]
    exact ha.2.2
  have hTogether : Tendsto (fun a ↦ (t a, (W a).starProjection)) f (𝓝 ((0 : ℂ), W₀.starProjection)) :=
    ht.prodMk_nhds hLim
  have h := incidence_of_tendsto_starProjection (fun _ : Unit ↦ relativePieriSectionKernelMap M i l b)
    (fun _ ↦ continuous_relativePieriSectionKernelMap_eval M i l b) r (fun _ ↦ d)
    hRank₀ hTogether hNear ()
  change d ≤ Module.finrank ℂ ↥(W₀ ⊓ (relativePieriSectionKernelMap M i l b 0).ker) at h
  rwa [ker_relativePieriSectionKernelMap, pieriPencilSection_zero_one ℂ hi hl] at h

end QtSelection.LR.Horn
