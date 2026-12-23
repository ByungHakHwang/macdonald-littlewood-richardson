import QtSelection.LR.Horn.Spectra.SchubertGraphLocalUniqueness

/-!
# Local persistence of singleton spectral flag incidence

Use quotient maps to express perturbed flag steps as moving kernels.
Compactness confines their simultaneous incidences to the local graph
chart whenever the central incidence plane is the horizontal plane.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [CompleteSpace E]

private abbrev FlagTuple (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [CompleteSpace E] in
private theorem continuous_eval_block_operator :
    Continuous (fun x : FlagPerturbation E F × (E × F) ↦ flagPerturbationOperator x.1 x.2) := by
  change Continuous (fun x : FlagPerturbation E F × (E × F) ↦
    (x.2.1 + x.1.1 x.2.1 + x.1.2.1 x.2.2, x.1.2.2.1 x.2.1 + (x.2.2 + x.1.2.2.2 x.2.2)))
  fun_prop

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [CompleteSpace E] in
private theorem continuous_mkQ_block_operator {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace Q] (S : Submodule ℂ (E × F))
    {q : Q → FlagPerturbation E F} (hq : Continuous q) (T : V ≃L[ℂ] E × F) :
    Continuous (fun z : Q × V ↦
      S.mkQ.comp ((flagPerturbationOperator (q z.1)).toLinearMap.comp
        T.toLinearEquiv.toLinearMap) z.2) :=
  S.continuous_mkQ.comp (continuous_eval_block_operator.comp
    ((hq.comp continuous_fst).prodMk (T.continuous.comp continuous_snd)))

set_option maxHeartbeats 850000 in
/-- Every nearby incidence plane of a central singleton lies in an
arbitrarily small graph neighborhood of the horizontal plane. -/
theorem eventually_graph_of_unique_graphFlagIncidence
    {ι κ ζ : Type*}
    (G : ι → Submodule ℂ (E × F)) (H : κ → Submodule ℂ (E × F))
    (J : ζ → Submodule ℂ (E × F)) (d : ι → ℕ) (e : κ → ℕ) (f : ζ → ℕ)
    (hUnique : ∀ X, graphFlagIncidence G H J d e f 0 X → X = (0 : E →ₗ[ℂ] F).graph)
    (N : Set (E →L[ℂ] F)) (hN : N ∈ 𝓝 0) :
    ∀ᶠ P : FlagTuple E F in 𝓝 0, ∀ X, graphFlagIncidence G H J d e f P X →
      ∃ x ∈ N, X = x.toLinearMap.graph := by
  let V := EuclideanSpace ℂ (Fin (Module.finrank ℂ (E × F)))
  let T : V ≃L[ℂ] E × F :=
    (LinearEquiv.ofFinrankEq V (E × F) finrank_euclideanSpace_fin).toContinuousLinearEquiv
  let t := T.toLinearEquiv.toLinearMap
  let I := ι ⊕ κ ⊕ ζ
  let Q := FlagTuple E F
  let Step : I → Submodule ℂ (E × F) := Sum.elim G (Sum.elim H J)
  let k : I → ℕ := Sum.elim d (Sum.elim e f)
  let q (i : I) (P : Q) : FlagPerturbation E F :=
    Sum.elim (fun _ ↦ P.1.1) (Sum.elim (fun _ ↦ P.1.2) (fun _ ↦ P.2)) i
  have hq (i : I) : Continuous (q i) := by
    rcases i with i | (i | i)
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd
  let Y (i : I) := (E × F) ⧸ Step i
  let p (i : I) (P : Q) : V →ₗ[ℂ] Y i := (Step i).mkQ.comp
    ((flagPerturbationOperator (q i P)).toLinearMap.comp t)
  let (i : I) : IsClosed (Step i : Set (E × F)) := (Step i).closed_of_finiteDimensional
  let (i : I) : T2Space (Y i) := inferInstanceAs (T2Space ((E × F) ⧸ Step i))
  have hp (i : I) : Continuous (fun z : Q × V ↦ p i z.1 z.2) :=
    continuous_mkQ_block_operator (Step i) (hq i) T
  have hRank (X : Submodule ℂ V) : Module.finrank ℂ X = Module.finrank ℂ (X.map t) :=
    (Submodule.equivMapOfInjective t T.injective X).finrank_eq
  have hInter (X : Submodule ℂ V) (P : Q) (i : I) :
      Module.finrank ℂ ↥(X ⊓ LinearMap.ker (p i P)) =
        Module.finrank ℂ ↥(X.map t ⊓ (Step i).comap (flagPerturbationOperator (q i P)).toLinearMap) := by
    rw [hRank, Submodule.map_inf _ T.injective]
    change Module.finrank ℂ ↥(X.map t ⊓ (LinearMap.ker ((Step i).mkQ.comp
      ((flagPerturbationOperator (q i P)).toLinearMap.comp t))).map t) = _
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_comp,
      Submodule.map_comap_eq_of_surjective T.surjective]
  have hInc (P : Q) (X : Submodule ℂ V) :
      graphFlagIncidence G H J d e f P (X.map t) ↔
        Module.finrank ℂ X = Module.finrank ℂ E ∧
          ∀ i : I, k i ≤ Module.finrank ℂ ↥(X ⊓ LinearMap.ker (p i P)) := by
    constructor
    · intro h
      refine ⟨(hRank X).trans h.1, fun i ↦ ?_⟩
      rw [hInter]
      rcases i with i | (i | i)
      · exact h.2.1 i
      · exact h.2.2.1 i
      · exact h.2.2.2 i
    · rintro ⟨hr, h⟩
      simp_rw [hInter] at h
      exact ⟨(hRank X).symm.trans hr, fun i ↦ h (.inl i),
        fun i ↦ h (.inr (.inl i)), fun i ↦ h (.inr (.inr i))⟩
  let X₀ := ((0 : E →ₗ[ℂ] F).graph).comap t
  have h₀ (x : E) : T.symm (x, 0) ∈ X₀ := by
    change T (T.symm (x, 0)) ∈ (0 : E →ₗ[ℂ] F).graph
    rw [T.apply_symm_apply]
    rfl
  have hUnique' (X : Submodule ℂ V) (hr : Module.finrank ℂ X = Module.finrank ℂ E)
      (h : ∀ i, k i ≤ Module.finrank ℂ ↥(X ⊓ LinearMap.ker (p i 0))) : X = X₀ := by
    have he := hUnique (X.map t) ((hInc 0 X).mpr ⟨hr, h⟩)
    rw [← Submodule.comap_map_eq_of_injective T.injective X, he]
  have hNear := eventually_graph_mem_of_unique_incident_plane T p hp k 0 X₀ h₀ hUnique' N hN
  filter_upwards [hNear] with P hP X hX
  let X' := X.comap t
  have he : X'.map t = X := Submodule.map_comap_eq_of_surjective T.surjective X
  obtain ⟨hr, h⟩ := (hInc P X').mp (he ▸ hX)
  obtain ⟨x, hx, hxGraph⟩ := hP X' hr h
  exact ⟨x, hx, he.symm.trans hxGraph⟩

variable [CompleteSpace F]

/-- A transverse incidence with a singleton central fiber remains a
singleton under sufficiently small independent flag perturbations. -/
theorem eventually_existsUnique_graphFlagIncidence_of_singleton
    {n : ℕ} {ι κ ζ : Type*}
    (U V W : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hSurj : Function.Surjective (schubertQuotientTangent U V W))
    (hKer : (U ⊓ V) ⊓ W = ⊥)
    (a : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (E →L[ℂ] F))
    (G : ι → Submodule ℂ (E × F)) (H : κ → Submodule ℂ (E × F))
    (J : ζ → Submodule ℂ (E × F)) (d : ι → ℕ) (e : κ → ℕ) (f : ζ → ℕ)
    (hG : ∀ u, u ∈ U ↔ ∀ i, d i ≤ Module.finrank ℂ ↥((a u).toLinearMap.graph ⊓ G i))
    (hH : ∀ v, v ∈ V ↔ ∀ i, e i ≤ Module.finrank ℂ ↥((a v).toLinearMap.graph ⊓ H i))
    (hJ : ∀ w, w ∈ W ↔ ∀ i, f i ≤ Module.finrank ℂ ↥((a w).toLinearMap.graph ⊓ J i))
    (hUnique : ∀ X, graphFlagIncidence G H J d e f 0 X → X = (0 : E →ₗ[ℂ] F).graph) :
    ∀ᶠ P : FlagTuple E F in 𝓝 0, ∃! X, graphFlagIncidence G H J d e f P X :=
  eventually_existsUnique_graphFlagIncidence_of_confinement U V W hSurj hKer a G H J d e f
    hG hH hJ (eventually_graph_of_unique_graphFlagIncidence G H J d e f hUnique)

end QtSelection.LR.Horn
