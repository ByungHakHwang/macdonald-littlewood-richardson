import QtSelection.LR.Horn.Spectra.SchubertGraphSingleton
import QtSelection.LR.Horn.Spectra.SchubertPaddedGraphChart
import QtSelection.LR.Horn.Spectra.SpectralIncidenceUniqueness
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The singleton incidence of a common spectral split

Use the Hilbert product on the two blocks to compare the three traces.
Strictness of the output spectrum then forces every vector in the
output-adapted orthonormal basis to have zero right component.
-/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev SplitSpace (p q : ℕ) := WithLp 2 (Vectors p × Vectors q)

private theorem sum_re_inner_linearMap_eq_of_bases
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] {W : Submodule ℂ E} (L : E →ₗ[ℂ] E)
    (e f : OrthonormalBasis ι ℂ W) :
    (∑ i, (⟪(e i : E), L (e i : E)⟫_ℂ).re) = ∑ j, (⟪(f j : E), L (f j : E)⟫_ℂ).re := by
  let R : W →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap.comp (L.comp W.subtype)
  have hTrace (b : OrthonormalBasis ι ℂ W) :
      (LinearMap.trace ℂ W R).re = ∑ i, (⟪(b i : E), L (b i : E)⟫_ℂ).re := by
    classical
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change (b.repr (R (b i)) i).re = _
    rw [b.repr_apply_apply]
    exact congrArg Complex.re (W.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) _)
  exact (hTrace e).symm.trans (hTrace f)

variable {n p q : ℕ} {A : Square p} {B : Square q}

private def splitForm (A : Square p) (B : Square q) (x : SplitSpace p q) : ℝ :=
  quadForm A (WithLp.ofLp x).1 + quadForm B (WithLp.ofLp x).2

private theorem sum_splitForm_eq_of_bases {W : Submodule ℂ (SplitSpace p q)} {ι : Type*}
    [Fintype ι] (A : Square p) (B : Square q) (e f : OrthonormalBasis ι ℂ W) :
    (∑ i, splitForm A B (e i : SplitSpace p q)) = ∑ j, splitForm A B (f j : SplitSpace p q) := by
  let t := WithLp.linearEquiv 2 ℂ (Vectors p × Vectors q)
  let L := t.symm.toLinearMap.comp ((A.toEuclideanLin.prodMap B.toEuclideanLin).comp t.toLinearMap)
  have hL (x : SplitSpace p q) : (⟪x, L x⟫_ℂ).re = splitForm A B x := by
    rw [WithLp.prod_inner_apply, Complex.add_re]
    rfl
  simpa only [hL] using sum_re_inner_linearMap_eq_of_bases L e f

private theorem splitForm_le_of_tail (hA : A.IsHermitian) (hB : B.IsHermitian)
    {s : Fin n → ℝ} (hs : Antitone s)
    (e : SortedSpectralInterleaving s (sortedSpectrum hA) (sortedSpectrum hB))
    (k : Fin n) (x : SplitSpace p q) (hx : WithLp.ofLp x ∈ splitSpectralFlag hA hB e.index (Finset.Ici k)) :
    splitForm A B x ≤ s k * ‖x‖ ^ 2 := by
  rw [splitForm, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  apply add_le_add
  · refine quadForm_le_on_spectralSubspace hA hx.1 fun i hi ↦ ?_
    rw [congrFun e.left_eq i]
    exact hs (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici] using hi)
  · refine quadForm_le_on_spectralSubspace hB hx.2 fun i hi ↦ ?_
    rw [congrFun e.right_eq i]
    exact hs (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici] using hi)

private theorem splitForm_head_bound_and_equality (hA : A.IsHermitian) (hB : B.IsHermitian)
    {s : Fin n → ℝ} (hs : StrictAnti s)
    (e : SortedSpectralInterleaving s (sortedSpectrum hA) (sortedSpectrum hB))
    (i : Fin p) (x : SplitSpace p q)
    (hx : WithLp.ofLp x ∈ splitSpectralFlag hA hB e.index (Finset.Iic (e.index (.inl i)))) :
    s (e.index (.inl i)) * ‖x‖ ^ 2 ≤ splitForm A B x ∧
      (splitForm A B x = s (e.index (.inl i)) * ‖x‖ ^ 2 → (WithLp.ofLp x).2 = 0) := by
  let c := s (e.index (.inl i))
  let L := Finset.univ.filter fun j : Fin p ↦ e.index (.inl j) ∈ Finset.Iic (e.index (.inl i))
  let R := Finset.univ.filter fun j : Fin q ↦ e.index (.inr j) ∈ Finset.Iic (e.index (.inl i))
  have hL (j : Fin p) (hj : j ∈ L) : c ≤ sortedSpectrum hA j := by
    rw [congrFun e.left_eq j]
    exact hs.antitone (by simpa only [L, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Iic] using hj)
  have hR (j : Fin q) (hj : j ∈ R) : c ≤ sortedSpectrum hB j := by
    rw [congrFun e.right_eq j]
    exact hs.antitone (by simpa only [R, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Iic] using hj)
  have hLBound := le_quadForm_on_spectralSubspace hA hx.1 hL
  have hRBound := le_quadForm_on_spectralSubspace hB hx.2 hR
  constructor
  · change c * ‖x‖ ^ 2 ≤ _
    rw [splitForm, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    exact add_le_add hLBound hRBound
  · intro hEq
    change splitForm A B x = c * ‖x‖ ^ 2 at hEq
    rw [splitForm, WithLp.prod_norm_sq_eq_of_L2, mul_add] at hEq
    change quadForm A (WithLp.ofLp x).1 + quadForm B (WithLp.ofLp x).2 =
      c * ‖(WithLp.ofLp x).1‖ ^ 2 + c * ‖(WithLp.ofLp x).2‖ ^ 2 at hEq
    have he : quadForm B (WithLp.ofLp x).2 = c * ‖(WithLp.ofLp x).2‖ ^ 2 := by linarith
    have hSupport := mem_spectralSubspace_filter_of_quadForm_eq_lower_bound hB hx.2 hR he
    have hEmpty : R.filter (fun j ↦ sortedSpectrum hB j = c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hv := (Finset.mem_filter.mp hj).2
      change sortedSpectrum hB j = s (e.index (.inl i)) at hv
      rw [congrFun e.right_eq j] at hv
      exact Sum.inr_ne_inl (e.index.injective (hs.injective hv))
    rw [hEmpty] at hSupport
    simpa [spectralSubspace] using hSupport

private theorem finrank_splitLeft_tail (hA : A.IsHermitian) {s : Fin n → ℝ}
    {b : Fin q → ℝ} (e : SortedSpectralInterleaving s (sortedSpectrum hA) b) (i : Fin p) :
    Module.finrank ℂ (splitSpectralFlagLeft hA e.index (Finset.Ici (e.index (.inl i)))) = p-i.val := by
  rw [splitSpectralFlagLeft, finrank_spectralSubspace, ← Fin.card_Ici i]
  congr 1
  ext j
  simp [e.left_mono.le_iff_le]

private theorem finrank_splitLeft_head (hA : A.IsHermitian) {s : Fin n → ℝ}
    {b : Fin q → ℝ} (e : SortedSpectralInterleaving s (sortedSpectrum hA) b) (i : Fin p) :
    Module.finrank ℂ (splitSpectralFlagLeft hA e.index (Finset.Iic (e.index (.inl i)))) = i.val+1 := by
  rw [splitSpectralFlagLeft, finrank_spectralSubspace, ← Fin.card_Iic i]
  congr 1
  ext j
  simp [e.left_mono.le_iff_le]

/-- If the output of a common spectral split has distinct eigenvalues,
its simultaneous tail, tail and head incidences determine the left block. -/
theorem eq_zero_graph_of_split_spectralFlagIncidence
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α β γ : Fin n → ℝ} (hα : Antitone α) (hβ : Antitone β) (hγ : StrictAnti γ)
    (eA : SortedSpectralInterleaving α (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving β (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR)))
    (X : Submodule ℂ (Vectors p × Vectors q)) (hX : Module.finrank ℂ X = p)
    (hA : ∀ i : Fin p, p-i.val ≤ Module.finrank ℂ ↥(X ⊓
      splitSpectralFlag hAL hAR eA.index (Finset.Ici (eA.index (.inl i)))))
    (hB : ∀ i : Fin p, p-i.val ≤ Module.finrank ℂ ↥(X ⊓
      splitSpectralFlag hBL hBR eB.index (Finset.Ici (eB.index (.inl i)))))
    (hC : ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(X ⊓
      splitSpectralFlag (hAL.add hBL) (hAR.add hBR) eC.index (Finset.Iic (eC.index (.inl i))))) :
    X = (0 : Vectors p →ₗ[ℂ] Vectors q).graph := by
  let t := (WithLp.linearEquiv 2 ℂ (Vectors p × Vectors q)).toLinearMap
  have ht : Function.Bijective t := (WithLp.linearEquiv 2 ℂ (Vectors p × Vectors q)).bijective
  let Y := X.comap t
  have hMap : Y.map t = X := Submodule.map_comap_eq_of_surjective ht.surjective X
  have hY : Module.finrank ℂ Y = p := by
    rw [(Submodule.equivMapOfInjective t ht.injective Y).finrank_eq, hMap, hX]
  have hInf (S : Submodule ℂ (Vectors p × Vectors q)) :
      Module.finrank ℂ ↥(Y ⊓ S.comap t) = Module.finrank ℂ ↥(X ⊓ S) := by
    rw [(Submodule.equivMapOfInjective t ht.injective _).finrank_eq,
      ← Submodule.map_inf_eq_map_inf_comap, hMap]
  let D (i : Fin p) := (splitSpectralFlag hAL hAR eA.index (Finset.Ici (eA.index (.inl i)))).comap t
  let E (i : Fin p) := (splitSpectralFlag hBL hBR eB.index (Finset.Ici (eB.index (.inl i)))).comap t
  let F (i : Fin p) := (splitSpectralFlag (hAL.add hBL) (hAR.add hBR) eC.index
    (Finset.Iic (eC.index (.inl i)))).comap t
  have hRev (i : Fin p) : p-i.rev.val = i.val+1 := by
    have hi := i.isLt
    rw [Fin.val_rev]
    omega
  obtain ⟨a, ha⟩ := orthonormalBasis_on_flag Y hY Fin.revPerm D (fun i ↦ by
    change i.val + 1 ≤ Module.finrank ℂ ↥(Y ⊓ (splitSpectralFlag _ _ _ _).comap t)
    rw [hInf, ← hRev]
    exact hA i.rev)
  obtain ⟨b, hb⟩ := orthonormalBasis_on_flag Y hY Fin.revPerm E (fun i ↦ by
    change i.val + 1 ≤ Module.finrank ℂ ↥(Y ⊓ (splitSpectralFlag _ _ _ _).comap t)
    rw [hInf, ← hRev]
    exact hB i.rev)
  obtain ⟨c, hc⟩ := orthonormalBasis_on_flag Y hY (Equiv.refl (Fin p)) F (fun i ↦ by
    change i.val+1 ≤ Module.finrank ℂ ↥(Y ⊓ (splitSpectralFlag _ _ _ _).comap t)
    rw [hInf]
    exact hC i)
  have hUpperA (i : Fin p) : splitForm AL AR (a i : SplitSpace p q) ≤ α (eA.index (.inl i)) := by
    have hOne : ‖(a i : SplitSpace p q)‖ = 1 := a.orthonormal.norm_eq_one i
    simpa only [hOne, one_pow, mul_one] using
      splitForm_le_of_tail hAL hAR hα eA _ (a i) (ha i)
  have hUpperB (i : Fin p) : splitForm BL BR (b i : SplitSpace p q) ≤ β (eB.index (.inl i)) := by
    have hOne : ‖(b i : SplitSpace p q)‖ = 1 := b.orthonormal.norm_eq_one i
    simpa only [hOne, one_pow, mul_one] using
      splitForm_le_of_tail hBL hBR hβ eB _ (b i) (hb i)
  have hLowerC (i : Fin p) : γ (eC.index (.inl i)) ≤ splitForm (AL + BL) (AR + BR) (c i : SplitSpace p q) := by
    have hOne : ‖(c i : SplitSpace p q)‖ = 1 := c.orthonormal.norm_eq_one i
    simpa only [hOne, one_pow, mul_one] using
      (splitForm_head_bound_and_equality (hAL.add hBL) (hAR.add hBR) hγ eC i (c i) (hc i)).1
  have hTrace : (∑ i : Fin p, γ (eC.index (.inl i))) =
      (∑ i : Fin p, α (eA.index (.inl i))) + ∑ i : Fin p, β (eB.index (.inl i)) := by
    rw [← eC.left_eq, ← eA.left_eq, ← eB.left_eq, ← trace_re_eq_sum_sortedSpectrum,
      ← trace_re_eq_sum_sortedSpectrum, ← trace_re_eq_sum_sortedSpectrum, Matrix.trace_add, Complex.add_re]
  have hSum : (∑ i, splitForm (AL + BL) (AR + BR) (c i : SplitSpace p q)) ≤
      ∑ i : Fin p, γ (eC.index (.inl i)) := by
    have hAdd (x : SplitSpace p q) : splitForm (AL + BL) (AR + BR) x =
        splitForm AL AR x + splitForm BL BR x := by
      simp only [splitForm, quadForm_add]
      abel
    simp_rw [hAdd, Finset.sum_add_distrib]
    rw [sum_splitForm_eq_of_bases AL AR c a, sum_splitForm_eq_of_bases BL BR c b, hTrace]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ hUpperA i) (Finset.sum_le_sum fun i _ ↦ hUpperB i)
  have hRight (i : Fin p) : (WithLp.ofLp (c i : SplitSpace p q)).2 = 0 := by
    have hVal : splitForm (AL + BL) (AR + BR) (c i : SplitSpace p q) = γ (eC.index (.inl i)) := by
      refine le_antisymm ?_ (hLowerC i)
      by_contra! hlt
      exact (not_lt_of_ge hSum) (Finset.sum_lt_sum (fun j _ ↦ hLowerC j) ⟨i, Finset.mem_univ i, hlt⟩)
    apply (splitForm_head_bound_and_equality (hAL.add hBL) (hAR.add hBR) hγ eC i (c i) (hc i)).2
    have hOne : ‖(c i : SplitSpace p q)‖ = 1 := c.orthonormal.norm_eq_one i
    simpa only [hOne, one_pow, mul_one] using hVal
  apply Submodule.eq_of_le_of_finrank_eq
  · have hSpan : Submodule.span ℂ (Set.range (t.comp Y.subtype ∘ c.toBasis)) = X := by
      rw [Set.range_comp, ← Submodule.map_span, c.toBasis.span_eq, Submodule.map_top,
        LinearMap.range_comp, Submodule.range_subtype, hMap]
    rw [← hSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hRight i
  · rw [hX, LinearMap.graph_eq_range_prod]
    exact finrank_euclideanSpace_fin.symm.trans
      (LinearEquiv.ofInjective _ (fun _ _ h ↦ congrArg Prod.fst h)).finrank_eq

/-- A common spectral split at the degree equality has exactly one
incident plane for every sufficiently small perturbation of its three
flags, with left-first ordering at ties in the input spectra. -/
theorem eventually_existsUnique_spectralFlagIncidence_of_inertia_eq
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α β γ : Fin n → ℝ} (hα : Antitone α) (hβ : Antitone β) (hγ : StrictAnti γ)
    (eA : SortedSpectralInterleaving α (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving β (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR)))
    (hTieA : ∀ i j, sortedSpectrum hAL i = sortedSpectrum hAR j → eA.index (.inl i) < eA.index (.inr j))
    (hTieB : ∀ i j, sortedSpectrum hBL i = sortedSpectrum hBR j → eB.index (.inl i) < eB.index (.inr j))
    (hDim : inertiaCount (-1) (sylvesterDifference_isHermitian hAL hAR) +
      inertiaCount (-1) (sylvesterDifference_isHermitian hBL hBR) =
      inertiaCount (-1) (sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR))) :
    let D := FlagPerturbation (Vectors p) (Vectors q)
    let G (i : Fin p) := splitSpectralFlag hAL hAR eA.index (Finset.Ici (eA.index (.inl i)))
    let H (i : Fin p) := splitSpectralFlag hBL hBR eB.index (Finset.Ici (eB.index (.inl i)))
    let J (i : Fin p) := splitSpectralFlag (hAL.add hBL) (hAR.add hBR) eC.index
      (Finset.Iic (eC.index (.inl i)))
    ∀ᶠ P : (D × D) × D in 𝓝 0,
      ∃! X, graphFlagIncidence G H J (fun i : Fin p ↦ p-i.val) (fun i : Fin p ↦ p-i.val)
        (fun i : Fin p ↦ i.val+1) P X := by
  dsimp only
  let hL := sylvesterDifference_isHermitian hAL hAR
  let hM := sylvesterDifference_isHermitian hBL hBR
  let hN := sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)
  let U := nonnegativeSpectralSubspace hL
  let V := nonnegativeSpectralSubspace hM
  let W := signedSpectralSubspace (-1) hN
  have hKer : (U ⊓ V) ⊓ W = ⊥ := by
    unfold W
    rw [signedSpectralSubspace_congr_matrix (-1) (sylvesterDifference_add AL BL AR BR)
      hN (hL.add hM)]
    exact nonnegativeSpectralSubspace_inf_negative_add_eq_bot hL hM
  have hSurj : Function.Surjective (schubertQuotientTangent U V W) :=
    surjective_schubertQuotientTangent_sylvester_nonnegative hAL hBL hAR hBR hDim
  let a : Vectors (p*q) ≃L[ℂ] (Vectors p →L[ℂ] Vectors q) :=
    (((LinearEquiv.ofBijective (tangentRect (p := p) (q := q))
      ⟨tangentRect_injective, tangentRect_surjective⟩).trans Matrix.toEuclideanLin).trans
        LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  apply eventually_existsUnique_graphFlagIncidence_of_singleton U V W hSurj hKer a
  · intro u
    exact (mem_nonnegativeSylvester_iff_tailFlag hAL hAR hα eA hTieA u).trans (by
      simp_rw [finrank_splitLeft_tail hAL eA]
      rfl)
  · intro v
    exact (mem_nonnegativeSylvester_iff_tailFlag hBL hBR hβ eB hTieB v).trans (by
      simp_rw [finrank_splitLeft_tail hBL eB]
      rfl)
  · intro w
    exact (mem_negativeSylvester_iff_headFlag (hAL.add hBL) (hAR.add hBR) eC.index
      hγ eC.left_eq eC.right_eq w).trans (by
        simp_rw [finrank_splitLeft_head (hAL.add hBL) eC]
        rfl)
  · intro X hX
    have hOp : (flagPerturbationOperator (0 : FlagPerturbation (Vectors p) (Vectors q))).toLinearMap =
        LinearMap.id := by rw [flagPerturbationOperator_zero]; rfl
    have hRank : Module.finrank ℂ X = p := hX.1.trans finrank_euclideanSpace_fin
    apply eq_zero_graph_of_split_spectralFlagIncidence hAL hBL hAR hBR hα hβ hγ eA eB eC X hRank
    · intro i
      have h := hX.2.1 i
      change p-i.val ≤ Module.finrank ℂ ↥(X ⊓ (splitSpectralFlag hAL hAR eA.index
        (Finset.Ici (eA.index (.inl i)))).comap
          (flagPerturbationOperator (0 : FlagPerturbation (Vectors p) (Vectors q))).toLinearMap) at h
      rwa [hOp, Submodule.comap_id] at h
    · intro i
      have h := hX.2.2.1 i
      change p-i.val ≤ Module.finrank ℂ ↥(X ⊓ (splitSpectralFlag hBL hBR eB.index
        (Finset.Ici (eB.index (.inl i)))).comap
          (flagPerturbationOperator (0 : FlagPerturbation (Vectors p) (Vectors q))).toLinearMap) at h
      rwa [hOp, Submodule.comap_id] at h
    · intro i
      have h := hX.2.2.2 i
      change i.val+1 ≤ Module.finrank ℂ ↥(X ⊓ (splitSpectralFlag (hAL.add hBL) (hAR.add hBR) eC.index
        (Finset.Iic (eC.index (.inl i)))).comap
          (flagPerturbationOperator (0 : FlagPerturbation (Vectors p) (Vectors q))).toLinearMap) at h
      rwa [hOp, Submodule.comap_id] at h

end QtSelection.LR.Horn
