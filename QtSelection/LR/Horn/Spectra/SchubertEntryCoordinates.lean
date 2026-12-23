import QtSelection.LR.Horn.Spectra.SchubertTransversality

/-!
# Entries of the Sylvester spectral tangent spaces

In eigenbases of the two reducing blocks, a tangent entry is allowed
precisely when its row and column eigenvalues have the required order.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Tangent (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {p q : ℕ}

/-- The rectangular matrix of a Sylvester tangent vector. -/
def tangentRect : Tangent (p*q) →ₗ[ℂ] Matrix (Fin q) (Fin p) ℂ where
  toFun x := Matrix.of fun j i ↦ x (finProdFinEquiv (i, j))
  map_add' x y := by ext i j; rfl
  map_smul' a x := by ext i j; rfl

theorem tangentRect_injective : Function.Injective (tangentRect (p := p) (q := q)) := by
  intro x y h
  apply PiLp.ext
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  exact congrFun (congrFun h j) i

theorem tangentRect_surjective : Function.Surjective (tangentRect (p := p) (q := q)) := by
  intro M
  refine ⟨WithLp.toLp 2 (fun k ↦ M (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1), ?_⟩
  ext j i
  change M (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 = M j i
  rw [Equiv.symm_apply_apply]

/-- The rectangular tangent matrix written in the two Hermitian
eigenvector bases. The row belongs to the complementary block. -/
def sylvesterEigenentries {A : Square p} {B : Square q} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Tangent (p*q) →ₗ[ℂ] Matrix (Fin q) (Fin p) ℂ where
  toFun x := hB.eigenvectorUnitary.valᴴ * tangentRect x * hA.eigenvectorUnitary.val
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem sylvesterEigenentries_injective {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : Function.Injective (sylvesterEigenentries hA hB) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  intro x y h
  change V.valᴴ * tangentRect x * U.val = V.valᴴ * tangentRect y * U.val at h
  have he := congrArg (fun Z : Matrix (Fin q) (Fin p) ℂ ↦ V.val * Z * U.valᴴ) h
  simp only [← Matrix.mul_assoc, show V.val * V.valᴴ = 1 from Unitary.coe_mul_star_self V,
    Matrix.one_mul] at he
  simp only [Matrix.mul_assoc, show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U,
    Matrix.mul_one] at he
  exact tangentRect_injective he

private theorem tangentRect_sylvesterDifference {A : Square p} {B : Square q} (x : Tangent (p*q)) :
    tangentRect ((sylvesterDifference A B).toEuclideanLin x) = tangentRect x * A - B * tangentRect x := by
  have hx : sylvesterColumn (tangentRect x) = Matrix.of (fun (k : Fin (p*q)) (_ : Fin 1) ↦ x k) := by
    ext k l
    change x (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = x k
    rw [Prod.eta, Equiv.apply_symm_apply]
  have hh := sylvesterDifference_mul_column A B (tangentRect x)
  rw [hx] at hh
  ext j i
  have hek := congrFun (congrFun hh (finProdFinEquiv (i,j))) 0
  change (∑ k, sylvesterDifference A B (finProdFinEquiv (i,j)) k * x k) =
    (sylvesterColumn (tangentRect x * A - B * tangentRect x)) (finProdFinEquiv (i,j)) 0 at hek
  rw [show (sylvesterColumn (tangentRect x * A - B * tangentRect x)) (finProdFinEquiv (i,j)) 0 =
      (tangentRect x * A - B * tangentRect x) j i from by
    simpa only [sylvesterRect, Matrix.of_apply] using
      congrFun (congrFun (sylvesterRect_column (tangentRect x * A - B * tangentRect x)) j) i] at hek
  exact hek

theorem sylvesterEigenentries_toEuclideanLin {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (x : Tangent (p*q)) (i : Fin p) (j : Fin q) :
    sylvesterEigenentries hA hB ((sylvesterDifference A B).toEuclideanLin x) j i =
      ((hA.eigenvalues i - hB.eigenvalues j : ℝ) : ℂ) * sylvesterEigenentries hA hB x j i := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let D := Matrix.diagonal fun k ↦ (hA.eigenvalues k : ℂ)
  let E := Matrix.diagonal fun k ↦ (hB.eigenvalues k : ℂ)
  let Y := tangentRect x
  have hAeq : A = U.val * D * U.valᴴ := hA.spectral_theorem
  have hBeq : B = V.val * E * V.valᴴ := hB.spectral_theorem
  have hu : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hv : V.valᴴ * V.val = 1 := Unitary.coe_star_mul_self V
  have hAu : A * U.val = U.val * D := by
    calc
      A * U.val = (U.val * D * U.valᴴ) * U.val := congrArg (· * U.val) hAeq
      _ = U.val * D := by rw [Matrix.mul_assoc (U.val * D), hu, Matrix.mul_one]
  have hBv : V.valᴴ * B = E * V.valᴴ := by
    calc
      V.valᴴ * B = V.valᴴ * (V.val * E * V.valᴴ) := congrArg (V.valᴴ * ·) hBeq
      _ = _ := by simp only [← Matrix.mul_assoc, hv, Matrix.one_mul]
  change (V.valᴴ * tangentRect ((sylvesterDifference A B).toEuclideanLin x) * U.val) j i =
    _ * (V.valᴴ * Y * U.val) j i
  rw [tangentRect_sylvesterDifference, Matrix.mul_sub, Matrix.sub_mul]
  have hFirst : V.valᴴ * (Y * A) * U.val = (V.valᴴ * Y * U.val) * D := by
    simp only [Matrix.mul_assoc, hAu]
  have hSecond : V.valᴴ * (B * Y) * U.val = E * (V.valᴴ * Y * U.val) := by
    simp only [← Matrix.mul_assoc, hBv]
  rw [hFirst, hSecond, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Complex.ofReal_sub]
  ring

/-- An entry of a Sylvester eigenvector can be nonzero only at a matching
difference of the left and right block eigenvalues. -/
private theorem sylvesterEigenentries_eq_zero_of_ne {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {x : Tangent (p*q)} {a : ℝ}
    (hx : (sylvesterDifference A B).toEuclideanLin x = (a : ℂ) • x) (i : Fin p) (j : Fin q)
    (h : hA.eigenvalues i - hB.eigenvalues j ≠ a) : sylvesterEigenentries hA hB x j i = 0 := by
  have he := sylvesterEigenentries_toEuclideanLin hA hB x i j
  rw [hx, map_smul, Matrix.smul_apply, smul_eq_mul] at he
  by_contra hne
  exact h (Complex.ofReal_injective (mul_right_cancel₀ hne he.symm))

/-- Selecting the Sylvester eigenspaces by any predicate on the eigenvalues
selects exactly the corresponding entries in the two block eigenbases. -/
theorem mem_sylvesterSpectralSubspace_iff {A : Square p} {B : Square q}
    (P : ℝ → Prop) [DecidablePred P] (hA : A.IsHermitian) (hB : B.IsHermitian) (x : Tangent (p*q)) :
    x ∈ spectralSubspace (sylvesterDifference_isHermitian hA hB)
        (Finset.univ.filter fun k ↦ P (sortedSpectrum (sylvesterDifference_isHermitian hA hB) k)) ↔
      ∀ i j, ¬ P (hA.eigenvalues i - hB.eigenvalues j) → sylvesterEigenentries hA hB x j i = 0 := by
  classical
  let h := sylvesterDifference_isHermitian hA hB
  let e := sortedEigenbasis h
  let s := Finset.univ.filter fun k ↦ P (sortedSpectrum h k)
  let z (k : Fin (p*q)) := e.toBasis.repr x k • e k
  have hZero (k : Fin (p*q)) (i : Fin p) (j : Fin q)
      (hn : hA.eigenvalues i - hB.eigenvalues j ≠ sortedSpectrum h k) :
      sylvesterEigenentries hA hB (e k) j i = 0 :=
    sylvesterEigenentries_eq_zero_of_ne hA hB (toEuclideanLin_sortedEigenbasis h k) i j hn
  constructor
  · intro hx i j hn
    refine Submodule.span_induction (p := fun y _ ↦ sylvesterEigenentries hA hB y j i = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, hk, rfl⟩
      apply hZero k i j
      intro he
      exact hn (he.symm ▸ (Finset.mem_filter.mp hk).2)
    · simp
    · intro u v _ _ hu hv
      simp [hu, hv]
    · intro c u _ hu
      simp [hu]
  · intro hx
    let y := ∑ k ∈ s, z k
    have hy : y ∈ spectralSubspace h s := by
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    have he : y = x := by
      apply sylvesterEigenentries_injective hA hB
      ext j i
      by_cases hOK : P (hA.eigenvalues i - hB.eigenvalues j)
      · have hZ (k : Fin (p*q)) (hk : k ∉ s) : sylvesterEigenentries hA hB (z k) j i = 0 := by
          have hne : hA.eigenvalues i - hB.eigenvalues j ≠ sortedSpectrum h k := by
            intro hEq
            exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hOK⟩)
          simp [z, hZero k i j hne]
        have hSum : (∑ k, z k) = x := e.toBasis.sum_repr x
        calc
          sylvesterEigenentries hA hB y j i = ∑ k ∈ s, sylvesterEigenentries hA hB (z k) j i := by
            simp only [y, map_sum, Matrix.sum_apply]
          _ = ∑ k, sylvesterEigenentries hA hB (z k) j i :=
            Finset.sum_eq_of_subset (Finset.subset_univ s) _ fun k _ hk ↦ hZ k hk
          _ = sylvesterEigenentries hA hB x j i := by
            rw [← hSum, map_sum, Matrix.sum_apply]
      · rw [hx i j hOK]
        change sylvesterEigenentries hA hB (∑ k ∈ s, z k) j i = 0
        simp only [map_sum, Matrix.sum_apply]
        apply Finset.sum_eq_zero
        intro k hk
        have hne : hA.eigenvalues i - hB.eigenvalues j ≠ sortedSpectrum h k := by
          intro hEq
          exact hOK (hEq.symm ▸ (Finset.mem_filter.mp hk).2)
        simp [z, hZero k i j hne]
    exact he ▸ hy

/-- The strict signed Sylvester tangent space is the space of matrices
supported on the entries with the chosen sign. -/
theorem mem_signedSpectralSubspace_sylvester_iff {A : Square p} {B : Square q} (ε : ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (x : Tangent (p*q)) :
    x ∈ signedSpectralSubspace ε (sylvesterDifference_isHermitian hA hB) ↔
    ∀ i j, ¬ 0 < ε * (hA.eigenvalues i - hB.eigenvalues j) → sylvesterEigenentries hA hB x j i = 0 :=
  mem_sylvesterSpectralSubspace_iff (fun r ↦ 0 < ε * r) hA hB x

private theorem mem_signedSylvester_iff_ordered_coordinates {n : ℕ} {A : Square p} {B : Square q}
    (ε : ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) {g : Fin n → ℝ}
    (hL : sortedSpectrum hA = fun i ↦ g (e (.inl i)))
    (hR : sortedSpectrum hB = fun j ↦ g (e (.inr j))) (x : Tangent (p*q)) :
    x ∈ signedSpectralSubspace ε (sylvesterDifference_isHermitian hA hB) ↔
      ∀ i j, ¬ 0 < ε * (g (e (.inl i)) - g (e (.inr j))) →
        sylvesterEigenentries hA hB x (spectrumIndex q j) (spectrumIndex p i) = 0 := by
  rw [mem_signedSpectralSubspace_sylvester_iff ε hA hB x]
  have hl (i : Fin p) : hA.eigenvalues (spectrumIndex p i) = g (e (.inl i)) :=
    (congrFun (sortedSpectrum_eq_comp hA) i).symm.trans (congrFun hL i)
  have hr (j : Fin q) : hB.eigenvalues (spectrumIndex q j) = g (e (.inr j)) :=
    (congrFun (sortedSpectrum_eq_comp hB) j).symm.trans (congrFun hR j)
  constructor
  · intro h i j hn
    apply h
    rwa [hl, hr]
  · intro h i j hn
    obtain ⟨i, rfl⟩ := (spectrumIndex p).surjective i
    obtain ⟨j, rfl⟩ := (spectrumIndex q).surjective j
    apply h
    rwa [hl, hr] at hn

/-- In decreasing ambient spectral order the input Schubert tangent entries
are exactly those whose complementary-block row precedes their column. -/
theorem mem_negativeSylvester_iff_schubert_entries {n : ℕ} {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    {g : Fin n → ℝ} (hg : StrictAnti g)
    (hL : sortedSpectrum hA = fun i ↦ g (e (.inl i)))
    (hR : sortedSpectrum hB = fun j ↦ g (e (.inr j))) (x : Tangent (p*q)) :
    x ∈ signedSpectralSubspace (-1) (sylvesterDifference_isHermitian hA hB) ↔
      ∀ i j, e (.inl i) ≤ e (.inr j) →
        sylvesterEigenentries hA hB x (spectrumIndex q j) (spectrumIndex p i) = 0 := by
  rw [mem_signedSylvester_iff_ordered_coordinates (-1) hA hB e hL hR x]
  have he (i j : Fin n) : (¬ 0 < (-1 : ℝ) * (g i - g j)) ↔ i ≤ j := by
    rw [neg_one_mul, not_lt, neg_nonpos, sub_nonneg]
    exact ⟨fun h ↦ le_of_not_gt fun hlt ↦ h.not_gt (hg hlt), fun h ↦ hg.antitone h⟩
  simp only [he]

end QtSelection.LR.Horn
