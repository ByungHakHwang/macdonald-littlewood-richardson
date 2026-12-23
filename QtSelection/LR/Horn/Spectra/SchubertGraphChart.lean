import QtSelection.LR.Horn.Spectra.HornBoundaryDegree
import QtSelection.LR.Horn.Spectra.SchubertEntryCoordinates

/-!
# Graph coordinates for Schubert incidence

When a flag splits along a plane and its complement, the graph chart
expresses the incidence conditions by vanishing matrix entries.
-/

noncomputable section

open scoped InnerProductSpace Matrix

namespace QtSelection.LR.Horn

section Graph

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Projection onto the first factor identifies the intersection of a graph
with a product subspace with the corresponding inverse-image subspace. -/
def graphInfProdEquiv (f : E →ₗ[ℂ] F) (S : Submodule ℂ E) (T : Submodule ℂ F) :
    ↥(f.graph ⊓ S.prod T) ≃ₗ[ℂ] ↥(S ⊓ T.comap f) where
  toFun x := ⟨x.val.1, x.property.2.1, by
    change f x.val.1 ∈ T
    have he : x.val.2 = f x.val.1 := x.property.1
    rw [← he]
    exact x.property.2.2⟩
  invFun x := ⟨(x.val, f x.val), rfl, x.property.1, x.property.2⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.property.1.symm)
  right_inv x := Subtype.ext rfl
  map_add' x y := Subtype.ext rfl
  map_smul' c x := Subtype.ext rfl

/-- Meeting the full projected dimension of a split flag step means that the
graph map sends its part in the plane into its part in the complement. -/
theorem finrank_le_graph_inf_prod_iff [FiniteDimensional ℂ E]
    (f : E →ₗ[ℂ] F) (S : Submodule ℂ E) (T : Submodule ℂ F) :
    Module.finrank ℂ S ≤ Module.finrank ℂ ↥(f.graph ⊓ S.prod T) ↔
      S ≤ T.comap f := by
  rw [(graphInfProdEquiv f S T).finrank_eq]
  constructor
  · intro h
    have he : S ⊓ T.comap f = S :=
      Submodule.eq_of_le_of_finrank_le inf_le_left h
    exact he ▸ (inf_le_right : S ⊓ T.comap f ≤ T.comap f)
  · intro h
    rw [inf_eq_left.mpr h]

end Graph

private abbrev Vectors (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ} {A : Square p} {B : Square q}

/-- The selected part of a flag step in the first block. -/
def splitSpectralFlagLeft (hA : A.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    (s : Finset (Fin n)) : Submodule ℂ (Vectors p) :=
  spectralSubspace hA (Finset.univ.filter fun i ↦ e (.inl i) ∈ s)

/-- The complementary part of a flag step in the second block. -/
def splitSpectralFlagRight (hB : B.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    (s : Finset (Fin n)) : Submodule ℂ (Vectors q) :=
  spectralSubspace hB (Finset.univ.filter fun j ↦ e (.inr j) ∈ s)

/-- The flag step on the block product from the two ordered eigenbases. -/
def splitSpectralFlag (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) (s : Finset (Fin n)) :
    Submodule ℂ (Vectors p × Vectors q) :=
  (splitSpectralFlagLeft hA e s).prod (splitSpectralFlagRight hB e s)

private theorem mem_spectralSubspace_iff_entries {m : ℕ} {A : Square m}
    (hA : A.IsHermitian) (s : Finset (Fin m)) (v : Vectors m) :
    v ∈ spectralSubspace hA s ↔
      ∀ j, j ∉ s → (sortedEigenbasis hA).repr v j = 0 := by
  classical
  let e := sortedEigenbasis hA
  change v ∈ Submodule.span ℂ (e.toBasis '' (s : Set (Fin m))) ↔ _
  rw [e.toBasis.mem_span_image]
  constructor
  · intro h j hj
    have hz : e.toBasis.repr v j = 0 :=
      Finsupp.notMem_support_iff.mp fun hn ↦ hj (h hn)
    exact hz
  · intro h j hj
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hj) (h j hn)

/-- A graph has the required dimension at one step of a split spectral flag
exactly when entries out of that step vanish. -/
theorem finrank_le_graph_inf_splitSpectralFlag_iff
    (hA : A.IsHermitian) (hB : B.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    (s : Finset (Fin n)) (f : Vectors p →ₗ[ℂ] Vectors q) :
    Module.finrank ℂ (splitSpectralFlagLeft hA e s) ≤
        Module.finrank ℂ ↥(f.graph ⊓ splitSpectralFlag hA hB e s) ↔
      ∀ i j, e (.inl i) ∈ s → e (.inr j) ∉ s →
        (sortedEigenbasis hB).repr (f (sortedEigenbasis hA i)) j = 0 := by
  rw [splitSpectralFlag, finrank_le_graph_inf_prod_iff, splitSpectralFlagLeft]
  rw [spectralSubspace, Submodule.span_le]
  constructor
  · intro h i j hi hj
    have hv : sortedEigenbasis hA i ∈
        (splitSpectralFlagRight hB e s).comap f :=
      h ⟨i, by simp [hi], rfl⟩
    exact (mem_spectralSubspace_iff_entries hB _ _).mp hv j (by simp [hj])
  · rintro h _ ⟨i, hi, rfl⟩
    have hi' : e (.inl i) ∈ s := (Finset.mem_filter.mp hi).2
    change f (sortedEigenbasis hA i) ∈ splitSpectralFlagRight hB e s
    apply (mem_spectralSubspace_iff_entries hB _ _).mpr
    intro j hj
    exact h i j hi' (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj)

/-- A graph map in the two block eigenbases is its Sylvester entry matrix. -/
theorem sortedEigenbasis_repr_tangentRect (hA : A.IsHermitian) (hB : B.IsHermitian)
    (x : Vectors (p*q)) (i : Fin p) (j : Fin q) :
    (sortedEigenbasis hB).repr
        ((tangentRect x).toEuclideanLin (sortedEigenbasis hA i)) j =
      sylvesterEigenentries hA hB x (spectrumIndex q j) (spectrumIndex p i) := by
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  change _ = ((hB.eigenvectorUnitary.valᴴ * tangentRect x) * hA.eigenvectorUnitary.val)
    (spectrumIndex q j) (spectrumIndex p i)
  rw [Matrix.mul_assoc]
  simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, sortedEigenbasis, OrthonormalBasis.reindex_apply,
    Equiv.symm_symm, Matrix.toLpLin_apply, Matrix.mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- In the split graph chart the full incidence conditions for the spectral
head flag are precisely membership in the negative Sylvester subspace. -/
theorem mem_negativeSylvester_iff_headFlag (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) {g : Fin n → ℝ} (hg : StrictAnti g)
    (hL : sortedSpectrum hA = fun i ↦ g (e (.inl i)))
    (hR : sortedSpectrum hB = fun j ↦ g (e (.inr j))) (x : Vectors (p*q)) :
    x ∈ signedSpectralSubspace (-1) (sylvesterDifference_isHermitian hA hB) ↔
      ∀ a : Fin p,
        Module.finrank ℂ (splitSpectralFlagLeft hA e (Finset.Iic (e (.inl a)))) ≤
          Module.finrank ℂ ↥((tangentRect x).toEuclideanLin.graph ⊓
            splitSpectralFlag hA hB e (Finset.Iic (e (.inl a)))) := by
  rw [mem_negativeSylvester_iff_schubert_entries hA hB e hg hL hR x]
  simp only [finrank_le_graph_inf_splitSpectralFlag_iff, Finset.mem_Iic,
    not_le, sortedEigenbasis_repr_tangentRect]
  constructor
  · intro h a i j hia haj
    exact h i j (hia.trans haj.le)
  · intro h i j hij
    refine h i i j le_rfl (lt_of_le_of_ne hij ?_)
    intro he
    have he' : Sum.inl i = Sum.inr j := e.injective he
    cases he'

end QtSelection.LR.Horn
