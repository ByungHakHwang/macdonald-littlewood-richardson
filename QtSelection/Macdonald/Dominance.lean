module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import PartitionDivision.Macdonald.Basic

/-!
# Weighted degree bounds for the finite Macdonald operator

Weights on the first rows turn monomial dominance into a family of degree bounds.
The Macdonald operator preserves each bound: scaling variables does not increase
weighted degree and the Vandermonde in its denominator cancels from the bound.
The resulting dominance-triangular eigenvectors agree with the lexicographically
triangular eigenvectors in PartitionDivisionLean by uniqueness.
-/

@[expose] public section

noncomputable section

open Finset
open Finsupp (weight)
open scoped Pointwise

namespace QtSelection.Macdonald

open MvPolynomial

variable {σ ι R : Type*} [CommSemiring R]

private theorem weightedTotalDegree_le_iff (w : σ → ℕ) (f : MvPolynomial σ R) (k : ℕ) :
    f.weightedTotalDegree w ≤ k ↔
      ∀ d ∈ f.support, weight w d ≤ k := by
  rw [weightedTotalDegree, Finset.sup_le_iff]

private theorem weightedTotalDegree_sum_le (w : σ → ℕ) (S : Finset ι)
    (f : ι → MvPolynomial σ R) {k : ℕ}
    (h : ∀ i ∈ S, (f i).weightedTotalDegree w ≤ k) :
    (∑ i ∈ S, f i).weightedTotalDegree w ≤ k := by
  rw [weightedTotalDegree_le_iff]
  intro d hd
  rw [mem_support_iff, coeff_sum] at hd
  obtain ⟨i, hi, hdi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact (le_weightedTotalDegree w (mem_support_iff.mpr hdi)).trans (h i hi)

private theorem weightedTotalDegree_mul_le (w : σ → ℕ) (f g : MvPolynomial σ R) :
    (f * g).weightedTotalDegree w ≤ f.weightedTotalDegree w + g.weightedTotalDegree w := by
  classical
  rw [weightedTotalDegree_le_iff]
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hd)
  rw [map_add]
  exact Nat.add_le_add (le_weightedTotalDegree w ha) (le_weightedTotalDegree w hb)

private theorem topWeightedComponent_ne_zero (w : σ → ℕ) (f : MvPolynomial σ R)
    (hf : f ≠ 0) : weightedHomogeneousComponent w (f.weightedTotalDegree w) f ≠ 0 := by
  have hnonempty := support_nonempty.mpr hf
  obtain ⟨d, hd, heq⟩ := f.support.exists_mem_eq_sup hnonempty (weight w)
  change f.weightedTotalDegree w = weight w d at heq
  intro h
  have hz := congrArg (fun p : MvPolynomial σ R ↦ p.coeff d) h
  simp [coeff_weightedHomogeneousComponent, heq] at hz
  exact mem_support_iff.mp hd hz

private theorem topWeightedComponent_mul (w : σ → ℕ) (f g : MvPolynomial σ R) :
    weightedHomogeneousComponent w (f.weightedTotalDegree w + g.weightedTotalDegree w) (f * g) =
      weightedHomogeneousComponent w (f.weightedTotalDegree w) f *
        weightedHomogeneousComponent w (g.weightedTotalDegree w) g := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases ha : f.coeff ab.1 = 0
    · simp [ha]
    by_cases hb : g.coeff ab.2 = 0
    · simp [hb]
    have hwa := le_weightedTotalDegree w (mem_support_iff.mpr ha)
    have hwb := le_weightedTotalDegree w (mem_support_iff.mpr hb)
    have hwab := Finset.mem_antidiagonal.mp hab
    rw [← hwab, map_add] at hd
    have hwa' : weight w ab.1 = f.weightedTotalDegree w := by omega
    have hwb' : weight w ab.2 = g.weightedTotalDegree w := by omega
    simp [hwa', hwb']
  · exact ((weightedHomogeneousComponent_isWeightedHomogeneous _ _).mul
        (weightedHomogeneousComponent_isWeightedHomogeneous _ _)).coeff_eq_zero d hd |>.symm

private theorem weightedTotalDegree_mul_eq {K : Type*} [CommRing K] [IsDomain K]
    (w : σ → ℕ) (f g : MvPolynomial σ K) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).weightedTotalDegree w = f.weightedTotalDegree w + g.weightedTotalDegree w := by
  refine le_antisymm (weightedTotalDegree_mul_le w f g) (le_of_not_gt fun h ↦ ?_)
  have hz := weightedHomogeneousComponent_eq_zero (w := w) _ _ h
  rw [topWeightedComponent_mul] at hz
  exact mul_ne_zero (topWeightedComponent_ne_zero w f hf) (topWeightedComponent_ne_zero w g hg) hz

variable {N : ℕ}

/-- Scaling a subset of the variables preserves every weighted degree bound. -/
theorem weightedTotalDegree_scaleVars_le (w : Fin N → ℕ) (c : R) (I : Finset (Fin N))
    (f : MvPolynomial (Fin N) R) :
    (scaleVars c I f).weightedTotalDegree w ≤ f.weightedTotalDegree w := by
  rw [weightedTotalDegree_le_iff]
  intro d hd
  rw [mem_support_iff, coeff_scaleVars] at hd
  exact le_weightedTotalDegree w (mem_support_iff.mpr (right_ne_zero_of_mul hd))

/-- The finite Macdonald operator preserves weighted degree bounds. -/
theorem weightedTotalDegree_macdonaldOp_le {K : Type*} [Field K] [CharZero K]
    (w : Fin N → ℕ) (q t : K) (r : ℕ) (f : symmetricSubalgebra (Fin N) K) :
    (↑(macdonaldOp q t r f) : MvPolynomial (Fin N) K).weightedTotalDegree w ≤
      (↑f : MvPolynomial (Fin N) K).weightedTotalDegree w := by
  let g := (↑(macdonaldOp q t r f) : MvPolynomial (Fin N) K)
  change g.weightedTotalDegree w ≤ (↑f : MvPolynomial (Fin N) K).weightedTotalDegree w
  by_cases hg : g = 0
  · simp [hg, weightedTotalDegree_zero]
  have hnum :
      (macdonaldOpNumerator q t r (↑f : MvPolynomial (Fin N) K)).weightedTotalDegree w ≤
        (vandermonde N K).weightedTotalDegree w +
          (↑f : MvPolynomial (Fin N) K).weightedTotalDegree w := by
    rw [macdonaldOpNumerator]
    apply weightedTotalDegree_sum_le
    intro I _
    exact (weightedTotalDegree_mul_le w _ _).trans
      (Nat.add_le_add (weightedTotalDegree_scaleVars_le w t I _)
        (weightedTotalDegree_scaleVars_le w q I _))
  rw [← vandermonde_mul_macdonaldOp] at hnum
  change (vandermonde N K * g).weightedTotalDegree w ≤ _ at hnum
  rw [weightedTotalDegree_mul_eq w _ _ (vandermonde_ne_zero N K) hg] at hnum
  exact Nat.le_of_add_le_add_left hnum

/-- The rows with index strictly smaller than `k`. -/
def prefixRows (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ i.val < k

/-- The number of boxes in the first `k` rows of a partition vector. -/
def prefixSize (k : ℕ) (lam : Nat.PartitionVector N) : ℕ :=
  ∑ i ∈ prefixRows N k, lam i

/-- The indicator weight on the first `k` rows. -/
def prefixWeight (N k : ℕ) (i : Fin N) : ℕ :=
  if i.val < k then 1 else 0

private theorem weight_prefixWeight (N k : ℕ) (d : Fin N →₀ ℕ) :
    weight (prefixWeight N k) d = ∑ i ∈ prefixRows N k, d i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, prefixWeight, prefixRows, Finset.sum_filter,
    mul_ite]

private theorem prefixRows_succ (i : Fin N) :
    prefixRows N (i.val + 1) = insert i (prefixRows N i.val) := by
  ext j
  simp [prefixRows, Fin.ext_iff]
  omega

private theorem prefixSize_succ (i : Fin N) (lam : Nat.PartitionVector N) :
    prefixSize (i.val + 1) lam = lam i + prefixSize i.val lam := by
  unfold prefixSize
  rw [prefixRows_succ, Finset.sum_insert]
  simp [prefixRows]

private theorem prefixSizes_injective :
    Function.Injective (fun lam : Nat.PartitionVector N ↦ fun k ↦ prefixSize k lam) := by
  intro mu lam h
  ext i
  have h0 := congrFun h i.val
  change prefixSize i.val mu = prefixSize i.val lam at h0
  have h1 := congrFun h (i.val + 1)
  simp only [prefixSize_succ] at h1
  omega

private theorem strictLex_of_prefixSize_le {mu lam : Nat.PartitionVector N}
    (h : ∀ k, prefixSize k mu ≤ prefixSize k lam) (hne : mu ≠ lam) :
    toLex (partitionVectorFinsupp mu) < toLex (partitionVectorFinsupp lam) := by
  classical
  have hnrev : ¬toLex (partitionVectorFinsupp lam) < toLex (partitionVectorFinsupp mu) := by
    rw [Finsupp.Lex.lt_iff]
    rintro ⟨i, hbefore, hi⟩
    simp only [ofLex_toLex, partitionVectorFinsupp_apply] at hbefore hi
    have hp : prefixSize i.val lam = prefixSize i.val mu := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hbefore j (by simpa [prefixRows] using hj)
    specialize h (i.val + 1)
    rw [prefixSize_succ, prefixSize_succ, hp] at h
    omega
  refine lt_of_le_of_ne (not_lt.mp hnrev) fun heq ↦ hne ?_
  ext i
  simpa using congrArg (fun x : Fin N →₀ ℕ ↦ x i) (toLex.injective heq)

private theorem sum_prefixRows_max (lam : Nat.PartitionVector N) (k : ℕ)
    (T : Finset (Fin N)) (hT : T.card = (prefixRows N k).card) :
    (∑ i ∈ T, lam i) ≤ prefixSize k lam := by
  let S := prefixRows N k
  change (∑ i ∈ T, lam i) ≤ ∑ i ∈ S, lam i
  by_cases hk : k < N
  · let cutoff : Fin N := ⟨k, hk⟩
    have hTS := Finset.card_sdiff_add_card_inter T S
    have hST := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at hST
    have hc : (T \ S).card = (S \ T).card := by
      change T.card = S.card at hT
      omega
    have hle : (∑ i ∈ T \ S, lam i) ≤ ∑ i ∈ S \ T, lam i :=
      calc
        (∑ i ∈ T \ S, lam i) ≤ ∑ _i ∈ T \ S, lam cutoff := by
          apply Finset.sum_le_sum
          intro i hi
          have hnot := (Finset.mem_sdiff.mp hi).2
          apply lam.antitone
          change k ≤ i.val
          simpa [S, prefixRows] using hnot
        _ = ∑ _i ∈ S \ T, lam cutoff := by simp [hc]
        _ ≤ ∑ i ∈ S \ T, lam i := by
          apply Finset.sum_le_sum
          intro i hi
          have hmem := (Finset.mem_sdiff.mp hi).1
          apply lam.antitone
          change i.val ≤ k
          exact Nat.le_of_lt (by simpa [S, prefixRows] using hmem)
    have hsumT := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := T) (f := lam) Finset.inter_subset_right
    have hsumS := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := S) (f := lam) Finset.inter_subset_left
    rw [Finset.sdiff_inter_self_right] at hsumT
    rw [Finset.sdiff_inter_self_left] at hsumS
    omega
  · have hS : S = Finset.univ := by
      ext i
      simpa [S, prefixRows] using (show i.val < k by omega)
    rw [hS]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ T)

private theorem weight_prefixWeight_of_mem_rearrangements (lam : Nat.PartitionVector N)
    (k : ℕ) {d : Fin N →₀ ℕ} (hd : d ∈ partitionVectorRearrangements lam) :
    weight (prefixWeight N k) d ≤ prefixSize k lam := by
  obtain ⟨e, rfl⟩ := (mem_partitionVectorRearrangements_iff lam d).mp hd
  rw [weight_prefixWeight]
  simp only [Finsupp.mapDomain_equiv_apply, partitionVectorFinsupp_apply]
  have h := sum_prefixRows_max lam k ((prefixRows N k).map e.symm.toEmbedding) (Finset.card_map _)
  rw [Finset.sum_map] at h
  exact h

/-- A monomial symmetric polynomial has weighted degree equal to the size of its row prefix. -/
theorem weightedTotalDegree_msymmVec_prefix (K : Type*) [CommSemiring K] [Nontrivial K]
    (k : ℕ) (lam : Nat.PartitionVector N) :
    (msymmVec K lam).weightedTotalDegree (prefixWeight N k) = prefixSize k lam := by
  classical
  apply le_antisymm
  · rw [weightedTotalDegree_le_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_msymmVec] at hd
    split_ifs at hd with h
    · exact weight_prefixWeight_of_mem_rearrangements lam k h
    · exact absurd rfl hd
  · have hmem : partitionVectorFinsupp lam ∈ (msymmVec K lam).support := by
      simp [MvPolynomial.mem_support_iff, coeff_msymmVec_partitionVectorFinsupp]
    simpa only [weight_prefixWeight, partitionVectorFinsupp_apply, prefixSize] using
      le_weightedTotalDegree (prefixWeight N k) hmem

/-- Strictly dominance-smaller partition vectors of a fixed size. -/
def dominanceLowerPartitionVectors (n : ℕ) (lam : Nat.PartitionVector N) :
    Set (Nat.PartitionVector N) :=
  {mu | partitionVectorDegree mu = n ∧
    (∀ k, prefixSize k mu ≤ prefixSize k lam) ∧ mu ≠ lam}

private theorem dominanceLower_subset_lexLower (n : ℕ) (lam : Nat.PartitionVector N) :
    dominanceLowerPartitionVectors n lam ⊆ lexLowerPartitionVectors n lam := by
  intro mu hmu
  exact ⟨hmu.1, strictLex_of_prefixSize_le hmu.2.1 hmu.2.2⟩

private theorem support_sub_smul_weight_le {K : Type*} [CommRing K] (w : Fin N → ℕ)
    {f g : MvPolynomial (Fin N) K} {c : K} {k : ℕ}
    (hf : f.weightedTotalDegree w ≤ k) (hg : g.weightedTotalDegree w ≤ k)
    {d : Fin N →₀ ℕ} (hd : d ∈ (f - c • g).support) : weight w d ≤ k := by
  by_contra! h
  have hf' : d ∉ f.support := fun hmem ↦ (not_le.mpr h)
    ((le_weightedTotalDegree w hmem).trans hf)
  have hg' : d ∉ g.support := fun hmem ↦ (not_le.mpr h)
    ((le_weightedTotalDegree w hmem).trans hg)
  rw [MvPolynomial.notMem_support_iff] at hf' hg'
  rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_smul, hf', hg', smul_zero, sub_zero] at hd
  exact hd rfl

/-- The Macdonald operator is triangular in the dominance order. -/
theorem macdonaldOp_msymmVec_sub_mem_span_dominance {K : Type*} [Field K] [CharZero K]
    (q t : K) (r : ℕ) (lam : Nat.PartitionVector N) :
    (↑(macdonaldOp q t r (msymmVecSym K lam)) : MvPolynomial (Fin N) K) -
        macdonaldEigenvalueR q t r lam • msymmVec K lam ∈
      Submodule.span K (msymmVec K '' dominanceLowerPartitionVectors (partitionVectorDegree lam) lam) := by
  classical
  let f := (↑(macdonaldOp q t r (msymmVecSym K lam)) : MvPolynomial (Fin N) K)
  let c := macdonaldEigenvalueR q t r lam
  let g := f - c • msymmVec K lam
  change g ∈ _
  have hsym : g.IsSymmetric :=
    (macdonaldOp q t r (msymmVecSym K lam)).2.sub ((msymmVec_isSymmetric K lam).smul c)
  have hhom : g.IsHomogeneous (partitionVectorDegree lam) :=
    (homogeneousSubmodule (Fin N) K _).sub_mem
      (IsHomogeneous.macdonaldOp q t r (isHomogeneous_msymmVec K lam))
      ((homogeneousSubmodule (Fin N) K _).smul_mem c (isHomogeneous_msymmVec K lam))
  refine hsym.mem_span_msymmVec fun mu hmu ↦ ⟨hhom.partitionVectorDegree_eq hmu, ?_, ?_⟩
  · intro k
    have hbound : f.weightedTotalDegree (prefixWeight N k) ≤ prefixSize k lam := by
      simpa only [coe_msymmVecSym, weightedTotalDegree_msymmVec_prefix] using
        weightedTotalDegree_macdonaldOp_le (prefixWeight N k) q t r (msymmVecSym K lam)
    have h := support_sub_smul_weight_le (prefixWeight N k) hbound
      (weightedTotalDegree_msymmVec_prefix K k lam).le hmu
    simpa only [weight_prefixWeight, partitionVectorFinsupp_apply, prefixSize] using h
  · rintro rfl
    have hcoeff : g.coeff (partitionVectorFinsupp mu) = 0 := by
      have hlex := macdonaldOp_msymmVec_sub_mem_span q t r mu
      refine (Submodule.span_le (p :=
        LinearMap.ker (lcoeff K (partitionVectorFinsupp mu)))).mpr ?_ hlex
      rintro _ ⟨nu, hnu, rfl⟩
      have hne : mu ≠ nu := fun h ↦ by
        subst h
        exact (lt_irrefl _) hnu.2
      simp [LinearMap.mem_ker, lcoeff_apply, coeff_msymmVec_partitionVectorFinsupp, hne]
    exact (MvPolynomial.mem_support_iff.mp hmu) hcoeff

private abbrev dominancePartialOrder (N n : ℕ) :
    PartialOrder {mu : Nat.PartitionVector N // partitionVectorDegree mu = n} :=
  PartialOrder.lift (fun mu k ↦ prefixSize k mu.1)
    (fun _ _ h ↦ Subtype.ext (prefixSizes_injective h))

local notation "𝕂" => FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The finite Macdonald polynomial is monic triangular in the dominance order. -/
theorem macdonaldP_sub_msymmVec_mem_span_dominance (lam : Nat.PartitionVector N) :
    macdonaldP lam - msymmVec 𝕂 lam ∈
      Submodule.span 𝕂 (msymmVec 𝕂 '' dominanceLowerPartitionVectors (partitionVectorDegree lam) lam) := by
  classical
  let n := partitionVectorDegree lam
  let I := {mu : Nat.PartitionVector N // partitionVectorDegree mu = n}
  let : PartialOrder I := dominancePartialOrder N n
  let d (mu : I) : 𝕂 := macdonaldEigenvalue macdonaldParamQ macdonaldParamT mu.1
  let B := msymmVecBasis 𝕂 N n
  let D := macdonaldOpRestrict (N := N) macdonaldParamQ macdonaldParamT 1 n
  have himage (mu : I) :
      (fun nu : I ↦ msymmVec 𝕂 nu.1) '' {nu | nu < mu} =
        msymmVec 𝕂 '' dominanceLowerPartitionVectors n mu.1 := by
    ext p
    constructor
    · rintro ⟨nu, hnu, rfl⟩
      have hnu' : nu < mu := hnu
      refine ⟨nu.1, ⟨nu.2, (le_of_lt hnu'), ?_⟩, rfl⟩
      exact fun h ↦ (ne_of_lt hnu') (Subtype.ext h)
    · rintro ⟨nu, hnu, rfl⟩
      let nu' : I := ⟨nu, hnu.1⟩
      refine ⟨nu', ?_, rfl⟩
      have hle : nu' ≤ mu := hnu.2.1
      exact lt_of_le_of_ne hle (fun h ↦ hnu.2.2 (congrArg (fun z : I ↦ z.1) h))
  have htri (mu : I) :
      D (B mu) - d mu • B mu ∈ Submodule.span 𝕂 (B '' {nu | nu < mu}) := by
    rw [mem_span_msymmVecBasis_image_iff, himage]
    have h := macdonaldOp_msymmVec_sub_mem_span_dominance macdonaldParamQ macdonaldParamT 1 mu.1
    rw [mu.2, macdonaldEigenvalueR_one] at h
    have hsym : symmetricHomogeneousToSubalgebra n (B mu) = msymmVecSym 𝕂 mu.1 :=
      Subtype.ext (coe_msymmVecBasis 𝕂 N n mu)
    simpa only [D, B, d, Submodule.coe_sub, Submodule.coe_smul, coe_macdonaldOpRestrict,
      hsym, coe_msymmVecBasis] using h
  have hsep (mu nu : I) (hlt : nu < mu) : d nu ≠ d mu :=
    macdonaldEigenvalue_ne_of_lexLt macdonaldParamQ macdonaldParamT
      (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) 𝕂)
      injective_toAlgHom_macdonaldField (IsScalarTower.toAlgHom_apply _ _ _ _)
      (IsScalarTower.toAlgHom_apply _ _ _ _) mu nu
      (strictLex_of_prefixSize_le (le_of_lt hlt) (fun h ↦ (ne_of_lt hlt) (Subtype.ext h)))
  let mu : I := ⟨lam, rfl⟩
  obtain ⟨v, ⟨hvspan, hveig⟩, _⟩ :=
    LinearMap.exists_unique_eigenvector_of_triangular B D d htri hsep mu
  rw [mem_span_msymmVecBasis_image_iff, himage] at hvspan
  have hvdom :
      (↑v : MvPolynomial (Fin N) 𝕂) - msymmVec 𝕂 lam ∈
        Submodule.span 𝕂 (msymmVec 𝕂 '' dominanceLowerPartitionVectors n lam) := by
    simpa only [B, mu, Submodule.coe_sub, coe_msymmVecBasis] using hvspan
  have hveig' : macdonaldOp macdonaldParamQ macdonaldParamT 1
      (symmetricHomogeneousToSubalgebra n v) =
        d mu • symmetricHomogeneousToSubalgebra n v := by
    apply Subtype.ext
    exact congrArg (fun x : symmetricHomogeneousSubmodule 𝕂 (Fin N) n ↦
      (x : MvPolynomial (Fin N) 𝕂)) hveig
  have hnum := (macdonaldOp_eq_smul_iff macdonaldParamQ macdonaldParamT 1
    (symmetricHomogeneousToSubalgebra n v) (d mu)).mp hveig'
  have hv_eq : (↑v : MvPolynomial (Fin N) 𝕂) = macdonaldP lam :=
    eq_macdonaldP
      (Submodule.span_mono (Set.image_mono (dominanceLower_subset_lexLower n lam)) hvdom)
      (by simpa only [coe_symmetricHomogeneousToSubalgebra, macdonaldOpNumerator_one, d, mu]
        using hnum)
  rwa [hv_eq] at hvdom

end QtSelection.Macdonald
