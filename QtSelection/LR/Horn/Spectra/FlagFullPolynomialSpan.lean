import QtSelection.LR.Horn.Spectra.FlagDeterminantTwists
import QtSelection.LR.Horn.Spectra.FlagPrefixMinorScheduling
import QtSelection.LR.Horn.Spectra.SingleFlagWeightShape

/-!
# Products of full flag polynomial spaces

Prefix-minor counts specify the tensor coordinate of each flag.
Multiplying by full determinants restores the last prefix count and
places the resulting polynomial in the product of flag minor spans.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] {n : ℕ}

private abbrev MatrixPoly (n : ℕ) := MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ
private abbrev FramePoly (ι : Type*) (n : ℕ) := MvPolynomial (ι × Fin (n+1) × Fin (n+1)) ℂ

/-- Embed a polynomial of a single matrix into one frame's variables. -/
def flagFramePolynomial (s : ι) : MatrixPoly n →ₐ[ℂ] FramePoly ι n :=
  MvPolynomial.rename (fun z ↦ (s,z.1,z.2))

/-- Span of products with one polynomial contributed by each flag. -/
def flagFrameProductSpan (V : ι → Submodule ℂ (MatrixPoly n)) : Submodule ℂ (FramePoly ι n) :=
  Submodule.span ℂ (Set.range (fun P : ∀ s, V s ↦ ∏ s, flagFramePolynomial s (P s).1))

/-- The product space of the one-flag minor spaces for the given weights. -/
def flagWeightProductSpan (a : ι → Fin (n+1) → ℕ) (ha : ∀ s, Antitone (a s)) :
    Submodule ℂ (FramePoly ι n) :=
  flagFrameProductSpan (fun s ↦ flagMinorSpan ℂ (YoungDiagram.colLen_zero_ofRowLensFin_le (a s) (ha s)))

private abbrev ProperHeight (p : ι × Fin n) : ℕ := p.2.val + 1
private abbrev FullHeight (k : Fin (n+1)) : ℕ := k.val + 1
private abbrev properHeight_le (p : ι × Fin n) : ProperHeight p ≤ n+1 := Nat.succ_le_succ p.2.isLt.le
private abbrev fullHeight_le (k : Fin (n+1)) : FullHeight k ≤ n+1 := Nat.succ_le_of_lt k.isLt

private theorem determinantTwist_prefixTensor_mem (a : ι → Fin (n+1) → ℕ) (ha : ∀ s, Antitone (a s))
    (N : ι × Fin n → ℕ) (hN : ∀ s k, N (s,k) = flagGapCount (a s) k)
    (x : PluckerTensorIndex (Fin (n+1)) ProperHeight N) :
    flagDeterminantTwist (fun s ↦ a s (Fin.last n))
      (MvPolynomial.aeval (flagPrefixMinorPolynomial properHeight_le Prod.fst) (abstractFlagPrefixTensor N x))
        ∈ flagWeightProductSpan a ha := by
  classical
  let m (s : ι) (k : Fin (n+1)) : ℕ := Fin.lastCases (a s (Fin.last n)) (fun i ↦ N (s,i)) k
  have hm (s : ι) : m s = fullFlagGapCount (a s) := by
    funext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [m, fullFlagGapCount_last]
    · simp [m, fullFlagGapCount_castSucc, hN]
  have hms (s : ι) (i : Fin n) : m s i.castSucc = N (s,i) := by simp [m]
  have hml (s : ι) : m s (Fin.last n) = a s (Fin.last n) := by simp [m]
  let I : Fin (n+1) ↪o Fin (n+1) := OrderEmbedding.ofStrictMono id strictMono_id
  let u : Set.powersetCard (Fin (n+1)) (n+1) := Set.powersetCard.ofFinEmbEquiv I
  let rowChoice (s : ι) (k : Fin (n+1)) : Fin (m s k) → Set.powersetCard (Fin (n+1)) (FullHeight k) :=
    Fin.lastCases (motive := fun k ↦ Fin (m s k) → Set.powersetCard (Fin (n+1)) (FullHeight k))
      (fun _ ↦ u) (fun i j ↦ x ⟨(s,i), Fin.cast (hms s i) j⟩) k
  let y (s : ι) : PluckerTensorIndex (Fin (n+1)) FullHeight (m s) :=
    fun p ↦ rowChoice s p.1 p.2
  let P (s : ι) : MatrixPoly n := singleFlagTensorPolynomial fullHeight_le (m s) (y s)
  have hP (s : ι) : P s ∈ flagMinorSpan ℂ (YoungDiagram.colLen_zero_ofRowLensFin_le (a s) (ha s)) := by
    rw [← span_singleFlagTensorPolynomial_fullWeight_eq_flagMinorSpan (a s) (ha s), ← hm]
    exact Submodule.subset_span (Set.mem_range_self (y s))
  apply Submodule.subset_span
  refine ⟨fun s ↦ ⟨P s, hP s⟩, ?_⟩
  have hFactor (s : ι) :
      flagFramePolynomial s (P s) =
        (∏ i : Fin n, ∏ j : Fin (N (s,i)),
          flagPrefixMinorPolynomial properHeight_le Prod.fst ⟨(s,i), x ⟨(s,i),j⟩⟩) *
        ((Matrix.of fun i j : Fin (n+1) ↦ (MvPolynomial.X (s,i,j) : FramePoly ι n)).det) ^ a s (Fin.last n) := by
    unfold P singleFlagTensorPolynomial
    rw [map_prod, Fintype.prod_sigma, Fin.prod_univ_castSucc]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      let minor (j : Fin (N (s,i))) := flagPrefixMinorPolynomial properHeight_le Prod.fst
        ⟨(s,i), x ⟨(s,i),j⟩⟩
      calc
        _ = ∏ j : Fin (m s i.castSucc), minor (Fin.cast (hms s i) j) := by
          apply Finset.prod_congr rfl
          intro j _
          simp only [y, rowChoice, Fin.lastCases_castSucc]
          dsimp only [minor]
          rw [flagFramePolynomial, AlgHom.map_det, flagPrefixMinorPolynomial]
          congr 1
          ext i j : 1
          simp [flagPrefixFrame]
        _ = _ := Equiv.prod_comp (finCongr (hms s i)) minor
    · have hDet :
          flagFramePolynomial s
              (((flagPrefixFrame (fullHeight_le (Fin.last n))
                (Matrix.of fun i j ↦ MvPolynomial.X (i,j))).submatrix I id).det) =
            (Matrix.of fun i j : Fin (n+1) ↦ (MvPolynomial.X (s,i,j) : FramePoly ι n)).det := by
        rw [flagFramePolynomial, AlgHom.map_det]
        congr 1
        ext i j : 1
        simp [flagPrefixFrame, I]
      simp only [y, rowChoice, Fin.lastCases_last, u, Equiv.symm_apply_apply, hDet,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hml]
  change (∏ s, flagFramePolynomial s (P s)) = _
  simp only [hFactor, flagDeterminantTwist, abstractFlagPrefixTensor, map_prod, MvPolynomial.aeval_X,
    Fintype.prod_sigma, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  exact mul_comm _ _

/-- A polynomial in the prescribed proper prefix-minor space enters
the full product of flag minor spans after restoring determinants. -/
theorem flagDeterminantTwist_mem_flagWeightProductSpan [DecidableEq ι]
    (a : ι → Fin (n+1) → ℕ) (ha : ∀ s, Antitone (a s))
    {P : FramePoly ι n}
    (hP : P ∈ flagPrefixMinorProductSpace properHeight_le Prod.fst
      (fun p : ι × Fin n ↦ flagGapCount (a p.1) p.2)) :
    flagDeterminantTwist (fun s ↦ a s (Fin.last n)) P ∈ flagWeightProductSpan a ha := by
  classical
  obtain ⟨q,hq,rfl⟩ := hP
  change q.IsWeightedHomogeneous flagPrefixMinorWeight _ at hq
  change flagDeterminantTwist _ (MvPolynomial.aeval _ q) ∈ _
  rw [q.as_sum]
  simp only [flagDeterminantTwist, map_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro m hm
  obtain ⟨x,hx⟩ := exists_abstractFlagPrefixTensor_eq_monomial m (hq (MvPolynomial.mem_support_iff.mp hm))
  have hMonomial : MvPolynomial.monomial m (q.coeff m) =
      q.coeff m • abstractFlagPrefixTensor (fun p : ι × Fin n ↦ flagGapCount (a p.1) p.2) x := by
    rw [hx, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hMonomial, map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ _ (determinantTwist_prefixTensor_mem a ha _ (fun _ _ ↦ rfl) x)

end QtSelection.LR.Horn
