import QtSelection.LR.Horn.Spectra.BlockSpectrum
import QtSelection.LR.Horn.Spectra.CommutantSplit

/-!
# Normal coordinates for a reducible Hermitian pair

A common nonzero traceless commutant gives actual complementary Hermitian
blocks. Each of the two inputs and their sum has its own order-preserving
interleaving of the spectra on those blocks, with repeated values included.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def finsetComplementEquiv {n : ℕ} (S : Finset (Fin n)) :
    (↑Sᶜ : Type) ≃ {i : Fin n // i ∉ S} where
  toFun i := ⟨i.val, Finset.mem_compl.mp i.property⟩
  invFun i := ⟨i.val, Finset.mem_compl.mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def blockIndex {n p q : ℕ} (S : Finset (Fin n))
    (hp : S.card = p) (hq : Sᶜ.card = q) : Fin p ⊕ Fin q ≃ Fin n :=
  ((S.orderIsoOfFin hp).toEquiv.sumCongr
    ((Sᶜ.orderIsoOfFin hq).toEquiv.trans (finsetComplementEquiv S))).trans
      (Equiv.sumCompl fun i ↦ i ∈ S)

/-- An actual common block decomposition, expressed in a common unitary frame. -/
structure HermitianCommonSplit {n : ℕ} (A B : Square n) where
  p : ℕ
  q : ℕ
  p_pos : 0 < p
  q_pos : 0 < q
  U : unitary (Square n)
  index : Fin p ⊕ Fin q ≃ Fin n
  crossA : ∀ (i : Fin p) (j : Fin q),
    (Unitary.conjStarAlgAut ℂ _ U A) (index (.inl i)) (index (.inr j)) = 0
  crossB : ∀ (i : Fin p) (j : Fin q),
    (Unitary.conjStarAlgAut ℂ _ U B) (index (.inl i)) (index (.inr j)) = 0

namespace HermitianCommonSplit

variable {n : ℕ} {A B : Square n} (D : HermitianCommonSplit A B)

theorem dimension : D.p + D.q = n := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr D.index

abbrev frameA : Square n := Unitary.conjStarAlgAut ℂ _ D.U A
abbrev frameB : Square n := Unitary.conjStarAlgAut ℂ _ D.U B

/-- Principal coordinates corresponding to the left summand. -/
def leftBlock (M : Square n) : Square D.p := M.submatrix (D.index ∘ Sum.inl) (D.index ∘ Sum.inl)

/-- Principal coordinates corresponding to the right summand. -/
def rightBlock (M : Square n) : Square D.q := M.submatrix (D.index ∘ Sum.inr) (D.index ∘ Sum.inr)

abbrev leftA := D.leftBlock D.frameA
abbrev rightA := D.rightBlock D.frameA
abbrev leftB := D.leftBlock D.frameB
abbrev rightB := D.rightBlock D.frameB

abbrev frameA_isHermitian (hA : A.IsHermitian) : D.frameA.IsHermitian :=
  isHermitian_unitary_conjugate hA D.U

abbrev frameB_isHermitian (hB : B.IsHermitian) : D.frameB.IsHermitian :=
  isHermitian_unitary_conjugate hB D.U

theorem leftA_isHermitian (hA : A.IsHermitian) : D.leftA.IsHermitian :=
  (D.frameA_isHermitian hA).submatrix _

theorem rightA_isHermitian (hA : A.IsHermitian) : D.rightA.IsHermitian :=
  (D.frameA_isHermitian hA).submatrix _

theorem leftB_isHermitian (hB : B.IsHermitian) : D.leftB.IsHermitian :=
  (D.frameB_isHermitian hB).submatrix _

theorem rightB_isHermitian (hB : B.IsHermitian) : D.rightB.IsHermitian :=
  (D.frameB_isHermitian hB).submatrix _

theorem reindex_eq_fromBlocks {M : Square n} (hM : M.IsHermitian)
    (hCross : ∀ (i : Fin D.p) (j : Fin D.q), M (D.index (.inl i)) (D.index (.inr j)) = 0) :
    Matrix.reindex D.index.symm D.index.symm M =
      Matrix.fromBlocks (D.leftBlock M) 0 0 (D.rightBlock M) := by
  ext (i | i) (j | j)
  · rfl
  · exact hCross i j
  · change M (D.index (.inr i)) (D.index (.inl j)) = 0
    rw [← hM.apply, hCross j i, star_zero]
  · rfl

theorem reindex_frameA (hA : A.IsHermitian) :
    Matrix.reindex D.index.symm D.index.symm D.frameA = Matrix.fromBlocks D.leftA 0 0 D.rightA :=
  D.reindex_eq_fromBlocks (D.frameA_isHermitian hA) D.crossA

theorem reindex_frameB (hB : B.IsHermitian) :
    Matrix.reindex D.index.symm D.index.symm D.frameB = Matrix.fromBlocks D.leftB 0 0 D.rightB :=
  D.reindex_eq_fromBlocks (D.frameB_isHermitian hB) D.crossB

theorem reindex_frameSum (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.reindex D.index.symm D.index.symm (D.frameA + D.frameB) =
      Matrix.fromBlocks (D.leftA + D.leftB) 0 0 (D.rightA + D.rightB) := by
  change Matrix.reindex D.index.symm D.index.symm D.frameA +
    Matrix.reindex D.index.symm D.index.symm D.frameB = _
  rw [D.reindex_frameA hA, D.reindex_frameB hB, Matrix.fromBlocks_add]
  simp only [zero_add]

theorem frameSum_spectrum (hA : A.IsHermitian) (hB : B.IsHermitian) :
    sortedSpectrum ((D.frameA_isHermitian hA).add (D.frameB_isHermitian hB)) =
      sortedSpectrum (hA.add hB) := by
  let E := Unitary.conjStarAlgAut ℂ _ D.U
  exact (sortedSpectrum_congr (map_add E A B).symm _ _).trans
    (sortedSpectrum_unitary_conjugate (hA.add hB) D.U)

end HermitianCommonSplit

/-- A nonzero common traceless commutant determines complementary blocks
of strictly positive dimensions. -/
theorem exists_hermitianCommonSplit_of_traceless_commutant {n : ℕ} {A B : Square n}
    {T : tracelessHermitian n} (hT : T ≠ 0) (hTA : Commute T.val A) (hTB : Commute T.val B) :
    Nonempty (HermitianCommonSplit A B) := by
  obtain ⟨U, S, hS, hProper, hCross⟩ := exists_common_unitary_block_of_traceless_commutant hT hTA hTB
  have hCompl : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hProper)
  let e := blockIndex S rfl rfl
  refine ⟨⟨S.card, Sᶜ.card, Finset.card_pos.mpr hS, Finset.card_pos.mpr hCompl, U, e,
    fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · exact (hCross _ (S.orderIsoOfFin rfl i).property _
      (Finset.mem_compl.mp (Sᶜ.orderIsoOfFin rfl j).property)).1
  · exact (hCross _ (S.orderIsoOfFin rfl i).property _
      (Finset.mem_compl.mp (Sᶜ.orderIsoOfFin rfl j).property)).2

/-- The finite multiset of entries of an eigenvalue list. -/
abbrev spectralReadings {ι : Type*} [Fintype ι] (f : ι → ℝ) : Multiset ℝ :=
  (Finset.univ : Finset ι).val.map f

/-- A block diagonal equation partitions the ambient spectral multiset. -/
theorem spectralReadings_fromBlocks {n p q : ℕ} {A : Square n} {L : Square p} {R : Square q}
    (hA : A.IsHermitian) (hL : L.IsHermitian) (hR : R.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n)
    (h : Matrix.reindex e.symm e.symm A = Matrix.fromBlocks L 0 0 R) :
    spectralReadings (sortedSpectrum hA) =
      spectralReadings (sortedSpectrum hL) + spectralReadings (sortedSpectrum hR) := by
  have hPoly := congrArg Matrix.charpoly h
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂] at hPoly
  have he : A.charpoly.roots = L.charpoly.roots + R.charpoly.roots := by
    rw [hPoly, Polynomial.roots_mul (mul_ne_zero L.charpoly_monic.ne_zero R.charpoly_monic.ne_zero)]
  rw [roots_charpoly_eq_sortedSpectrum hA, roots_charpoly_eq_sortedSpectrum hL,
    roots_charpoly_eq_sortedSpectrum hR] at he
  simpa only [spectralReadings, Multiset.map_add, Multiset.map_map, Function.comp_def,
    Complex.ofReal_re] using congrArg (Multiset.map Complex.re) he

/-- The sorted arrays from the two blocks pick complementary increasing
lists of slots in the ambient sorted array. -/
structure SortedSpectralInterleaving {n p q : ℕ}
    (ambient : Fin n → ℝ) (left : Fin p → ℝ) (right : Fin q → ℝ) where
  index : Fin p ⊕ Fin q ≃ Fin n
  left_mono : StrictMono fun i ↦ index (.inl i)
  right_mono : StrictMono fun j ↦ index (.inr j)
  left_eq : left = fun i ↦ ambient (index (.inl i))
  right_eq : right = fun j ↦ ambient (index (.inr j))

namespace SortedSpectralInterleaving

variable {n p q : ℕ} {s : Fin n → ℝ} {a : Fin p → ℝ} {b : Fin q → ℝ}
  (e : SortedSpectralInterleaving s a b)

/-- Ambient slots occupied by the left block, with repeated readings at
separate indices. -/
def leftSlots : Finset (Fin n) :=
  Finset.univ.map ⟨fun i ↦ e.index (.inl i), e.left_mono.injective⟩

/-- Ambient slots occupied by the right block. -/
def rightSlots : Finset (Fin n) :=
  Finset.univ.map ⟨fun j ↦ e.index (.inr j), e.right_mono.injective⟩

@[simp] theorem card_leftSlots : e.leftSlots.card = p := by simp [leftSlots]
@[simp] theorem card_rightSlots : e.rightSlots.card = q := by simp [rightSlots]

theorem sum_leftSlots : (∑ k ∈ e.leftSlots, s k) = ∑ i, a i := by
  rw [leftSlots, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ (congrFun e.left_eq i).symm

end SortedSpectralInterleaving

private theorem antitone_eq_of_spectralReadings_eq {p : ℕ} {a b : Fin p → ℝ}
    (ha : Antitone a) (hb : Antitone b) (h : spectralReadings a = spectralReadings b) : a = b := by
  apply List.ofFn_injective
  exact List.Perm.eq_of_sortedGE ha.sortedGE_ofFn hb.sortedGE_ofFn
    (Multiset.coe_eq_coe.mp (by simpa only [spectralReadings, Fin.univ_val_map] using h))

private theorem spectralReadings_orderEmbOfFin {n p : ℕ} (s : Fin n → ℝ)
    (I : Finset (Fin n)) (hI : I.card = p) :
    spectralReadings (fun i ↦ s (I.orderEmbOfFin hI i)) = I.val.map s := by
  have hm := congrArg Finset.val (I.map_orderEmbOfFin_univ hI)
  rw [Finset.map_val] at hm
  change (Finset.univ : Finset (Fin p)).val.map (s ∘ I.orderEmbOfFin hI) = I.val.map s
  rw [← Multiset.map_map]
  exact congrArg (Multiset.map s) hm

/-- Sorting the two lists and the ambient list upgrades equality of finite
multisets to an exact interleaving, including repetitions in any list. -/
theorem exists_sortedSpectralInterleaving {n p q : ℕ}
    {s : Fin n → ℝ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hs : Antitone s) (ha : Antitone a) (hb : Antitone b)
    (h : spectralReadings s = spectralReadings a + spectralReadings b) :
    Nonempty (SortedSpectralInterleaving s a b) := by
  classical
  have hLe : spectralReadings a ≤ spectralReadings s := by
    rw [h]
    exact Multiset.le_add_right _ _
  obtain ⟨I, _, hI⟩ := exists_subset_with_valueMultiset Finset.univ s _ hLe
  have hAll : I.val + Iᶜ.val = (Finset.univ : Finset (Fin n)).val := by
    change (I.disjUnion Iᶜ disjoint_compl_right).val = _
    rw [Finset.disjUnion_eq_union, Finset.union_compl]
  have hR : Iᶜ.val.map s = spectralReadings b := by
    have he := congrArg (Multiset.map s) hAll
    change (I.val + Iᶜ.val).map s = spectralReadings s at he
    rw [Multiset.map_add, hI, h] at he
    exact add_left_cancel he
  have hp := congrArg Multiset.card hI
  have hq := congrArg Multiset.card hR
  simp only [spectralReadings, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_fin] at hp hq
  have hp_mono : StrictMono (I.orderEmbOfFin hp) := (I.orderEmbOfFin hp).strictMono
  have hq_mono : StrictMono (Iᶜ.orderEmbOfFin hq) := (Iᶜ.orderEmbOfFin hq).strictMono
  let e := blockIndex I hp hq
  refine ⟨⟨e, hp_mono, hq_mono, ?_, ?_⟩⟩
  · change a = fun i ↦ s (I.orderEmbOfFin hp i)
    exact antitone_eq_of_spectralReadings_eq ha (fun _ _ hij ↦ hs (hp_mono.monotone hij))
      (hI.symm.trans (spectralReadings_orderEmbOfFin s I hp).symm)
  · change b = fun j ↦ s (Iᶜ.orderEmbOfFin hq j)
    exact antitone_eq_of_spectralReadings_eq hb (fun _ _ hij ↦ hs (hq_mono.monotone hij))
      (hR.symm.trans (spectralReadings_orderEmbOfFin s Iᶜ hq).symm)

namespace HermitianCommonSplit

variable {n : ℕ} {A B : Square n} (D : HermitianCommonSplit A B)

/-- The first input's eigenvalues are the multiset sum of its block eigenvalues. -/
theorem spectralReadingsA (hA : A.IsHermitian) :
    spectralReadings (sortedSpectrum hA) =
      spectralReadings (sortedSpectrum (D.leftA_isHermitian hA)) +
      spectralReadings (sortedSpectrum (D.rightA_isHermitian hA)) := by
  rw [← sortedSpectrum_unitary_conjugate hA D.U]
  exact spectralReadings_fromBlocks (D.frameA_isHermitian hA) (D.leftA_isHermitian hA)
    (D.rightA_isHermitian hA) D.index (D.reindex_frameA hA)

/-- The second input's eigenvalues are the multiset sum of its block eigenvalues. -/
theorem spectralReadingsB (hB : B.IsHermitian) :
    spectralReadings (sortedSpectrum hB) =
      spectralReadings (sortedSpectrum (D.leftB_isHermitian hB)) +
      spectralReadings (sortedSpectrum (D.rightB_isHermitian hB)) := by
  rw [← sortedSpectrum_unitary_conjugate hB D.U]
  exact spectralReadings_fromBlocks (D.frameB_isHermitian hB) (D.leftB_isHermitian hB)
    (D.rightB_isHermitian hB) D.index (D.reindex_frameB hB)

/-- The sum's eigenvalues are the multiset sum of its two block spectra. -/
theorem spectralReadingsSum (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralReadings (sortedSpectrum (hA.add hB)) =
      spectralReadings (sortedSpectrum ((D.leftA_isHermitian hA).add (D.leftB_isHermitian hB))) +
      spectralReadings (sortedSpectrum ((D.rightA_isHermitian hA).add (D.rightB_isHermitian hB))) := by
  rw [← D.frameSum_spectrum hA hB]
  exact spectralReadings_fromBlocks ((D.frameA_isHermitian hA).add (D.frameB_isHermitian hB))
    ((D.leftA_isHermitian hA).add (D.leftB_isHermitian hB))
    ((D.rightA_isHermitian hA).add (D.rightB_isHermitian hB)) D.index (D.reindex_frameSum hA hB)

theorem exists_spectralInterleavingA (hA : A.IsHermitian) :
    Nonempty (SortedSpectralInterleaving (sortedSpectrum hA)
      (sortedSpectrum (D.leftA_isHermitian hA)) (sortedSpectrum (D.rightA_isHermitian hA))) :=
  exists_sortedSpectralInterleaving (sortedSpectrum_antitone _) (sortedSpectrum_antitone _)
    (sortedSpectrum_antitone _) (D.spectralReadingsA hA)

theorem exists_spectralInterleavingB (hB : B.IsHermitian) :
    Nonempty (SortedSpectralInterleaving (sortedSpectrum hB)
      (sortedSpectrum (D.leftB_isHermitian hB)) (sortedSpectrum (D.rightB_isHermitian hB))) :=
  exists_sortedSpectralInterleaving (sortedSpectrum_antitone _) (sortedSpectrum_antitone _)
    (sortedSpectrum_antitone _) (D.spectralReadingsB hB)

theorem exists_spectralInterleavingSum (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Nonempty (SortedSpectralInterleaving (sortedSpectrum (hA.add hB))
      (sortedSpectrum ((D.leftA_isHermitian hA).add (D.leftB_isHermitian hB)))
      (sortedSpectrum ((D.rightA_isHermitian hA).add (D.rightB_isHermitian hB)))) :=
  exists_sortedSpectralInterleaving (sortedSpectrum_antitone _) (sortedSpectrum_antitone _)
    (sortedSpectrum_antitone _) (D.spectralReadingsSum hA hB)

end HermitianCommonSplit

/-- An actual common reducing split together with index assignments for
all three eigenvalue lists, even when some eigenvalues have multiplicity. -/
theorem exists_hermitianCommonSpectralNormalForm_of_traceless_commutant
    {n : ℕ} {A B : Square n} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {T : tracelessHermitian n} (hT : T ≠ 0) (hTA : Commute T.val A) (hTB : Commute T.val B) :
    ∃ D : HermitianCommonSplit A B,
      Nonempty (SortedSpectralInterleaving (sortedSpectrum hA)
        (sortedSpectrum (D.leftA_isHermitian hA)) (sortedSpectrum (D.rightA_isHermitian hA))) ∧
      Nonempty (SortedSpectralInterleaving (sortedSpectrum hB)
        (sortedSpectrum (D.leftB_isHermitian hB)) (sortedSpectrum (D.rightB_isHermitian hB))) ∧
      Nonempty (SortedSpectralInterleaving (sortedSpectrum (hA.add hB))
        (sortedSpectrum ((D.leftA_isHermitian hA).add (D.leftB_isHermitian hB)))
        (sortedSpectrum ((D.rightA_isHermitian hA).add (D.rightB_isHermitian hB)))) := by
  obtain ⟨D⟩ := exists_hermitianCommonSplit_of_traceless_commutant hT hTA hTB
  exact ⟨D, D.exists_spectralInterleavingA hA, D.exists_spectralInterleavingB hB,
    D.exists_spectralInterleavingSum hA hB⟩

end QtSelection.LR.Horn
