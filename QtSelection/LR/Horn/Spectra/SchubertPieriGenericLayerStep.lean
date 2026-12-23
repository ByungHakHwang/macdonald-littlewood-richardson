import QtSelection.LR.Horn.Spectra.SchubertPieriCountReindex
import QtSelection.LR.Horn.Spectra.SchubertPieriGenericCountTransport

/-!
# From generic fibre counts to the Pieri count recurrence

A simultaneous principal open lets the conserved pencil count
specialize at frames where all child counts have their prescribed
values. Nonzero fibre transport compares the same number with the
generic stationary parent count.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev FrameIndex (n : ℕ) := Fin 3 × Fin n × Fin n
private abbrev Frames (n : ℕ) := FrameIndex n → ℂ
private abbrev supportOf {n p : ℕ} (a : Fin p → Fin n) (O : Finset (Fin n)) :=
  ((Finset.univ.image a) ∪ O)ᶜ

/-- The generic stationary parent count is the sum of the generic
relative child counts whenever the normalized pencil conserves the
special-fibre count. -/
theorem schubertPieriGenericCount_step
    (L : Fin 3 → Finset (Fin n)) (a b : Fin p → Fin n) (j : Fin p)
    [Fintype (PieriStageSuccessor a b j)]
    (O O' : Finset (Fin n)) (k : Fin (supportOf a O').card)
    (hRows : supportOf a O = (supportOf a O').erase (position (supportOf a O') k))
    (parentCount : ℕ) (childCount : PieriStageSuccessor a b j → ℕ)
    (hParent : ∃ f : MvPolynomial (FrameIndex n) ℂ, f ≠ 0 ∧ ∀ x : Frames n, MvPolynomial.eval x f ≠ 0 →
      Nat.card (schubertPieriRelativeFiber L a b j O x) = parentCount)
    (hChildren : ∀ s : PieriStageSuccessor a b j, ∃ f : MvPolynomial (FrameIndex n) ℂ, f ≠ 0 ∧
      ∀ x : Frames n, MvPolynomial.eval x f ≠ 0 →
        Nat.card (schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O' x) = childCount s)
    (hPencil : ∃ f : MvPolynomial (FrameIndex n) ℂ, f ≠ 0 ∧ ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
      ∀ᶠ z in 𝓝 (y,(0 : ℂ)),
        Nat.card (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O' (k.val+1)) z) =
          ∑ s : PieriStageSuccessor a b j,
            Nat.card (schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O' y)) :
    parentCount = ∑ s : PieriStageSuccessor a b j, childCount s := by
  classical
  obtain ⟨g,hg,hG⟩ := hParent
  obtain ⟨f,hf,hF⟩ := hPencil
  choose q hq hQ using hChildren
  let P := f * ∏ s, q s
  have hP : P ≠ 0 := mul_ne_zero hf (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hq s)
  obtain ⟨y,hy⟩ := (dense_eval_ne_zero hP).nonempty
  change MvPolynomial.eval y P ≠ 0 at hy
  simp only [P,map_mul,map_prod,mul_ne_zero_iff] at hy
  have hY (s : PieriStageSuccessor a b j) := hQ s y (Finset.prod_ne_zero_iff.mp hy.2 s (Finset.mem_univ s))
  have hNear := hF y hy.1
  simp_rw [hY] at hNear
  exact schubertPieriRelativeCount_eq_of_eventually_stageCount L a b j O O' k hRows y _ parentCount hNear
    {x | MvPolynomial.eval x g ≠ 0} (dense_eval_ne_zero hg) (fun x hx ↦ hG x hx)

/-- A sum of labeled geometric successors is the next-layer sum
appearing in bounded Pieri recursion. -/
theorem sum_pieriStageSuccessor_eq_sum_boundedNextIndex {t : ℕ}
    (a : Fin p → Fin n) (b : BoundedPieriWord (Fin.val ∘ a) n t) (j : Fin p)
    (hj : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b.val) j)
    [Fintype (PieriStageSuccessor a b.val j)] [Fintype (BoundedPieriNextIndex (Fin.val ∘ a) b)]
    (f : BoundedPieriWord (Fin.val ∘ a) n (t+1) → ℕ) :
    (∑ s : PieriStageSuccessor a b.val j,
      f (boundedPieriNextWord (Fin.val ∘ a) b (pieriStageSuccessorEquivBoundedNextIndex a b j hj s))) =
        ∑ i : BoundedPieriNextIndex (Fin.val ∘ a) b, f (boundedPieriNextWord (Fin.val ∘ a) b i) :=
  Fintype.sum_equiv (pieriStageSuccessorEquivBoundedNextIndex a b j hj) _ _ (fun _ ↦ rfl)

end QtSelection.LR.Horn
