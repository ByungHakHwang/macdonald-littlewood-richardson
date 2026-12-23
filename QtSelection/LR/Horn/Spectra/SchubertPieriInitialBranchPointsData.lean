import QtSelection.LR.Horn.Spectra.SchubertPieriInitialGenericFrames

/-!
# Reading the exact plane of an initial branch

Every inhabited relative branch has an ambient-bounded successor
word. The comparison with the retained-frame incidence preserves
the actual plane.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- The rank bounds of an inhabited relative branch bound its shifted
word in the ambient range. -/
theorem exists_initialPieriRelativeSuccessor_of_branch
    (a : Fin p → Fin n) (O : Finset (Fin n)) (z j : Fin p) (hz : z.val = 0) (hNe : j ≠ z)
    (W : Submodule ℂ (Fin n → ℂ)) (h : InitialPieriBranchAt a O W j) :
    ∃ s : InitialPieriRelativeSuccessor a z, s.val.val.2 = j := by
  obtain ⟨hI,hFirst,hRank,_⟩ := h
  let b := pieriIncrement (Fin.val ∘ a) j
  have hRange (i : Fin p) : b i < n := by
    by_contra! hn
    have hBot : pieriTail ℂ n (b i) = ⊥ := by
      ext v
      rw [mem_pieriTail ℂ,Submodule.mem_bot]
      constructor
      · intro h
        funext r
        exact h r (r.isLt.trans_le hn)
      · rintro rfl _ _
        rfl
    have hr : i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ pieriTail ℂ n (b i)) := hRank i
    rw [hBot,inf_bot_eq,finrank_bot] at hr
    omega
  let c (i : Fin p) := (⟨b i,hRange i⟩ : Fin n)
  have hLast : j.val ≤ p-1 := by have := j.isLt; omega
  have hPos : z < j := by
    change z.val < j.val
    rw [hz]
    exact Nat.pos_of_ne_zero fun h ↦ hNe (Fin.ext (h.trans hz.symm))
  exact ⟨⟨⟨(c,j),hLast,rfl,hI,hFirst⟩,hPos⟩,rfl⟩

/-- The retained relative comparison sends a branch plane to the
same plane in Euclidean coordinates. -/
theorem initialRelativePieriBranchFiberEquiv_plane
    (L : Fin 4 → Finset (Fin n)) (x : Frames n) (hF : (parameterFrameMatrix x 1).det ≠ 0)
    (a b : Fin p → Fin n) (hb : StrictAnti b) (k : Fin p) (O : Finset (Fin n))
    (hStep : ∀ i, (b i).val = pieriIncrement (fun i ↦ (a i).val) k i)
    (hInter : PieriInterlacing (fun i ↦ (a i).val) (fun i ↦ (b i).val))
    (hFirst : FirstPieriChange (fun i ↦ (a i).val) (fun i ↦ (b i).val) k)
    (W : InitialPieriBranchFiber L x a O k) :
    grassmannianCoordinatePlane (initialRelativePieriBranchFiberEquiv L x hF a b hb k O
      hStep hInter hFirst W).val = W.val := by
  let e := initialRelativePieriBranchFiberEquiv L x hF a b hb k O hStep hInter hFirst
  exact congrArg (fun U : InitialPieriBranchFiber L x a O k ↦ U.val) (e.symm_apply_apply W)

end QtSelection.LR.Horn
