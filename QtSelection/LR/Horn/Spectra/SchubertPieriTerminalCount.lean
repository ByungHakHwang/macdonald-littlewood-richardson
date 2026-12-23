import QtSelection.LR.Horn.Spectra.SchubertPieriWordLabels
import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition

/-!
# The last Pieri layer has the ordinary Schubert count

When no omitted coordinates remain, the relative line condition is
automatic. The tail bound gives one dimension more than the number
of original pivot coordinates that can survive there.
-/

noncomputable section

open scoped Matrix
open TauCeti QtSelection.LR

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

/-- At the terminal layer, erasing the original coordinates cannot
annihilate a plane satisfying the changed tail bound. -/
theorem inf_pieriTail_inf_originalComplement_ne_bot_of_finrank (a : Fin p → Fin n) (ha : StrictAnti a)
    (j : Fin p) (k : ℕ) (hShift : (a j).val < k) (W : Submodule ℂ (Fin n → ℂ))
    (hRank : j.val+1 ≤ Module.finrank ℂ ↥(W ⊓ pieriTail ℂ n k)) :
    (W ⊓ pieriTail ℂ n k) ⊓ flagCoordinateSubspace (Finset.univ.image a)ᶜ ≠ ⊥ := by
  classical
  by_contra! hBot
  let U := W ⊓ pieriTail ℂ n k
  let f : U →ₗ[ℂ] (Fin j.val → ℂ) :=
    LinearMap.pi fun i ↦ (LinearMap.proj (a ⟨i.val,i.isLt.trans j.isLt⟩)).comp U.subtype
  have hf : f.ker = ⊥ := by
    apply (Submodule.eq_bot_iff f.ker).mpr
    intro w hw
    have hZero := LinearMap.mem_ker.mp hw
    have hCoords : w.val ∈ flagCoordinateSubspace (Finset.univ.image a)ᶜ := by
      rw [mem_flagCoordinateSubspace]
      simp only [Finset.notMem_compl]
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      by_cases hi : i < j
      · exact congrFun hZero ⟨i.val,hi⟩
      · exact (mem_pieriTail ℂ).mp w.property.2 (a i)
          ((show (a i).val ≤ (a j).val from ha.antitone (le_of_not_gt hi)).trans_lt hShift)
    have hMem : w.val ∈ U ⊓ flagCoordinateSubspace (Finset.univ.image a)ᶜ := ⟨w.property,hCoords⟩
    change w.val ∈ (W ⊓ pieriTail ℂ n k) ⊓ flagCoordinateSubspace (Finset.univ.image a)ᶜ at hMem
    rw [hBot] at hMem
    apply Subtype.ext
    change w.val = 0
    simpa only [Submodule.mem_bot] using hMem
  have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hf)
  rw [Module.finrank_fin_fun] at h
  change j.val+1 ≤ Module.finrank ℂ U at hRank
  omega

/-- Without omitted coordinates, the terminal relative fibre is the
ordinary triple fibre. -/
def schubertPieriRelativeFiber_empty_equivHeadFlag (K : Fin 3 → Finset (Fin n))
    (a c : Fin p → Fin n) (ha : StrictAnti a) (hc : StrictAnti c) (hK : K 1 = pieriWordHeadPositions c)
    (j : Fin p) (hj : (a j).val < (c j).val) (x : Frames n)
    (hx : (parameterFrameMatrix x 1).det ≠ 0) :
    schubertPieriRelativeFiber K a c j ∅ x ≃ HeadFlagIncidenceFiber K p x := by
  have hEq : schubertPieriRelativeFiber K a c j ∅ x =
      {w : Gr n p | (w,x) ∈ headFlagIncidenceSet K p} := by
    ext w
    constructor
    · exact fun hw ↦ hw.1
    · intro hw
      refine ⟨hw,?_⟩
      let W := grassmannianCoordinatePlane w
      let W' := (W.map (parameterFrameMatrix x 1).mulVecLin).map (pieriReverseRead n)
      have hMid := hw 1
      rw [hK] at hMid
      have hRank := (pieriTailBounds_iff_headFrameBounds c hc W (parameterFrameMatrix x 1) hx).mpr hMid j
      simpa only [Finset.union_empty] using inf_pieriTail_inf_originalComplement_ne_bot_of_finrank
        a ha j (c j).val hj W' hRank
  rw [hEq]
  exact headFlagIncidenceFiberEquiv K p x

/-- A single principal open computes the terminal counts of every
bounded word using its labeled horizontal cover. -/
theorem exists_principal_open_schubertPieriWordTerminalCounts [Finite (SchubertLabel n p)]
    (hp : p ≤ n) (A B C : SchubertLabel n p) (hD : C.val.card = A.val.card + B.val.card + d) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x, MvPolynomial.eval x f ≠ 0 →
        ∀ (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n d) (j : Fin p),
          FirstPieriChange (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ b.val) j →
          let M := (schubertPieriWordEquivHorizontalCover hp B b).val
          let K := schubertTripleHeadIndices hp A M C
          Finite (schubertPieriRelativeFiber K (schubertPieriWord hp B) b.val j ∅ x) ∧
          Nat.card (schubertPieriRelativeFiber K (schubertPieriWord hp B) b.val j ∅ x) =
            schubertIntersectionNumber hp A M C := by
  obtain ⟨f,hf,hOpen⟩ := exists_principal_open_schubertHorizontalCoverData hp A B C hD
  refine ⟨f,hf,fun x hx b j hj ↦ ?_⟩
  let M := schubertPieriWordEquivHorizontalCover hp B b
  let K := schubertTripleHeadIndices hp A M.val C
  obtain ⟨hInv,hCover⟩ := hOpen x hx
  obtain ⟨hFinite,hCard,_,_⟩ := hCover M
  have hK : K 1 = pieriWordHeadPositions b.val := headSlots_schubertPieriWordEquivHorizontalCover hp B b
  let e := schubertPieriRelativeFiber_empty_equivHeadFlag K (schubertPieriWord hp B) b.val
    (strictAnti_schubertPieriWord hp B) (fun _ _ h ↦ b.property.1.strictAnti h) hK j hj.1 x (hInv 1)
  let _ : Finite (HeadFlagIncidenceFiber K p x) := hFinite
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans hCard⟩

end QtSelection.LR.Horn
