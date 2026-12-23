import QtSelection.LR.Horn.Spectra.SchubertPieriCountReindex
import QtSelection.LR.Horn.Spectra.SchubertPieriHardPersistence
import QtSelection.LR.Horn.Spectra.SchubertPieriRelativeCount
import QtSelection.LR.Horn.Spectra.SchubertPieriStageOmissions

/-!
# Canonical stationary fibres at all Pieri layers

A first-position change completes the top tail directly. The remaining
branches use the relative condition with the corresponding omitted
window. Both forms have finite constant cardinality on a principal
open of the retained frame space.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d t : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

/-- The actual stationary fibre of a bounded Pieri word. -/
def schubertPieriLayerFiber (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t ≤ d)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t) (j : Fin p) (y : Frames n) :
    Set (Gr n p) :=
  let a := schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  if j = z then
    if hFit : (b.val z).val+(d-t) < n then
      let b' := completeFirstPieriWord a b z rfl ht hFit
      let M := (schubertPieriWordEquivHorizontalCover hp B b').val
      {w | (w,y) ∈ headFlagIncidenceSet (schubertTripleHeadIndices hp A M C) p}
    else ∅
  else
    let M := (schubertPieriWordEquivHorizontalCover hp B b).val
    let L := schubertTripleHeadIndices hp A M C
    let O := pieriStageOmissions a (strictAnti_schubertPieriWord hp B) z (d-t) ((Nat.sub_le _ _).trans hd)
    schubertPieriRelativeFiber L a b.val j O y

/-- A fitting first-position change is represented by its completed
head flag condition. -/
theorem schubertPieriLayerFiber_first_fit (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t ≤ d) (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t)
    (j : Fin p) (hJ : j = ⟨0,hp₀⟩) (hFit : (b.val ⟨0,hp₀⟩).val+(d-t) < n) (y : Frames n) :
    let c := completeFirstPieriWord (schubertPieriWord hp B) b ⟨0,hp₀⟩ rfl ht hFit
    let M := (schubertPieriWordEquivHorizontalCover hp B c).val
    schubertPieriLayerFiber hp₀ hp A B C hd ht b j y =
      {w | (w,y) ∈ headFlagIncidenceSet (schubertTripleHeadIndices hp A M C) p} := by
  dsimp only
  unfold schubertPieriLayerFiber
  rw [ite_eq_left hJ,dite_eq_left hFit]

/-- A completed first-position change past the ambient range has no
solutions. -/
theorem schubertPieriLayerFiber_first_overflow (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t ≤ d) (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t)
    (j : Fin p) (hJ : j = ⟨0,hp₀⟩) (hFit : ¬ (b.val ⟨0,hp₀⟩).val+(d-t) < n) (y : Frames n) :
    schubertPieriLayerFiber hp₀ hp A B C hd ht b j y = ∅ := by
  unfold schubertPieriLayerFiber
  rw [ite_eq_left hJ,dite_eq_right hFit]

/-- Every nonfirst change has the relative fibre for the omitted
window. -/
theorem schubertPieriLayerFiber_relative (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t ≤ d) (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t)
    (j : Fin p) (hJ : j ≠ ⟨0,hp₀⟩) (y : Frames n) :
    let a := schubertPieriWord hp B
    let M := (schubertPieriWordEquivHorizontalCover hp B b).val
    let K := schubertTripleHeadIndices hp A M C
    let O := pieriStageOmissions a (strictAnti_schubertPieriWord hp B) ⟨0,hp₀⟩ (d-t) ((Nat.sub_le _ _).trans hd)
    schubertPieriLayerFiber hp₀ hp A B C hd ht b j y = schubertPieriRelativeFiber K a b.val j O y := by
  dsimp only
  unfold schubertPieriLayerFiber
  rw [ite_eq_right hJ]

/-- Every stationary layer fibre has a finite generic count at the
required total degree. -/
theorem exists_principal_open_const_card_schubertPieriLayerFiber
    (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t ≤ d)
    (hDeg : C.val.card = A.val.card + B.val.card+d)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t) (j : Fin p)
    (hFirst : FirstPieriChange (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ b.val) j) :
    ∃ (f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ) (m : ℕ), f ≠ 0 ∧
      ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
      Finite (schubertPieriLayerFiber hp₀ hp A B C hd ht b j y) ∧
        Nat.card (schubertPieriLayerFiber hp₀ hp A B C hd ht b j y) = m := by
  classical
  let a := schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  by_cases hJ : j = z
  · by_cases hFit : (b.val z).val+(d-t) < n
    · let b' := completeFirstPieriWord a b z rfl ht hFit
      let M := (schubertPieriWordEquivHorizontalCover hp B b').val
      let K := schubertTripleHeadIndices hp A M C
      have hM : M.val.card = B.val.card+d := (schubertPieriWordEquivHorizontalCover hp B b').property.2
      have hD' : C.val.card = A.val.card+M.val.card := by rw [hM]; omega
      obtain ⟨f,hf,hF⟩ := exists_card_eq_headFlagIntersectionNumber K
        (card_schubertTripleHeadIndices hp A M C) hp (schubertTripleHeadIndices_degree_bound hp A M C hD')
      refine ⟨f,headFlagIntersectionNumber K (card_schubertTripleHeadIndices hp A M C) hp
        (schubertTripleHeadIndices_degree_bound hp A M C hD'),hf,fun y hy ↦ ?_⟩
      obtain ⟨_,hFin,hCount⟩ := hF y hy
      have hEq : schubertPieriLayerFiber hp₀ hp A B C hd ht b j y =
          {w | (w,y) ∈ headFlagIncidenceSet K p} := schubertPieriLayerFiber_first_fit hp₀ hp A B C hd ht b j hJ hFit y
      rw [hEq]
      let e := headFlagIncidenceFiberEquiv K p y
      exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans hCount⟩
    · refine ⟨1,0,one_ne_zero,fun y _ ↦ ?_⟩
      rw [schubertPieriLayerFiber_first_overflow hp₀ hp A B C hd ht b j hJ hFit y]
      exact ⟨inferInstance,Nat.card_of_isEmpty⟩
  · let M := (schubertPieriWordEquivHorizontalCover hp B b).val
    let K := schubertTripleHeadIndices hp A M C
    let ha := strictAnti_schubertPieriWord hp B
    let hQ : d-t ≤ n-p := (Nat.sub_le _ _).trans hd
    let O := pieriStageOmissions a ha z (d-t) hQ
    have hWord : K 1 = pieriWordHeadPositions b.val := headSlots_schubertPieriWordEquivHorizontalCover hp B b
    have hzj : z < j := by
      change 0 < j.val
      exact Nat.pos_of_ne_zero (fun h ↦ hJ (Fin.ext h))
    have hAbove := stageOmissions_above_for_relativeBranch a b.val ha b.property.1 z j rfl hzj hFirst (d-t) hQ
    have hDim : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) =
        Fintype.card (Fin 3 × Fin n × Fin n) + O.card := by
      rw [card_pieriStageOmissions]
      exact card_schubertFrameVariable_labeledPieriWord hp A B C hDeg ht b
    obtain ⟨f,m,hf,hF⟩ := exists_principal_open_const_card_schubertPieriRelativeFiber K
      (card_schubertTripleHeadIndices hp A M C) hp a b.val ha hWord b.property.1 j hFirst O
      (disjoint_pieriStageOmissions a ha z (d-t) hQ) hAbove hDim
    refine ⟨f,m,hf,fun y hy ↦ ?_⟩
    have hEq : schubertPieriLayerFiber hp₀ hp A B C hd ht b j y =
        schubertPieriRelativeFiber K a b.val j O y := schubertPieriLayerFiber_relative hp₀ hp A B C hd ht b j hJ y
    rw [hEq]
    exact hF y hy

end QtSelection.LR.Horn
