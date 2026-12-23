import QtSelection.LR.Horn.Spectra.SchubertPieriLayerSuccessorFiber
import QtSelection.LR.Horn.Spectra.SchubertPieriGenericLayerStep
import QtSelection.LR.Horn.Spectra.SchubertPieriCanonicalStageConservation
import QtSelection.LR.Horn.Spectra.SchubertPieriInactiveLayer

/-!
# Count conservation for a canonical nonfirst layer

The active cut uses the closed normalized pencil and the stationary
frame transport. The inactive saturated cut has empty relative
fibres on both sides. The resulting numerical step is indexed by
bounded Pieri successors.
-/

noncomputable section

open Filter Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d t : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

/-- A stationary frame family has the stated cardinality on a nonempty
principal open set. -/
def PieriPrincipalCard (F : Frames n → Set (Gr n p)) (m : ℕ) : Prop :=
  ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
    ∀ x, MvPolynomial.eval x f ≠ 0 → Nat.card (F x) = m

theorem PieriPrincipalCard.congr_of_invertibleMiddle {F G : Frames n → Set (Gr n p)} {m : ℕ}
    (h : PieriPrincipalCard F m)
    (hEq : ∀ y, (parameterFrameMatrix y 1).det ≠ 0 → F y = G y) : PieriPrincipalCard G m := by
  obtain ⟨f,hf,hF⟩ := h
  let D := frameDetPolynomial (n := n) (1 : Fin 3)
  have hD : D ≠ 0 := by
    let I : Frames n := fun u ↦ (1 : Matrix (Fin n) (Fin n) ℂ) u.2.1 u.2.2
    have hI : parameterFrameMatrix I 1 = 1 := rfl
    have hVal : MvPolynomial.eval I D = 1 := by rw [show D = _ from rfl,eval_frameDetPolynomial,hI,Matrix.det_one]
    intro hZero
    rw [hZero,map_zero] at hVal
    exact zero_ne_one hVal
  refine ⟨f*D,mul_ne_zero hf hD,fun y hy ↦ ?_⟩
  rw [map_mul] at hy
  obtain ⟨hyF,hyD⟩ := mul_ne_zero_iff.mp hy
  rw [← hEq y (by simpa only [D,eval_frameDetPolynomial] using hyD)]
  exact hF y hyF

theorem PieriPrincipalCard.zero_of_empty {F : Frames n → Set (Gr n p)} {m : ℕ}
    (h : PieriPrincipalCard F m) (hE : ∀ x, IsEmpty (F x)) : m = 0 := by
  obtain ⟨f,hf,hF⟩ := h
  obtain ⟨y,hy⟩ := (dense_eval_ne_zero hf).nonempty
  let _ : IsEmpty (F y) := hE y
  exact (hF y hy).symm.trans Nat.card_of_isEmpty

theorem PieriPrincipalCard.unique {F : Frames n → Set (Gr n p)} {m k : ℕ}
    (hm : PieriPrincipalCard F m) (hk : PieriPrincipalCard F k) : m = k := by
  obtain ⟨f,hf,hF⟩ := hm
  obtain ⟨g,hg,hG⟩ := hk
  obtain ⟨y,hy⟩ := (dense_eval_ne_zero (mul_ne_zero hf hg)).nonempty
  change MvPolynomial.eval y (f*g) ≠ 0 at hy
  rw [map_mul] at hy
  exact (hF y (mul_ne_zero_iff.mp hy).1).symm.trans (hG y (mul_ne_zero_iff.mp hy).2)

/-- The stationary count of a nonfirst branch is the sum of the
stationary counts of all its bounded successors. -/
theorem schubertPieriLayerCount_step_relative
    (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t < d) (hDeg : C.val.card = A.val.card+B.val.card+d)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t) (j : Fin p)
    (hFirst : FirstPieriChange (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ b.val) j)
    (hJ : j ≠ ⟨0,hp₀⟩)
    [Fintype (BoundedPieriNextIndex (Fin.val ∘ schubertPieriWord hp B) b)]
    (m : ℕ) (f : BoundedPieriNextIndex (Fin.val ∘ schubertPieriWord hp B) b → ℕ)
    (hParent : PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd ht.le b j) m)
    (hChildren : ∀ i, PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd (Nat.succ_le_of_lt ht)
      (boundedPieriNextWord (Fin.val ∘ schubertPieriWord hp B) b i) i.val) (f i)) :
    m = ∑ i, f i := by
  classical
  let a := schubertPieriWord hp B
  let ha := strictAnti_schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  let q := d-(t+1)
  have hQeq : q+1 = d-t := by dsimp only [q]; omega
  have hQ : q+1 ≤ n-p := hQeq.trans_le ((Nat.sub_le _ _).trans hd)
  let O' := pieriStageOmissions a ha z q (q.le_succ.trans hQ)
  let O := pieriStageOmissions a ha z (q+1) hQ
  let M := (schubertPieriWordEquivHorizontalCover hp B b).val
  let L := schubertTripleHeadIndices hp A M C
  let S := PieriStageSuccessor a b.val j
  let _ : Fintype S := Fintype.ofFinite _
  let e := pieriStageSuccessorEquivBoundedNextIndex a b j hFirst
  let U := pieriStageSupportRows a ha z q (q.le_succ.trans hQ)
  let V := pieriStageSupportRows a ha z (q+1) hQ
  have hzj : z < j := by
    change 0 < j.val
    exact Nat.pos_of_ne_zero (fun h ↦ hJ (Fin.ext h))
  obtain ⟨k,hRows,hActive,hInactive⟩ := exists_pieriStageActiveCut a b.val ha b.property.1 z j rfl hzj hFirst q hQ
  have hOeq : pieriStageOmissions a ha z (d-t) ((Nat.sub_le _ _).trans hd) = O := by
    let H (s : {s : ℕ // s ≤ n-p}) := pieriStageOmissions a ha z s.val s.property
    have hIdx : (⟨d-t,(Nat.sub_le _ _).trans hd⟩ : {s : ℕ // s ≤ n-p}) = ⟨q+1,hQ⟩ :=
      Subtype.ext hQeq.symm
    exact congrArg H hIdx
  have hP : PieriPrincipalCard (schubertPieriRelativeFiber L a b.val j O) m :=
    hParent.congr_of_invertibleMiddle fun y _ ↦ by
      rw [schubertPieriLayerFiber_relative hp₀ hp A B C hd ht.le b j hJ y]
      change schubertPieriRelativeFiber L a b.val j (pieriStageOmissions a ha z (d-t) _) y = _
      rw [hOeq]
  have hC (s : S) : PieriPrincipalCard
      (schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O') (f (e s)) :=
    (hChildren (e s)).congr_of_invertibleMiddle fun y hy ↦
      schubertPieriLayerFiber_successor_eq_relative hp₀ hp A B C hd ht b j hFirst hJ s y hy
  have hSum : m = ∑ s : S, f (e s) := by
    by_cases hSurvive : b.val j ∈ V
    · obtain ⟨hBU,hCut⟩ := hActive hSurvive
      have hWord : L 1 = pieriWordHeadPositions b.val := headSlots_schubertPieriWordEquivHorizontalCover hp B b
      have hDim : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) L) =
          Fintype.card (Fin 3 × Fin n × Fin n) + q + 1 := by
        rw [Nat.add_assoc,hQeq]
        exact card_schubertFrameVariable_labeledPieriWord hp A B C hDeg ht.le b
      obtain ⟨g,hg,hG⟩ := exists_principal_open_pieriStage_canonical_count L
        (card_schubertTripleHeadIndices hp A M C) hp a b.val ha b.property.1 hWord
        z j rfl hzj hFirst q (q.le_succ.trans hQ) (k.val+1) hBU hCut (Nat.succ_le_of_lt k.isLt) hDim
      exact schubertPieriGenericCount_step L a b.val j O O' k hRows m (fun s ↦ f (e s)) hP hC
        ⟨g,hg,fun y hy ↦ (hG y hy).2.2.mono (fun _ h ↦ h.2)⟩
    · have hSub : V ⊆ U := by
        have hVU : V = U.erase (position U k) := hRows
        rw [hVU]
        exact Finset.erase_subset _ _
      have hEmpty (y : Frames n) := isEmpty_relativePieriLayer_of_inactiveCut L a b.val b.property.1
        j O O' y hSub hSurvive (hInactive hSurvive)
      have hM := hP.zero_of_empty (fun y ↦ (hEmpty y).1)
      have hZ (s : S) := (hC s).zero_of_empty (fun y ↦ (hEmpty y).2 s)
      simp only [hM,hZ,Finset.sum_const_zero]
  exact hSum.trans (Fintype.sum_equiv e _ _ (fun s ↦ rfl))

end QtSelection.LR.Horn
