import QtSelection.LR.Horn.Inequalities

/-!
# From rational lists to partitions of bounded lengths

A common positive denominator turns the three decreasing nonnegative lists
into row lengths of Young diagrams. All trace and two-block inequalities are
preserved by this common scaling.
-/

namespace QtSelection.LR.Horn

/-- The row lengths of a Young diagram, with zeros at indices beyond the diagram. -/
def diagramSpectrum {n : ℕ} (D : YoungDiagram) (i : Fin n) : ℝ := D.rowLen i.val

theorem diagramSpectrum_antitone {n : ℕ} (D : YoungDiagram) :
    Antitone (diagramSpectrum (n := n) D) := by
  intro i j hij
  change (D.rowLen j.val : ℝ) ≤ (D.rowLen i.val : ℝ)
  exact_mod_cast D.rowLen_anti i.val j.val hij

theorem diagramSpectrum_nonneg {n : ℕ} (D : YoungDiagram) (i : Fin n) :
    0 ≤ diagramSpectrum D i := Nat.cast_nonneg _

theorem padSpectrum_diagramSpectrum {g n : ℕ} {D : YoungDiagram} (h : D.colLen 0 ≤ g) :
    padSpectrum (diagramSpectrum (n := g) D) = diagramSpectrum (n := n) D := by
  funext i
  unfold padSpectrum
  split
  · rfl
  · rename_i hi
    have hz : D.rowLen i.val = 0 := Nat.eq_zero_of_not_pos fun hp ↦
      hi ((YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hp)).trans_le h)
    simp [diagramSpectrum, hz]

theorem traceCondition_scale {a b c : ℕ} {α : Fin a → ℝ} {β : Fin b → ℝ} {γ : Fin c → ℝ}
    (t : ℝ) (h : TraceCondition α β γ) :
    TraceCondition (fun i ↦ t * α i) (fun j ↦ t * β j) (fun k ↦ t * γ k) := by
  unfold TraceCondition at h ⊢
  simpa only [← Finset.mul_sum, ← mul_add] using congrArg (t * ·) h

theorem twoBlockInequalities_scale {r₁ r₂ : ℕ} {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : TwoBlockInequalities α β γ) :
    TwoBlockInequalities (fun i ↦ t * α i) (fun j ↦ t * β j) (fun k ↦ t * γ k) := by
  intro I J K hK hc
  simpa only [← Finset.mul_sum, ← mul_add] using mul_le_mul_of_nonneg_left (h I J K hK hc) ht

private theorem exists_nat_dilation {ι : Type*} [Fintype ι] (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℕ, ∀ i, (a i : ℚ) = (d : ℚ) * q i := by
  classical
  let d := ∏ i, (q i).den
  refine ⟨d, Finset.prod_pos (fun i _ ↦ (q i).den_pos),
    fun i ↦ d / (q i).den * (q i).num.toNat, ?_⟩
  intro i
  let x := q i
  have hDiv : x.den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hNum : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq i))
  have hNumCast : (x.num.toNat : ℚ) = (x.num : ℚ) := by exact_mod_cast hNum
  have hDen : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hClear : (x.den : ℚ) * x = x.num := by
    rw [mul_comm]
    exact (eq_div_iff hDen).mp (Rat.num_div_den x).symm
  change ((d / x.den * x.num.toNat : ℕ) : ℚ) = (d : ℚ) * x
  rw [Nat.cast_mul, hNumCast, ← hClear, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hDiv]

private theorem exists_diagram_of_integral_rows {n : ℕ} (a : Fin n → ℕ) (ha : Antitone a) :
    ∃ D : YoungDiagram, D.colLen 0 ≤ n ∧ ∀ i : Fin n, D.rowLen i.val = a i := by
  let D := YoungDiagram.ofRowLens (List.ofFn a) ha.sortedGE_ofFn
  refine ⟨D, le_of_not_gt ?_, ?_⟩
  · intro h
    have inDiagram : (n, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr h
    obtain ⟨hLen, _⟩ := YoungDiagram.mem_ofRowLens.mp inDiagram
    simp only [List.length_ofFn, lt_self_iff_false] at hLen
  · intro i
    let j : Fin (List.ofFn a).length := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    calc
      D.rowLen i.val = (List.ofFn a).get j :=
        YoungDiagram.rowLen_ofRowLens (hw := ha.sortedGE_ofFn) j
      _ = a i := (List.get_ofFn a j).trans (congrArg a (Fin.ext rfl))

/-- A common positive integral dilation writes three rational lists of
arbitrary lengths as diagram spectra. -/
theorem exists_diagrams_of_rationalLists {r₁ r₂ r₃ : ℕ}
    (α : Fin r₁ → ℚ) (β : Fin r₂ → ℚ) (γ : Fin r₃ → ℚ)
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ i, 0 ≤ β i) (hγ₀ : ∀ i, 0 ≤ γ i) :
    ∃ (d : ℕ) (D E F : YoungDiagram), 0 < d ∧
      D.colLen 0 ≤ r₁ ∧ E.colLen 0 ≤ r₂ ∧ F.colLen 0 ≤ r₃ ∧
      diagramSpectrum D = (fun i : Fin r₁ ↦ (d : ℝ) * (α i : ℝ)) ∧
      diagramSpectrum E = (fun j : Fin r₂ ↦ (d : ℝ) * (β j : ℝ)) ∧
      diagramSpectrum F = (fun k : Fin r₃ ↦ (d : ℝ) * (γ k : ℝ)) := by
  let q : Fin r₁ ⊕ Fin r₂ ⊕ Fin r₃ → ℚ := Sum.elim α (Sum.elim β γ)
  have hq (i : Fin r₁ ⊕ Fin r₂ ⊕ Fin r₃) : 0 ≤ q i := by
    rcases i with i | (j | k)
    · exact hα₀ i
    · exact hβ₀ j
    · exact hγ₀ k
  obtain ⟨d, hd, a, ha⟩ := exists_nat_dilation q hq
  have liftToDiagram {n : ℕ} (f : Fin n → ℚ) (hf : Antitone f)
      (emb : Fin n → Fin r₁ ⊕ Fin r₂ ⊕ Fin r₃) (he : ∀ i, q (emb i) = f i) :
      ∃ D : YoungDiagram, D.colLen 0 ≤ n ∧
        diagramSpectrum D = (fun i : Fin n ↦ (d : ℝ) * (f i : ℝ)) := by
    have hscale (i : Fin n) : (a (emb i) : ℚ) = (d : ℚ) * f i := (ha (emb i)).trans (by rw [he])
    have hanti : Antitone (a ∘ emb) := by
      intro i j hij
      have hle : (a (emb j) : ℚ) ≤ (a (emb i) : ℚ) := by
        rw [hscale, hscale]
        exact mul_le_mul_of_nonneg_left (hf hij) (Nat.cast_nonneg _)
      exact_mod_cast hle
    obtain ⟨D, hlen, hrows⟩ := exists_diagram_of_integral_rows (a ∘ emb) hanti
    refine ⟨D, hlen, ?_⟩
    funext i
    change (D.rowLen i.val : ℝ) = (d : ℝ) * (f i : ℝ)
    rw [hrows]
    have hc := congrArg (fun x : ℚ ↦ (x : ℝ)) (hscale i)
    simpa only [Rat.cast_mul, Rat.cast_natCast, Function.comp_apply] using hc
  obtain ⟨D, hD, hD'⟩ := liftToDiagram α hα Sum.inl (fun _ ↦ rfl)
  obtain ⟨E, hE, hE'⟩ := liftToDiagram β hβ (Sum.inr ∘ Sum.inl) (fun _ ↦ rfl)
  obtain ⟨F, hF, hF'⟩ := liftToDiagram γ hγ (Sum.inr ∘ Sum.inr) (fun _ ↦ rfl)
  exact ⟨d, D, E, F, hd, hD, hE, hF, hD', hE', hF'⟩

/-- A common positive integral dilation writes the two-block rational lists as diagram spectra. -/
theorem exists_diagrams_of_rationalSpectra {r₁ r₂ : ℕ}
    (α : Fin r₁ → ℚ) (β : Fin r₂ → ℚ) (γ : Fin (r₁ + r₂) → ℚ)
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ i, 0 ≤ β i) (hγ₀ : ∀ i, 0 ≤ γ i) :
    ∃ (d : ℕ) (D E F : YoungDiagram), 0 < d ∧
      D.colLen 0 ≤ r₁ ∧ E.colLen 0 ≤ r₂ ∧ F.colLen 0 ≤ r₁ + r₂ ∧
      diagramSpectrum D = (fun i : Fin r₁ ↦ (d : ℝ) * (α i : ℝ)) ∧
      diagramSpectrum E = (fun j : Fin r₂ ↦ (d : ℝ) * (β j : ℝ)) ∧
      diagramSpectrum F = (fun k : Fin (r₁ + r₂) ↦ (d : ℝ) * (γ k : ℝ)) :=
  exists_diagrams_of_rationalLists α β γ hα hβ hγ hα₀ hβ₀ hγ₀

end QtSelection.LR.Horn
