import QtSelection.ContentRule.Enlarged
import QtSelection.ContentRule.Pieces
import QtSelection.ContentRule.ResidualArc
import QtSelection.LR.Cone.Support
import QtSelection.LR.Hive.Measure.Dual.CornerEquality
import QtSelection.LR.Horn.Spectra.HiveScalarShift

/-!
# Triples with flexible column lengths

Consider a triple with Littlewood–Richardson coefficient one whose minimal face in the cone of
triples with positive coefficient has dimension one. By the count of corners, the minimal face
of the transposed triple is as large as possible. Its span consists of all vectors that preserve
equalities of column lengths, empty columns and the additivity of the numbers of cells. After
full rows are added, the empty columns need not be preserved, since constants can be subtracted
from the column lengths. By saturation, large multiples of the enlarged triple keep a positive
coefficient under every small change that preserves equalities and additivity. The same holds for
the complement of such a triple.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Module Filter LR LR.Cone LR.Hive LR.Hive.Measure
  LR.Hive.Measure.Inflation

variable {d n : ℕ}

/-- The vector `v` has equal entries where the rows of `η` have equal lengths, and it vanishes
where the rows are empty. -/
private def IsAdapted (η : YoungDiagram) (v : Fin d → ℝ) : Prop :=
  (∀ i j : Fin d, η.rowLen i = η.rowLen j → v i = v j) ∧ ∀ i : Fin d, η.rowLen i = 0 → v i = 0

/-- The vector whose entries depend on the row lengths of `η` as given by `f`. -/
private def spread (d : ℕ) (η : YoungDiagram) : (η.rowLens.toFinset → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun f i := if h : η.rowLen i ∈ η.rowLens.toFinset then f ⟨_, h⟩ else 0
  map_add' f g := funext fun i ↦ by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := funext fun i ↦ by dsimp only [Pi.smul_apply]; split_ifs <;> simp

private theorem IsAdapted.exists_spread {η : YoungDiagram} {v : Fin d → ℝ} (hv : IsAdapted η v) :
    ∃ f, spread d η f = v := by
  classical
  refine ⟨fun k ↦ if h : ∃ i : Fin d, η.rowLen i = k then v h.choose else 0, funext fun i ↦ ?_⟩
  by_cases h : η.rowLen i ∈ η.rowLens.toFinset
  · have h' : ∃ j : Fin d, η.rowLen j = η.rowLen i := ⟨i, rfl⟩
    simp only [spread, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h, dite_eq_left h']
    exact hv.1 _ _ h'.choose_spec
  · simp only [spread, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right h]
    refine (hv.2 i (Nat.eq_zero_of_not_pos fun hi ↦ h ?_)).symm
    rw [List.mem_toFinset, YoungDiagram.rowLens, List.mem_map]
    exact ⟨i, List.mem_range.mpr ((rowLen_pos_iff_lt_height η i).mp hi), rfl⟩

/-- The sum of the output entries minus the sum of the input entries. -/
private def traceDefect (d : ℕ) : HiveBoundary d ℝ →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w.2.2 i - (∑ i, w.1 i + ∑ i, w.2.1 i)
  map_add' w w' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c w := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sum,
      RingHom.id_apply]
    ring

private theorem sum_output_eq {b v : HiveBoundary n ℝ} {t : ℝ} (ht : 0 < t)
    (hp : b + t • v ∈ positiveBoundary n) (hm : b - t • v ∈ positiveBoundary n) :
    ∑ i, v.2.2 i = ∑ i, v.1 i + ∑ i, v.2.1 i := by
  have hp := (constraints_of_mem_positiveBoundary hp).1
  have hm := (constraints_of_mem_positiveBoundary hm).1
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum] at hp hm
  exact mul_left_cancel₀ ht.ne' (by linarith)

private theorem eq_of_antitone {f g : Fin n → ℝ} {t : ℝ} (ht : 0 < t) (hp : Antitone (f + t • g))
    (hm : Antitone (f - t • g)) {i j : Fin n} (h : f i = f j) : g i = g j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (le_of_not_ge hij)).symm
  have hp := hp hij
  have hm := hm hij
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h] at hp hm
  exact mul_left_cancel₀ ht.ne' (by linarith)

/-- If the face of a triple with coefficient one has the largest possible dimension, then every
vector that preserves the equalities of row lengths, the empty rows and the trace condition is
a direction of the face. -/
private theorem mem_twoSidedDirections {α β γ : YoungDiagram} (hOne : coefficient α β γ = 1)
    (hγ : γ.colLen 0 = d) (hd : 0 < d)
    (hFace : cornerCount α + cornerCount β + cornerCount γ ≤
      finrank ℝ (cappedBoundaryDirectionSubmodule α β γ) + 1) {v : HiveBoundary d ℝ}
    (hα : IsAdapted α v.1) (hβ : IsAdapted β v.2.1) (hγ' : IsAdapted γ v.2.2)
    (hv : ∑ i, v.2.2 i = ∑ i, v.1 i + ∑ i, v.2.1 i) :
    v ∈ twoSidedDirections (positiveBoundary d) (realBoundary (shapeBoundary d α β γ)) := by
  have hPos : 0 < coefficient α β γ := hOne.symm ▸ Nat.one_pos
  obtain ⟨hαd, hβd⟩ := input_height_le_output_of_coefficient_pos hPos
  rw [hγ] at hαd hβd
  set b := realBoundary (shapeBoundary d α β γ) with hb'
  obtain ⟨g, hg, hgu⟩ := (coefficient_eq_one_iff_existsUnique_realHive hαd hβd hγ.le).mp hOne
  -- the directions of the face form a subspace
  obtain ⟨D, hD⟩ : ∃ D : Submodule ℝ (HiveBoundary d ℝ),
      twoSidedDirections (positiveBoundary d) b = D := by
    have hb : b ∈ positiveBoundary d :=
      (coefficient_pos_iff_mem_positiveBoundary hαd hβd hγ.le).mp hPos
    have hgp : g.val ∈ positiveHiveLabels d := by
      refine mem_positiveHiveLabels_iff.mpr ⟨g.apply_origin, g.rhombusConcave, ?_, ?_⟩
      · exact hg ▸ (mem_positiveBoundary_iff.mp hb).2.1
      · exact hg ▸ (mem_positiveBoundary_iff.mp hb).2.2
    refine ⟨(activeKernel (hiveConstraint d) g.val).map (boundaryLinearMap d), ?_⟩
    rw [hb', ← hg, twoSidedDirections_positiveBoundary_of_unique hgp, Submodule.map_coe]
    exact ⟨fun p q ↦ Subtype.ext ((hgu _ (p.2.trans hg)).trans (hgu _ (q.2.trans hg)).symm)⟩
  have hDim : finrank ℝ (cappedBoundaryDirectionSubmodule α β γ) = finrank ℝ D := by
    have h := finrank_span_twoSidedDirections_shapeBoundary_padding
      (hγ.symm.trans_le (output_height_le_sum_input_heights_of_coefficient_pos hPos))
      hαd hβd hγ.le
    rw [hD, Submodule.span_eq] at h
    exact h
  -- the vectors that satisfy the conditions
  let Φ := (spread d α).prodMap ((spread d β).prodMap (spread d γ))
  have hRange {w : HiveBoundary d ℝ} (h₁ : IsAdapted α w.1) (h₂ : IsAdapted β w.2.1)
      (h₃ : IsAdapted γ w.2.2) : w ∈ LinearMap.range Φ := by
    obtain ⟨f₁, h₁⟩ := h₁.exists_spread
    obtain ⟨f₂, h₂⟩ := h₂.exists_spread
    obtain ⟨f₃, h₃⟩ := h₃.exists_spread
    exact ⟨(f₁, f₂, f₃), Prod.ext h₁ (Prod.ext h₂ h₃)⟩
  have hLe : D ≤ LinearMap.range Φ ⊓ LinearMap.ker (traceDefect d) := by
    intro w hw
    have hw : w ∈ twoSidedDirections (positiveBoundary d) b := hD ▸ hw
    have hCast {k l : ℕ} (h : k = l) : (((k : ℕ) : ℤ) : ℝ) = (((l : ℕ) : ℤ) : ℝ) := by rw [h]
    have hTail : BoundaryTailZero (α.colLen 0) (β.colLen 0) (γ.colLen 0) w := by
      refine tailZero_of_twoSidedDirections_positiveBoundary ⟨?_, ?_, ?_⟩ hw <;> intro i hi <;>
        exact (hCast (YoungDiagram.rowLen_eq_zero_of_colLen_le hi)).trans (by simp)
    obtain ⟨t, ht, hp, hm⟩ := hw
    have hp' := (constraints_of_mem_positiveBoundary hp).2
    have hm' := (constraints_of_mem_positiveBoundary hm).2
    have hNot {η : YoungDiagram} {i : ℕ} (h : η.rowLen i = 0) : η.colLen 0 ≤ i :=
      not_lt.mp fun hi ↦ ((rowLen_pos_iff_lt_height η i).mpr hi).ne' h
    refine ⟨hRange ⟨fun i j h ↦ ?_, fun i hi ↦ hTail.1 i (hNot hi)⟩
      ⟨fun i j h ↦ ?_, fun i hi ↦ hTail.2.1 i (hNot hi)⟩
      ⟨fun i j h ↦ ?_, fun i hi ↦ hTail.2.2 i (hNot hi)⟩, ?_⟩
    · exact eq_of_antitone (f := b.1) ht hp'.1 hm'.1 (hCast h)
    · exact eq_of_antitone (f := b.2.1) ht hp'.2.1 hm'.2.1 (hCast h)
    · exact eq_of_antitone (f := b.2.2) ht hp'.2.2 hm'.2.2 (hCast h)
    · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (sum_output_eq ht hp hm))
  have hLt : LinearMap.range Φ ⊓ LinearMap.ker (traceDefect d) < LinearMap.range Φ := by
    refine lt_of_le_of_ne inf_le_left fun h ↦ ?_
    have hOneMem : ((0, 0, 1) : HiveBoundary d ℝ) ∈ LinearMap.range Φ := by
      refine hRange ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩ ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
        ⟨fun _ _ _ ↦ rfl, fun i hi ↦ ?_⟩
      exact absurd hi ((rowLen_pos_iff_lt_height γ i).mpr (hγ ▸ i.2)).ne'
    have h0 := LinearMap.mem_ker.mp (h.ge hOneMem).2
    simp only [traceDefect, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, Pi.zero_apply, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, add_zero, sub_zero,
      Nat.cast_eq_zero] at h0
    omega
  have hRank : finrank ℝ (LinearMap.range Φ) ≤
      cornerCount α + cornerCount β + cornerCount γ := by
    refine (LinearMap.finrank_range_le Φ).trans_eq ?_
    simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe, cornerCount, add_assoc]
  have hEq : D = LinearMap.range Φ ⊓ LinearMap.ker (traceDefect d) := by
    refine Submodule.eq_of_le_of_finrank_le hLe (Nat.le_of_lt_succ ?_)
    exact (Submodule.finrank_lt_finrank_of_lt hLt).trans_le
      (hRank.trans (hFace.trans_eq (congrArg (· + 1) hDim)))
  rw [hD, hEq]
  exact ⟨hRange hα hβ hγ', LinearMap.mem_ker.mpr (sub_eq_zero.mpr hv)⟩

/-- A direction of the face can be added to every large multiple of the boundary. -/
private theorem eventually_smul_add_mem {b v : HiveBoundary d ℝ} (hb : b ∈ positiveBoundary d)
    (hv : v ∈ twoSidedDirections (positiveBoundary d) b) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) • b + v ∈ positiveBoundary d := by
  obtain ⟨t, ht, hp, -⟩ := hv
  filter_upwards [eventually_ge_atTop (⌈t⁻¹⌉₊ + 1)] with k hk
  have hk' : t⁻¹ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hk)
  have hk₀ : (0 : ℝ) < k := (inv_pos.mpr ht).trans_le hk'
  have h := (convex_positiveBoundary d).add_smul_mem hb hp (t := (k * t)⁻¹)
    ⟨by positivity, inv_le_one_of_one_le₀ (by rwa [← inv_le_iff_one_le_mul₀ ht])⟩
  have h := smul_mem_positiveBoundary hk₀.le h
  rwa [smul_add, smul_smul, smul_smul, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ ht.ne',
    mul_one, mul_inv_cancel₀ hk₀.ne', one_smul] at h

/-- After a constant is subtracted, a change that preserves equalities of column lengths vanishes
at the empty columns. -/
private theorem exists_isAdapted_sub {η : YoungDiagram} (hd : 0 < d) {a : Fin d → ℤ}
    (ha : ∀ p q : Fin d, η.colLen p = η.colLen q → a p = a q) :
    ∃ c : ℤ, IsAdapted η.transpose fun p ↦ (a p : ℝ) - c := by
  let q : Fin d := ⟨d - 1, by omega⟩
  refine ⟨if η.colLen q = 0 then a q else 0, fun i j h ↦ ?_, fun i hi ↦ ?_⟩
  · rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose] at h
    dsimp only
    rw [ha i j h]
  · rw [YoungDiagram.rowLen_transpose] at hi
    have hq : η.colLen q = 0 :=
      Nat.eq_zero_of_le_zero ((η.colLen_anti i q (show (i : ℕ) ≤ d - 1 by omega)).trans_eq hi)
    dsimp only
    rw [ite_eq_left hq, ha i q (hi.trans hq.symm), sub_self]

private theorem colLen_enlargedTriple {T : DiagramTriple} {h : ℕ}
    (hT : ∀ r, (T.diagram r).colLen 0 ≤ rectangleHeight n n r) (r : Role) (p : Fin d) :
    ((enlargedTriple d n h T).diagram r).colLen p =
      (T.diagram r).colLen p + rectangleHeight h h r := by
  have hp := ((T.diagram r).colLen_anti 0 p (Nat.zero_le _)).trans (hT r)
  rw [enlargedTriple, colLen_complementTriple _ _ p.2, colLen_complementTriple _ _ (by omega),
    show d - 1 - (d - 1 - (p : ℕ)) = p by omega]
  cases r <;> simp only [rectangleHeight] at hp ⊢ <;> omega

/-- Suppose that the minimal face of a triple with coefficient one has dimension one. If full
rows are added, then small changes of the column lengths that preserve equalities and the
additivity of the numbers of cells keep the coefficient of large multiples positive. -/
theorem isFlexible_enlargedTriple {t : Filling}
    (hFace : finrank ℝ (LR.Hive.Measure.Inflation.cappedBoundaryDirectionSubmodule t.boundary.left
      t.boundary.right t.boundary.output) = 1) (_ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1) {d n h : ℕ}
    (hd : t.boundary.output.rowLen 0 = d) (hn : t.boundary.output.colLen 0 < n) (hh : 0 < h) :
    IsFlexible d (enlargedTriple d n h t.boundary) := by
  generalize t.boundary = U at *
  obtain ⟨lam, mu, nu⟩ := U
  dsimp only at hFace hOne hd hn
  have hOne' := (coefficient_transpose lam mu nu).trans hOne
  have hPos : 0 < coefficient lam mu nu := hOne.symm ▸ Nat.one_pos
  have hPos' : 0 < coefficient lam.transpose mu.transpose nu.transpose := hOne'.symm ▸ Nat.one_pos
  obtain ⟨hlam, hmu⟩ := input_height_le_output_of_coefficient_pos hPos
  obtain ⟨hlam', hmu'⟩ := input_height_le_output_of_coefficient_pos hPos'
  have hnu' : nu.transpose.colLen 0 = d := by rw [YoungDiagram.colLen_transpose, hd]
  rw [hnu'] at hlam' hmu'
  have hd₀ : 0 < d := by
    by_contra h₀
    have : IsEmpty (Fin (lam.colLen 0 + mu.colLen 0)) := by
      have hnu : nu.colLen 0 = 0 := Nat.eq_zero_of_not_pos fun h₁ ↦ h₀ <| hd ▸
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h₁)
      rw [show lam.colLen 0 + mu.colLen 0 = 0 by omega]
      infer_instance
    exact absurd (finrank_zero_of_subsingleton.symm.trans hFace) zero_ne_one
  have hCorner := finrank_cappedBoundaryDirections_add_conjugate_eq_cornerCounts hOne'
  rw [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose,
    YoungDiagram.transpose_transpose, hFace] at hCorner
  have hCol := colLen_enlargedTriple (d := d) (n := n) (h := h) (T := ⟨lam, mu, nu⟩) <| by
    rintro (_ | _ | _) <;> simp only [DiagramTriple.diagram, rectangleHeight] <;> omega
  intro a ha hsum
  simp only [hCol, Nat.add_right_cancel_iff] at ha
  obtain ⟨c, hc⟩ := exists_isAdapted_sub hd₀ (ha .left)
  obtain ⟨e, he⟩ := exists_isAdapted_sub hd₀ (ha .right)
  let v : HiveBoundary d ℝ := (fun p ↦ (a .left p : ℝ) - c, fun p ↦ (a .right p : ℝ) - e,
    fun p ↦ (a .output p : ℝ) - (c + e))
  have hv : v ∈ twoSidedDirections (positiveBoundary d) (realBoundary (shapeBoundary d
      lam.transpose mu.transpose nu.transpose)) := by
    refine mem_twoSidedDirections hOne' hnu' hd₀ hCorner.ge hc he
      ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩ ?_
    · rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose] at hij
      exact congrArg (fun z : ℤ ↦ (z : ℝ) - (c + e)) (ha .output i j hij)
    · exact absurd hi ((rowLen_pos_iff_lt_height _ i).mpr (hnu' ▸ i.2)).ne'
    · have h' : ∑ p, (a .output p : ℝ) = ∑ p, (a .left p : ℝ) + ∑ p, (a .right p : ℝ) := by
        exact_mod_cast hsum
      simp only [v, sum_sub_distrib, h', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hMem := eventually_smul_add_mem
    ((coefficient_pos_iff_mem_positiveBoundary hlam' hmu' hnu'.le).mp hPos') hv
  filter_upwards [hMem, eventually_ge_atTop (c.natAbs + e.natAbs)] with k hk hkc
  replace hk : ((fun p ↦ k * (lam.colLen p : ℝ) + (a .left p - c),
      fun p ↦ k * (mu.colLen p : ℝ) + (a .right p - e),
      fun p ↦ k * (nu.colLen p : ℝ) + (a .output p - (c + e))) : HiveBoundary d ℝ) ∈
      positiveBoundary d := by
    convert hk using 1
    ext p <;> simp [v, realBoundary, shapeBoundary, YoungDiagram.rowLen_transpose]
  obtain ⟨hFibre, hL, hR⟩ := mem_positiveBoundary_iff.mp hk
  let B : HiveBoundary d ℤ := (fun p ↦ k * (lam.colLen p + h : ℕ) + a .left p,
    fun p ↦ k * (mu.colLen p + h : ℕ) + a .right p,
    fun p ↦ k * (nu.colLen p + (h + h) : ℕ) + a .output p)
  have hB : Nonempty (Fibre B) := by
    refine Saturation.nonempty_integerFibre_of_realFibre ?_
    convert (nonempty_fibre_scalarShift_iff _ _ _ (k * h + c) (k * h + e)).mp hFibre using 2
    ext p <;> simp only [realBoundary, B] <;> push_cast <;> ring
  have hNonneg {x : ℕ} {y z : ℤ} (hz : z.natAbs ≤ k) (hy : 0 ≤ k * (x : ℝ) + (y - z)) :
      0 ≤ k * (x + h : ℕ) + y := by
    have hy : 0 ≤ k * (x : ℤ) + (y - z) := by exact_mod_cast hy
    have : (k : ℤ) ≤ k * h := by exact_mod_cast Nat.le_mul_of_pos_right k hh
    push_cast
    rw [mul_add]
    omega
  obtain ⟨α, β, γ, hα, hβ, hγ, hCoeff, hS⟩ := exists_positive_coefficient_of_integral_boundary hB
    (fun p ↦ hNonneg (by omega) (hL p)) (fun p ↦ hNonneg (by omega) (hR p))
  refine ⟨⟨α.transpose, β.transpose, γ.transpose⟩, ?_, ?_,
    (coefficient_transpose α β γ).symm ▸ hCoeff⟩
  · rintro (_ | _ | _) <;> simpa only [DiagramTriple.diagram, YoungDiagram.rowLen_transpose]
  · rintro (_ | _ | _) p <;> rw [hCol] <;>
      simp only [DiagramTriple.diagram, YoungDiagram.colLen_transpose, rectangleHeight]
    · exact congrArg (fun b : HiveBoundary d ℤ ↦ b.1 p) hS
    · exact congrArg (fun b : HiveBoundary d ℤ ↦ b.2.1 p) hS
    · exact congrArg (fun b : HiveBoundary d ℤ ↦ b.2.2 p) hS

/-- The complement of a flexible triple in larger rectangles is flexible. -/
theorem IsFlexible.complementTriple {d n : ℕ} {U : DiagramTriple} (hU : IsFlexible d U)
    (_hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hn : ∀ r (p : Fin d), (U.diagram r).colLen p < rectangleHeight n n r) :
    IsFlexible d (ContentRule.complementTriple d n n U) := by
  intro a ha hsum
  have hCol (r) (p : Fin d) : ((ContentRule.complementTriple d n n U).diagram r).colLen p =
      rectangleHeight n n r - (U.diagram r).colLen p.rev := by
    rw [colLen_complementTriple _ _ p.2, Fin.val_rev]
    congr 2
    omega
  have hRev (r) : ∑ p, -a r (Fin.rev p) = -∑ p, a r p := by
    rw [sum_neg_distrib]
    exact congrArg _ (Equiv.sum_comp Fin.revPerm (a r))
  have hEq := hU (fun r p ↦ -a r p.rev) (fun r p q h ↦ ?_) ?_
  · filter_upwards [hEq, eventually_ge_atTop (∑ r, ∑ p, (a r p).natAbs)] with k ⟨S, hS, hS', hC⟩ hk
    have ha' (r) (p : Fin d) : (a r p).natAbs ≤ k :=
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ p)).trans <|
        (single_le_sum (f := fun r ↦ ∑ p, (a r p).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (mem_univ r)).trans hk
    have hHeight (r) : rectangleHeight (k * n) (k * n) r = k * rectangleHeight n n r := by
      cases r <;> simp only [rectangleHeight, mul_add]
    have hBound (r) (p : Fin d) : (S.diagram r).colLen p ≤ k * rectangleHeight n n r := by
      have h₁ := hS' r p
      have h₂ := ha' r p.rev
      have h₃ := Nat.mul_le_mul_left k (hn r p)
      rw [Nat.succ_eq_add_one, mul_add] at h₃
      zify at h₃ ⊢
      omega
    refine ⟨ContentRule.complementTriple d (k * n) (k * n) S,
      fun r ↦ rowLen_complementTriple_le S r 0, fun r p ↦ ?_, ?_⟩
    · have h₁ := hS' r p.rev
      rw [Fin.rev_rev] at h₁
      rw [colLen_complementTriple _ _ p.2, show d - 1 - (p : ℕ) = p.rev by rw [Fin.val_rev]; omega,
        hHeight, Nat.cast_sub (hBound r p.rev), h₁, hCol, Nat.cast_sub (hn r p.rev).le]
      push_cast
      ring
    · rw [coefficient_complementTriple (fun r ↦ ?_) hS]
      · exact hC
      · rcases Nat.eq_zero_or_pos d with rfl | hd
        · by_contra! h
          exact absurd ((YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (pos_of_gt h))).trans_le (hS r)) (lt_irrefl 0)
        · exact (hBound r ⟨0, hd⟩).trans_eq (hHeight r).symm
  · exact congrArg _ (ha r _ _ (by simp only [hCol, Fin.rev_rev, h]))
  · simp only [hRev, hsum]
    ring

end QtSelection.ContentRule
