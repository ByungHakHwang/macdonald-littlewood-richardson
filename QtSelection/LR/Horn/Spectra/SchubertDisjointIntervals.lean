import QtSelection.LR.Horn.Spectra.SchubertIntervalSupport

/-!
# Plane construction for separated opposite flag intervals

When the selected intervals are pairwise disjoint, a vector supported on
their union can be included in an incident plane. One line in each block
provides the required head and tail intersection dimensions.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ

variable {n p : ℕ}

/-- For disjoint intervals the union has the full interval capacity. -/
theorem card_schubertIntervalSupport_of_disjoint {a c : Fin p → Fin n}
    (hac : ∀ i, a i ≤ c i)
    (hDisjoint : Pairwise fun i j ↦ Disjoint (Finset.Icc (a i) (c i)) (Finset.Icc (a j) (c j))) :
    (schubertIntervalSupport a c).card = p + ∑ i, ((c i).val - (a i).val) := by
  rw [schubertIntervalSupport, Finset.card_biUnion (fun _ _ _ _ hij ↦ hDisjoint hij),
    sum_card_schubertIntervals hac]

private theorem linearIndependent_of_disjoint_coordinate_support (S : Fin p → Finset (Fin n))
    (hDisjoint : Pairwise fun i j ↦ Disjoint (S i) (S j)) {b : Fin p → Vectors n}
    (hb : ∀ i, b i ∈ flagCoordinateSubspace (S i)) (hNonzero : ∀ i, b i ≠ 0) :
    LinearIndependent ℂ b := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have hExists : ∃ j, b i j ≠ 0 := by
    by_contra! h
    exact hNonzero i (funext h)
  obtain ⟨j, hj⟩ := hExists
  have hji : j ∈ S i := by
    by_contra h
    exact hj ((mem_flagCoordinateSubspace _ _).mp (hb i) _ h)
  have he := congrFun hf j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Fintype.sum_eq_single i (fun k hki ↦ ?_)] at he
  · exact (mul_eq_zero.mp he).resolve_right hj
  · have hNot : j ∉ S k := fun hk ↦ (Finset.disjoint_left.mp (hDisjoint hki)) hk hji
    rw [(mem_flagCoordinateSubspace _ _).mp (hb k) _ hNot, mul_zero]

private theorem card_le_finrank_inf_span_of_supported_family {b : Fin p → Vectors n}
    (hLI : LinearIndependent ℂ b) (s : Finset (Fin p)) (S : Finset (Fin n))
    (hb : ∀ i ∈ s, b i ∈ flagCoordinateSubspace S) :
    s.card ≤ Module.finrank ℂ ↥(Submodule.span ℂ (Set.range b) ⊓ flagCoordinateSubspace S) := by
  let b' : s → Vectors n := fun i ↦ b i.val
  have hLI' : LinearIndependent ℂ b' := hLI.comp _ Subtype.val_injective
  have hRank : Module.finrank ℂ (Submodule.span ℂ (Set.range b')) = s.card := by
    rw [finrank_span_eq_card hLI', Fintype.card_coe]
  rw [← hRank]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨Submodule.subset_span ⟨i.val, rfl⟩, hb i.val i.property⟩

private def coordinatePart (S : Finset (Fin n)) (w : Vectors n) : Vectors n :=
  fun j ↦ if j ∈ S then w j else 0

private theorem coordinatePart_mem (S : Finset (Fin n)) (w : Vectors n) :
    coordinatePart S w ∈ flagCoordinateSubspace S :=
  (mem_flagCoordinateSubspace _ _).mpr fun j hj ↦ by simp [coordinatePart, hj]

private theorem sum_coordinatePart_eq (S : Fin p → Finset (Fin n))
    (hDisjoint : Pairwise fun i j ↦ Disjoint (S i) (S j)) {w : Vectors n}
    (hw : w ∈ flagCoordinateSubspace (Finset.univ.biUnion S)) :
    (∑ i, coordinatePart (S i) w) = w := by
  funext j
  rw [Finset.sum_apply]
  by_cases hj : j ∈ Finset.univ.biUnion S
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    rw [Fintype.sum_eq_single i (fun k hki ↦ ?_)]
    · simp [coordinatePart, hi]
    · have hNot : j ∉ S k := fun hk ↦ (Finset.disjoint_left.mp (hDisjoint hki)) hk hi
      simp [coordinatePart, hNot]
  · have hZero := (mem_flagCoordinateSubspace _ _).mp hw j hj
    simp [coordinatePart, hZero]

/-- Every vector on the union of disjoint intervals lies in a plane
realizing both opposite coordinate flag conditions. -/
theorem exists_plane_containing_of_disjoint_schubertIntervals {a c : Fin p → Fin n}
    (ha : Monotone a) (hc : Monotone c) (hac : ∀ i, a i ≤ c i)
    (hDisjoint : Pairwise fun i j ↦ Disjoint (Finset.Icc (a i) (c i)) (Finset.Icc (a j) (c j)))
    {w : Vectors n} (hw : w ∈ flagCoordinateSubspace (schubertIntervalSupport a c)) :
    ∃ W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
      (∀ i, p - i.val ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Ici (a i)))) ∧
      (∀ i, i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Iic (c i)))) ∧ w ∈ W := by
  classical
  let S (i : Fin p) := Finset.Icc (a i) (c i)
  let u (i : Fin p) := coordinatePart (S i) w
  let b (i : Fin p) := if u i = 0 then Pi.single (a i) 1 else u i
  have hBZero (i : Fin p) (h : u i = 0) : b i = Pi.single (a i) 1 := ite_eq_left h
  have hBNonzero (i : Fin p) (h : u i ≠ 0) : b i = u i := ite_eq_right h
  have hb (i : Fin p) : b i ∈ flagCoordinateSubspace (S i) := by
    by_cases h : u i = 0
    · rw [hBZero i h, mem_flagCoordinateSubspace]
      intro j hj
      have hji : j ≠ a i := fun he ↦ hj (he ▸ Finset.mem_Icc.mpr ⟨le_rfl, hac i⟩)
      exact Pi.single_eq_of_ne hji _
    · rw [hBNonzero i h]
      exact coordinatePart_mem _ _
  have hNonzero (i : Fin p) : b i ≠ 0 := by
    by_cases h : u i = 0
    · rw [hBZero i h]
      intro he
      have hEval := congrFun he (a i)
      simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at hEval
    · rwa [hBNonzero i h]
  have hLI := linearIndependent_of_disjoint_coordinate_support S hDisjoint hb hNonzero
  let W := Submodule.span ℂ (Set.range b)
  refine ⟨W, (finrank_span_eq_card hLI).trans (Fintype.card_fin p), ?_, ?_, ?_⟩
  · intro i
    rw [← Fin.card_Ici]
    apply card_le_finrank_inf_span_of_supported_family hLI
    intro j hj
    apply flagCoordinateSubspace_mono _ (hb j)
    intro k hk
    exact Finset.mem_Ici.mpr ((ha (Finset.mem_Ici.mp hj)).trans (Finset.mem_Icc.mp hk).1)
  · intro i
    rw [← Fin.card_Iic]
    apply card_le_finrank_inf_span_of_supported_family hLI
    intro j hj
    apply flagCoordinateSubspace_mono _ (hb j)
    intro k hk
    exact Finset.mem_Iic.mpr ((Finset.mem_Icc.mp hk).2.trans (hc (Finset.mem_Iic.mp hj)))
  · rw [← sum_coordinatePart_eq S hDisjoint hw]
    apply Submodule.sum_mem
    intro i _
    by_cases h : u i = 0
    · change u i ∈ W
      rw [h]
      exact W.zero_mem
    · have hi : b i = u i := hBNonzero i h
      change u i ∈ W
      rw [← hi]
      exact Submodule.subset_span ⟨i, rfl⟩

/-- Any subspace of sufficiently small codimension meets an incident
plane for a pair of opposite flags with disjoint intervals. -/
theorem exists_plane_of_disjoint_schubertIntervals {a c : Fin p → Fin n}
    (ha : Monotone a) (hc : Monotone c) (hac : ∀ i, a i ≤ c i)
    (hDisjoint : Pairwise fun i j ↦ Disjoint (Finset.Icc (a i) (c i)) (Finset.Icc (a j) (c j)))
    {H : Submodule ℂ (Vectors n)}
    (hSize : n < Module.finrank ℂ H + (schubertIntervalSupport a c).card) :
    ∃ W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
      (∀ i, p - i.val ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Ici (a i)))) ∧
      (∀ i, i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Iic (c i)))) ∧
      0 < Module.finrank ℂ ↥(W ⊓ H) := by
  let U := flagCoordinateSubspace (schubertIntervalSupport a c)
  have hRank := Submodule.finrank_sup_add_finrank_inf_eq H U
  have hSup := Submodule.finrank_le (H ⊔ U)
  rw [Module.finrank_fin_fun] at hSup
  change _ + _ = _ + Module.finrank ℂ (flagCoordinateSubspace _) at hRank
  rw [finrank_flagCoordinateSubspace] at hRank
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ ↥(H ⊓ U))
  obtain ⟨W, hW, hTail, hHead, hwW⟩ := exists_plane_containing_of_disjoint_schubertIntervals
    ha hc hac hDisjoint w.property.2
  refine ⟨W, hW, hTail, hHead, Module.finrank_pos_iff_exists_ne_zero.mpr ?_⟩
  exact ⟨⟨w.val, hwW, w.property.1⟩, fun he ↦ hw (Subtype.ext
    (congrArg (fun z : ↥(W ⊓ H) ↦ (z : Vectors n)) he))⟩

private theorem coordinatePart_mem_of_opposite_incidence {a c : Fin p → Fin n}
    (hDisjoint : Pairwise fun i j ↦ Disjoint (Finset.Icc (a i) (c i)) (Finset.Icc (a j) (c j)))
    {W : Submodule ℂ (Vectors n)} (hW : Module.finrank ℂ W = p)
    (hTail : ∀ i, p - i.val ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Ici (a i))))
    (hHead : ∀ i, i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Iic (c i))))
    {w : Vectors n} (hw : w ∈ W) :
    ∀ i, coordinatePart (Finset.Icc (a i) (c i)) w ∈ W := by
  classical
  let S (i : Fin p) := Finset.Icc (a i) (c i)
  have hBlock (i : Fin p) : 0 < Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (S i)) := by
    let A := flagCoordinateSubspace (Finset.Ici (a i))
    let C := flagCoordinateSubspace (Finset.Iic (c i))
    have hSum := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ A) (W ⊓ C)
    have hSup := Submodule.finrank_mono (sup_le (inf_le_left : W ⊓ A ≤ W) (inf_le_left : W ⊓ C ≤ W))
    have hInter : Finset.Ici (a i) ∩ Finset.Iic (c i) = S i := by ext j; simp [S]
    have hInf : (W ⊓ A) ⊓ (W ⊓ C) = W ⊓ flagCoordinateSubspace (S i) := by
      rw [inf_assoc W A, inf_left_comm A W C, ← inf_assoc W W, inf_idem]
      change W ⊓ (flagCoordinateSubspace (Finset.Ici (a i)) ⊓ flagCoordinateSubspace (Finset.Iic (c i))) = _
      rw [flagCoordinateSubspace_inf, hInter]
    rw [hInf] at hSum
    have ht := hTail i
    have hh := hHead i
    change _ ≤ Module.finrank ℂ ↥(W ⊓ A) at ht
    change _ ≤ Module.finrank ℂ ↥(W ⊓ C) at hh
    have hi := i.isLt
    omega
  have hChoose (i : Fin p) : ∃ x : Vectors n, x ∈ W ∧ x ∈ flagCoordinateSubspace (S i) ∧ x ≠ 0 := by
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hBlock i)
    exact ⟨x.val, x.property.1, x.property.2, fun he ↦ hx (Subtype.ext he)⟩
  choose b hbW hbS hbN using hChoose
  have hLI := linearIndependent_of_disjoint_coordinate_support S hDisjoint hbS hbN
  have hSpan : Submodule.span ℂ (Set.range b) = W := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hbW i))
    rw [hW, finrank_span_eq_card hLI, Fintype.card_fin]
  have hwSpan : w ∈ Submodule.span ℂ (Set.range b) := hSpan ▸ hw
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hwSpan
  intro i
  have he : coordinatePart (S i) w = f i • b i := by
    funext j
    change (if j ∈ S i then w j else 0) = f i * b i j
    by_cases hj : j ∈ S i
    · rw [ite_eq_left hj, ← hf, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      apply Fintype.sum_eq_single i
      intro k hki
      have hNot : j ∉ S k := fun hk ↦ (Finset.disjoint_left.mp (hDisjoint hki)) hk hj
      rw [(mem_flagCoordinateSubspace _ _).mp (hbS k) j hNot, mul_zero]
    · rw [ite_eq_right hj, (mem_flagCoordinateSubspace _ _).mp (hbS i) j hj, mul_zero]
  change coordinatePart (S i) w ∈ W
  rw [he]
  exact W.smul_mem (f i) (hbW i)

/-- A one-dimensional meeting with the interval support determines the
incident plane when the meeting line has a nonzero projection to every
interval. -/
theorem existsUnique_plane_of_disjoint_schubertIntervals_of_line {a c : Fin p → Fin n}
    (ha : Monotone a) (hc : Monotone c) (hac : ∀ i, a i ≤ c i)
    (hDisjoint : Pairwise fun i j ↦ Disjoint (Finset.Icc (a i) (c i)) (Finset.Icc (a j) (c j)))
    {H : Submodule ℂ (Vectors n)} {w : Vectors n} (hw : w ≠ 0)
    (hLine : H ⊓ flagCoordinateSubspace (schubertIntervalSupport a c) = ℂ ∙ w)
    (hNonzero : ∀ i, (fun j ↦ if j ∈ Finset.Icc (a i) (c i) then w j else 0) ≠ 0) :
    ∃! W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
      (∀ i, p - i.val ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Ici (a i)))) ∧
      (∀ i, i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Iic (c i)))) ∧
      0 < Module.finrank ℂ ↥(W ⊓ H) := by
  let S (i : Fin p) := Finset.Icc (a i) (c i)
  let b (i : Fin p) := coordinatePart (S i) w
  have hLI : LinearIndependent ℂ b := linearIndependent_of_disjoint_coordinate_support S hDisjoint
    (fun i ↦ coordinatePart_mem _ _) hNonzero
  have hEq (W : Submodule ℂ (Vectors n)) (hW : Module.finrank ℂ W = p)
      (hTail : ∀ i, p - i.val ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Ici (a i))))
      (hHead : ∀ i, i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Iic (c i))))
      (hMeeting : 0 < Module.finrank ℂ ↥(W ⊓ H)) : W = Submodule.span ℂ (Set.range b) := by
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hMeeting
    have hSub := le_flagCoordinateSubspace_schubertIntervalSupport hW hTail hHead
    have hxHU : x.val ∈ H ⊓ flagCoordinateSubspace (schubertIntervalSupport a c) :=
      ⟨x.property.2, hSub x.property.1⟩
    rw [hLine] at hxHU
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hxHU
    have huN : u ≠ 0 := by
      intro he
      apply hx
      apply Subtype.ext
      rw [← hu, he, zero_smul]
      rfl
    have hwW := W.smul_mem u⁻¹ x.property.1
    rw [← hu, smul_smul, inv_mul_cancel₀ huN, one_smul] at hwW
    apply (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact coordinatePart_mem_of_opposite_incidence hDisjoint hW hTail hHead hwW i
    · rw [hW, finrank_span_eq_card hLI, Fintype.card_fin]
  have hwHU : w ∈ H ⊓ flagCoordinateSubspace (schubertIntervalSupport a c) := by
    rw [hLine]
    exact Submodule.mem_span_singleton_self w
  obtain ⟨W, hW, hTail, hHead, hwW⟩ := exists_plane_containing_of_disjoint_schubertIntervals
    ha hc hac hDisjoint hwHU.2
  have hMeet : 0 < Module.finrank ℂ ↥(W ⊓ H) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨w, hwW, hwHU.1⟩, fun he ↦ hw (congrArg (fun z : ↥(W ⊓ H) ↦ (z : Vectors n)) he)⟩
  refine ⟨W, ⟨hW, hTail, hHead, hMeet⟩, ?_⟩
  rintro W' ⟨hW', hTail', hHead', hMeet'⟩
  exact (hEq W' hW' hTail' hHead' hMeet').trans (hEq W hW hTail hHead hMeet).symm

end QtSelection.LR.Horn
