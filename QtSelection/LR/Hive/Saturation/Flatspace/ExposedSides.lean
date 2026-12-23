import QtSelection.LR.Hive.Saturation.Flatspace.Obstruction

/-!
# Exposed sides of a union of flatspaces

In a lattice polygon, each obtuse corner of a contained rhombus can lie on
only two of the six bounding lines. Each such line contains an acute
corner. The two lines arising from distinct obtuse corners and meeting
at the same acute corner would make it sharp. These incidences give a
local indicator inequality when no sharp corner has two exposed sides.
-/

namespace QtSelection.LR.Hive.Saturation

namespace HexagonalRegion

/-- The six flags specify which supporting sides are exposed on the boundary
of a larger region. -/
structure SideExposure where
  minJ : Prop
  maxJ : Prop
  minI : Prop
  maxI : Prop
  minD : Prop
  maxD : Prop

/-- A point is on a supporting line flagged as exposed. -/
def ExposedAt (H : HexagonalRegion) (E : SideExposure) (j i : ℤ) : Prop :=
  (E.minJ ∧ j = H.minJ) ∨ (E.maxJ ∧ j = H.maxJ) ∨
  (E.minI ∧ i = H.minI) ∨ (E.maxI ∧ i = H.maxI) ∨
  (E.minD ∧ i - j = H.minD) ∨ (E.maxD ∧ i - j = H.maxD)

/-- The two bounding lines of one of the six possible sharp corners. -/
def SharpAt (H : HexagonalRegion) (j i : ℤ) : Prop :=
  (j = H.minJ ∧ i = H.maxI) ∨ (j = H.maxJ ∧ i = H.minI) ∨
  (j = H.minJ ∧ i - j = H.minD) ∨ (j = H.maxJ ∧ i - j = H.maxD) ∨
  (i = H.minI ∧ i - j = H.maxD) ∨ (i = H.maxI ∧ i - j = H.minD)

/-- A sharp pair of supporting lines at a point are both exposed. -/
def SharpExposedAt (H : HexagonalRegion) (E : SideExposure) (j i : ℤ) : Prop :=
  (E.minJ ∧ E.maxI ∧ j = H.minJ ∧ i = H.maxI) ∨
  (E.maxJ ∧ E.minI ∧ j = H.maxJ ∧ i = H.minI) ∨
  (E.minJ ∧ E.minD ∧ j = H.minJ ∧ i - j = H.minD) ∨
  (E.maxJ ∧ E.maxD ∧ j = H.maxJ ∧ i - j = H.maxD) ∨
  (E.minI ∧ E.maxD ∧ i = H.minI ∧ i - j = H.maxD) ∨
  (E.maxI ∧ E.minD ∧ i = H.maxI ∧ i - j = H.minD)

/-- Local conditions relating the selected region's interior to a polygon
within it. At a non-sharp point, an exterior sector must expose one of the
polygon's sides. Sharp pairs of exposed sides are forbidden. -/
structure ExposureSpec (H : HexagonalRegion) (E : SideExposure) (P : ℤ → ℤ → Prop) : Prop where
  outside_of_exposed {j i} : H.Closed j i → H.ExposedAt E j i → ¬ P j i
  exposed_of_outside {j i} : H.Closed j i → ¬ H.SharpAt j i → ¬ P j i → H.ExposedAt E j i
  not_sharpExposed {j i} : H.Closed j i → ¬ H.SharpExposedAt E j i

/-- Real indicator of a set of lattice points. -/
noncomputable def pointIndicator (P : ℤ → ℤ → Prop) (j i : ℤ) : ℝ := by
  classical
  exact if P j i then 1 else 0

private theorem indicator_balance {A B C D X Y Z W : Prop}
    [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (hA : ¬ A → X ∨ Y) (hD : ¬ D → Z ∨ W)
    (hXB : X → ¬ B) (hYC : Y → ¬ C) (hZB : Z → ¬ B) (hWC : W → ¬ C)
    (hXZ : ¬ (X ∧ Z)) (hYW : ¬ (Y ∧ W)) :
    (if B then (1 : ℝ) else 0) + (if C then 1 else 0) ≤
      (if A then 1 else 0) + (if D then 1 else 0) := by
  have hAB (ha : ¬ A) : ¬ B ∨ ¬ C := (hA ha).elim (Or.inl ∘ hXB) (Or.inr ∘ hYC)
  have hDB (hd : ¬ D) : ¬ B ∨ ¬ C := (hD hd).elim (Or.inl ∘ hZB) (Or.inr ∘ hWC)
  have hAD (ha : ¬ A) (hd : ¬ D) : ¬ B ∧ ¬ C := by
    rcases hA ha with hx | hy <;> rcases hD hd with hz | hw
    · exact (hXZ ⟨hx, hz⟩).elim
    · exact ⟨hXB hx, hWC hw⟩
    · exact ⟨hZB hz, hYC hy⟩
    · exact (hYW ⟨hy, hw⟩).elim
  by_cases ha : A
  · by_cases hd : D
    · simp only [ite_eq_left ha, ite_eq_left hd]
      split_ifs <;> norm_num
    · rcases hDB hd with hb | hc
      · simp only [ite_eq_right hb, ite_eq_left ha, ite_eq_right hd]
        split_ifs <;> norm_num
      · simp only [ite_eq_right hc, ite_eq_left ha, ite_eq_right hd]
        split_ifs <;> norm_num
  · by_cases hd : D
    · rcases hAB ha with hb | hc
      · simp only [ite_eq_right hb, ite_eq_right ha, ite_eq_left hd]
        split_ifs <;> norm_num
      · simp only [ite_eq_right hc, ite_eq_right ha, ite_eq_left hd]
        split_ifs <;> norm_num
    · obtain ⟨hb, hc⟩ := hAD ha hd
      simp [ha, hd, hb, hc]

/-- The interior indicator satisfies the diagonal rhombus inequality. -/
theorem ExposureSpec.diagonal {H : HexagonalRegion} {E : SideExposure} {P : ℤ → ℤ → Prop}
    (h : H.ExposureSpec E P) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed (j + 1) i)
    (hc : H.Closed j (i + 1)) (hd : H.Closed (j + 1) (i + 1)) :
    pointIndicator P (j + 1) i + pointIndicator P j (i + 1) ≤
      pointIndicator P j i + pointIndicator P (j + 1) (i + 1) := by
  classical
  have hA : ¬ P j i →
      (E.minI ∧ i = H.minI) ∨ (E.minJ ∧ j = H.minJ) := by
    intro hOutside
    have hSharp : ¬ H.SharpAt j i := by simp only [SharpAt, Closed] at *; omega
    have hExposure := h.exposed_of_outside ha hSharp hOutside
    rcases hExposure with hJ | hJ | hI | hI | hD | hD
    · exact Or.inr hJ
    · simp only [Closed] at *; omega
    · exact Or.inl hI
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
  have hD : ¬ P (j + 1) (i + 1) →
      (E.maxJ ∧ j + 1 = H.maxJ) ∨ (E.maxI ∧ i + 1 = H.maxI) := by
    intro hOutside
    have hSharp : ¬ H.SharpAt (j + 1) (i + 1) := by simp only [SharpAt, Closed] at *; omega
    have hExposure := h.exposed_of_outside hd hSharp hOutside
    rcases hExposure with hJ | hJ | hI | hI | hD | hD
    · simp only [Closed] at *; omega
    · exact Or.inl hJ
    · simp only [Closed] at *; omega
    · exact Or.inr hI
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
  unfold pointIndicator
  apply indicator_balance hA hD
  · exact fun hI ↦ h.outside_of_exposed hb (Or.inr (Or.inr (Or.inl hI)))
  · exact fun hJ ↦ h.outside_of_exposed hc (Or.inl hJ)
  · exact fun hJ ↦ h.outside_of_exposed hb (Or.inr (Or.inl hJ))
  · exact fun hI ↦ h.outside_of_exposed hc (Or.inr (Or.inr (Or.inr (Or.inl hI))))
  · rintro ⟨⟨heI, hI⟩, ⟨heJ, hJ⟩⟩
    exact h.not_sharpExposed hb (Or.inr (Or.inl ⟨heJ, heI, hJ, hI⟩))
  · rintro ⟨⟨heJ, hJ⟩, ⟨heI, hI⟩⟩
    exact h.not_sharpExposed hc (Or.inl ⟨heJ, heI, hJ, hI⟩)

/-- The interior indicator satisfies the vertical rhombus inequality. -/
theorem ExposureSpec.vertical {H : HexagonalRegion} {E : SideExposure} {P : ℤ → ℤ → Prop}
    (h : H.ExposureSpec E P) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed (j + 1) i)
    (hc : H.Closed (j + 1) (i + 1)) (hd : H.Closed (j + 2) (i + 1)) :
    pointIndicator P j i + pointIndicator P (j + 2) (i + 1) ≤
      pointIndicator P (j + 1) i + pointIndicator P (j + 1) (i + 1) := by
  classical
  have hB : ¬ P (j + 1) i →
      (E.minI ∧ i = H.minI) ∨ (E.minD ∧ i - (j + 1) = H.minD) := by
    intro hOutside
    have hSharp : ¬ H.SharpAt (j + 1) i := by simp only [SharpAt, Closed] at *; omega
    have hExposure := h.exposed_of_outside hb hSharp hOutside
    rcases hExposure with hJ | hJ | hI | hI | hD | hD
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
    · exact Or.inl hI
    · simp only [Closed] at *; omega
    · exact Or.inr hD
    · simp only [Closed] at *; omega
  have hC : ¬ P (j + 1) (i + 1) →
      (E.maxD ∧ (i + 1) - (j + 1) = H.maxD) ∨ (E.maxI ∧ i + 1 = H.maxI) := by
    intro hOutside
    have hSharp : ¬ H.SharpAt (j + 1) (i + 1) := by simp only [SharpAt, Closed] at *; omega
    have hExposure := h.exposed_of_outside hc hSharp hOutside
    rcases hExposure with hJ | hJ | hI | hI | hD | hD
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
    · exact Or.inr hI
    · simp only [Closed] at *; omega
    · exact Or.inl hD
  unfold pointIndicator
  apply indicator_balance hB hC
  · exact fun hI ↦ h.outside_of_exposed ha (Or.inr (Or.inr (Or.inl hI)))
  · rintro ⟨heD, hD⟩
    exact h.outside_of_exposed hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heD, by omega⟩)))))
  · rintro ⟨heD, hD⟩
    exact h.outside_of_exposed ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heD, by omega⟩)))))
  · exact fun hI ↦ h.outside_of_exposed hd (Or.inr (Or.inr (Or.inr (Or.inl hI))))
  · rintro ⟨⟨heI, hI⟩, ⟨heD, hD⟩⟩
    exact h.not_sharpExposed ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heI, heD, hI, by omega⟩)))))
  · rintro ⟨⟨heD, hD⟩, ⟨heI, hI⟩⟩
    exact h.not_sharpExposed hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heI, heD, hI, by omega⟩)))))

/-- The interior indicator satisfies the horizontal rhombus inequality. -/
theorem ExposureSpec.horizontal {H : HexagonalRegion} {E : SideExposure} {P : ℤ → ℤ → Prop}
    (h : H.ExposureSpec E P) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed j (i + 1))
    (hc : H.Closed (j + 1) (i + 1)) (hd : H.Closed (j + 1) (i + 2)) :
    pointIndicator P j i + pointIndicator P (j + 1) (i + 2) ≤
      pointIndicator P j (i + 1) + pointIndicator P (j + 1) (i + 1) := by
  classical
  have hB : ¬ P j (i + 1) →
      (E.minJ ∧ j = H.minJ) ∨ (E.maxD ∧ i + 1 - j = H.maxD) := by
    intro hOutside
    have hSharp : ¬ H.SharpAt j (i + 1) := by simp only [SharpAt, Closed] at *; omega
    have hExposure := h.exposed_of_outside hb hSharp hOutside
    rcases hExposure with hJ | hJ | hI | hI | hD | hD
    · exact Or.inl hJ
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
    · exact Or.inr hD
  have hC : ¬ P (j + 1) (i + 1) →
      (E.minD ∧ (i + 1) - (j + 1) = H.minD) ∨ (E.maxJ ∧ j + 1 = H.maxJ) := by
    intro hOutside
    have hSharp : ¬ H.SharpAt (j + 1) (i + 1) := by simp only [SharpAt, Closed] at *; omega
    have hExposure := h.exposed_of_outside hc hSharp hOutside
    rcases hExposure with hJ | hJ | hI | hI | hD | hD
    · simp only [Closed] at *; omega
    · exact Or.inr hJ
    · simp only [Closed] at *; omega
    · simp only [Closed] at *; omega
    · exact Or.inl hD
    · simp only [Closed] at *; omega
  unfold pointIndicator
  apply indicator_balance hB hC
  · exact fun hJ ↦ h.outside_of_exposed ha (Or.inl hJ)
  · rintro ⟨heD, hD⟩
    exact h.outside_of_exposed hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heD, by omega⟩)))))
  · rintro ⟨heD, hD⟩
    exact h.outside_of_exposed ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heD, by omega⟩)))))
  · exact fun hJ ↦ h.outside_of_exposed hd (Or.inr (Or.inl hJ))
  · rintro ⟨⟨heJ, hJ⟩, ⟨heD, hD⟩⟩
    exact h.not_sharpExposed ha (Or.inr (Or.inr (Or.inl ⟨heJ, heD, hJ, by omega⟩)))
  · rintro ⟨⟨heD, hD⟩, ⟨heJ, hJ⟩⟩
    exact h.not_sharpExposed hd (Or.inr (Or.inr (Or.inr (Or.inl ⟨heJ, heD, hJ, by omega⟩))))

end HexagonalRegion

variable {n : ℕ}

/-- The integer-coordinate version of membership in a finite set of grid vertices. -/
def gridPointIn (S : Finset (Vertex n)) (j i : ℤ) : Prop :=
  ∃ p ∈ S, coordJ p = j ∧ coordI p = i

@[simp] theorem gridPointIn_coord_iff {S : Finset (Vertex n)} {p : Vertex n} :
    gridPointIn S (coordJ p) (coordI p) ↔ p ∈ S := by
  constructor
  · rintro ⟨q, hq, hJ, hI⟩
    have h : q = p := by
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · exact Int.ofNat_inj.mp hJ
      · exact Int.ofNat_inj.mp hI
    exact h ▸ hq
  · intro hp
    exact ⟨p, hp, rfl, rfl⟩

private theorem indicator_eq_pointIndicator (S : Finset (Vertex n)) (p : Vertex n) :
    vertexIndicator S p = HexagonalRegion.pointIndicator (gridPointIn S) (coordJ p) (coordI p) := by
  classical
  simp [vertexIndicator, HexagonalRegion.pointIndicator]

private theorem sharedFirst_mem_triangle (r : RhombusIndex n) :
    (rhombusSharedVertices r).1 ∈ triangleVertices (rhombusTriangles r).1 := by
  rcases r with (_ | (_ | _))
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)

private theorem sharedLast_mem_triangle (r : RhombusIndex n) :
    (rhombusSharedVertices r).2 ∈ triangleVertices (rhombusTriangles r).1 := by
  rcases r with (_ | (_ | _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private theorem oppositeFirst_mem_triangle (r : RhombusIndex n) :
    (rhombusOppositeVertices r).1 ∈ triangleVertices (rhombusTriangles r).1 := by
  rcases r with (_ | (_ | _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Finset.mem_insert_self ..

private theorem oppositeLast_mem_triangle (r : RhombusIndex n) :
    (rhombusOppositeVertices r).2 ∈ triangleVertices (rhombusTriangles r).2 := by
  rcases r with (_ | (_ | _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private theorem vertexIndicator_slack_nonneg_of_exposure (S : Finset (Vertex n))
    (r : RhombusIndex n) (H : HexagonalRegion) (E : HexagonalRegion.SideExposure)
    (hE : H.ExposureSpec E (gridPointIn S))
    (hLeft : ∀ p ∈ triangleVertices (rhombusTriangles r).1, H.Closed (coordJ p) (coordI p))
    (hRight : ∀ p ∈ triangleVertices (rhombusTriangles r).2, H.Closed (coordJ p) (coordI p)) :
    0 ≤ rhombusSlack r (vertexIndicator S) := by
  have hSF := hLeft _ (sharedFirst_mem_triangle r)
  have hSL := hLeft _ (sharedLast_mem_triangle r)
  have hOF := hLeft _ (oppositeFirst_mem_triangle r)
  have hOL := hRight _ (oppositeLast_mem_triangle r)
  rw [rhombusSlack_eq_cornerLabels, sub_nonneg, indicator_eq_pointIndicator, indicator_eq_pointIndicator,
    indicator_eq_pointIndicator, indicator_eq_pointIndicator]
  rcases r with (⟨⟨j,i⟩,hji⟩ | (⟨⟨j,i⟩,hji⟩ | ⟨⟨⟨j,i⟩,hji⟩,hi⟩))
  · let P := HexagonalRegion.pointIndicator (gridPointIn S)
    change P (j : ℕ) ((i : ℕ) + 1 : ℕ) + P ((j : ℕ) + 1 : ℕ) (i : ℕ) ≤
      P (j : ℕ) (i : ℕ) + P ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 1 : ℕ)
    change H.Closed (j : ℕ) (i : ℕ) at hSF
    change H.Closed ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 1 : ℕ) at hSL
    change H.Closed (j : ℕ) ((i : ℕ) + 1 : ℕ) at hOF
    change H.Closed ((j : ℕ) + 1 : ℕ) (i : ℕ) at hOL
    simp only [Nat.cast_add, Nat.cast_one] at hSL hOF hOL ⊢
    rw [add_comm (P (j : ℕ) ((i : ℤ) + 1))]
    exact hE.diagonal j.val i.val hSF hOL hOF hSL
  · let P := HexagonalRegion.pointIndicator (gridPointIn S)
    change P ((j : ℕ) + 2 : ℕ) ((i : ℕ) + 1 : ℕ) + P (j : ℕ) (i : ℕ) ≤
      P ((j : ℕ) + 1 : ℕ) (i : ℕ) + P ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 1 : ℕ)
    change H.Closed ((j : ℕ) + 1 : ℕ) (i : ℕ) at hSF
    change H.Closed ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 1 : ℕ) at hSL
    change H.Closed ((j : ℕ) + 2 : ℕ) ((i : ℕ) + 1 : ℕ) at hOF
    change H.Closed (j : ℕ) (i : ℕ) at hOL
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hSF hSL hOF ⊢
    rw [add_comm (P ((j : ℤ) + 2) ((i : ℤ) + 1))]
    exact hE.vertical j.val i.val hOL hSF hSL hOF
  · let P := HexagonalRegion.pointIndicator (gridPointIn S)
    change P (j : ℕ) (i : ℕ) + P ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 2 : ℕ) ≤
      P (j : ℕ) ((i : ℕ) + 1 : ℕ) + P ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 1 : ℕ)
    change H.Closed (j : ℕ) ((i : ℕ) + 1 : ℕ) at hSF
    change H.Closed ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 1 : ℕ) at hSL
    change H.Closed (j : ℕ) (i : ℕ) at hOF
    change H.Closed ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 2 : ℕ) at hOL
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hSF hSL hOL ⊢
    exact hE.horizontal j.val i.val hOF hSF hSL hOL

/-- A selected union of flatspaces gives an increasable set if it has a
lattice interior point and each selected flatspace has the stated exposure
conditions. This reduces a geometric construction of the union to local
conditions on its boundary. -/
theorem increasable_of_flatspace_union_exposures (h : Hive n ℝ)
    (T : Finset (UnitTriangle n)) (S : Finset (Vertex n))
    (hNonempty : S.Nonempty)
    (hSupport : ∀ p ∈ S, IsInterior p ∧ ∀ t, p ∈ triangleVertices t → t ∈ T)
    (hUnion : ∀ r : RhombusIndex n, rhombusSlack r h.val = 0 →
      ((rhombusTriangles r).1 ∈ T ↔ (rhombusTriangles r).2 ∈ T))
    (hExposure : ∀ t ∈ T, ∃ (H : HexagonalRegion) (E : HexagonalRegion.SideExposure),
      H.ExposureSpec E (gridPointIn S) ∧
      ∀ u, SameFlatspace h.val t u → ∀ p ∈ triangleVertices u, H.Closed (coordJ p) (coordI p)) :
    Increasable h S := by
  classical
  apply (increasable_iff_tight_rhombi h S).mpr
  refine ⟨hNonempty, fun p hp ↦ (hSupport p hp).1, ?_⟩
  intro r hr
  by_cases hLeft : (rhombusTriangles r).1 ∈ T
  · obtain ⟨H, E, hE, hH⟩ := hExposure _ hLeft
    have hSame : SameFlatspace h.val (rhombusTriangles r).1 (rhombusTriangles r).2 :=
      Relation.ReflTransGen.single ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩
    exact vertexIndicator_slack_nonneg_of_exposure S r H E hE
      (hH _ Relation.ReflTransGen.refl) (hH _ hSame)
  · have hRight : (rhombusTriangles r).2 ∉ T := fun ht ↦ hLeft ((hUnion r hr).mpr ht)
    have hz {t : UnitTriangle n} (ht : t ∉ T) {p : Vertex n} (hp : p ∈ triangleVertices t) :
        vertexIndicator S p = 0 := by
      rw [vertexIndicator, ite_eq_right]
      exact fun hS ↦ ht ((hSupport p hS).2 t hp)
    rw [rhombusSlack_eq_cornerLabels, hz hLeft (sharedFirst_mem_triangle r),
      hz hLeft (sharedLast_mem_triangle r), hz hLeft (oppositeFirst_mem_triangle r),
      hz hRight (oppositeLast_mem_triangle r)]
    simp

end QtSelection.LR.Hive.Saturation
