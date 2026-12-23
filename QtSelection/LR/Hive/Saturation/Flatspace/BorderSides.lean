import QtSelection.LR.Hive.Saturation.Flatspace.PolygonSides

/-!
# Long sides do not lie on a regular border

A side of length at least two can have its midpoint on the outer boundary
only if its affine region contains three consecutive boundary vertices.
Their distinct boundary slopes rule this out.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

namespace HiveSide

private def gridPoint (s : HiveSide) (n : ℕ) (z : ℤ) : ℤ × ℤ :=
  match s with
  | .left => (0, z)
  | .right => (z, n)
  | .diagonal => (z, z)

private theorem vertex_coords (s : HiveSide) (q : Fin (n + 1)) :
    (coordJ (s.vertex n q), coordI (s.vertex n q)) = s.gridPoint n q.val := by
  cases s <;> rfl

end HiveSide

private theorem no_affine_boundary_interval (h : Hive n ℝ) (hReg : RegularBoundary (boundary h))
    (H : HexagonalRegion) (a : AffineLabel) (hBox : H.InsideTriangle n)
    (hAgree : ∀ p, H.Closed (coordJ p) (coordI p) → a.atVertex p = h.val p)
    (s : HiveSide) {z w : ℤ} (hGap : z + 2 ≤ w)
    (hZ : H.Closed (s.gridPoint n z).1 (s.gridPoint n z).2)
    (hW : H.Closed (s.gridPoint n w).1 (s.gridPoint n w).2) : False := by
  have hNonneg : 0 ≤ z := by
    cases s <;> simp only [HiveSide.gridPoint, HexagonalRegion.InsideTriangle,
      HexagonalRegion.Closed] at hBox hZ <;> omega
  have hUpper : z + 2 ≤ (n : ℤ) := by
    cases s <;> simp only [HiveSide.gridPoint, HexagonalRegion.InsideTriangle,
      HexagonalRegion.Closed] at hBox hW <;> omega
  have hClosed (v : ℤ) (hLo : z ≤ v) (hHi : v ≤ z + 2) :
      H.Closed (s.gridPoint n v).1 (s.gridPoint n v).2 := by
    cases s <;> simp only [HiveSide.gridPoint, HexagonalRegion.Closed] at hZ hW ⊢ <;> omega
  have hz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hNonneg
  let i : Fin n := ⟨z.toNat, by omega⟩
  let j : Fin n := ⟨z.toNat + 1, by omega⟩
  have hAt (v : Fin (n + 1)) (hv : z ≤ (v.val : ℤ)) (hv' : (v.val : ℤ) ≤ z + 2) :
      a.atVertex (s.vertex n v) = h.val (s.vertex n v) := by
    apply hAgree
    have hCoords := s.vertex_coords v
    have hV := hClosed v.val hv hv'
    rw [← congrArg Prod.fst hCoords, ← congrArg Prod.snd hCoords] at hV
    exact hV
  exact not_three_consecutive_border_vertices_on_affine h hReg s a
    (i := i) (j := j) rfl
    (hAt i.castSucc (by change z ≤ (z.toNat : ℤ); omega) (by change (z.toNat : ℤ) ≤ _; omega))
    (hAt i.succ (by change z ≤ ((z.toNat + 1 : ℕ) : ℤ); omega)
      (by change ((z.toNat + 1 : ℕ) : ℤ) ≤ _; omega))
    (hAt j.succ (by change z ≤ ((z.toNat + 1 + 1 : ℕ) : ℤ); omega)
      (by change ((z.toNat + 1 + 1 : ℕ) : ℤ) ≤ _; omega))

private theorem long_side_endpoints_separate (H : HexagonalRegion) (hT : H.TightBounds)
    (k : Fin 6) (hLen : 2 ≤ H.sideLengths k) :
    let p := H.corners k
    let q := H.corners (k + 1)
    (p.1 = q.1 → p.2 + 2 ≤ q.2 ∨ q.2 + 2 ≤ p.2) ∧
    (p.2 = q.2 → p.1 + 2 ≤ q.1 ∨ q.1 + 2 ≤ p.1) ∧
    (p.2 - p.1 = q.2 - q.1 → p.1 + 2 ≤ q.1 ∨ q.1 + 2 ≤ p.1) := by
  have hLenI : 2 ≤ H.sideLengthInt k := by
    rw [← H.sideLengths_cast hT k]
    exact_mod_cast hLen
  dsimp
  fin_cases k <;>
    simp [HexagonalRegion.corners, HexagonalRegion.sideLengthInt, Fin.add_def] at hLenI ⊢ <;> omega

/-- The sum of endpoints of a long affine side gives twice a point in the
strict interior of the outer hive triangle. -/
theorem long_side_midpoint_inside (h : Hive n ℝ) (hReg : RegularBoundary (boundary h))
    (H : HexagonalRegion) (a : AffineLabel) (hBox : H.InsideTriangle n) (hT : H.TightBounds)
    (hAgree : ∀ p, H.Closed (coordJ p) (coordI p) → a.atVertex p = h.val p)
    (k : Fin 6) (hLen : 2 ≤ H.sideLengths k) :
    let p := H.corners k
    let q := H.corners (k + 1)
    0 < p.1 + q.1 ∧ p.1 + q.1 < p.2 + q.2 ∧ p.2 + q.2 < 2 * (n : ℤ) := by
  let p := H.corners k
  let q := H.corners (k + 1)
  have hp : H.Closed p.1 p.2 := H.corners_closed hT k
  have hq : H.Closed q.1 q.2 := H.corners_closed hT (k + 1)
  have hpJ : 0 ≤ p.1 := hBox.1.trans hp.1
  have hqJ : 0 ≤ q.1 := hBox.1.trans hq.1
  have hpI : p.2 ≤ (n : ℤ) := hp.2.2.2.1.trans hBox.2.1
  have hqI : q.2 ≤ (n : ℤ) := hq.2.2.2.1.trans hBox.2.1
  have hpD : p.1 ≤ p.2 := by have := hBox.2.2.trans hp.2.2.2.2.1; omega
  have hqD : q.1 ≤ q.2 := by have := hBox.2.2.trans hq.2.2.2.2.1; omega
  obtain ⟨hSepJ, hSepI, hSepD⟩ := long_side_endpoints_separate H hT k hLen
  change 0 < p.1 + q.1 ∧ p.1 + q.1 < p.2 + q.2 ∧ p.2 + q.2 < 2 * (n : ℤ)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    have hp₀ : p.1 = 0 := by omega
    have hq₀ : q.1 = 0 := by omega
    have hp' : H.Closed (HiveSide.left.gridPoint n p.2).1 (HiveSide.left.gridPoint n p.2).2 := by
      simpa only [HiveSide.gridPoint, hp₀] using hp
    have hq' : H.Closed (HiveSide.left.gridPoint n q.2).1 (HiveSide.left.gridPoint n q.2).2 := by
      simpa only [HiveSide.gridPoint, hq₀] using hq
    exact (hSepJ (hp₀.trans hq₀.symm)).elim
      (fun hg ↦ no_affine_boundary_interval h hReg H a hBox hAgree .left hg hp' hq')
      (fun hg ↦ no_affine_boundary_interval h hReg H a hBox hAgree .left hg hq' hp')
  · by_contra hn
    have hp₀ : p.2 = p.1 := by omega
    have hq₀ : q.2 = q.1 := by omega
    have hp' : H.Closed (HiveSide.diagonal.gridPoint n p.1).1 (HiveSide.diagonal.gridPoint n p.1).2 := by
      simpa only [HiveSide.gridPoint, hp₀] using hp
    have hq' : H.Closed (HiveSide.diagonal.gridPoint n q.1).1 (HiveSide.diagonal.gridPoint n q.1).2 := by
      simpa only [HiveSide.gridPoint, hq₀] using hq
    have hD₀ : p.2 - p.1 = q.2 - q.1 := by omega
    exact (hSepD hD₀).elim
      (fun hg ↦ no_affine_boundary_interval h hReg H a hBox hAgree .diagonal hg hp' hq')
      (fun hg ↦ no_affine_boundary_interval h hReg H a hBox hAgree .diagonal hg hq' hp')
  · by_contra hn
    have hp₀ : p.2 = (n : ℤ) := by omega
    have hq₀ : q.2 = (n : ℤ) := by omega
    have hp' : H.Closed (HiveSide.right.gridPoint n p.1).1 (HiveSide.right.gridPoint n p.1).2 := by
      simpa only [HiveSide.gridPoint, hp₀] using hp
    have hq' : H.Closed (HiveSide.right.gridPoint n q.1).1 (HiveSide.right.gridPoint n q.1).2 := by
      simpa only [HiveSide.gridPoint, hq₀] using hq
    exact (hSepI (hp₀.trans hq₀.symm)).elim
      (fun hg ↦ no_affine_boundary_interval h hReg H a hBox hAgree .right hg hp' hq')
      (fun hg ↦ no_affine_boundary_interval h hReg H a hBox hAgree .right hg hq' hp')

end QtSelection.LR.Hive.Saturation
