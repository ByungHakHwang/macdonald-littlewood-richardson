import QtSelection.LR.Hive.Saturation.Flatspace.BorderSides
import QtSelection.LR.Hive.Saturation.Flatspace.ContactPatches
import QtSelection.LR.Hive.Saturation.Flatspace.ExposureBarycentric
import QtSelection.LR.Hive.Saturation.Flatspace.SideCoordinates
import QtSelection.LR.Hive.Saturation.Flatspace.SideInterior

/-!
# Neighbors across long sides

A side of length at least two lies away from the regular hive border at its
midpoint. Its neighboring affine patch shares the full side, which is the
opposite side of that patch, with the same length and reversed endpoints.
-/

namespace QtSelection.LR.Hive.Saturation

namespace HexagonalRegion

/-- The normal coordinate on real points, extending `normalValue`. -/
def realNormalValue (k : Fin 6) (p : ℝ × ℝ) : ℝ :=
  ((sideNormal k).1 : ℝ) * p.1 + ((sideNormal k).2 : ℝ) * p.2

private theorem real_sideNormal_nonzero (k : Fin 6) :
    ((sideNormal k).1 : ℝ) ≠ 0 ∨ ((sideNormal k).2 : ℝ) ≠ 0 := by
  rcases sideNormal_nonzero k with h | h
  · left
    exact_mod_cast h
  · right
    exact_mod_cast h

@[simp] theorem realNormalValue_intPoint (k : Fin 6) (p : ℤ × ℤ) :
    realNormalValue k (intPoint p) = (normalValue k p : ℝ) := by
  simp [realNormalValue, intPoint, normalValue]

theorem realNormalValue_le_supportValue (H : HexagonalRegion) (k : Fin 6) {p : ℝ × ℝ}
    (hp : H.realClosed p) : realNormalValue k p ≤ (H.supportValue k : ℝ) := by
  fin_cases k <;> simp [realNormalValue, realClosed, sideNormal, supportValue] at * <;> linarith

end HexagonalRegion

namespace AffinePatch

open HexagonalRegion

variable {n : ℕ} {f : Vertex n → ℝ}

/-- The adjacent patch has the opposite side with the same endpoints. -/
structure OppositeSide (hf : RhombusConcave f) (a : AffinePatch f) (k : Fin 6)
    (b : AffinePatch f) : Prop where
  distinct : a ≠ b
  first_eq : (b.polygon hf).corners (k + 3) = (a.polygon hf).corners (k + 1)
  last_eq : (b.polygon hf).corners (k + 3 + 1) = (a.polygon hf).corners k
  length_eq : (b.polygon hf).sideLengths (k + 3) = (a.polygon hf).sideLengths k

theorem OppositeSide.symm {hf : RhombusConcave f} {a b : AffinePatch f} {k : Fin 6}
    (h : OppositeSide hf a k b) : OppositeSide hf b (k + 3) a := by
  have hop : ∀ k : Fin 6, k + 3 + 3 = k := by decide
  constructor
  · exact h.distinct.symm
  · rw [hop]
    exact h.last_eq.symm
  · rw [hop]
    exact h.first_eq.symm
  · rw [hop]
    exact h.length_eq.symm

private theorem endpoints_mem_contactRegion (hf : RhombusConcave f) (a : AffinePatch f) (k : Fin 6) :
    intPoint ((a.polygon hf).corners k) ∈ contactRegion f a.val ∧
    intPoint ((a.polygon hf).corners (k + 1)) ∈ contactRegion f a.val :=
  ⟨(a.mem_contactRegion_iff hf _).mpr (realClosed_intPoint_corners (a.polygon_tight hf) k),
    (a.mem_contactRegion_iff hf _).mpr (realClosed_intPoint_corners (a.polygon_tight hf) (k + 1))⟩

/-- Across a long side of a hive with regular border there is an adjacent
patch with the matching opposite side. -/
theorem exists_oppositeSide_of_two_le (h : Hive n ℝ) (hReg : RegularBoundary (boundary h))
    (a : AffinePatch h.val) (k : Fin 6) (hLong : 2 ≤ (a.polygon h.rhombusConcave).sideLengths k) :
    ∃ b, OppositeSide h.rhombusConcave a k b := by
  let hf := h.rhombusConcave
  let H := a.polygon hf
  let p := intPoint (H.corners k)
  let q := intPoint (H.corners (k + 1))
  let c : ℝ := (sideNormal k).1
  let d : ℝ := (sideNormal k).2
  let z : ℝ := H.supportValue k
  have hNZ : c ≠ 0 ∨ d ≠ 0 := real_sideNormal_nonzero k
  have hpq : p ≠ q := intPoint_corners_ne_next_of_sideLength_pos (k := k) (a.polygon_tight hf) (by omega)
  have hpLevel : c * p.1 + d * p.2 = z := by
    change realNormalValue k (intPoint (H.corners k)) = (H.supportValue k : ℝ)
    rw [realNormalValue_intPoint, H.normalValue_corner]
  have hqLevel : c * q.1 + d * q.2 = z := by
    change realNormalValue k (intPoint (H.corners (k + 1))) = (H.supportValue k : ℝ)
    rw [realNormalValue_intPoint, H.normalValue_nextCorner]
  have hSupp (x : ℝ × ℝ) (hx : x ∈ contactRegion h.val a.val) : c * x.1 + d * x.2 ≤ z :=
    H.realNormalValue_le_supportValue k ((a.mem_contactRegion_iff hf x).mp hx)
  have hpA : p ∈ contactRegion h.val (triangleAffine h.val a.representative) := by
    rw [a.triangleAffine_representative]
    exact (endpoints_mem_contactRegion hf a k).1
  have hqA : q ∈ contactRegion h.val (triangleAffine h.val a.representative) := by
    rw [a.triangleAffine_representative]
    exact (endpoints_mem_contactRegion hf a k).2
  have hInt := long_side_midpoint_inside h hReg H a.val (a.polygon_inside hf)
    (a.polygon_tight hf) (fun y hy ↦ (a.polygon_closed_iff hf y).mp hy) k hLong
  have hMid : 0 < p.1 + q.1 ∧ p.1 + q.1 < p.2 + q.2 ∧ p.2 + q.2 < 2 * (n : ℝ) := by
    dsimp only [p, q, intPoint]
    exact_mod_cast hInt
  obtain ⟨u, hau, hpu, hqu⟩ := exists_contactRegion_neighbor_of_side hpA hqA hNZ hpLevel hqLevel
    (fun x hx ↦ hSupp x (by simpa only [a.triangleAffine_representative] using hx)) hMid
  let b : AffinePatch h.val := ofTriangle u
  let K := b.polygon hf
  have hab : a ≠ b := fun he ↦ hau (by rw [a.triangleAffine_representative, he]; rfl)
  obtain ⟨hFull, hSS⟩ := contactRegions_share_full_side hau hpq ⟨hpA, hpu⟩ ⟨hqA, hqu⟩
    hNZ hpLevel hqLevel
  have hOpp (x : ℝ × ℝ) (hx : x ∈ contactRegion h.val b.val) : z ≤ c * x.1 + d * x.2 := by
    rcases hSS with hSide | hWrong
    · exact hSide.2 hx
    · obtain ⟨hj, hi, hd⟩ := a.polygon_widths_pos hf
      obtain ⟨y, hy, hLt⟩ := H.exists_normalValue_lt (a.polygon_tight hf) hj hi hd k
      have hyR := (a.mem_contactRegion_iff hf (intPoint y)).mpr ((H.realClosed_intPoint _ _).mpr hy)
      have hyA : intPoint y ∈ contactRegion h.val (triangleAffine h.val a.representative) := by
        simpa only [a.triangleAffine_representative] using hyR
      have hLe := hWrong.1 hyA
      change (H.supportValue k : ℝ) ≤ realNormalValue k (intPoint y) at hLe
      rw [realNormalValue_intPoint] at hLe
      exact (hLt.not_ge (by exact_mod_cast hLe)).elim
  have hKGe (y : ℤ × ℤ) (hy : K.Closed y.1 y.2) : H.supportValue k ≤ normalValue k y := by
    have hyC := (b.mem_contactRegion_iff hf (intPoint y)).mpr ((K.realClosed_intPoint _ _).mpr hy)
    have hLe := hOpp (intPoint y) hyC
    change (H.supportValue k : ℝ) ≤ realNormalValue k (intPoint y) at hLe
    rw [realNormalValue_intPoint] at hLe
    exact_mod_cast hLe
  have hNorm : K.supportValue (k + 3) = -H.supportValue k := by
    have hLe := hKGe (K.corners (k + 3)) (K.corners_closed (b.polygon_tight hf) _)
    have hEq := K.normalValue_corner (k + 3)
    rw [normalValue_opposite] at hEq
    have hpK : K.Closed (H.corners k).1 (H.corners k).2 :=
      (K.realClosed_intPoint _ _).mp ((b.mem_contactRegion_iff hf p).mp hpu)
    have hGe := K.normalValue_le_supportValue (k + 3) hpK
    rw [normalValue_opposite, H.normalValue_corner] at hGe
    omega
  have hFull' : contactRegion h.val a.val ∩ {x | c * x.1 + d * x.2 = z} =
      contactRegion h.val b.val ∩ {x | c * x.1 + d * x.2 = z} := by
    change _ = contactRegion h.val (triangleAffine h.val u) ∩ {x | c * x.1 + d * x.2 = z}
    simpa only [a.triangleAffine_representative] using hFull
  have hSlice (y : ℤ × ℤ) (hy : normalValue k y = H.supportValue k) :
      H.Closed y.1 y.2 ↔ K.Closed y.1 y.2 := by
    rw [← H.realClosed_intPoint, ← K.realClosed_intPoint,
      ← a.mem_contactRegion_iff hf, ← b.mem_contactRegion_iff hf]
    have hyR : c * (intPoint y).1 + d * (intPoint y).2 = z := by
      change realNormalValue k (intPoint y) = (H.supportValue k : ℝ)
      rw [realNormalValue_intPoint, hy]
    have hE := Set.ext_iff.mp hFull' (intPoint y)
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, hyR, and_true] using hE
  obtain ⟨hFirst, hLast, hLength⟩ :=
    H.opposite_corners_eq K (a.polygon_tight hf) (b.polygon_tight hf) k hNorm hSlice
  exact ⟨b, hab, hFirst, hLast, hLength⟩

/-- Only the two paired patches are active strictly between the endpoints
of their shared side. -/
theorem active_eq_or_eq_of_oppositeSide {hf : RhombusConcave f} {a b v : AffinePatch f}
    {k : Fin 6} (hSide : OppositeSide hf a k b)
    (hPos : 0 < (a.polygon hf).sideLengths k) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1)
    (hActive : r • intPoint ((a.polygon hf).corners k) + s • intPoint ((a.polygon hf).corners (k + 1))
      ∈ contactRegion f v.val) : v = a ∨ v = b := by
  let H := a.polygon hf
  let p := intPoint (H.corners k)
  let q := intPoint (H.corners (k + 1))
  let c : ℝ := (sideNormal k).1
  let d : ℝ := (sideNormal k).2
  let z : ℝ := H.supportValue k
  have hNZ : c ≠ 0 ∨ d ≠ 0 := real_sideNormal_nonzero k
  have hpq : p ≠ q := intPoint_corners_ne_next_of_sideLength_pos (k := k) (a.polygon_tight hf) hPos
  have hpLevel : c * p.1 + d * p.2 = z := by
    change realNormalValue k (intPoint (H.corners k)) = (H.supportValue k : ℝ)
    rw [realNormalValue_intPoint, H.normalValue_corner]
  have hqLevel : c * q.1 + d * q.2 = z := by
    change realNormalValue k (intPoint (H.corners (k + 1))) = (H.supportValue k : ℝ)
    rw [realNormalValue_intPoint, H.normalValue_nextCorner]
  have ha := endpoints_mem_contactRegion hf a k
  have hb := endpoints_mem_contactRegion hf b (k + 3)
  rw [hSide.first_eq, hSide.last_eq] at hb
  have hB := convex_contactRegion f b.val hb.2 hb.1 hr.le hs.le hrs
  have hEq := triangleAffine_eq_or_eq_of_active_on_shared_side hf
    (t := a.representative) (u := b.representative) (v := v.representative)
    (by simpa only [a.triangleAffine_representative, b.triangleAffine_representative] using
      fun hv ↦ hSide.distinct (Subtype.ext hv))
    hpq
    (by simpa only [a.triangleAffine_representative] using ha.1)
    (by simpa only [a.triangleAffine_representative] using ha.2)
    hNZ hpLevel hqLevel hr hs hrs
    (by simpa only [b.triangleAffine_representative] using hB)
    (by simpa only [v.triangleAffine_representative] using hActive)
  rw [a.triangleAffine_representative, b.triangleAffine_representative, v.triangleAffine_representative] at hEq
  exact hEq.imp Subtype.ext Subtype.ext

/-- The opposite patch is unique on any positive-length side. -/
theorem oppositeSide_unique {hf : RhombusConcave f} {a b v : AffinePatch f} {k : Fin 6}
    (hb : OppositeSide hf a k b) (hv : OppositeSide hf a k v)
    (hPos : 0 < (a.polygon hf).sideLengths k) : v = b := by
  have hMem := endpoints_mem_contactRegion hf v (k + 3)
  rw [hv.first_eq, hv.last_eq] at hMem
  have hActive : (1 / 2 : ℝ) • intPoint ((a.polygon hf).corners k) +
      (1 / 2 : ℝ) • intPoint ((a.polygon hf).corners (k + 1)) ∈ contactRegion f v.val :=
    convex_contactRegion f v.val hMem.2 hMem.1 (by norm_num) (by norm_num) (by norm_num)
  exact (active_eq_or_eq_of_oppositeSide hb hPos (by norm_num) (by norm_num) (by norm_num)
    hActive).resolve_left hv.distinct.symm

end AffinePatch

end QtSelection.LR.Hive.Saturation
