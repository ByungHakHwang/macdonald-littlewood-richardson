import QtSelection.LR.Hive.Fulton.Hexagon

/-!
# A rigid hive has a flat radial rhombus at each interior vertex

If all six radial rhombi have positive slack, lowering the central
label preserves each tight rhombus and leaves the boundary fixed.
-/

namespace QtSelection.LR.Hive.Measure

open Cone Saturation Fulton

variable {n : ℕ}

theorem exists_flat_rhombus_at_interior_of_subsingleton_fibre {h : Hive n ℝ}
    (hu : Subsingleton (Fibre (boundary h))) (p : Vertex n) (hp : IsInterior p) :
    ∃ r : RhombusIndex n,
      ((rhombusSharedVertices r).1 = p ∨ (rhombusSharedVertices r).2 = p) ∧ rhombusSlack r h.val = 0 := by
  classical
  by_contra! hNo
  let S : Finset (Vertex n) := {p}
  let v : Vertex n → ℝ := -vertexIndicator S
  have hInt : ∀ q ∈ S, IsInterior q := by simpa only [S,Finset.mem_singleton,forall_eq] using hp
  have hOrigin : v (Vertex.origin n) = 0 := by
    change -vertexIndicator S (Vertex.left n 0) = 0
    rw [vertexIndicator_left S hInt,neg_zero]
  have hBoundary : boundaryLinearMap n v = 0 := by
    rw [show v = -vertexIndicator S from rfl,map_neg,boundaryLinearMap_vertexIndicator S hInt,neg_zero]
  have hNonnegative (q : Vertex n) : 0 ≤ vertexIndicator S q := by
    unfold vertexIndicator
    split <;> norm_num
  have hTight (r : RhombusIndex n) (hr : rhombusSlack r h.val = 0) :
      0 ≤ rhombusSlack r v := by
    have hShared₁ : (rhombusSharedVertices r).1 ≠ p := fun he ↦ hNo r (Or.inl he) hr
    have hShared₂ : (rhombusSharedVertices r).2 ≠ p := fun he ↦ hNo r (Or.inr he) hr
    have hZero (q : Vertex n) (hq : q ≠ p) : vertexIndicator S q = 0 := by
      simp [vertexIndicator,S,hq]
    rw [show v = -vertexIndicator S from rfl,map_neg,rhombusSlack_eq_cornerLabels,
      hZero _ hShared₁,hZero _ hShared₂,zero_add,zero_sub,neg_neg]
    exact add_nonneg (hNonnegative _) (hNonnegative _)
  obtain ⟨ε,hε,g,hg⟩ := (exists_positiveStep_iff h v hOrigin hBoundary).mpr hTight
  have hEq := congrArg (fun g : Fibre (boundary h) ↦ g.val.val p) (hu.elim g ⟨h,rfl⟩)
  have hAt := congrFun hg p
  simp only [v,S,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
    vertexIndicator,Finset.mem_singleton_self,ite_true,mul_neg,mul_one] at hAt
  change g.val.val p = h.val p at hEq
  linarith

private theorem unitHexagon_center_interior (H : UnitHexagon n) : IsInterior H.center := by
  have hJ := H.j_lt_i
  have hN := H.i_add_two_le
  refine ⟨fun h ↦ ?_,?_,fun h ↦ ?_⟩
  · have hz : H.j + 1 = 0 := congrArg Fin.val h
    omega
  · change H.j+1 < H.i+1
    omega
  · have he : H.i + 1 = n := congrArg Fin.val h
    omega

/-- Every short edge containing the hexagon center is one of the six
radial edges of the hexagon. -/
theorem exists_radial_eq_of_shared_center (H : UnitHexagon n) (r : RhombusIndex n)
    (hr : (rhombusSharedVertices r).1 = H.center ∨ (rhombusSharedVertices r).2 = H.center) :
    ∃ k : Fin 6, r = H.radial k := by
  rcases r with ⟨⟨j,i⟩,h⟩ | (⟨⟨j,i⟩,h⟩ | ⟨⟨⟨j,i⟩,h⟩,hi⟩)
  · rcases hr with he | he
    · have hJ : j.val = H.j+1 := congrArg (fun x : Vertex n ↦ x.val.1.val) he
      have hI : i.val = H.i+1 := congrArg (fun x : Vertex n ↦ x.val.2.val) he
      exact ⟨1,congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext hJ) (Fin.ext hI)))⟩
    · have hJ : j.val+1 = H.j+1 := congrArg (fun x : Vertex n ↦ x.val.1.val) he
      have hI : i.val+1 = H.i+1 := congrArg (fun x : Vertex n ↦ x.val.2.val) he
      exact ⟨4,congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext (Nat.add_right_cancel hJ))
        (Fin.ext (Nat.add_right_cancel hI))))⟩
  · rcases hr with he | he
    · have hJ : j.val+1 = H.j+1 := congrArg (fun x : Vertex n ↦ x.val.1.val) he
      have hI : i.val = H.i+1 := congrArg (fun x : Vertex n ↦ x.val.2.val) he
      exact ⟨2,congrArg (fun x : UpperWindow n ↦ (Sum.inr (Sum.inl x) : RhombusIndex n))
        (Subtype.ext (Prod.ext (Fin.ext (Nat.add_right_cancel hJ)) (Fin.ext hI)))⟩
    · have hJ : j.val+1 = H.j+1 := congrArg (fun x : Vertex n ↦ x.val.1.val) he
      have hI : i.val+1 = H.i+1 := congrArg (fun x : Vertex n ↦ x.val.2.val) he
      exact ⟨5,congrArg (fun x : UpperWindow n ↦ (Sum.inr (Sum.inl x) : RhombusIndex n))
        (Subtype.ext (Prod.ext (Fin.ext (Nat.add_right_cancel hJ))
        (Fin.ext (Nat.add_right_cancel hI))))⟩
  · rcases hr with he | he
    · have hJ : j.val = H.j+1 := congrArg (fun x : Vertex n ↦ x.val.1.val) he
      have hI : i.val+1 = H.i+1 := congrArg (fun x : Vertex n ↦ x.val.2.val) he
      exact ⟨0,congrArg (fun x : AcrossWindow n ↦ (Sum.inr (Sum.inr x) : RhombusIndex n)) (Subtype.ext (Subtype.ext
        (Prod.ext (Fin.ext hJ) (Fin.ext (Nat.add_right_cancel hI)))))⟩
    · have hJ : j.val+1 = H.j+1 := congrArg (fun x : Vertex n ↦ x.val.1.val) he
      have hI : i.val+1 = H.i+1 := congrArg (fun x : Vertex n ↦ x.val.2.val) he
      exact ⟨3,congrArg (fun x : AcrossWindow n ↦ (Sum.inr (Sum.inr x) : RhombusIndex n)) (Subtype.ext (Subtype.ext
        (Prod.ext (Fin.ext (Nat.add_right_cancel hJ)) (Fin.ext (Nat.add_right_cancel hI)))))⟩

/-- A rigid hive cannot give positive density to all six radial edges
meeting at one interior node. -/
theorem exists_zero_radialSlack_of_subsingleton_fibre {h : Hive n ℝ}
    (hu : Subsingleton (Fibre (boundary h))) (H : UnitHexagon n) :
    ∃ k : Fin 6, rhombusSlack (H.radial k) h.val = 0 := by
  obtain ⟨r,hr,hSlack⟩ := exists_flat_rhombus_at_interior_of_subsingleton_fibre hu H.center
    (unitHexagon_center_interior H)
  obtain ⟨k,rfl⟩ := exists_radial_eq_of_shared_center H r hr
  exact ⟨k,hSlack⟩

end QtSelection.LR.Hive.Measure
