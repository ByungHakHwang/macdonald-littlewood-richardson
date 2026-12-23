import QtSelection.LR.Hive.Fulton.DetourStar

/-!
# Unit triangles incident to a lattice vertex

A boundary vertex meets at most three unit triangles. At an interior
vertex, every incident triangle is one of the six sectors of its unit
hexagon.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

private inductive TriangleCorner
  | upStart | upMiddle | upEnd | downStart | downMiddle | downEnd

private def TriangleCorner.matches (p : Vertex n) (r : TriangleCorner) (t : UnitTriangle n) : Prop :=
  let j := p.val.1.val
  let i := p.val.2.val
  match r, t with
  | .upStart, .inl a => j = a.val.1.val ∧ i = a.val.2.val
  | .upMiddle, .inl a => j = a.val.1.val ∧ i = a.val.2.val + 1
  | .upEnd, .inl a => j = a.val.1.val + 1 ∧ i = a.val.2.val + 1
  | .downStart, .inr a => j = a.val.1.val ∧ i = a.val.2.val
  | .downMiddle, .inr a => j = a.val.1.val + 1 ∧ i = a.val.2.val
  | .downEnd, .inr a => j = a.val.1.val + 1 ∧ i = a.val.2.val + 1
  | _, _ => False

private theorem exists_triangleCorner {p : Vertex n} {t : UnitTriangle n}
    (hp : p ∈ triangleVertices t) : ∃ r : TriangleCorner, r.matches p t := by
  rcases t with ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩ <;>
    simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton] at hp <;>
    rcases hp with rfl | rfl | rfl
  · exact ⟨.upStart, rfl, rfl⟩
  · exact ⟨.upMiddle, rfl, rfl⟩
  · exact ⟨.upEnd, rfl, rfl⟩
  · exact ⟨.downStart, rfl, rfl⟩
  · exact ⟨.downMiddle, rfl, rfl⟩
  · exact ⟨.downEnd, rfl, rfl⟩

private theorem TriangleCorner.eq_triangle_of_matches {p : Vertex n} {r : TriangleCorner}
    {s t : UnitTriangle n} (hs : r.matches p s) (ht : r.matches p t) : s = t := by
  rcases s with ⟨⟨sj, si⟩, hsPart⟩ | ⟨⟨sj, si⟩, hsPart⟩ <;>
    rcases t with ⟨⟨tj, ti⟩, htPart⟩ | ⟨⟨tj, ti⟩, htPart⟩ <;>
    cases r <;> simp only [TriangleCorner.matches] at hs ht
  all_goals
    first | apply congrArg Sum.inl | apply congrArg Sum.inr
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · change sj.val = tj.val
      omega
    · change si.val = ti.val
      omega

private inductive OuterSide
  | left | top | diagonal

private def OuterSide.on (s : OuterSide) (p : Vertex n) : Prop :=
  match s with
  | .left => p.val.1.val = 0
  | .top => p.val.2.val = n
  | .diagonal => p.val.1.val = p.val.2.val

private def OuterSide.cornerAllowed : OuterSide → TriangleCorner → Prop
  | .left, .upStart | .left, .upMiddle | .left, .downStart => True
  | .top, .upMiddle | .top, .upEnd | .top, .downEnd => True
  | .diagonal, .upStart | .diagonal, .upEnd | .diagonal, .downMiddle => True
  | _, _ => False

private def OuterSide.cornerCode : OuterSide → TriangleCorner → Fin 3
  | .left, .upMiddle | .top, .upEnd | .diagonal, .upEnd => 1
  | .left, .downStart | .top, .downEnd | .diagonal, .downMiddle => 2
  | _, _ => 0

private theorem OuterSide.cornerAllowed_of_matches {s : OuterSide} {p : Vertex n}
    {r : TriangleCorner} {t : UnitTriangle n} (hp : s.on p) (hr : r.matches p t) :
    s.cornerAllowed r := by
  rcases t with ⟨⟨j,i⟩, hji⟩ | ⟨⟨j,i⟩,hji⟩
  · have hj : j.val ≤ i.val := hji
    have hi := i.isLt
    cases r <;> cases s <;>
      simp only [TriangleCorner.matches, OuterSide.on, OuterSide.cornerAllowed] at hp hr ⊢ <;>
      omega
  · have hj : j.val < i.val := hji
    have hi := i.isLt
    cases r <;> cases s <;>
      simp only [TriangleCorner.matches, OuterSide.on, OuterSide.cornerAllowed] at hp hr ⊢ <;>
      omega

private theorem OuterSide.cornerCode_inj {s : OuterSide} {r r' : TriangleCorner}
    (hr : s.cornerAllowed r) (hr' : s.cornerAllowed r') (he : s.cornerCode r = s.cornerCode r') :
    r = r' := by
  cases s <;> cases r <;> cases r' <;>
    simp_all [OuterSide.cornerAllowed, OuterSide.cornerCode]

private theorem exists_outerSide_of_not_isInterior {p : Vertex n} (hp : ¬ IsInterior p) :
    ∃ s : OuterSide, s.on p := by
  by_cases hJ : p.val.1 = 0
  · exact ⟨.left, congrArg Fin.val hJ⟩
  by_cases hI : p.val.2 = Fin.last n
  · exact ⟨.top, congrArg Fin.val hI⟩
  have hEq : p.val.1.val = p.val.2.val := by
    have hLe : p.val.1.val ≤ p.val.2.val := p.property
    have hNot : ¬ p.val.1.val < p.val.2.val := fun h ↦ hp ⟨hJ, h, hI⟩
    omega
  exact ⟨.diagonal, hEq⟩

/-- Four distinct incident unit triangles force the common vertex to be interior. -/
theorem interior_of_four_incident_triangles {p : Vertex n} (triangles : Fin 4 → UnitTriangle n)
    (hInj : Function.Injective triangles) (hMem : ∀ k, p ∈ triangleVertices (triangles k)) :
    IsInterior p := by
  by_contra hp
  obtain ⟨s, hs⟩ := exists_outerSide_of_not_isInterior hp
  choose r hr using fun k ↦ exists_triangleCorner (hMem k)
  have hCode : Function.Injective (fun k : Fin 4 ↦ s.cornerCode (r k)) := by
    intro k l he
    apply hInj
    have hCorner := OuterSide.cornerCode_inj (s.cornerAllowed_of_matches hs (hr k))
      (s.cornerAllowed_of_matches hs (hr l)) he
    exact TriangleCorner.eq_triangle_of_matches (hr k) (hCorner ▸ hr l)
  have hc := Fintype.card_le_of_injective _ hCode
  simp at hc

namespace UnitHexagon

end UnitHexagon


/-- The lattice vertices shared by the two triangles are precisely the
endpoints of the short diagonal. -/
theorem mem_both_rhombus_triangleVertices_iff (r : RhombusIndex n) (p : Vertex n) :
    (p ∈ triangleVertices (rhombusTriangles r).1 ∧
      p ∈ triangleVertices (rhombusTriangles r).2) ↔
    p = (rhombusSharedVertices r).1 ∨ p = (rhombusSharedVertices r).2 := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)) <;>
    simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton, rhombusSharedVertices,
      rhombusTriangles, id_eq]
  · constructor
    · rintro ⟨h | h | h, h'⟩
      · exact Or.inl h
      · rcases h' with h' | h' | h' <;> subst p
        all_goals
          first | exact False.elim (by
            have hCoord := congrArg (fun q : Vertex n ↦ q.val.1.val) h'
            change j.val = j.val + 1 at hCoord
            omega) | exact False.elim (by
            have hCoord := congrArg (fun q : Vertex n ↦ q.val.2.val) h'
            change i.val + 1 = i.val at hCoord
            omega)
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
  · constructor
    · rintro ⟨h | h | h, h'⟩
      · exact Or.inl h
      · exact Or.inr h
      · rcases h' with h' | h' | h' <;> subst p
        all_goals
          first | exact False.elim (by
            have hCoord := congrArg (fun q : Vertex n ↦ q.val.2.val) h'
            change i.val + 1 = i.val at hCoord
            omega) | exact False.elim (by
            have hCoord := congrArg (fun q : Vertex n ↦ q.val.1.val) h'
            change j.val + 2 = j.val + 1 at hCoord
            omega)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · constructor
    · rintro ⟨h | h | h, h'⟩
      · rcases h' with h' | h' | h' <;> subst p
        all_goals
          first | exact False.elim (by
            have hCoord := congrArg (fun q : Vertex n ↦ q.val.1.val) h'
            change j.val = j.val + 1 at hCoord
            omega) | exact False.elim (by
            have hCoord := congrArg (fun q : Vertex n ↦ q.val.2.val) h'
            change i.val = i.val + 1 at hCoord
            omega)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩


/-- The two lattice vertices at the ends of an actual grid edge. -/
def _root_.QtSelection.LR.Hive.Saturation.GridEdge.vertices : GridEdge n → Finset (Vertex n)
  | .vertical ⟨⟨j, i⟩, h⟩ => by
    have hji : j.val ≤ i.val := h
    exact {Vertex.chart n j i hji (by omega), Vertex.chart n j (i + 1) (by omega) (by omega)}
  | .horizontal ⟨⟨j, i⟩, h⟩ => by
    have hji : j.val ≤ i.val := h
    exact {Vertex.chart n j (i + 1) (by omega) (by omega),
      Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)}
  | .diagonal ⟨⟨j, i⟩, h⟩ => by
    have hji : j.val ≤ i.val := h
    exact {Vertex.chart n j i hji (by omega), Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)}

/-- The grid-edge chart and rhombus chart agree on the two shared vertices. -/
theorem vertices_ofRhombus (r : RhombusIndex n) :
    (GridEdge.ofRhombus r).vertices = {(rhombusSharedVertices r).1, (rhombusSharedVertices r).2} := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)) <;> rfl

end QtSelection.LR.Hive.Fulton
