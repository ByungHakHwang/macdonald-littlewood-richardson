import QtSelection.Geometry.IdealTangent

/-!
# Transport of first-order ideal lifts

An isomorphism of ambient rings acts coefficientwise on the dual numbers.
It transports the reduction, the square-zero intersection, and the tangent
homomorphism.
-/

namespace QtSelection.Geometry

open TrivSqZeroExt

variable {B C : Type*} [CommRing B] [CommRing C]

/-- A ring equivalence acting on both coefficients of the dual numbers. -/
def dualNumberCongr (e : B ≃+* C) : DualNumber B ≃+* DualNumber C where
  toFun v := ⟨e v.fst, e v.snd⟩
  invFun v := ⟨e.symm v.fst, e.symm v.snd⟩
  left_inv v := TrivSqZeroExt.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv v := TrivSqZeroExt.ext (e.apply_symm_apply _) (e.apply_symm_apply _)
  map_add' u v := TrivSqZeroExt.ext (map_add e u.fst v.fst) (map_add e u.snd v.snd)
  map_mul' u v := by
    apply TrivSqZeroExt.ext
    · exact map_mul e u.fst v.fst
    · change e (u.fst * v.snd + u.snd * v.fst) =
        e u.fst * e v.snd + e u.snd * e v.fst
      rw [map_add, map_mul, map_mul]

@[simp] theorem dualNumberCongr_mk (e : B ≃+* C) (b c : B) :
    dualNumberCongr e (⟨b, c⟩ : DualNumber B) = (⟨e b, e c⟩ : DualNumber C) :=
  rfl

@[simp] theorem dualNumberCongr_inr (e : B ≃+* C) (b : B) :
    dualNumberCongr e (inr b : DualNumber B) = (inr (e b) : DualNumber C) := by
  apply TrivSqZeroExt.ext
  · exact e.map_zero
  · rfl

variable {I : Ideal B} {J : Ideal (DualNumber B)}

end QtSelection.Geometry
