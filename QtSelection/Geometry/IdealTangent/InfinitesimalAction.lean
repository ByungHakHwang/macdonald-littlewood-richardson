import QtSelection.Geometry.IdealTangent.Transport
import QtSelection.Geometry.StableRadical

/-!
# Infinitesimal automorphisms on first-order lifts

The automorphism `1 + ε D` translates the tangent homomorphism by
the derivation restricted to the ideal and projected to the quotient.
-/

namespace QtSelection.Geometry

open TrivSqZeroExt

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- The map obtained by restricting a derivation to an ideal and reducing modulo it. -/
def derivationIdealHom (D : Derivation K B B) (I : Ideal B) : I →ₗ[B] B ⧸ I where
  toFun b := Ideal.Quotient.mk I (D b)
  map_add' b c := by
    change Ideal.Quotient.mk I (D ((b : B) + c)) =
      Ideal.Quotient.mk I (D b) + Ideal.Quotient.mk I (D c)
    rw [map_add, map_add]
  map_smul' a b := by
    change Ideal.Quotient.mk I (D (a * (b : B))) = a • Ideal.Quotient.mk I (D b)
    have hb : Ideal.Quotient.mk I (b : B) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr b.prop
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hb,
      zero_mul, add_zero]
    rfl

@[simp] theorem derivationIdealHom_apply (D : Derivation K B B) (I : Ideal B) (b : I) :
    derivationIdealHom D I b = Ideal.Quotient.mk I (D b) :=
  rfl

/-- Transport by `1 + ε D` is translation by the negative of the induced tangent map.
The sign comes from writing a lift as `b + ε*c` with `[c] = -φ b`. -/
theorem map_derivationAutomorphism_idealOfHom (D : Derivation K B B) (I : Ideal B)
    (φ : I →ₗ[B] B ⧸ I) :
    (idealOfHom I φ).map (derivationAutomorphism D).toRingHom =
      idealOfHom I (φ - derivationIdealHom D I) := by
  ext v
  cases v with
  | mk b c =>
    have hmap : (⟨b, c⟩ : DualNumber B) ∈ (idealOfHom I φ).map
        (derivationAutomorphism D).toRingHom ↔
        (⟨b, c - D b⟩ : DualNumber B) ∈ idealOfHom I φ :=
      (Ideal.symm_apply_mem_of_equiv_iff (f := (derivationAutomorphism D).toRingEquiv)).symm
    refine hmap.trans ?_
    refine (mem_idealOfHom_iff φ (⟨b, c - D b⟩ : DualNumber B)).trans ?_
    refine Iff.trans ?_
      (mem_idealOfHom_iff (φ - derivationIdealHom D I) (⟨b, c⟩ : DualNumber B)).symm
    apply exists_congr
    intro hb
    change Ideal.Quotient.mk I (c - D b) = -φ ⟨b, hb⟩ ↔
      Ideal.Quotient.mk I c = -(φ ⟨b, hb⟩ - Ideal.Quotient.mk I (D b))
    rw [map_sub, sub_eq_iff_eq_add, neg_sub, sub_eq_add_neg, add_comm]

end QtSelection.Geometry
