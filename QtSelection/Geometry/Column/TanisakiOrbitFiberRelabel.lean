import QtSelection.Geometry.Column.TanisakiOrbitFamilyRelabel

/-!
# Relabelling on fibres of the scaled orbit family

Relabelling fixes the parameter algebra, so it descends through every
principal fibre quotient. The formula on the quotient is the original
permutation of the labelled coordinates.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram) {H : ℕ} (z : Fin H → K)

local notation "Labels" => OrderedLabel μ.card
local notation "A" => tanisakiOrbitFamily K μ z
local notation "I" => tanisakiOrbitSpecialFiberIdeal K μ z

local instance : IsScalarTower K (Polynomial K) A :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Relabelling descends to a quotient by a scalar from the parameter ring. -/
def tanisakiOrbitFiberRelabel (σ : Equiv.Perm Labels) (J : Ideal A) (p : Polynomial K)
    (hJ : J = Ideal.span {algebraMap (Polynomial K) A p}) :
    A ⧸ J →ₐ[K] A ⧸ J :=
  let g := tanisakiOrbitFamilyRelabel K μ z σ
  Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ K J).comp (g.restrictScalars K))
    (fun a ha ↦ by
      have hle : J ≤ J.comap g.toRingHom := by
        rw [hJ]
        apply Ideal.span_le.mpr
        intro b hb
        rw [Set.mem_singleton_iff] at hb
        subst b
        change g (algebraMap (Polynomial K) A p) ∈ Ideal.span ({algebraMap (Polynomial K) A p} : Set A)
        rw [g.commutes]
        exact Ideal.mem_span_singleton_self _
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))

@[simp]
theorem tanisakiOrbitFiberRelabel_mk (σ : Equiv.Perm Labels) (J : Ideal A) (p : Polynomial K)
    (hJ : J = Ideal.span {algebraMap (Polynomial K) A p}) (a : A) :
    tanisakiOrbitFiberRelabel K μ z σ J p hJ (Ideal.Quotient.mk J a) =
      Ideal.Quotient.mk J (tanisakiOrbitFamilyRelabel K μ z σ a) :=
  rfl

/-- Relabelling on the coalesced orbit fibre at zero. -/
abbrev tanisakiOrbitSpecialFiberRelabel (σ : Equiv.Perm Labels) :
    tanisakiOrbitSpecialFiber K μ z →ₐ[K] tanisakiOrbitSpecialFiber K μ z :=
  tanisakiOrbitFiberRelabel K μ z σ I Polynomial.X rfl

end QtSelection.Geometry.Column
