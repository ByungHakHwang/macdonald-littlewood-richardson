import QtSelection.Geometry.Punctual.OrderedMatchingSignEigenspace
import QtSelection.Geometry.Character.DerivedCharacterSpace

/-!
# The block label representation on the actual matching quotient
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Algebra.TensorProduct

set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m)

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "Q" => U ⧸ I

/-- The independent permutations of the two input label blocks. -/
abbrev OrderedMatchingPerm (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)

local notation "G" => OrderedMatchingPerm n m
local notation "relabel[" g "]" => orderedChartMatchingRelabel K D E R hn hm (Prod.fst g) (Prod.snd g)
local notation "qRelabel[" g "]" => orderedChartMatchingQuotientRelabel K D E L R hn hm g

private theorem fiberRelabelEquiv_one {r : ℕ} (F : FerrersIndex.{u} r)
    [Algebra (CoordinateRing K (ferrersWords F)) R] (hr : 0 < r) :
    orderedChartFiberRelabelEquiv K F R hr 1 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact orderedChartFiberRelabel_one K F R hr

private theorem fiberRelabelEquiv_mul {r : ℕ} (F : FerrersIndex.{u} r)
    [Algebra (CoordinateRing K (ferrersWords F)) R] (hr : 0 < r)
    (s t : Equiv.Perm (OrderedLabel.{u} r)) :
    orderedChartFiberRelabelEquiv K F R hr (s * t) =
      (orderedChartFiberRelabelEquiv K F R hr t).trans
        (orderedChartFiberRelabelEquiv K F R hr s) := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact orderedChartFiberRelabel_mul K F R hr s t

theorem orderedChartMatchingRelabel_one_eq :
    relabel[(1 : G)] = AlgEquiv.refl := by
  unfold orderedChartMatchingRelabel
  rw [show (1 : G).1 = 1 from rfl, show (1 : G).2 = 1 from rfl,
    fiberRelabelEquiv_one, fiberRelabelEquiv_one, Algebra.TensorProduct.congr_refl]

theorem orderedChartMatchingRelabel_mul_eq (g k : G) :
    relabel[g * k] = (relabel[k]).trans (relabel[g]) := by
  unfold orderedChartMatchingRelabel
  rw [show (g * k).1 = g.1 * k.1 from rfl, show (g * k).2 = g.2 * k.2 from rfl,
    fiberRelabelEquiv_mul K R D hn, fiberRelabelEquiv_mul K R E hm, Algebra.TensorProduct.congr_trans]

/-- Label permutations act on the actual input matching quotient. -/
def orderedChartMatchingQuotientRepresentation : Representation R G Q where
  toFun g := (qRelabel[g]).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Module.End.one_apply]
    change qRelabel[(1 : G)] (Ideal.Quotient.mk I v) = Ideal.Quotient.mk I v
    rw [orderedChartMatchingQuotientRelabel_mk, orderedChartMatchingRelabel_one_eq]
    rfl
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Module.End.mul_apply]
    change qRelabel[g * k] (Ideal.Quotient.mk I v) =
      qRelabel[g] (qRelabel[k] (Ideal.Quotient.mk I v))
    simp only [orderedChartMatchingQuotientRelabel_mk,
      orderedChartMatchingRelabel_mul_eq, AlgEquiv.trans_apply]

private theorem matchingBlockSign_mul (g k : G) :
    orderedMatchingBlockSign R (g * k) =
      orderedMatchingBlockSign R g * orderedMatchingBlockSign R k := by
  simp [orderedMatchingBlockSign, mul_mul_mul_comm]

private theorem matchingBlockSign_sq_eq_one (g : G) :
    orderedMatchingBlockSign R g * orderedMatchingBlockSign R g = 1 := by
  have hUnit (s : ℤˣ) : ((s : ℤ) : R) * ((s : ℤ) : R) = 1 := by
    have hh := congrArg (fun t : ℤˣ ↦ ((t : ℤ) : R)) (Int.units_mul_self s)
    simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using hh
  rw [orderedMatchingBlockSign, mul_mul_mul_comm, hUnit, hUnit, mul_one]

/-- The actual block representation multiplied by the product of the
two signs. Its invariant submodule gives the sign part. -/
def orderedChartMatchingQuotientSignTwist : Representation R G Q where
  toFun g := orderedMatchingBlockSign R g • orderedChartMatchingQuotientRepresentation K D E L R hn hm g
  map_one' := by simp [orderedMatchingBlockSign]
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    rw [matchingBlockSign_mul, map_mul]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul,
      mul_comm (orderedMatchingBlockSign R g) (orderedMatchingBlockSign R k)]

/-- The invariants of the twisted representation are the native sign
eigenspace previously identified using the determinant pairing. -/
theorem orderedChartMatchingQuotientSignTwist_invariants :
    (orderedChartMatchingQuotientSignTwist K D E L R hn hm).invariants =
      orderedChartMatchingQuotientSignSpace K D E L R hn hm := by
  ext x
  rw [Representation.mem_invariants, orderedChartMatchingQuotientSignSpace,
    SignIdeal.mem_commonCharacterEigenspace]
  constructor
  · intro h g
    have hg := h g
    change orderedMatchingBlockSign R g • (qRelabel[g]) x = x at hg
    calc
      (qRelabel[g]) x = orderedMatchingBlockSign R g •
          (orderedMatchingBlockSign R g • (qRelabel[g]) x) := by
        rw [smul_smul, matchingBlockSign_sq_eq_one, one_smul]
      _ = _ := congrArg (orderedMatchingBlockSign R g • ·) hg
  · intro h g
    change orderedMatchingBlockSign R g • (qRelabel[g]) x = x
    have hg := h g
    change (qRelabel[g]) x = orderedMatchingBlockSign R g • x at hg
    rw [hg, smul_smul, matchingBlockSign_sq_eq_one, one_smul]

open CategoryTheory in
/-- Taking Tor of the native matching sign module computes the sign part of
Tor of the full matching quotient. -/
def torOrderedChartMatchingSignEquiv
    [Invertible (Fintype.card G : R)] (A' : ModuleCat.{u} R) (d : ℕ) :
    ((Tor (ModuleCat.{u} R) d).obj A').obj
        (ModuleCat.of R (orderedChartMatchingQuotientSignSpace K D E L R hn hm)) ≃ₗ[R]
      (Character.torRepresentation A' d
        (orderedChartMatchingQuotientSignTwist K D E L R hn hm)).invariants := by
  rw [← orderedChartMatchingQuotientSignTwist_invariants]
  exact Character.torInvariantsEquiv
    (orderedChartMatchingQuotientSignTwist K D E L R hn hm) A' d

end QtSelection.Geometry.MonomialChart.Atlas
