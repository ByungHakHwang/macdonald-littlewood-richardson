import QtSelection.Geometry.AffineFamily.ResidualPoint

/-!
# Nested subfamilies as lines in a residual annihilator

For a fixed larger family, the smaller quotient is specified by a split
rank-one submodule of its coordinate algebra. Prescribing the residual
point means that its shifted coordinates annihilate this submodule.
-/

noncomputable section

open LinearMap MvPolynomial

namespace QtSelection.Geometry.AffineFamily

set_option backward.isDefEq.respectTransparency false

variable {σ R : Type*} [CommRing R] {n : ℕ}
variable (G : AffineFamily σ R (n + 1)) (c : σ → R)

local notation "P" => MvPolynomial σ R
local notation "A" => P ⧸ G.ideal

/-- A subline of the larger coordinate algebra supported at the given point. -/
@[ext] structure ResidualSubline where
  line : Submodule R A
  split : ∃ r : A →ₗ[R] line, r.comp line.subtype = LinearMap.id
  rank_one : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) line p = 1
  annihilated : ∀ x ∈ line, ∀ v : σ, Ideal.Quotient.mk G.ideal (X v - C (c v)) * x = 0

/-- The smaller embedded families with prescribed containing family and
residual point. -/
def ResidualSubfamily :=
  {F : AffineFamily σ R n // ∃ h : G.ideal ≤ F.ideal, residualPointFamily G h = ofPoint c}

namespace ResidualSubline

variable {G c}

instance lineProjective (L : ResidualSubline G c) : Module.Projective R L.line :=
  Module.Projective.of_split L.line.subtype L.split.choose L.split.choose_spec

instance lineFinite (L : ResidualSubline G c) : Module.Finite R L.line :=
  Module.Finite.of_surjective L.split.choose fun x ↦
    ⟨L.line.subtype x, LinearMap.congr_fun L.split.choose_spec x⟩

theorem mul_eq_smul (L : ResidualSubline G c) (a : A) (ha : a ∈ L.line) (p : P) :
    Ideal.Quotient.mk G.ideal p * a = aeval c p • a := by
  have hX (v : σ) : Ideal.Quotient.mk G.ideal (X v) * a = c v • a := by
    have h := L.annihilated a ha v
    rw [map_sub, sub_mul, sub_eq_zero] at h
    exact h.trans ((Algebra.smul_def (c v) a).symm)
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact (Algebra.smul_def r a).symm
  | add p q hp hq => rw [map_add, add_mul, hp, hq, map_add, add_smul]
  | mul_X p v hp =>
    rw [map_mul, mul_assoc, hX, mul_smul_comm, hp, smul_smul, map_mul, aeval_X, mul_comm]

/-- The polynomial ideal pulled back from the line under the larger quotient. -/
def smallerIdeal (L : ResidualSubline G c) : Ideal P where
  carrier := {p | Ideal.Quotient.mk G.ideal p ∈ L.line}
  zero_mem' := by change Ideal.Quotient.mk G.ideal 0 ∈ L.line; rw [map_zero]; exact L.line.zero_mem
  add_mem' := by
    intro p q hp hq
    change Ideal.Quotient.mk G.ideal (p + q) ∈ L.line
    rw [map_add]
    exact L.line.add_mem hp hq
  smul_mem' := by
    intro q p hp
    change Ideal.Quotient.mk G.ideal (q * p) ∈ L.line
    rw [map_mul, L.mul_eq_smul _ hp q]
    exact L.line.smul_mem _ hp

@[simp] theorem mem_smallerIdeal (L : ResidualSubline G c) (p : P) :
    p ∈ L.smallerIdeal ↔ Ideal.Quotient.mk G.ideal p ∈ L.line := Iff.rfl

theorem le_smallerIdeal (L : ResidualSubline G c) : G.ideal ≤ L.smallerIdeal := by
  intro p hp
  rw [mem_smallerIdeal, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  exact L.line.zero_mem

private def smallerMap (L : ResidualSubline G c) :
    A →ₗ[R] (P ⧸ L.smallerIdeal) :=
  (Ideal.quotientMapₐ L.smallerIdeal (AlgHom.id R P) L.le_smallerIdeal).toLinearMap

private theorem smallerMap_surjective (L : ResidualSubline G c) :
    Function.Surjective L.smallerMap := by
  intro b
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨Ideal.Quotient.mk G.ideal q, rfl⟩

private theorem ker_smallerMap (L : ResidualSubline G c) : L.smallerMap.ker = L.line := by
  ext a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [LinearMap.mem_ker]
  change Ideal.Quotient.mk L.smallerIdeal q = 0 ↔ _
  exact (Ideal.Quotient.eq_zero_iff_mem).trans (L.mem_smallerIdeal q)

private def smallerSplitting (L : ResidualSubline G c) :
    A ≃ₗ[R] L.line × (P ⧸ L.smallerIdeal) := by
  have he : Function.Exact L.line.subtype L.smallerMap := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, ker_smallerMap]
  exact (he.splitInjectiveEquiv L.smallerMap_surjective
    ⟨L.split.choose, L.split.choose_spec⟩).val

/-- Quotienting the larger algebra by a supported subline gives the smaller
embedded family in the incidence. -/
def smallerFamily (L : ResidualSubline G c) : AffineFamily σ R n := by
  let B := P ⧸ L.smallerIdeal
  let e := L.smallerSplitting
  let i : B →ₗ[R] A := e.symm.toLinearMap.comp (LinearMap.inr R L.line B)
  let r : A →ₗ[R] B := (LinearMap.snd R L.line B).comp e.toLinearMap
  have hs : r.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (e (e.symm (0, x))).2 = x
    rw [e.apply_symm_apply]
  let hfin : Module.Finite R B := Module.Finite.of_surjective L.smallerMap L.smallerMap_surjective
  let hproj : Module.Projective R B := Module.Projective.of_split i r hs
  refine ⟨L.smallerIdeal, hfin, hproj, ?_⟩
  intro p
  have he := congrFun (Module.rankAtStalk_eq_of_equiv e) p
  rw [G.rankAtStalk_eq, Module.rankAtStalk_prod, Pi.add_apply, L.rank_one] at he
  omega

theorem residualPointFamily_smallerFamily (L : ResidualSubline G c) :
    residualPointFamily G (F := L.smallerFamily) L.le_smallerIdeal = ofPoint c := by
  let h := L.le_smallerIdeal
  have Hz (v : σ) : X v - C (c v) ∈ (residualPointFamily G (F := L.smallerFamily) h).ideal := by
    rw [residualPointFamily_ideal_eq_colon, Submodule.mem_colon]
    intro q hq
    change (X v - C (c v)) * q ∈ G.ideal
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul]
    exact L.annihilated _ ((L.mem_smallerIdeal q).1 hq) v
  change ofPoint (fun v ↦ residualPoint G (F := L.smallerFamily) h (X v)) = ofPoint c
  congr 1
  funext v
  have hv := Hz v
  rw [residualPointFamily_ideal, RingHom.mem_ker] at hv
  change residualPoint G h (X v - C (c v)) = 0 at hv
  simpa only [map_sub, C_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_eq_zero] using hv

/-- The incidence kernel is the supported line of the smaller family. -/
def ofSubfamily (F : ResidualSubfamily G c) : ResidualSubline G c := by
  let h := F.property.choose
  let π := (containmentQuotient F.val G h).toLinearMap
  let L := containmentKernel F.val G h
  have hex : Function.Exact L.subtype π := by rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hright := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (containmentQuotient_surjective F.val G h))
  let i := hright.choose
  have hi : π.comp i = LinearMap.id := hright.choose_spec
  let e := (hex.splitSurjectiveEquiv L.subtype_injective ⟨i, hi⟩).val
  refine ⟨L, ⟨(LinearMap.fst R _ _).comp e.toLinearMap, ?_⟩,
    containmentKernel_rankAtStalk F.val G h, ?_⟩
  · have he :=
      (hex.splitSurjectiveEquiv L.subtype_injective ⟨i, hi⟩).property.1
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun he x
    change L.subtype x = e.symm (x, 0) at hx
    change (e (L.subtype x)).1 = x
    rw [hx, e.apply_symm_apply]
  · intro x hx v
    have hv : X v - C (c v) ∈ (ofPoint c).ideal := by simp [ofPoint, pointIdeal]
    rw [← F.property.choose_spec, residualPointFamily_ideal, RingHom.mem_ker] at hv
    change residualPoint G h (X v - C (c v)) = 0 at hv
    have H := residualPoint_action G h (X v - C (c v)) ⟨x, hx⟩
    rw [hv, zero_smul] at H
    exact H

end ResidualSubline

/-- The affine functor of smaller families at the fixed residual point is
expressed by split rank-one submodules in the larger algebra. -/
def residualSubfamilyEquivSubline : ResidualSubfamily G c ≃ ResidualSubline G c where
  toFun := ResidualSubline.ofSubfamily
  invFun L := ⟨L.smallerFamily, L.le_smallerIdeal, L.residualPointFamily_smallerFamily⟩
  left_inv F := by
    apply Subtype.ext
    apply AffineFamily.ext
    change (ResidualSubline.ofSubfamily F).smallerIdeal = F.val.ideal
    ext q
    simp only [ResidualSubline.mem_smallerIdeal]
    change Ideal.Quotient.mk G.ideal q ∈ containmentKernel F.val G F.property.choose ↔ q ∈ F.val.ideal
    rw [LinearMap.mem_ker]
    change containmentQuotient F.val G F.property.choose (Ideal.Quotient.mk G.ideal q) = 0 ↔ _
    rw [containmentQuotient_mk, Ideal.Quotient.eq_zero_iff_mem]
  right_inv L := by
    apply ResidualSubline.ext
    ext a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk G.ideal q ∈ containmentKernel L.smallerFamily G L.le_smallerIdeal ↔ _
    rw [LinearMap.mem_ker]
    change containmentQuotient L.smallerFamily G L.le_smallerIdeal (Ideal.Quotient.mk G.ideal q) = 0 ↔ _
    rw [containmentQuotient_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact L.mem_smallerIdeal q

end QtSelection.Geometry.AffineFamily
