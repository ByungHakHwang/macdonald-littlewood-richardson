import QtSelection.Geometry.Character.EulerPoincare
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Graded traces after imposing an invariant regular equation

The degree pieces of a quotient are images of the corresponding homogeneous
pieces. Imposing a further homogeneous regular equation gives a short exact
sequence on each degree. The trace series is therefore multiplied by the
factor `1 - X ^ degree` when the equation is fixed by the endomorphism.
-/

noncomputable section

open scoped DirectSum PowerSeries

namespace QtSelection.Geometry.Character

private theorem trace_eq_of_linear_intertwine {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (f : Module.End K M) (g : Module.End K N)
    (h : ∀ x, e (f x) = g (e x)) : LinearMap.trace K M f = LinearMap.trace K N g := by
  have he : e.conj f = g := by
    apply LinearMap.ext
    intro y
    change e (f (e.symm y)) = g y
    rw [h, e.apply_symm_apply]
  rw [← he, LinearMap.trace_conj']

private theorem trace_eq_kernel_add_target {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N]
    (q : M →ₗ[K] N) (hq : Function.Surjective q) (f : Module.End K M) (g : Module.End K N)
    (h : ∀ x, q (f x) = g (q x))
    (hker : ∀ x ∈ q.ker, f x ∈ q.ker) :
    LinearMap.trace K M f = LinearMap.trace K q.ker (f.restrict hker) + LinearMap.trace K N g := by
  have hr : ∀ x ∈ q.range, g x ∈ q.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, h x⟩
  rw [trace_eq_ker_add_range q f g h hker hr]
  have he : q.range = ⊤ := LinearMap.range_eq_top.mpr hq
  let e : q.range ≃ₗ[K] N := LinearEquiv.ofBijective q.range.subtype
    ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, he.symm ▸ Submodule.mem_top⟩, rfl⟩⟩
  exact congrArg (LinearMap.trace K q.ker (f.restrict hker) + ·)
    (trace_eq_of_linear_intertwine e (g.restrict hr) g fun _ ↦ rfl)

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (P : ℕ → Submodule K A)

/-- The degree piece of a quotient obtained from the source grading. -/
def gradedQuotientPiece (I : Ideal A) (d : ℕ) : Submodule K (A ⧸ I) :=
  (P d).map (Ideal.Quotient.mkₐ K I).toLinearMap

/-- The quotient image of a homogeneous element. -/
def gradedQuotientPiece.mk (I : Ideal A) {d : ℕ} (a : P d) : gradedQuotientPiece P I d :=
  ⟨Ideal.Quotient.mk I a, ⟨a, a.property, rfl⟩⟩

@[simp]
theorem gradedQuotientPiece.coe_mk (I : Ideal A) {d : ℕ} (a : P d) :
    ((gradedQuotientPiece.mk P I a : gradedQuotientPiece P I d) : A ⧸ I) = Ideal.Quotient.mk I a :=
  rfl

theorem gradedQuotientPiece.mk_surjective (I : Ideal A) (d : ℕ) :
    Function.Surjective (gradedQuotientPiece.mk P I (d := d)) := by
  rintro ⟨x, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

instance gradedQuotientPiece_finite (I : Ideal A) (d : ℕ) [FiniteDimensional K (P d)] :
    FiniteDimensional K (gradedQuotientPiece P I d) :=
  Module.Finite.of_surjective
    (((Ideal.Quotient.mkₐ K I).toLinearMap.comp (P d).subtype).codRestrict _
      fun a ↦ (gradedQuotientPiece.mk P I a).property)
    (gradedQuotientPiece.mk_surjective P I d)

variable (f : A →ₐ[K] A) (hf : ∀ d, Set.MapsTo f (P d) (P d))

/-- The action induced on a quotient by an invariant ideal. -/
def gradedQuotientAction (I : Ideal A) (hI : Set.MapsTo f I I) : A ⧸ I →ₐ[K] A ⧸ I :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K I).comp f) fun _ ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI ha)

/-- The induced endomorphism of a quotient degree piece. -/
def gradedQuotientPieceAction (I : Ideal A) (hI : Set.MapsTo f I I) (d : ℕ) :
    Module.End K (gradedQuotientPiece P I d) :=
  (gradedQuotientAction f I hI).toLinearMap.restrict fun _ hx ↦ by
    obtain ⟨a, ha, rfl⟩ := hx
    exact (gradedQuotientPiece.mk P I ⟨f a, hf d ha⟩).property

@[simp]
theorem gradedQuotientPieceAction_mk (I : Ideal A) (hI : Set.MapsTo f I I) {d : ℕ} (a : P d) :
    gradedQuotientPieceAction P f hf I hI d (gradedQuotientPiece.mk P I a) =
      gradedQuotientPiece.mk P I ⟨f a, hf d a.property⟩ := rfl

/-- Formal series whose coefficient in degree `d` is the quotient trace in that degree. -/
def gradedQuotientTraceSeries (I : Ideal A) (hI : Set.MapsTo f I I) : PowerSeries K :=
  PowerSeries.mk fun d ↦ LinearMap.trace K _ (gradedQuotientPieceAction P f hf I hI d)

section Principal

variable {I J : Ideal A} (hIJ : I ≤ J)

private def gradedQuotientPieceFactor (d : ℕ) : gradedQuotientPiece P I d →ₗ[K] gradedQuotientPiece P J d :=
  ((Ideal.Quotient.factorₐ K hIJ).toLinearMap.comp (gradedQuotientPiece P I d).subtype).codRestrict _
    fun x ↦ by
      obtain ⟨a, rfl⟩ := gradedQuotientPiece.mk_surjective P I d x
      exact (gradedQuotientPiece.mk P J a).property

private theorem gradedQuotientPieceFactor_mk {d : ℕ} (a : P d) :
    gradedQuotientPieceFactor P hIJ d (gradedQuotientPiece.mk P I a) = gradedQuotientPiece.mk P J a :=
  rfl

private theorem gradedQuotientPieceFactor_surjective (d : ℕ) :
    Function.Surjective (gradedQuotientPieceFactor P hIJ d) := by
  intro x
  obtain ⟨a, rfl⟩ := gradedQuotientPiece.mk_surjective P J d x
  exact ⟨gradedQuotientPiece.mk P I a, gradedQuotientPieceFactor_mk P hIJ a⟩

private theorem gradedQuotientPieceFactor_intertwines (hI : Set.MapsTo f I I) (hJ : Set.MapsTo f J J) (d : ℕ)
    (x : gradedQuotientPiece P I d) :
    gradedQuotientPieceFactor P hIJ d (gradedQuotientPieceAction P f hf I hI d x) =
      gradedQuotientPieceAction P f hf J hJ d (gradedQuotientPieceFactor P hIJ d x) := by
  obtain ⟨a, rfl⟩ := gradedQuotientPiece.mk_surjective P I d x
  rfl

variable [GradedAlgebra P] {s : ℕ} {e : A} (he : e ∈ P s)

private def gradedQuotientPieceMul (d : ℕ) :
    gradedQuotientPiece P I d →ₗ[K] gradedQuotientPiece P I (s + d) :=
  ((LinearMap.mul K (A ⧸ I) (Ideal.Quotient.mk I e)).comp (gradedQuotientPiece P I d).subtype).codRestrict _
    fun x ↦ by
      obtain ⟨a, rfl⟩ := gradedQuotientPiece.mk_surjective P I d x
      exact ⟨e * a, SetLike.mul_mem_graded he a.property, map_mul (Ideal.Quotient.mk I) _ _⟩

private theorem gradedQuotientPieceMul_mk (d : ℕ) (a : P d) :
    gradedQuotientPieceMul P (I := I) he d (gradedQuotientPiece.mk P I a) =
      gradedQuotientPiece.mk P I ⟨e * a, SetLike.mul_mem_graded he a.property⟩ := by
  apply Subtype.ext
  exact (map_mul (Ideal.Quotient.mk I) e a).symm

private theorem gradedQuotientPieceMul_injective (hReg : IsSMulRegular (A ⧸ I) e) (d : ℕ) :
    Function.Injective (gradedQuotientPieceMul P (I := I) he d) := by
  intro x y h
  apply Subtype.ext
  apply hReg
  exact congrArg Subtype.val h

private theorem gradedQuotientPieceMul_intertwines (hI : Set.MapsTo f I I) (hfix : f e = e) (d : ℕ)
    (x : gradedQuotientPiece P I d) :
    gradedQuotientPieceMul P (I := I) he d (gradedQuotientPieceAction P f hf I hI d x) =
      gradedQuotientPieceAction P f hf I hI (s + d) (gradedQuotientPieceMul P (I := I) he d x) := by
  obtain ⟨a, rfl⟩ := gradedQuotientPiece.mk_surjective P I d x
  rw [gradedQuotientPieceAction_mk, gradedQuotientPieceMul_mk, gradedQuotientPieceMul_mk,
    gradedQuotientPieceAction_mk]
  apply Subtype.ext
  change Ideal.Quotient.mk I (e * f a) = Ideal.Quotient.mk I (f (e * a))
  rw [map_mul f e (a : A), hfix]

omit [GradedAlgebra P] in
private theorem gradedQuotientPieceFactor_ker_mk_iff {d : ℕ} (a : P d) :
    gradedQuotientPiece.mk P I a ∈ (gradedQuotientPieceFactor P hIJ d).ker ↔ (a : A) ∈ J := by
  rw [LinearMap.mem_ker, gradedQuotientPieceFactor_mk]
  exact ⟨fun h ↦ Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h),
    fun h ↦ Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩

local notation "J'" => (I ⊔ Ideal.span (Set.singleton e))
local notation "leJ" => (le_sup_left : I ≤ J')

include he in
private theorem gradedComponent_eq_mul_add {a b c : A} {d : ℕ} (hc : c ∈ P (s + d))
    (h : a + e * b = c) :
    (DirectSum.decompose P a (s + d) : A) + e * (DirectSum.decompose P b d : A) = c := by
  calc
    _ = GradedRing.proj P (s + d) (a + e * b) := by
      rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply,
        DirectSum.coe_decompose_mul_add_of_left_mem P he]
    _ = _ := by rw [h, GradedRing.proj_apply, DirectSum.decompose_of_mem P hc, DirectSum.of_eq_same]

include he in
private theorem gradedComponent_mul_of_lt (b : A) {d : ℕ} (hd : d < s) :
    (DirectSum.decompose P (e * b) d : A) = 0 := by
  rw [DirectSum.decompose_mul, DirectSum.decompose_of_mem P he]
  exact DirectSum.coe_of_mul_apply_of_not_le P ⟨e, he⟩ (DirectSum.decompose P b) d (not_le_of_gt hd)

private theorem gradedQuotientPieceFactor_principal_exact (hI : I.IsHomogeneous P) (d : ℕ) :
    (gradedQuotientPieceMul P (I := I) he d).range =
      (gradedQuotientPieceFactor P leJ (s + d)).ker := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := gradedQuotientPiece.mk_surjective P I d a
    rw [gradedQuotientPieceMul_mk, gradedQuotientPieceFactor_ker_mk_iff]
    have hmem : e ∈ J' :=
      (le_sup_right : Ideal.span (Set.singleton e) ≤ J') (Ideal.subset_span (Set.mem_singleton e))
    exact (J').mul_mem_right (p : A) hmem
  · intro hx
    obtain ⟨p, rfl⟩ := gradedQuotientPiece.mk_surjective P I (s + d) x
    have hp := (gradedQuotientPieceFactor_ker_mk_iff P leJ p).mp hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hp
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hb
    let q : P d := DirectSum.decompose P y d
    have hd := gradedComponent_eq_mul_add P he p.property hab
    have ha' : (DirectSum.decompose P a (s + d) : A) ∈ I := (hI.mem_iff.mp ha) _
    refine ⟨gradedQuotientPiece.mk P I q, ?_⟩
    rw [gradedQuotientPieceMul_mk]
    apply Subtype.ext
    change Ideal.Quotient.mk I (e * q) = Ideal.Quotient.mk I (p : A)
    calc
      _ = Ideal.Quotient.mk I ((DirectSum.decompose P a (s + d) : A) + e * q) := by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha', zero_add]
      _ = _ := congrArg (Ideal.Quotient.mk I) hd

include he in
private theorem gradedQuotientPieceFactor_principal_injective_of_lt (hI : I.IsHomogeneous P)
    {d : ℕ} (hd : d < s) : Function.Injective (gradedQuotientPieceFactor P leJ d) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨p, rfl⟩ := gradedQuotientPiece.mk_surjective P I d x
  have hp := (gradedQuotientPieceFactor_ker_mk_iff P leJ p).mp hx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hp
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hc : (DirectSum.decompose P a d : A) = p := by
    have h := congrArg (GradedRing.proj P d) hab
    rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply, GradedRing.proj_apply,
      gradedComponent_mul_of_lt P he y hd, add_zero, DirectSum.decompose_of_mem P p.property,
      DirectSum.of_eq_same] at h
    exact h
  have hp' : (p : A) ∈ I := hc ▸ (hI.mem_iff.mp ha) d
  exact (Submodule.mem_bot K).mpr (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hp'))

variable [∀ d, FiniteDimensional K (P d)]

include he in
private theorem gradedQuotientTrace_principal_add (hI : I.IsHomogeneous P)
    (hI' : Set.MapsTo f I I) (hJ' : Set.MapsTo f (↑J' : Set A) (↑J' : Set A)) (hfix : f e = e)
    (hReg : IsSMulRegular (A ⧸ I) e) (d : ℕ) :
    LinearMap.trace K _ (gradedQuotientPieceAction P f hf I hI' (s + d)) =
      LinearMap.trace K _ (gradedQuotientPieceAction P f hf I hI' d) +
        LinearMap.trace K _ (gradedQuotientPieceAction P f hf J' hJ' (s + d)) := by
  let q := gradedQuotientPieceFactor P leJ (s + d)
  let a := gradedQuotientPieceAction P f hf I hI' (s + d)
  let b := gradedQuotientPieceAction P f hf J' hJ' (s + d)
  let c := gradedQuotientPieceAction P f hf I hI' d
  let m := gradedQuotientPieceMul P (I := I) he d
  have hComm : ∀ x, q (a x) = b (q x) := gradedQuotientPieceFactor_intertwines P f hf leJ hI' hJ' (s + d)
  have hStable : ∀ x ∈ q.ker, a x ∈ q.ker := by
    intro x hx
    exact LinearMap.mem_ker.mpr ((hComm x).trans (by rw [LinearMap.mem_ker.mp hx, map_zero]))
  have hExact : m.range = q.ker := gradedQuotientPieceFactor_principal_exact P he hI d
  let m' := m.codRestrict q.ker (fun x ↦ hExact ▸ LinearMap.mem_range_self m x)
  let equiv : gradedQuotientPiece P I d ≃ₗ[K] q.ker := LinearEquiv.ofBijective m' ⟨(fun _ _ h ↦
    gradedQuotientPieceMul_injective P he hReg d (congrArg Subtype.val h)), fun x ↦ by
      have hx : (x : gradedQuotientPiece P I (s + d)) ∈ m.range := hExact.symm ▸ x.property
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, Subtype.ext hy⟩⟩
  have hEquiv (x : gradedQuotientPiece P I d) :
      equiv (c x) = a.restrict hStable (equiv x) := by
    apply Subtype.ext
    change m (c x) = a (m x)
    exact gradedQuotientPieceMul_intertwines P f hf he hI' hfix d x
  have htrace : LinearMap.trace K _ c = LinearMap.trace K q.ker (a.restrict hStable) :=
    trace_eq_of_linear_intertwine (M := gradedQuotientPiece P I d) (N := ↥q.ker)
      equiv c (a.restrict hStable) hEquiv
  change LinearMap.trace K _ a = LinearMap.trace K _ c + LinearMap.trace K _ b
  rw [htrace]
  exact trace_eq_kernel_add_target q (gradedQuotientPieceFactor_surjective P leJ (s + d)) a b hComm hStable

include he in
omit [∀ d, FiniteDimensional K (P d)] in
private theorem gradedQuotientTrace_principal_lt (hI : I.IsHomogeneous P)
    (hI' : Set.MapsTo f I I) (hJ' : Set.MapsTo f (↑J' : Set A) (↑J' : Set A)) {d : ℕ} (hd : d < s) :
    LinearMap.trace K _ (gradedQuotientPieceAction P f hf I hI' d) =
      LinearMap.trace K _ (gradedQuotientPieceAction P f hf J' hJ' d) :=
  trace_eq_of_linear_intertwine (LinearEquiv.ofBijective (gradedQuotientPieceFactor P leJ d)
    ⟨gradedQuotientPieceFactor_principal_injective_of_lt P he hI hd,
      gradedQuotientPieceFactor_surjective P leJ d⟩)
    _ _ (gradedQuotientPieceFactor_intertwines P f hf leJ hI' hJ' d)

/-- Imposing an invariant homogeneous regular equation multiplies the graded trace series by
`1 - X ^ s`, where `s` is the degree of the equation. -/
theorem gradedQuotientTraceSeries_sup_span_singleton (he : e ∈ P s) (hI : I.IsHomogeneous P)
    (hI' : Set.MapsTo f I I) (hJ' : Set.MapsTo f (↑J' : Set A) (↑J' : Set A)) (hfix : f e = e)
    (hReg : IsSMulRegular (A ⧸ I) e) :
    gradedQuotientTraceSeries P f hf J' hJ' =
      (1 - PowerSeries.X ^ s) * gradedQuotientTraceSeries P f hf I hI' := by
  ext d
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [gradedQuotientTraceSeries, PowerSeries.coeff_mk]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.add_sub_cancel_left]
    rw [gradedQuotientTrace_principal_add P f hf he hI hI' hJ' hfix hReg k]
    abel
  · rw [sub_zero, gradedQuotientTrace_principal_lt P f hf he hI hI' hJ' (lt_of_not_ge hd)]


end Principal

end QtSelection.Geometry.Character
