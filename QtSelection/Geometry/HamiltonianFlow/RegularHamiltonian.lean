import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartDerivation

/-!
# Regular representatives of Hamiltonian derivations
-/

noncomputable section

open scoped Pointwise

namespace QtSelection.Geometry.HamiltonianFlow

section Fiber

variable {K A M N : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Finite A N]

/-- If no nonzero dual vector at a field-valued point annihilates a linear
map, a scalar taking value one at that point sends every target vector into
its range. -/
theorem exists_scale_mem_range_of_residue_dual (e : A →ₐ[K] K) (C : M →ₗ[A] N)
    (hFiber : letI : Algebra A K := e.toAlgebra
      ∀ F : N →ₗ[A] K, (∀ x, F (C x) = 0) → F = 0) :
    ∃ s : A, e s = 1 ∧ ∀ x : N, s • x ∈ LinearMap.range C := by
  let : Algebra A K := e.toAlgebra
  let : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq fun k ↦ (e.commutes k).symm
  let : Module K N := Module.compHom N (algebraMap K A)
  let : IsScalarTower K A N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let p := RingHom.ker e.toRingHom
  let q : Submodule A N := LinearMap.range C ⊔ p • ⊤
  let : Module K (N ⧸ q) := Module.compHom (N ⧸ q) (algebraMap K A)
  let : IsScalarTower K A (N ⧸ q) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hQz (x : N) : q.mkQ x = 0 ↔ x ∈ q := Submodule.Quotient.mk_eq_zero q
  have hq : (⊤ : Submodule A N) ≤ q := by
    intro x _
    by_contra hx
    have hnz : q.mkQ x ≠ 0 := fun h ↦ hx ((hQz _).mp h)
    let : Module.Free K (N ⧸ q) := Module.Free.of_divisionRing K (N ⧸ q)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero K hnz
    have hScalar (a : A) (y : N) : q.mkQ (a • y) = e a • q.mkQ y := by
      have ha : a - algebraMap K A (e a) ∈ p := by
        change e (a - algebraMap K A (e a)) = 0
        rw [map_sub, e.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have hz : q.mkQ ((a - algebraMap K A (e a)) • y) = 0 :=
        (hQz _).mpr ((show p • (⊤ : Submodule A N) ≤ q from le_sup_right) (Submodule.smul_mem_smul ha trivial))
      rw [sub_smul, map_sub, sub_eq_zero] at hz
      rw [hz, map_smul, IsScalarTower.algebraMap_smul]
    let F : N →ₗ[A] K :=
      { toFun := fun y ↦ ℓ (q.mkQ y)
        map_add' := fun y z ↦ by simp
        map_smul' := fun a y ↦ by
          change ℓ (q.mkQ (a • y)) = e a • ℓ (q.mkQ y)
          rw [hScalar, map_smul] }
    have hF : F = 0 := hFiber F fun y ↦ by
      have hy : q.mkQ (C y) = 0 := (hQz _).mpr ((show LinearMap.range C ≤ q from le_sup_left) ⟨y, rfl⟩)
      change ℓ (q.mkQ (C y)) = 0
      rw [hy, map_zero]
    exact hℓ (LinearMap.congr_fun hF x)
  obtain ⟨s, hs, hsRange⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := p) (N := LinearMap.range C) (N' := ⊤) (P := ⊤) Module.Finite.fg_top le_rfl hq
  have hs' : e s = 1 := by
    change e (s - 1) = 0 at hs
    simpa only [map_sub, map_one, sub_eq_zero] using hs
  exact ⟨s, hs', fun x ↦ hsRange (Submodule.smul_mem_pointwise_smul x s ⊤ trivial)⟩

end Fiber

section Contraction

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]

local notation "Ω" => KaehlerDifferential K A

/-- Contraction with a finite sum of wedges of exact differentials. -/
def regularContraction (c a b : ι → A) : (Ω →ₗ[A] A) →ₗ[A] Ω where
  toFun D := ∑ i, c i • (D (KaehlerDifferential.D K A (a i)) • KaehlerDifferential.D K A (b i) -
    D (KaehlerDifferential.D K A (b i)) • KaehlerDifferential.D K A (a i))
  map_add' D F := by
    simp only [LinearMap.add_apply, add_smul]
    simp_rw [add_sub_add_comm, smul_add, Finset.sum_add_distrib]
  map_smul' r D := by
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← smul_sub]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm]

/-- Pointwise evaluation of the two-form associated to a regular contraction. -/
def pointedExactWedgeForm (e : A →ₐ[K] K) (c a b : ι → A) (D F : TraceBridge.PointDerivation e) : K :=
  ∑ i, e (c i) * (D (a i) * F (b i) - F (a i) * D (b i))

/-- Contraction gives a genuine regular derivation with the requested
Hamiltonian differential after clearing a scalar that equals one at the
base point. The equality holds on the entire affine algebra. -/
theorem exists_regularHamiltonian_of_pointedNondegenerate [Module.Projective A Ω] [Module.Finite A Ω]
    (e : A →ₐ[K] K) (c a b : ι → A)
    (hNondeg : ∀ F : TraceBridge.PointDerivation e,
      (∀ D : TraceBridge.PointDerivation e, pointedExactWedgeForm e c a b D F = 0) → F = 0)
    (f : A) : ∃ (s : A) (D : Derivation K A A), e s = 1 ∧
      regularContraction (K := K) c a b D.liftKaehlerDifferential = s • KaehlerDifferential.D K A f := by
  let : Algebra A K := e.toAlgebra
  let : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq fun k ↦ (e.commutes k).symm
  let C := regularContraction (K := K) c a b
  let E : A →ₗ[A] K := Algebra.linearMap A K
  have hE : Function.Surjective E := fun k ↦ ⟨algebraMap K A k, e.commutes k⟩
  have hFiber (F : Ω →ₗ[A] K) (hF : ∀ D, F (C D) = 0) : F = 0 := by
    have hZero : F.compDer (KaehlerDifferential.D K A) = 0 := by
      apply hNondeg
      intro D
      obtain ⟨D', hD'⟩ := Module.projective_lifting_property E D.liftKaehlerDifferential hE
      have hD (x : A) : e (D' (KaehlerDifferential.D K A x)) = D x := by
        exact (LinearMap.congr_fun hD' (KaehlerDifferential.D K A x)).trans
          (D.liftKaehlerDifferential_comp_D x)
      have hEq := hF D'
      simp only [C, regularContraction, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, map_sub,
        Algebra.smul_def] at hEq
      change ∑ i, e (c i) * (e (D' (KaehlerDifferential.D K A (a i))) *
        F (KaehlerDifferential.D K A (b i)) - e (D' (KaehlerDifferential.D K A (b i))) *
        F (KaehlerDifferential.D K A (a i))) = 0 at hEq
      change ∑ i, e (c i) * (D (a i) * F (KaehlerDifferential.D K A (b i)) -
        F (KaehlerDifferential.D K A (a i)) * D (b i)) = 0
      simp only [hD] at hEq
      simpa only [mul_comm (D (b _))] using hEq
    apply Derivation.liftKaehlerDifferential_unique F 0
    rw [hZero]
    rfl
  obtain ⟨s, hs, hRange⟩ := exists_scale_mem_range_of_residue_dual e C hFiber
  obtain ⟨D, hD⟩ := hRange (KaehlerDifferential.D K A f)
  refine ⟨s, D.compDer (KaehlerDifferential.D K A), hs, ?_⟩
  have hLift : (D.compDer (KaehlerDifferential.D K A)).liftKaehlerDifferential = D :=
    (KaehlerDifferential.linearMapEquivDerivation (R := K) (S := A) (M := A)).symm_apply_apply D
  rw [hLift]
  exact hD

end Contraction

end QtSelection.Geometry.HamiltonianFlow
