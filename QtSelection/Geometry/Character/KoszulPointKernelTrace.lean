import QtSelection.Geometry.Character.KoszulPointConormalTrace
import QtSelection.Geometry.Character.KoszulPointConormalCharacter

/-!
# Ground-field Euler trace in the intrinsic conormal fiber
-/

noncomputable section

open scoped TensorProduct

universe u v

namespace QtSelection.Geometry.Koszul

open RingTheory.Sequence Character

variable {K R B : Type u} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]
  {f : R →ₐ[K] B} {e : B →ₐ[K] K}

/-- The native Euler trace is the product of the eigenvalue binomials
of the defining kernel's conormal fiber, over any coefficient field. -/
theorem groundFieldPointTorEulerTrace_eq_idealKernelConormalProd {n : ℕ}
    (a : Fin n → R) (ha : IsWeaklyRegular R (List.ofFn a))
    (σ : R ≃ₐ[K] R) (hSpan : Ideal.span (Set.range (finEquations a)) = RingHom.ker f.toRingHom)
    (hp : (e.comp f).comp σ.toAlgHom = e.comp f) (hi : ∀ x, f (σ x) = 0 ↔ f x = 0)
    {ι : Type v} [Fintype ι] (b : Module.Basis ι K (PointConormalFiber f e)) (w : ι → K)
    (hWeight : ∀ i, pointConormalAutomorphism σ hp hi (b i) = w i • b i) :
    let : Algebra R K := (e.comp f).toRingHom.toAlgebra
    let hσ : ∀ r, algebraMap R K (σ.toRingEquiv r) = algebraMap R K r := AlgHom.congr_fun hp
    let hIdeal := equationIdeal_le_of_kernel_preserved a σ hSpan hi
    groundFieldPointTorEulerTrace K σ.toRingEquiv hσ a hIdeal = ∏ i, (1 - w i) := by
  let : Algebra R K := (e.comp f).toRingHom.toAlgebra
  let : IsScalarTower K R K := IsScalarTower.of_algebraMap_eq fun c ↦ ((e.comp f).commutes c).symm
  let hσ : ∀ r, algebraMap R K (σ.toRingEquiv r) = algebraMap R K r := AlgHom.congr_fun hp
  let hIdeal := equationIdeal_le_of_kernel_preserved a σ hSpan hi
  change groundFieldPointTorEulerTrace K σ.toRingEquiv hσ a hIdeal = ∏ i, (1 - w i)
  have hZero (i : Fin n) : algebraMap R K (a i) = 0 := by
    have hx : a i ∈ Ideal.span (Set.range (finEquations a)) := Ideal.subset_span ⟨ULift.up i, rfl⟩
    rw [hSpan] at hx
    have hfx : f (a i) = 0 := RingHom.mem_ker.mp hx
    change e (f (a i)) = 0
    rw [hfx, map_zero]
  let E := equationIdealPointConormalIso (e := e) a hSpan
  let b' := b.map E.symm
  have hAct (x : K ⊗[R] Ideal.span (Set.range (finEquations a))) :
      E (equationIdealPointAction K σ.toRingEquiv hσ a hIdeal x) =
        pointConormalAutomorphism σ hp hi (E x) :=
    DFunLike.congr_fun (equationIdealPointConormalIso_intertwines a σ hSpan hp hi) x
  apply groundFieldPointTorEulerTrace_eq_nativeConormalProd K a σ.toRingEquiv hσ ha hZero hIdeal b' w
  intro i
  apply E.injective
  change E (equationIdealPointAction K σ.toRingEquiv hσ a hIdeal (E.symm (b i))) =
    E (w i • E.symm (b i))
  rw [hAct, map_smul, E.apply_symm_apply, hWeight]

end QtSelection.Geometry.Koszul
