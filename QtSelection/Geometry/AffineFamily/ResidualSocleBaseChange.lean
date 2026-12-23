import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Annihilator submodules under extension of scalars

The socle supported at a prescribed plane point is the common kernel of
multiplication by the two coordinate differences. A finite family of
multiplication kernels commutes with flat extension of scalars.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

variable (K : Type*) [CommRing K] {A σ : Type*} [CommRing A] [Algebra K A]

/-- Elements killed by multiplication by every member of a family. -/
def annihilatorSubmodule (a : σ → A) : Submodule K A :=
  (LinearMap.pi fun i ↦ LinearMap.mulLeft K (a i)).ker

@[simp]
theorem mem_annihilatorSubmodule (a : σ → A) (z : A) :
    z ∈ annihilatorSubmodule K a ↔ ∀ i, a i * z = 0 := by
  change (fun i ↦ a i * z) = (0 : σ → A) ↔ _
  exact ⟨fun h i ↦ congrFun h i, funext⟩

/-- Transport of the common annihilator along an algebra isomorphism. -/
theorem annihilatorSubmodule_map_algEquiv {B : Type*} [CommRing B] [Algebra K B]
    (e : A ≃ₐ[K] B) (a : σ → A) :
    (annihilatorSubmodule K a).map e.toLinearMap =
      annihilatorSubmodule K (fun i ↦ e (a i)) := by
  ext z
  rw [Submodule.mem_map, mem_annihilatorSubmodule]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    simpa only [AlgEquiv.toLinearMap_apply, ← map_mul, map_zero] using
      congrArg e ((mem_annihilatorSubmodule K a x).mp hx i)
  · intro hz
    refine ⟨e.symm z, (mem_annihilatorSubmodule K a _).mpr fun i ↦ e.injective ?_,
      e.apply_symm_apply z⟩
    rw [map_mul, map_zero, e.apply_symm_apply]
    exact hz i

/-- Restrict an algebra isomorphism to the two corresponding annihilators. -/
def annihilatorSubmoduleAlgEquiv {B : Type*} [CommRing B] [Algebra K B]
    (e : A ≃ₐ[K] B) (a : σ → A) :
    annihilatorSubmodule K a ≃ₗ[K] annihilatorSubmodule K (fun i ↦ e (a i)) :=
  e.toLinearEquiv.ofSubmodules _ _ (annihilatorSubmodule_map_algEquiv K e a)

@[simp]
theorem annihilatorSubmoduleAlgEquiv_apply {B : Type*} [CommRing B] [Algebra K B]
    (e : A ≃ₐ[K] B) (a : σ → A) (z : annihilatorSubmodule K a) :
    (annihilatorSubmoduleAlgEquiv K e a z : B) = e (z : A) := rfl

section BaseChange

variable (R : Type*) [CommRing R] [Algebra K R] [Module.Flat K R] [Finite σ]

/-- The common annihilator of a finite family commutes with flat base change. -/
theorem annihilatorSubmodule_baseChange (a : σ → A) :
    (annihilatorSubmodule K a).baseChange R =
      annihilatorSubmodule R (fun i ↦ (1 : R) ⊗ₜ[K] a i) := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let f : A →ₗ[K] (σ → A) := LinearMap.pi fun i ↦ LinearMap.mulLeft K (a i)
  let e := TensorProduct.piRight K R R (fun _ : σ ↦ A)
  let f' : R ⊗[K] A →ₗ[R] (σ → R ⊗[K] A) :=
    LinearMap.pi fun i ↦ LinearMap.mulLeft R ((1 : R) ⊗ₜ[K] a i)
  have heq : e.toLinearMap.comp (f.baseChange R) = f' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r z
    rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
    change TensorProduct.piRight K R R (fun _ : σ ↦ A) (r ⊗ₜ[K] f z) = _
    rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    funext i
    change r ⊗ₜ[K] (a i * z) = ((1 : R) ⊗ₜ[K] a i) * (r ⊗ₜ[K] z)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  change (LinearMap.ker f).baseChange R = LinearMap.ker f'
  calc
    _ = (f.baseChange R).ker := (Module.Flat.ker_lTensor_eq R R f).symm
    _ = _ := by
      rw [← heq]
      ext z
      change ((f.baseChange R) z = 0) ↔ e ((f.baseChange R) z) = 0
      exact (e.map_eq_zero_iff).symm

/-- Canonical linear equivalence between the tensor of the annihilator and
the annihilator computed after flat base change. -/
def annihilatorSubmoduleBaseChangeEquiv (a : σ → A) :
    R ⊗[K] (annihilatorSubmodule K a) ≃ₗ[R]
      annihilatorSubmodule R (fun i ↦ (1 : R) ⊗ₜ[K] a i) :=
  (Submodule.toBaseChange.toLinearEquiv R (annihilatorSubmodule K a)).trans
    (LinearEquiv.ofEq _ _ (annihilatorSubmodule_baseChange K R a))

@[simp]
theorem annihilatorSubmoduleBaseChangeEquiv_tmul (a : σ → A) (r : R)
    (z : annihilatorSubmodule K a) :
    (annihilatorSubmoduleBaseChangeEquiv K R a (r ⊗ₜ[K] z) : R ⊗[K] A) =
      r ⊗ₜ[K] (z : A) := by
  simp [annihilatorSubmoduleBaseChangeEquiv]

/-- Transport the tensor of the annihilator into an isomorphic algebra. -/
def annihilatorSubmoduleBaseChangeAlongAlgEquiv {B : Type*} [CommRing B] [Algebra R B]
    (e : R ⊗[K] A ≃ₐ[R] B) (a : σ → A) :
    R ⊗[K] (annihilatorSubmodule K a) ≃ₗ[R]
      annihilatorSubmodule R (fun i ↦ e ((1 : R) ⊗ₜ[K] a i)) :=
  annihilatorSubmoduleBaseChangeEquiv K R a ≪≫ₗ
    annihilatorSubmoduleAlgEquiv R e (fun i : σ ↦ (1 : R) ⊗ₜ[K] a i)

@[simp]
theorem annihilatorSubmoduleBaseChangeAlongAlgEquiv_tmul {B : Type*} [CommRing B] [Algebra R B]
    (e : R ⊗[K] A ≃ₐ[R] B) (a : σ → A) (r : R) (z : annihilatorSubmodule K a) :
    (annihilatorSubmoduleBaseChangeAlongAlgEquiv K R e a (r ⊗ₜ[K] z) : B) =
      e (r ⊗ₜ[K] (z : A)) := by
  simp [annihilatorSubmoduleBaseChangeAlongAlgEquiv]

/-- The tensor identification with an explicitly matched coordinate family. -/
def annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq {B : Type*} [CommRing B] [Algebra R B]
    (e : R ⊗[K] A ≃ₐ[R] B) (a : σ → A) (b : σ → B)
    (h : (fun i ↦ e ((1 : R) ⊗ₜ[K] a i)) = b) :
    R ⊗[K] (annihilatorSubmodule K a) ≃ₗ[R] annihilatorSubmodule R b := by
  subst b
  exact annihilatorSubmoduleBaseChangeAlongAlgEquiv K R e a

@[simp]
theorem annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq_tmul {B : Type*} [CommRing B] [Algebra R B]
    (e : R ⊗[K] A ≃ₐ[R] B) (a : σ → A) (b : σ → B)
    (h : (fun i ↦ e ((1 : R) ⊗ₜ[K] a i)) = b)
    (r : R) (z : annihilatorSubmodule K a) :
    (annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq K R e a b h (r ⊗ₜ[K] z) : B) =
      e (r ⊗ₜ[K] (z : A)) := by
  subst b
  exact annihilatorSubmoduleBaseChangeAlongAlgEquiv_tmul K R e a r z

end BaseChange

/-- The scalar extension of an annihilator over a field is a split submodule
in every scalar extension of the ambient algebra. -/
theorem annihilatorSubmoduleBaseChange_exists_retraction {k A₀ B : Type*} [Field k]
    [CommRing A₀] [Algebra k A₀] (T : Type*) [CommRing T] [Algebra k T]
    [CommRing B] [Algebra T B] [Finite σ] (e : T ⊗[k] A₀ ≃ₐ[T] B)
    (a : σ → A₀) (b : σ → B) (h : (fun i ↦ e ((1 : T) ⊗ₜ[k] a i)) = b) :
    ∃ p : B →ₗ[T] annihilatorSubmodule T b, p.comp (annihilatorSubmodule T b).subtype = LinearMap.id := by
  let : Algebra k B := ((algebraMap T B).comp (algebraMap k T)).toAlgebra
  let : IsScalarTower k T B := IsScalarTower.of_algebraMap_eq' rfl
  let H := annihilatorSubmodule k a
  obtain ⟨r, hr⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  let q := e.toLinearEquiv
  let eH := annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq k T e a b h
  have he : (annihilatorSubmodule T b).subtype.comp eH.toLinearMap =
      q.toLinearMap.comp (H.subtype.baseChange T) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s z
    exact annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq_tmul k T e a b h s z
  refine ⟨eH.toLinearMap.comp ((r.baseChange T).comp q.symm.toLinearMap), ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := eH.surjective z
  change eH (r.baseChange T (q.symm (eH x : B))) = eH x
  have hx := LinearMap.congr_fun he x
  change (eH x : B) = q (H.subtype.baseChange T x) at hx
  rw [hx, q.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hr,
    LinearMap.baseChange_id, LinearMap.id_apply]

end QtSelection.Geometry.AffineFamily
