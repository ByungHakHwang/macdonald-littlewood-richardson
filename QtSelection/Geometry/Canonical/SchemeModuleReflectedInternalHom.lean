import QtSelection.Geometry.Canonical.SchemeModuleDualHom
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Reflected internal Hom complexes of scheme modules

An internal Hom into a fixed sheaf acts contravariantly on cochain complexes
after reflecting their degrees.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CochainComplex

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}}

/-- The reflected internal-Hom sheaf complex, with precomposition as its differentials. -/
def schemeModuleReflectedInternalHom (K : CochainComplex X.Modules ℤ) (N : X.Modules) :
    CochainComplex X.Modules ℤ :=
  CochainComplex.of (fun i ↦ schemeModuleInternalHom (K.X (-i)) N)
    (fun i ↦ schemeModuleInternalHomPrecomp (K.d (-(i + 1)) (-i))) (fun i ↦ by
      rw [← schemeModuleInternalHomPrecomp_comp, K.d_comp_d, schemeModuleInternalHomPrecomp_zero])

@[simp] theorem schemeModuleReflectedInternalHom_X (K : CochainComplex X.Modules ℤ)
    (N : X.Modules) (i : ℤ) : (schemeModuleReflectedInternalHom K N).X i =
      schemeModuleInternalHom (K.X (-i)) N := rfl

@[simp] theorem schemeModuleReflectedInternalHom_d (K : CochainComplex X.Modules ℤ) (N : X.Modules)
    (i : ℤ) : (schemeModuleReflectedInternalHom K N).d i (i + 1) =
      schemeModuleInternalHomPrecomp (K.d (-(i + 1)) (-i)) := by
  simp only [schemeModuleReflectedInternalHom, CochainComplex.of_d]

/-- A cochain map acts on reflected internal Hom by degreewise precomposition. -/
def schemeModuleReflectedInternalHomMap {K L : CochainComplex X.Modules ℤ}
    (f : K ⟶ L) (N : X.Modules) :
    schemeModuleReflectedInternalHom L N ⟶ schemeModuleReflectedInternalHom K N :=
  CochainComplex.ofHom (fun i ↦ schemeModuleInternalHomPrecomp (f.f (-i))) (fun i ↦ by
    let pre {A B : X.Modules} (ψ : A ⟶ B) := schemeModuleInternalHomPrecomp (N := N) ψ
    calc
      _ = pre (f.f (-i)) ≫ pre (K.d (-(i + 1)) (-i)) :=
        congrArg (pre (f.f (-i)) ≫ ·) (schemeModuleReflectedInternalHom_d K N i)
      _ = pre (K.d (-(i + 1)) (-i) ≫ f.f (-i)) :=
        (schemeModuleInternalHomPrecomp_comp _ _).symm
      _ = pre (f.f (-(i + 1)) ≫ L.d (-(i + 1)) (-i)) :=
        congrArg pre (f.comm (-(i + 1)) (-i)).symm
      _ = pre (L.d (-(i + 1)) (-i)) ≫ pre (f.f (-(i + 1))) :=
        schemeModuleInternalHomPrecomp_comp _ _
      _ = _ := congrArg (· ≫ pre (f.f (-(i + 1)))) (schemeModuleReflectedInternalHom_d L N i).symm)

@[simp] theorem schemeModuleReflectedInternalHomMap_f {K L : CochainComplex X.Modules ℤ}
    (f : K ⟶ L) (N : X.Modules) (i : ℤ) :
    (schemeModuleReflectedInternalHomMap f N).f i =
      schemeModuleInternalHomPrecomp (f.f (-i)) := rfl

@[simp] theorem schemeModuleReflectedInternalHomMap_id (K : CochainComplex X.Modules ℤ)
    (N : X.Modules) : schemeModuleReflectedInternalHomMap (𝟙 K) N =
      𝟙 (schemeModuleReflectedInternalHom K N) := by
  apply HomologicalComplex.hom_ext
  intro i
  exact schemeModuleInternalHomPrecomp_id

@[simp] theorem schemeModuleReflectedInternalHomMap_comp
    {K L M : CochainComplex X.Modules ℤ} (f : K ⟶ L) (g : L ⟶ M) (N : X.Modules) :
    schemeModuleReflectedInternalHomMap (f ≫ g) N =
      schemeModuleReflectedInternalHomMap g N ≫ schemeModuleReflectedInternalHomMap f N := by
  apply HomologicalComplex.hom_ext
  intro i
  exact schemeModuleInternalHomPrecomp_comp _ _

/-- A degreewise source isomorphism gives the corresponding reverse internal Hom isomorphism. -/
def schemeModuleInternalHomSourceIso {A B : X.Modules} (e : A ≅ B) (N : X.Modules) :
    schemeModuleInternalHom B N ≅ schemeModuleInternalHom A N :=
  (schemeModuleInternalHomFunctor N).mapIso e.op

@[simp] theorem schemeModuleInternalHomSourceIso_hom {A B : X.Modules} (e : A ≅ B)
    (N : X.Modules) : (schemeModuleInternalHomSourceIso e N).hom =
      schemeModuleInternalHomPrecomp e.hom := rfl

@[simp] theorem schemeModuleInternalHomSourceIso_inv {A B : X.Modules} (e : A ≅ B)
    (N : X.Modules) : (schemeModuleInternalHomSourceIso e N).inv =
      schemeModuleInternalHomPrecomp e.inv := rfl

@[reassoc]
theorem schemeModuleInternalHomSourceIso_naturality
    {A B C D : X.Modules} (eA : A ≅ C) (eB : B ≅ D) (f : A ⟶ B) (g : C ⟶ D)
    (h : f ≫ eB.hom = eA.hom ≫ g) (N : X.Modules) :
    (schemeModuleInternalHomSourceIso eB N).hom ≫ schemeModuleInternalHomPrecomp f =
      schemeModuleInternalHomPrecomp g ≫ (schemeModuleInternalHomSourceIso eA N).hom :=
  (schemeModuleInternalHomPrecomp_comp f eB.hom).symm.trans
    ((congrArg (schemeModuleInternalHomPrecomp (N := N)) h).trans
      (schemeModuleInternalHomPrecomp_comp eA.hom g))

theorem schemeModuleInternalHom_isZero_of_source_isZero {A : X.Modules} (h : IsZero A)
    (N : X.Modules) : IsZero (schemeModuleInternalHom A N) :=
  (schemeModuleInternalHomFunctor N).map_isZero h.op

theorem schemeModuleReflectedInternalHom_isStrictlyGE (K : CochainComplex X.Modules ℤ)
    (N : X.Modules) (b : ℤ) [K.IsStrictlyLE b] :
    (schemeModuleReflectedInternalHom K N).IsStrictlyGE (-b) := by
  rw [isStrictlyGE_iff]
  intro i hi
  exact schemeModuleInternalHom_isZero_of_source_isZero
    (K.isZero_of_isStrictlyLE b (-i) (by omega)) N

theorem schemeModuleReflectedInternalHom_isStrictlyLE (K : CochainComplex X.Modules ℤ)
    (N : X.Modules) (a : ℤ) [K.IsStrictlyGE a] :
    (schemeModuleReflectedInternalHom K N).IsStrictlyLE (-a) := by
  rw [isStrictlyLE_iff]
  intro i hi
  exact schemeModuleInternalHom_isZero_of_source_isZero
    (K.isZero_of_isStrictlyGE a (-i) (by omega)) N

end QtSelection.Geometry.Canonical
