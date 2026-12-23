module

public import QtSelection.Algebra.GradedLinearKernel
public import QtSelection.Algebra.GradedFreeCoverLowerBound
public import QtSelection.Algebra.GradedBasisCoordinates
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite graded free resolutions by dimension shifting

A short exact graded free cover replaces a bounded-below finite graded
module by its graded kernel. Dimension shifting after an exact scalar
extension bounds the number of such steps until the kernel is free.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DirectSum


namespace QtSelection.Algebra

universe u v

variable {R : Type u} [CommRing R]

/-- A finite graded module whose homogeneous pieces below `lower` vanish. -/
structure FiniteGradedModule (ringGrade : ℕ → AddSubmonoid R) (lower : ℕ) where
  obj : ModuleCat.{u} R
  grade : ℕ → AddSubmonoid obj
  [decomposition : DirectSum.Decomposition grade]
  [gradedSMul : SetLike.GradedSMul ringGrade grade]
  [finite : Module.Finite R obj]
  eq_zero_of_degree_lt : ∀ {d}, d < lower → ∀ {x}, x ∈ grade d → x = 0

attribute [instance] FiniteGradedModule.decomposition FiniteGradedModule.gradedSMul
  FiniteGradedModule.finite

variable {ringGrade : ℕ → AddSubmonoid R} {lower : ℕ}

namespace FiniteGradedModule

/-- A linear map preserving the homogeneous components. -/
structure Hom (M N : FiniteGradedModule ringGrade lower) where
  toLinearMap : M.obj →ₗ[R] N.obj
  map_mem_grade : ∀ d x, x ∈ M.grade d → toLinearMap x ∈ N.grade d

namespace Hom

variable {M N L : FiniteGradedModule ringGrade lower}

/-- Composition of degree-preserving linear maps. -/
def comp (g : Hom N L) (f : Hom M N) : Hom M L where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_mem_grade d x hx := g.map_mem_grade d _ (f.map_mem_grade d x hx)

/-- The identity degree-preserving map. -/
def id (M : FiniteGradedModule ringGrade lower) : Hom M M where
  toLinearMap := LinearMap.id
  map_mem_grade _ _ hx := hx

/-- The zero degree-preserving map. -/
def zero (M N : FiniteGradedModule ringGrade lower) : Hom M N where
  toLinearMap := 0
  map_mem_grade d _ _ := (N.grade d).zero_mem

/-- A graded map, viewed as a morphism of the underlying modules. -/
def morphism (f : Hom M N) : M.obj ⟶ N.obj := ModuleCat.ofHom f.toLinearMap

@[simp]
theorem morphism_hom (f : Hom M N) : f.morphism.hom = f.toLinearMap := rfl

end Hom

/-- A finite basis together with the degree of each basis vector. -/
structure HomogeneousBasis (M : FiniteGradedModule ringGrade lower) where
  rank : ℕ
  basis : Module.Basis (Fin rank) R M.obj
  degree : Fin rank → ℕ
  mem_grade : ∀ i, basis i ∈ M.grade (degree i)

theorem HomogeneousBasis.le_degree [Nontrivial R] {M : FiniteGradedModule ringGrade lower}
    (b : HomogeneousBasis M) (i : Fin b.rank) : lower ≤ b.degree i := by
  by_contra! h
  exact b.basis.ne_zero i (M.eq_zero_of_degree_lt h (b.mem_grade i))

/-- The zero graded module with all degrees trivial. -/
def zeroModule (ringGrade : ℕ → AddSubmonoid R) (lower : ℕ) : FiniteGradedModule ringGrade lower where
  obj := ModuleCat.of R (Fin 0 → R)
  grade _ := ⊥
  decomposition :=
    { decompose' := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  gradedSMul := by
    constructor
    intro i j a x ha hx
    exact AddSubmonoid.mem_bot.mpr (Subsingleton.elim _ _)
  finite := inferInstance
  eq_zero_of_degree_lt {_} _ {_} _ := Subsingleton.elim _ _

/-- The zero module has the empty homogeneous basis. -/
def zeroBasis (ringGrade : ℕ → AddSubmonoid R) (lower : ℕ) :
    HomogeneousBasis (zeroModule ringGrade lower) where
  rank := 0
  basis := Pi.basisFun R (Fin 0)
  degree := Fin.elim0
  mem_grade i := Fin.elim0 i

/-- The entries of a graded map in homogeneous bases have degree given by
the difference of basis shifts, and vanish when that difference is negative. -/
theorem Hom.matrix_entry_mem [Decomposition ringGrade]
    {M N : FiniteGradedModule ringGrade lower} (f : Hom M N)
    (b : HomogeneousBasis M) (c : HomogeneousBasis N) (i : Fin b.rank) (j : Fin c.rank) :
    LinearMap.toMatrix b.basis c.basis f.toLinearMap j i ∈
      if c.degree j ≤ b.degree i then ringGrade (b.degree i - c.degree j) else ⊥ := by
  have hx := f.map_mem_grade _ _ (b.mem_grade i)
  have h := basisEquivFun_mem_of_homogeneous ringGrade N.grade c.degree c.basis c.mem_grade hx
  rw [LinearMap.toMatrix_apply]
  exact (mem_shiftedFreeGrade ringGrade c.degree).mp h j

section ShiftedFree

variable [SetLike.GradedMonoid ringGrade]

/-- The standard homogeneous basis with the prescribed shifts. -/
theorem basisFun_mem_shiftedFreeGrade {k : ℕ} (shift : Fin k → ℕ) (i : Fin k) :
    Pi.basisFun R (Fin k) i ∈ shiftedFreeGrade ringGrade shift (shift i) := by
  rw [Pi.basisFun_apply]
  apply single_mem_shiftedFreeGrade
  rw [ite_eq_left le_rfl, Nat.sub_self]
  exact SetLike.one_mem_graded ringGrade

/-- A degree-preserving equivalence from the shifted free module gives a
finite homogeneous basis in the target. -/
def HomogeneousBasis.ofShiftedFreeEquiv {M : FiniteGradedModule ringGrade lower} {k : ℕ}
    (shift : Fin k → ℕ) (e : (Fin k → R) ≃ₗ[R] M.obj)
    (he : ∀ d x, x ∈ shiftedFreeGrade ringGrade shift d → e x ∈ M.grade d) : HomogeneousBasis M where
  rank := k
  basis := (Pi.basisFun R (Fin k)).map e
  degree := shift
  mem_grade i := by
    rw [Module.Basis.map_apply]
    exact he _ _ (basisFun_mem_shiftedFreeGrade shift i)

section

variable [Decomposition ringGrade]

/-- The finite free module with its grading shifted by the degree of each
basis vector. -/
def shiftedFreeModule {k : ℕ} (shift : Fin k → ℕ) (hShift : ∀ i, lower ≤ shift i) :
    FiniteGradedModule ringGrade lower where
  obj := ModuleCat.of R (Fin k → R)
  grade := shiftedFreeGrade ringGrade shift
  decomposition := inferInstance
  gradedSMul := inferInstance
  finite := inferInstance
  eq_zero_of_degree_lt := by
    intro d hd x hx
    rw [shiftedFreeGrade_eq_bot_of_lt ringGrade shift hShift hd] at hx
    exact AddSubmonoid.mem_bot.mp hx

/-- The shifted free module retains its standard basis and basis degrees. -/
def shiftedFreeModuleBasis {k : ℕ} (shift : Fin k → ℕ) (hShift : ∀ i, lower ≤ shift i) :
    HomogeneousBasis (shiftedFreeModule (ringGrade := ringGrade) shift hShift) where
  rank := k
  basis := Pi.basisFun R (Fin k)
  degree := shift
  mem_grade := basisFun_mem_shiftedFreeGrade (ringGrade := ringGrade) shift

end

end ShiftedFree

/-- A short exact graded presentation with a finite homogeneous basis of the
middle term. The subobject is supplied with its inherited grading. -/
structure FreePresentation (M : FiniteGradedModule ringGrade lower) where
  syzygy : FiniteGradedModule ringGrade lower
  free : FiniteGradedModule ringGrade lower
  homogeneousBasis : HomogeneousBasis free
  inclusion : Hom syzygy free
  projection : Hom free M
  inclusion_injective : Function.Injective inclusion.toLinearMap
  projection_surjective : Function.Surjective projection.toLinearMap
  exact : Function.Exact inclusion.toLinearMap projection.toLinearMap

variable {M : FiniteGradedModule ringGrade lower}

/-- The short complex of an ungraded presentation. -/
def FreePresentation.shortComplex (P : FreePresentation M) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk P.inclusion.morphism P.projection.morphism (by
    apply ModuleCat.hom_ext
    ext x
    exact P.exact.apply_apply_eq_zero x)

private theorem shortComplex_exact_of_function_exact (S : ShortComplex (ModuleCat.{u} R))
    (h : Function.Exact S.f.hom S.g.hom) : S.Exact := by
  apply S.exact_iff_surjective_moduleCatToCycles.mpr
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (h y).mp hy
  exact ⟨x, Subtype.ext hx⟩

/-- The short exact sequence underlying a graded presentation. -/
theorem FreePresentation.shortExact (P : FreePresentation M) : P.shortComplex.ShortExact := by
  let : Mono P.shortComplex.f := (ModuleCat.mono_iff_injective P.shortComplex.f).mpr P.inclusion_injective
  let : Epi P.shortComplex.g := (ModuleCat.epi_iff_surjective P.shortComplex.g).mpr P.projection_surjective
  exact ShortComplex.ShortExact.mk (shortComplex_exact_of_function_exact P.shortComplex P.exact)

variable [IsNoetherianRing R]

/-- The actual kernel of a graded map, with the induced grading. -/
def Hom.kernel {N : FiniteGradedModule ringGrade lower} (f : Hom M N) :
    FiniteGradedModule ringGrade lower where
  obj := ModuleCat.of R f.toLinearMap.ker
  grade := gradedLinearKernelGrade M.grade f.toLinearMap
  decomposition := gradedLinearKernelDecomposition M.grade N.grade f.toLinearMap f.map_mem_grade
  gradedSMul := gradedLinearKernel_gradedSMul ringGrade M.grade f.toLinearMap
  finite := Module.Finite.of_injective f.toLinearMap.ker.subtype Subtype.val_injective
  eq_zero_of_degree_lt := by
    intro d hd x hx
    exact Subtype.ext (M.eq_zero_of_degree_lt hd hx)

/-- The degree-preserving inclusion of the kernel. -/
def Hom.kernelInclusion {N : FiniteGradedModule ringGrade lower} (f : Hom M N) : Hom f.kernel M where
  toLinearMap := f.toLinearMap.ker.subtype
  map_mem_grade _ _ hx := hx

/-- A finite homogeneous free cover gives a short exact graded presentation
using its actual kernel. -/
def FreePresentation.ofSurjective {N : FiniteGradedModule ringGrade lower}
    (b : HomogeneousBasis N) (f : Hom N M) (hf : Function.Surjective f.toLinearMap) : FreePresentation M where
  syzygy := f.kernel
  free := N
  homogeneousBasis := b
  inclusion := f.kernelInclusion
  projection := f
  inclusion_injective := Subtype.val_injective
  projection_surjective := hf
  exact y := ⟨fun h ↦ ⟨⟨y, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩

/-- A bounded-below finite graded module has a short exact finite homogeneous
free presentation with its actual graded kernel. -/
theorem nonempty_freePresentation [GradedRing ringGrade] (M : FiniteGradedModule ringGrade lower) :
    Nonempty (FreePresentation M) := by
  obtain ⟨k, shift, f, hs, hh, hShift⟩ := exists_shiftedFreeCover_of_vanishes_below (R := R) M.grade ringGrade lower
    (fun _ hd x hx ↦ M.eq_zero_of_degree_lt hd (x := x) hx)
  let p : Hom (shiftedFreeModule (ringGrade := ringGrade) shift hShift) M := ⟨f, hh⟩
  exact ⟨FreePresentation.ofSurjective (shiftedFreeModuleBasis shift hShift) p hs⟩

end FiniteGradedModule

open FiniteGradedModule

/-- A bounded exact augmented complex of finite free graded modules. -/
structure FiniteGradedFreeResolution (M : FiniteGradedModule ringGrade lower) (length : ℕ) where
  term : ℕ → FiniteGradedModule ringGrade lower
  homogeneousBasis : ∀ i, HomogeneousBasis (term i)
  differential : ∀ i, FiniteGradedModule.Hom (term (i + 1)) (term i)
  augmentation : FiniteGradedModule.Hom (term 0) M
  exact : ∀ i, Function.Exact (differential (i + 1)).toLinearMap (differential i).toLinearMap
  exact_augmentation : Function.Exact (differential 0).toLinearMap augmentation.toLinearMap
  augmentation_surjective : Function.Surjective augmentation.toLinearMap
  zero_above : ∀ i, length < i → Subsingleton (term i).obj

namespace FiniteGradedFreeResolution

variable {M : FiniteGradedModule ringGrade lower} {length : ℕ}

/-- The corresponding chain complex of ordinary modules. -/
def complex (P : FiniteGradedFreeResolution M length) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun i ↦ (P.term i).obj) (fun i ↦ (P.differential i).morphism) (by
    intro i
    apply ModuleCat.hom_ext
    ext x
    exact (P.exact i).apply_apply_eq_zero x)

@[simp]
theorem complex_X (P : FiniteGradedFreeResolution M length) (i : ℕ) :
    P.complex.X i = (P.term i).obj := rfl

@[simp]
theorem complex_d (P : FiniteGradedFreeResolution M length) (i : ℕ) :
    P.complex.d (i + 1) i = (P.differential i).morphism := by
  unfold complex
  exact ChainComplex.of_d (V := ModuleCat.{u} R) (fun j ↦ (P.term j).obj)
    (fun j ↦ (P.differential j).morphism) i

private theorem exact_at_degree {X Y Z : FiniteGradedModule ringGrade lower}
    (f : Hom X Y) (g : Hom Y Z) (h : Function.Exact f.toLinearMap g.toLinearMap)
    {d : ℕ} {y : Y.obj} (hy : y ∈ Y.grade d) :
    g.toLinearMap y = 0 ↔ ∃ x ∈ X.grade d, f.toLinearMap x = y := by
  constructor
  · intro hZero
    obtain ⟨x, hx⟩ := (h y).mp hZero
    refine ⟨decompose X.grade x d, (decompose X.grade x d).2, ?_⟩
    rw [map_component_of_preserves_grade X.grade Y.grade f.toLinearMap f.map_mem_grade, hx,
      decompose_of_mem_same Y.grade hy]
  · rintro ⟨x, _, hx⟩
    exact (h y).mpr ⟨x, hx⟩

/-- In every positive homological degree, a homogeneous cycle has a
preimage in the same homogeneous degree. -/
theorem exact_grade (P : FiniteGradedFreeResolution M length) (i : ℕ)
    {d : ℕ} {y : (P.term (i + 1)).obj} (hy : y ∈ (P.term (i + 1)).grade d) :
    (P.differential i).toLinearMap y = 0 ↔
      ∃ x ∈ (P.term (i + 2)).grade d, (P.differential (i + 1)).toLinearMap x = y :=
  exact_at_degree (P.differential (i + 1)) (P.differential i) (P.exact i) hy

/-- At the first term, the kernel of the augmentation is the degreewise
image of the first differential. -/
theorem exact_augmentation_grade (P : FiniteGradedFreeResolution M length)
    {d : ℕ} {y : (P.term 0).obj} (hy : y ∈ (P.term 0).grade d) :
    P.augmentation.toLinearMap y = 0 ↔
      ∃ x ∈ (P.term 1).grade d, (P.differential 0).toLinearMap x = y :=
  exact_at_degree (P.differential 0) P.augmentation P.exact_augmentation hy

/-- The augmentation is surjective in every internal degree. -/
theorem augmentation_surjective_grade (P : FiniteGradedFreeResolution M length)
    {d : ℕ} {y : M.obj} (hy : y ∈ M.grade d) :
    ∃ x ∈ (P.term 0).grade d, P.augmentation.toLinearMap x = y :=
  exists_homogeneous_preimage_of_surjective (P.term 0).grade M.grade P.augmentation.toLinearMap
    P.augmentation.map_mem_grade P.augmentation_surjective hy

/-- The augmentation as a chain map to the original module in degree zero. -/
def augmentationChainMap (P : FiniteGradedFreeResolution M length) :
    P.complex ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj M.obj :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨P.augmentation.morphism, by
    rw [complex_d]
    apply ModuleCat.hom_ext
    ext x
    exact P.exact_augmentation.apply_apply_eq_zero x⟩

@[simp] theorem augmentationChainMap_f_zero (P : FiniteGradedFreeResolution M length) :
    P.augmentationChainMap.f 0 = P.augmentation.morphism :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The terms of the length-zero resolution. -/
def lengthZeroTerm (M : FiniteGradedModule ringGrade lower) : ℕ → FiniteGradedModule ringGrade lower
  | 0 => M
  | _ + 1 => zeroModule ringGrade lower

/-- A finite homogeneous basis gives the resolution of length zero. -/
def ofHomogeneousBasis (B : HomogeneousBasis M) : FiniteGradedFreeResolution M 0 where
  term := lengthZeroTerm M
  homogeneousBasis
    | 0 => B
    | _ + 1 => zeroBasis ringGrade lower
  differential i := Hom.zero (lengthZeroTerm M (i + 1)) (lengthZeroTerm M i)
  augmentation := Hom.id M
  exact i := by
    intro x
    let : Subsingleton (lengthZeroTerm M (i + 1)).obj := inferInstanceAs (Subsingleton (Fin 0 → R))
    change (0 : (lengthZeroTerm M (i + 1)).obj →ₗ[R] (lengthZeroTerm M i).obj) x = 0 ↔
      x ∈ Set.range (0 : (lengthZeroTerm M (i + 2)).obj →ₗ[R] (lengthZeroTerm M (i + 1)).obj)
    constructor
    · intro _
      exact ⟨0, Subsingleton.elim _ _⟩
    · intro _
      exact rfl
  exact_augmentation := by
    intro x
    change x = 0 ↔ ∃ y : (zeroModule ringGrade lower).obj, (0 : M.obj) = x
    exact ⟨fun hx ↦ ⟨0, hx.symm⟩, fun ⟨_, hx⟩ ↦ hx.symm⟩
  augmentation_surjective := Function.surjective_id
  zero_above
    | 0, h => (Nat.lt_irrefl _ h).elim
    | _ + 1, _ => inferInstanceAs (Subsingleton (Fin 0 → R))

/-- Prepending an exact graded free cover resolves the original module. -/
def prepend (P : FreePresentation M) (Q : FiniteGradedFreeResolution P.syzygy length) :
    FiniteGradedFreeResolution M (length + 1) where
  term
    | 0 => P.free
    | i + 1 => Q.term i
  homogeneousBasis
    | 0 => P.homogeneousBasis
    | i + 1 => Q.homogeneousBasis i
  differential
    | 0 => P.inclusion.comp Q.augmentation
    | i + 1 => Q.differential i
  augmentation := P.projection
  exact
    | 0 => by
      intro y
      change P.inclusion.toLinearMap (Q.augmentation.toLinearMap y) = 0 ↔
        y ∈ Set.range (Q.differential 0).toLinearMap
      rw [← P.inclusion.toLinearMap.map_zero, P.inclusion_injective.eq_iff]
      exact Q.exact_augmentation y
    | i + 1 => Q.exact i
  exact_augmentation := by
    intro y
    change P.projection.toLinearMap y = 0 ↔ y ∈
      Set.range (P.inclusion.toLinearMap.comp Q.augmentation.toLinearMap)
    rw [P.exact y]
    change (∃ z, P.inclusion.toLinearMap z = y) ↔
      ∃ z, P.inclusion.toLinearMap (Q.augmentation.toLinearMap z) = y
    exact ⟨fun ⟨z, hz⟩ ↦ by
      obtain ⟨w, rfl⟩ := Q.augmentation_surjective z
      exact ⟨w, hz⟩, fun ⟨w, hw⟩ ↦ ⟨_, hw⟩⟩
  augmentation_surjective := P.projection_surjective
  zero_above
    | 0, h => (Nat.not_lt_zero _ h).elim
    | i + 1, h => Q.zero_above i (Nat.lt_of_succ_lt_succ h)

variable {S : Type v} [CommRing S] (F : ModuleCat.{u} R ⥤ ModuleCat.{v} S)
  [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesProjectiveObjects]

/-- A bound on the projective dimension after exact scalar extension gives
an actual bounded graded free resolution, given graded covers and descent
of a homogeneous basis in the projective case. -/
theorem nonempty_of_hasProjectiveDimensionLE
    (cover : ∀ N : FiniteGradedModule ringGrade lower, Nonempty (FreePresentation N))
    (descend : ∀ N : FiniteGradedModule ringGrade lower,
      Projective (F.obj N.obj) → Nonempty (HomogeneousBasis N))
    (M : FiniteGradedModule ringGrade lower) (d : ℕ)
    (hDim : HasProjectiveDimensionLE (F.obj M.obj) d) : Nonempty (FiniteGradedFreeResolution M d) := by
  induction d generalizing M with
  | zero =>
    obtain ⟨basis⟩ := descend M ((projective_iff_hasProjectiveDimensionLE_zero _).mpr hDim)
    exact ⟨ofHomogeneousBasis basis⟩
  | succ d ih =>
    obtain ⟨P⟩ := cover M
    have hProj : Projective (F.obj P.free.obj) :=
      F.projective_obj_of_projective (ModuleCat.projective_of_free P.homogeneousBasis.basis)
    have hShort := P.shortExact.map_of_exact F
    have hPD : HasProjectiveDimensionLE (F.obj P.syzygy.obj) d :=
      (hShort.hasProjectiveDimensionLT_X₃_iff d hProj).mp hDim
    obtain ⟨Q⟩ := ih P.syzygy hPD
    exact ⟨prepend P Q⟩

/-- A flat scalar extension bounds the length of the graded free resolution
if its projective modules descend to finite homogeneous bases. -/
theorem nonempty_of_flat_extension [GradedRing ringGrade] [IsNoetherianRing R]
    {A : Type u} [CommRing A] (f : R →+* A) (hf : f.Flat)
    (descend : ∀ N : FiniteGradedModule ringGrade lower,
      Projective ((ModuleCat.extendScalars f).obj N.obj) → Nonempty (HomogeneousBasis N))
    (M : FiniteGradedModule ringGrade lower) (d : ℕ)
    (hDim : HasProjectiveDimensionLE ((ModuleCat.extendScalars f).obj M.obj) d) :
    Nonempty (FiniteGradedFreeResolution M d) := by
  let G : ModuleCat.{u} R ⥤ ModuleCat.{u} A := ModuleCat.extendScalars f
  let : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (ModuleCat.restrictScalars.{u} f).PreservesEpimorphisms := ⟨fun g ↦
    (ModuleCat.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective g).1 inferInstance)⟩
  let : G.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms (ModuleCat.extendRestrictScalarsAdj f)
  exact nonempty_of_hasProjectiveDimensionLE G nonempty_freePresentation descend M d hDim

end FiniteGradedFreeResolution

end QtSelection.Algebra
