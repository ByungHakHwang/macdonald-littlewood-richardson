import QtSelection.Geometry.Character.KoszulRegular
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# The finite free Koszul resolution

The augmentation to the quotient is a quasi-isomorphism for weakly regular
sequences. The resolution has the actual Koszul differential and vanishes
above the length of the sequence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits RingTheory.Sequence

namespace QtSelection.Geometry.Koszul

universe u

variable {R ι : Type u} [CommRing R] [LinearOrder ι] {n : ℕ}

@[simp]
theorem complex_d_succ (a : ι → R) (p : ℕ) :
    (complex a).d (p + 1) p = ModuleCat.ofHom (gradeBoundary a p) :=
  ChainComplex.of_d (fun j ↦ ModuleCat.of R (grade R ι j))
    (fun j ↦ ModuleCat.ofHom (gradeBoundary a j)) p

private theorem boundary_comp_augmentation (a : ι → R) :
    (complex a).d 1 0 ≫ ModuleCat.ofHom (augmentation a) = 0 := by
  rw [complex_d_succ a 0]
  apply ModuleCat.hom_ext
  ext v
  change augmentation a (gradeBoundary a 0 v) = 0
  apply LinearMap.mem_ker.mp
  rw [← range_gradeBoundary_eq_ker_augmentation]
  exact LinearMap.mem_range_self _ v

/-- The augmentation as a chain map to the quotient concentrated in degree zero. -/
def augmentationChainMap (a : ι → R) :
    complex a ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj
      (ModuleCat.of R (R ⧸ Ideal.span (Set.range a))) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom (augmentation a), boundary_comp_augmentation a⟩

@[simp]
theorem augmentationChainMap_f_zero (a : ι → R) :
    (augmentationChainMap a).f 0 = ModuleCat.ofHom (augmentation a) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private theorem augmentationChainMap_quasiIsoAt_zero (a : ι → R) :
    QuasiIsoAt (augmentationChainMap a) 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
  constructor
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range ((complex a).d 1 0).hom = LinearMap.ker ((augmentationChainMap a).f 0).hom
    rw [complex_d_succ a 0, augmentationChainMap_f_zero]
    exact range_gradeBoundary_eq_ker_augmentation a
  · let aug : ModuleCat.of R (grade R ι 0) ⟶ ModuleCat.of R (R ⧸ Ideal.span (Set.range a)) :=
      ModuleCat.ofHom (augmentation a)
    have h : Epi aug := by
      apply (ModuleCat.epi_iff_surjective aug).mpr
      change Function.Surjective (augmentation a)
      exact augmentation_surjective a
    change Epi ((augmentationChainMap a).f 0)
    exact (augmentationChainMap_f_zero a).symm ▸ h

/-- An actual Koszul complex exact in positive degrees resolves its quotient. -/
def projectiveResolutionOfExactAtSucc (a : Fin n → R)
    (ha : ∀ p : ℕ, (complex (finEquations a)).ExactAt (p + 1)) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a)))) where
  complex := complex (finEquations a)
  projective p := ModuleCat.projective_of_free (gradeBasis R (KoszulFin.{u} n) p)
  π := augmentationChainMap (finEquations a)
  quasiIso := ⟨fun p ↦ by
    cases p with
    | zero => exact augmentationChainMap_quasiIsoAt_zero (finEquations a)
    | succ p =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
      exact ha p⟩

/-- The actual augmented Koszul complex of a weakly regular sequence is a
projective resolution of its quotient. -/
def projectiveResolutionOfIsWeaklyRegular (a : Fin n → R) (ha : IsWeaklyRegular R (List.ofFn a)) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a)))) :=
  projectiveResolutionOfExactAtSucc a (complex_exactAt_succ_of_isWeaklyRegular a ha)

@[simp]
theorem projectiveResolutionOfIsWeaklyRegular_π_f_zero (a : Fin n → R)
    (ha : IsWeaklyRegular R (List.ofFn a)) :
    (projectiveResolutionOfIsWeaklyRegular a ha).π.f 0 =
      ModuleCat.ofHom (augmentation (finEquations a)) :=
  augmentationChainMap_f_zero _

/-- Every term of the projective resolution is a finite free module. -/
theorem projectiveResolutionOfIsWeaklyRegular_finite_free (a : Fin n → R)
    (ha : IsWeaklyRegular R (List.ofFn a)) (p : ℕ) :
    Module.Finite R ((projectiveResolutionOfIsWeaklyRegular a ha).complex.X p) ∧
      Module.Free R ((projectiveResolutionOfIsWeaklyRegular a ha).complex.X p) :=
  ⟨inferInstanceAs (Module.Finite R (grade R (KoszulFin.{u} n) p)),
    inferInstanceAs (Module.Free R (grade R (KoszulFin.{u} n) p))⟩

/-- Terms above the length of the Koszul sequence are zero. -/
theorem projectiveResolutionOfIsWeaklyRegular_isZero_of_lt (a : Fin n → R)
    (ha : IsWeaklyRegular R (List.ofFn a)) (p : ℕ) (hp : n < p) :
    IsZero ((projectiveResolutionOfIsWeaklyRegular a ha).complex.X p) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (grade R (KoszulFin.{u} n) p)
  refine ⟨fun x y ↦ Subtype.ext (Finsupp.ext fun s ↦ ?_)⟩
  have hs : s ∉ {t : Finset (KoszulFin.{u} n) | t.card = p} := by
    intro he
    have hcard : s.card ≤ n := by simpa using Finset.card_le_univ s
    exact hp.not_ge ((show s.card = p from he) ▸ hcard)
  rw [(Finsupp.mem_supported' R x.val).mp x.property s hs,
    (Finsupp.mem_supported' R y.val).mp y.property s hs]

end QtSelection.Geometry.Koszul
