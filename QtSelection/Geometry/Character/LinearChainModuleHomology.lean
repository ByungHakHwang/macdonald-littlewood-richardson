import QtSelection.Geometry.Character.EulerPoincare
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The categorical homology of a linear chain complex

The cycles and boundaries used for equivariant Euler–Poincaré give the
kernel and cokernel that compute Mathlib's homology. This identification
intertwines endomorphisms of the chain complex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character.LinearChain

universe u v

variable {K : Type u} [Field K] {V : ℕ → Type v} [∀ p, AddCommGroup (V p)]
  [∀ p, Module K (V p)]

variable (C : LinearChain K V)

local notation "shape" => ComplexShape.down ℕ

/-- The chain complex in the category of modules with the given differential. -/
def toChainComplex : ChainComplex (ModuleCat.{v} K) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of K (V p)) (fun p ↦ ModuleCat.ofHom (C.differential p)) (by
    intro p
    apply ModuleCat.hom_ext
    ext x
    exact C.differential_squared_zero p x)

@[simp]
theorem toChainComplex_d_succ (p : ℕ) :
    C.toChainComplex.d (p + 1) p = ModuleCat.ofHom (C.differential p) :=
  ChainComplex.of_d (fun j ↦ ModuleCat.of K (V j)) (fun j ↦ ModuleCat.ofHom (C.differential j)) p

private theorem cycles_eq_ker_outgoing (p : ℕ) :
    C.cycles p = (C.toChainComplex.dFrom p).hom.ker := by
  cases p with
  | zero =>
    have hz : ¬(shape).Rel 0 ((shape).next 0) := by
      rw [ChainComplex.next_nat_zero]
      decide
    rw [C.toChainComplex.dFrom_eq_zero hz, ModuleCat.hom_zero, LinearMap.ker_zero]
    rfl
  | succ p =>
    let e := C.toChainComplex.xNextIso (show (shape).Rel (p + 1) p from rfl)
    have he : LinearMap.ker e.hom.hom = ⊥ := LinearMap.ker_eq_bot.mpr
      ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)
    rw [← LinearMap.ker_comp_of_ker_eq_bot (C.toChainComplex.dFrom (p + 1)).hom he,
      ← ModuleCat.hom_comp, C.toChainComplex.dFrom_comp_xNextIso, toChainComplex_d_succ]
    rfl

private theorem boundaries_eq_range_incoming (p : ℕ) :
    C.boundaries p = (C.toChainComplex.dTo p).hom.range := by
  let e := C.toChainComplex.xPrevIso (show (shape).Rel (p + 1) p from rfl)
  have he : LinearMap.range e.inv.hom = ⊤ := LinearMap.range_eq_top.mpr
    ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance)
  have hd : e.inv ≫ C.toChainComplex.dTo p = C.toChainComplex.d (p + 1) p :=
    C.toChainComplex.xPrevIso_comp_dTo _
  change (ModuleCat.ofHom (C.differential p)).hom.range = _
  rw [← C.toChainComplex_d_succ, ← hd]
  change ((C.toChainComplex.dTo p).hom.comp e.inv.hom).range = (C.toChainComplex.dTo p).hom.range
  rw [LinearMap.range_comp, he, Submodule.map_top]

private abbrev cyclesInclusion (p : ℕ) :
    ModuleCat.of K (C.cycles p) ⟶ (C.toChainComplex.sc p).X₂ :=
  ModuleCat.ofHom (C.cycles p).subtype

private theorem cyclesInclusion_comp_g (p : ℕ) : C.cyclesInclusion p ≫ (C.toChainComplex.sc p).g = 0 := by
  apply ModuleCat.hom_ext
  ext z
  have hz : (z : V p) ∈ (C.toChainComplex.dFrom p).hom.ker := by
    rw [← C.cycles_eq_ker_outgoing p]
    exact z.property
  exact LinearMap.mem_ker.mp hz

private def cyclesKernel (p : ℕ) : IsLimit (KernelFork.ofι (C.cyclesInclusion p) (C.cyclesInclusion_comp_g p)) := by
  letI : Mono (C.cyclesInclusion p) := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  refine KernelFork.IsLimit.ofι' _ _ ?_
  intro W k hk
  let kLin : W →ₗ[K] V p := k.hom
  have hk' (z : W) : kLin z ∈ C.cycles p := by
    rw [C.cycles_eq_ker_outgoing]
    change (C.toChainComplex.sc p).g (k z) = 0
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hk) z
  exact ⟨ModuleCat.ofHom (kLin.codRestrict _ hk'), ModuleCat.hom_ext rfl⟩

private def cyclesIncoming (p : ℕ) : (C.toChainComplex.sc p).X₁ ⟶ ModuleCat.of K (C.cycles p) :=
  (C.cyclesKernel p).lift (KernelFork.ofι (C.toChainComplex.sc p).f (C.toChainComplex.sc p).zero)

private theorem cyclesIncoming_coe (p : ℕ) (z : (C.toChainComplex.sc p).X₁) :
    (C.cyclesIncoming p z : V p) = (C.toChainComplex.sc p).f z := by
  have h : C.cyclesIncoming p ≫ C.cyclesInclusion p = (C.toChainComplex.sc p).f :=
    (C.cyclesKernel p).fac _ WalkingParallelPair.zero
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) z

private theorem range_cyclesIncoming (p : ℕ) :
    (C.cyclesIncoming p).hom.range = C.boundariesInCycles p := by
  ext z
  change z ∈ (C.cyclesIncoming p).hom.range ↔ (z : V p) ∈ C.boundaries p
  rw [C.boundaries_eq_range_incoming p]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (C.cyclesIncoming_coe p x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext ((C.cyclesIncoming_coe p x).trans hx)⟩

private abbrev homologyProjection (p : ℕ) :
    ModuleCat.of K (C.cycles p) ⟶ ModuleCat.of K (C.homology p) :=
  ModuleCat.ofHom (C.boundariesInCycles p).mkQ

private theorem cyclesIncoming_comp_projection (p : ℕ) : C.cyclesIncoming p ≫ C.homologyProjection p = 0 := by
  apply ModuleCat.hom_ext
  ext z
  change (C.boundariesInCycles p).mkQ (C.cyclesIncoming p z) = 0
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ, ← C.range_cyclesIncoming p]
  exact LinearMap.mem_range_self _ _

private def homologyCokernel (p : ℕ) :
    IsColimit (CokernelCofork.ofπ (C.homologyProjection p) (C.cyclesIncoming_comp_projection p)) := by
  letI : Epi (C.homologyProjection p) :=
    (ModuleCat.epi_iff_surjective _).mpr (C.boundariesInCycles p).mkQ_surjective
  refine CokernelCofork.IsColimit.ofπ' _ _ ?_
  intro W q hq
  have hle : C.boundariesInCycles p ≤ q.hom.ker := by
    rw [← C.range_cyclesIncoming, LinearMap.range_le_ker_iff]
    exact ModuleCat.hom_ext_iff.mp hq
  exact ⟨ModuleCat.ofHom ((C.boundariesInCycles p).liftQ q.hom hle),
    ModuleCat.hom_ext ((C.boundariesInCycles p).liftQ_mkQ q.hom hle)⟩

private def explicitHomologyData (p : ℕ) : (C.toChainComplex.sc p).LeftHomologyData where
  K := ModuleCat.of K (C.cycles p)
  H := ModuleCat.of K (C.homology p)
  i := C.cyclesInclusion p
  π := C.homologyProjection p
  wi := C.cyclesInclusion_comp_g p
  hi := C.cyclesKernel p
  wπ := C.cyclesIncoming_comp_projection p
  hπ := C.homologyCokernel p

/-- Categorical cycles agree with the explicit cycle submodule. -/
def moduleCyclesIso (p : ℕ) : C.toChainComplex.cycles p ≅ ModuleCat.of K (C.cycles p) :=
  (C.explicitHomologyData p).cyclesIso

@[reassoc]
theorem moduleCyclesIso_hom_subtype (p : ℕ) :
    (C.moduleCyclesIso p).hom ≫ ModuleCat.ofHom (C.cycles p).subtype = C.toChainComplex.iCycles p :=
  (C.explicitHomologyData p).cyclesIso_hom_comp_i

/-- Categorical homology agrees canonically with the quotient of cycles by boundaries. -/
def moduleHomologyIso (p : ℕ) : C.toChainComplex.homology p ≅ ModuleCat.of K (C.homology p) :=
  (C.explicitHomologyData p).homologyIso

/-- The categorical projection on homology is the quotient by boundaries. -/
@[reassoc]
theorem homologyπ_moduleHomologyIso_hom (p : ℕ) :
    C.toChainComplex.homologyπ p ≫ (C.moduleHomologyIso p).hom =
      (C.moduleCyclesIso p).hom ≫ ModuleCat.ofHom (C.boundariesInCycles p).mkQ :=
  (C.explicitHomologyData p).homologyπ_comp_homologyIso_hom

namespace Action

variable {C} (F : C.Action)

/-- The given linear action as an endomorphism of the chain complex. -/
def toChainMap : C.toChainComplex ⟶ C.toChainComplex where
  f p := ModuleCat.ofHom (F.term p)
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    apply ModuleCat.hom_ext
    simp only [toChainComplex_d_succ]
    exact LinearMap.ext (F.commute j)

@[simp]
theorem toChainMap_f_hom (p : ℕ) : (F.toChainMap.f p).hom = F.term p := rfl

private def explicitHomologyMapData (p : ℕ) : ShortComplex.LeftHomologyMapData
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} K) shape p).map F.toChainMap)
    (C.explicitHomologyData p) (C.explicitHomologyData p) := by
  let S := C.toChainComplex.sc p
  let φ : S ⟶ S := (HomologicalComplex.shortComplexFunctor (ModuleCat.{v} K) shape p).map F.toChainMap
  let D := C.explicitHomologyData p
  let f : D.K ⟶ D.K := ModuleCat.ofHom (F.onCycles p)
  have hi : f ≫ D.i = D.i ≫ φ.τ₂ := ModuleCat.hom_ext rfl
  refine { φK := f, φH := ModuleCat.ofHom (F.onHomology p), commi := hi, commf' := ?_, commπ := ?_ }
  · rw [← cancel_mono D.i, Category.assoc, Category.assoc, hi, ← Category.assoc, D.f'_i]
    exact φ.comm₁₂.symm
  · apply ModuleCat.hom_ext
    rfl

/-- The categorical cycles map is the restricted linear action on cycles. -/
@[reassoc]
theorem moduleCyclesIso_naturality (p : ℕ) :
    HomologicalComplex.cyclesMap F.toChainMap p ≫ (C.moduleCyclesIso p).hom =
      (C.moduleCyclesIso p).hom ≫ ModuleCat.ofHom (F.onCycles p) :=
  (F.explicitHomologyMapData p).cyclesMap_comm

/-- Under the canonical comparison, the homology map is the action on the quotient of cycles. -/
@[reassoc]
theorem moduleHomologyIso_naturality (p : ℕ) :
    HomologicalComplex.homologyMap F.toChainMap p ≫ (C.moduleHomologyIso p).hom =
      (C.moduleHomologyIso p).hom ≫ ModuleCat.ofHom (F.onHomology p) :=
  (F.explicitHomologyMapData p).homologyMap_comm

/-- The Euler–Poincaré trace on the explicit homology equals the trace of the categorical action. -/
theorem trace_homologyMap (p : ℕ) :
    LinearMap.trace K (C.toChainComplex.homology p) (HomologicalComplex.homologyMap F.toChainMap p).hom =
      LinearMap.trace K (C.homology p) (F.onHomology p) := by
  let e := (C.moduleHomologyIso p).toLinearEquiv
  let f := (HomologicalComplex.homologyMap F.toChainMap p).hom
  have he : e.toLinearMap.comp f = (F.onHomology p).comp e.toLinearMap :=
    ModuleCat.hom_ext_iff.mp (F.moduleHomologyIso_naturality p)
  have h : e.conj f = F.onHomology p := by
    rw [LinearEquiv.conj_apply, he, LinearMap.comp_assoc]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← h, LinearMap.trace_conj']

end Action
end QtSelection.Geometry.Character.LinearChain
