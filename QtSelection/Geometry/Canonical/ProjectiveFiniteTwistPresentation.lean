import QtSelection.Geometry.Canonical.AffineQuasicoherentKernel
import QtSelection.Geometry.Canonical.ProjectiveChartPolynomial
import QtSelection.Geometry.Canonical.ProjectiveFiniteTwistGenerators
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistBiproductQuasicoherence
import QtSelection.Upstream.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeAffineSections

/-!
# Finite presentations by negative twists on projective space
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjSpace Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "U" => twistingCover R n
local notation "O₋" => negativeTwistingSheaf R n

/-- The finite type property gives finite modules of sections on all
standard projective charts. -/
theorem hasFiniteChartSections_of_isFiniteType (M : (P).Modules)
    (hM : M.IsQuasicoherent) (hFin : M.IsFiniteType) :
    HasFiniteChartSections R n M := by
  intro i
  exact moduleFinite_sections_of_isFiniteType M (U i)
    (Proj.isAffineOpen_basicOpen 𝒜 _ (ProjSpace.X_mem_one R n i.down) (by decide))

private def twistSectionFrameEquiv (d : ℕ) (i : ULift.{u} (Fin (n + 1))) :
    Γ(P, U i) ≃ₗ[Γ(P, U i)] Γ(O₋ d, U i) := by
  let s := glueFrame (negativeTwistingCocycle R n d) i
  let h : IsFrameOn s (U i) := isFrameOn_glueFrame _ i
  let φ : Γ(P, U i) →ₗ[Γ(P, U i)] Γ(O₋ d, U i) :=
    { toFun := fun c => c • s
      map_add' := fun c e => add_smul c e s
      map_smul' := fun c e => mul_smul c e s }
  refine LinearEquiv.ofBijective φ ?_
  have e : (O₋ d).presheaf.map (𝟙 (op (U i))) s = s := by
    have he := (O₋ d).presheaf.map_id (op (U i))
    exact congrArg (fun f : Γ(O₋ d, U i) ⟶ Γ(O₋ d, U i) => f s) he
  have hb := h (W := U i) le_rfl le_rfl
  change Function.Bijective (fun c : Γ(P, U i) =>
    c • (O₋ d).presheaf.map (homOfLE (le_refl (U i))).op s) at hb
  have hid : (homOfLE (le_refl (U i))).op = 𝟙 (op (U i)) := Subsingleton.elim _ _
  rw [hid, e] at hb
  exact hb

private theorem finiteTwists_hasFiniteChartSections {ι : Type u} [Fintype ι] (a : ι → ℕ) :
    HasFiniteChartSections R n (finiteSheafBiproduct (fun k => O₋ (a k))) := by
  intro i
  have : ∀ k : ι, Module.Finite Γ(P, U i) Γ(O₋ (a k), U i) :=
    fun k => Module.Finite.equiv (twistSectionFrameEquiv R n (a k) i)
  exact Module.Finite.equiv (finiteSheafSectionsEquiv (fun k => O₋ (a k)) (U i)).symm

variable [IsNoetherianRing R]

private theorem isNoetherianRing_projectiveChart (i : ULift.{u} (Fin (n + 1))) :
    IsNoetherianRing Γ(P, U i) := by
  let e := ProjectiveCech.projectiveChartPolynomialEquiv R n i.down
  let e' := Proj.basicOpenIsoAway 𝒜 _ (ProjSpace.X_mem_one R n i.down) (by decide)
  exact isNoetherianRing_of_ringEquiv _ (e.toRingEquiv.trans e'.commRingCatIsoToRingEquiv)

private theorem kernel_hasFiniteChartSections {F M : (P).Modules} (g : F ⟶ M)
    (hF : HasFiniteChartSections R n F) : HasFiniteChartSections R n (kernel g) := by
  intro i
  let A := (P).ringCatSheaf.obj.obj (op (U i))
  let ev := SheafOfModules.evaluation (P).ringCatSheaf (op (U i))
  have : IsNoetherianRing A := isNoetherianRing_projectiveChart R n i
  have : Module.Finite A (ev.obj F) := hF i
  have : IsNoetherian A (ev.obj F) := isNoetherian_of_isNoetherianRing_of_finite A _
  have hMono : Mono (ev.map (kernel.ι g)) := Functor.map_mono ev (kernel.ι g)
  let l : (ev.obj (kernel g)) →ₗ[A] (ev.obj F) := (ev.map (kernel.ι g)).hom
  have hl : Function.Injective l := (ModuleCat.mono_iff_injective _).mp hMono
  have : Module.Finite A l.range := inferInstance
  have hKer : Module.Finite A (ev.obj (kernel g)) :=
    Module.Finite.equiv (R := A) (LinearEquiv.ofInjective l hl).symm
  exact hKer

/-- A finite projective presentation by coordinate twists, with
relation exponents at least as large as all generator exponents. -/
theorem exists_finiteTwistPresentation_of_extensions (M : (P).Modules)
    (hM : M.IsQuasicoherent) (hFin : HasFiniteChartSections R n M)
    (hExt : ∀ Q : (P).Modules, Q.IsQuasicoherent → HasTwistExtensions R n Q) (D : ℕ) :
    ∃ (I J : Type u) (_ : Fintype I) (_ : Fintype J) (a : I → ℕ) (b : J → ℕ)
      (p : finiteSheafBiproduct (fun j => O₋ (b j)) ⟶ finiteSheafBiproduct (fun i => O₋ (a i)))
      (g : finiteSheafBiproduct (fun i => O₋ (a i)) ⟶ M),
      (∀ i, D ≤ a i) ∧ (∀ j, D ≤ b j) ∧ (∀ i j, a i ≤ b j) ∧
      ∃ h : p ≫ g = 0, Nonempty (IsColimit (CokernelCofork.ofπ g h)) := by
  obtain ⟨I, hI, a, g, hDa, hepi⟩ :=
    exists_finiteTwist_epi_of_extensions R n hM hFin (hExt M hM) D
  let F := finiteSheafBiproduct (fun i => O₋ (a i))
  have hF : F.IsQuasicoherent := isQuasicoherent_finiteSheafBiproduct _
  have hK : (kernel g).IsQuasicoherent := isQuasicoherent_kernel g
  let E := max D (Finset.univ.sup a)
  obtain ⟨J, hJ, b, q, hEb, hepiq⟩ := exists_finiteTwist_epi_of_extensions R n hK
    (kernel_hasFiniteChartSections R n g (finiteTwists_hasFiniteChartSections R n a))
    (hExt (kernel g) hK) E
  let p := q ≫ kernel.ι g
  have h : p ≫ g = 0 := by simp [p]
  have h₀ := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel g)
  refine ⟨I, J, hI, hJ, a, b, p, g, hDa, fun j => (le_max_left _ _).trans (hEb j),
    fun i j => ?_, h, ⟨isCokernelEpiComp h₀ q (show p = q ≫ kernel.ι g from rfl)⟩⟩
  exact (Finset.le_sup (f := a) (Finset.mem_univ i)).trans ((le_max_right _ _).trans (hEb j))

end QtSelection.Geometry.Canonical.ProjectiveSpace
