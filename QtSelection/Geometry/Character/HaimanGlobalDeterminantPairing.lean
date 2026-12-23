import QtSelection.Geometry.Canonical.StructurePushforwardMultiplication
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomQuasicoherent
import QtSelection.Geometry.Character.HaimanTautologicalSignLine
import QtSelection.Geometry.Character.HaimanPairingOfFlat

/-!
# Alternation on the native isospectral direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Character

open Canonical Cohomology Column MonomialChart.Atlas MonomialChart.Representable

universe u v w

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section FiniteRepresentation

variable {C : Type u} [Category.{v} C] [Preadditive C] {M : C}
  {ι : Type w} [Fintype ι] [DecidableEq ι]
  (ρ : Equiv.Perm ι →* End M)

private def permutationSignedSum : M ⟶ M :=
  ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • (ρ σ).asHom

private theorem permutationSignedSum_eigen (g : Equiv.Perm ι) :
    permutationSignedSum ρ ≫ (ρ g).asHom = (Equiv.Perm.sign g : ℤ) • permutationSignedSum ρ := by
  let w (σ : Equiv.Perm ι) := (Equiv.Perm.sign σ : ℤ)
  have hw : w g * w g = 1 := congrArg Units.val (Int.units_mul_self (Equiv.Perm.sign g))
  have hm (σ : Equiv.Perm ι) : w (g * σ) = w g * w σ := by
    exact congrArg Units.val (map_mul Equiv.Perm.sign g σ)
  unfold permutationSignedSum
  rw [Preadditive.sum_comp, Finset.smul_sum]
  calc
    (∑ σ, (w σ • (ρ σ).asHom) ≫ (ρ g).asHom) =
        ∑ σ, w g • (w (g * σ) • (ρ (g * σ)).asHom) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Preadditive.zsmul_comp]
      have hρ : (ρ σ).asHom ≫ (ρ g).asHom = (ρ (g * σ)).asHom :=
        (congrArg End.asHom (map_mul ρ g σ)).symm
      rw [hρ, smul_smul, hm, ← mul_assoc, hw, one_mul]
    _ = _ := Equiv.sum_comp (Equiv.mulLeft g) (fun σ ↦ w g • (w σ • (ρ σ).asHom))

end FiniteRepresentation

section Isospectral

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n)

local notation "X" => ferrersScheme K hn
local notation "p" => isospectralToHilbert K hn
local notation "P" => isospectralStructureDirectImage K hn
local notation "S" => isospectralStructureSignSheaf K hn
local notation "ρ" => isospectralStructureDirectImageAction K hn
local notation "Σalt" => permutationSignedSum (ρ)

/-- The raw signed sum on the structure direct image, as a morphism into
its sign eigensheaf. Under the wedge-to-Vandermonde identification this
is the alternation on pure products. -/
def isospectralStructureAlternation : P ⟶ S :=
  schemeModuleSignEigensheafLift (ρ) (fun σ ↦ (Equiv.Perm.sign σ : ℤ)) (Σalt)
    (permutationSignedSum_eigen (ρ))

@[reassoc]
theorem isospectralStructureAlternation_comp_inclusion :
    isospectralStructureAlternation K hn ≫ isospectralStructureSignInclusion K hn = (Σalt) :=
  schemeModuleSignEigensheafLift_ι _ _ _ _

variable (D : FerrersIndex.{u} n)

local notation "R" => CoordinateRing K (ferrersWords D)
local notation "A" => reducedOrderedChartRing K D
local notation "j" => ferrersChartInclusion K hn D
local notation "U" => (j).opensRange
local notation "δ" => reducedOrderedChartVandermonde K D hn
local notation "eR" => isospectralSignChartScalarEquiv K hn D
local notation "eP" => isospectralStructureChartSectionsEquiv K hn D
local notation "eS" => isospectralSignChartSectionsEquiv K hn D
local notation "Alt" => isospectralStructureAlternation K hn

private theorem isospectralSignSection_chart_coe (x : Γ(S, U)) :
    ((eS) x : A) = (eP) ((isospectralStructureSignInclusion K hn).app U x) :=
  graphSignSectionsEquivOfSemilinear_apply_coe U (ρ) (fun σ ↦ (Equiv.Perm.sign σ : ℤ))
    (eR) (eP) (fun σ ↦ (reducedOrderedChartRelabel K D σ).toLinearMap)
    (isospectralStructureDirectImageAction_app_chart K hn D) x

/-- On a Ferrers chart, the native sign sum evaluates as the descended
alternating functional times the ordinary Vandermonde. -/
theorem isospectralStructureAlternation_app_chart
    (τ : A →ₗ[R] R)
    (hτ : τ.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (x : Γ(P, U)) :
    ((eS) ((Alt).app U x) : A) = τ ((eP) x) • δ := by
  rw [isospectralSignSection_chart_coe]
  have hι := congrArg (fun f : P ⟶ P ↦ f.app U x)
    (isospectralStructureAlternation_comp_inclusion K hn)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hι
  rw [hι]
  let F := schemeModuleSectionsOnOpen U
  change (eP) ((F.map (Σalt)).hom x) = _
  unfold permutationSignedSum
  simp only [Functor.map_sum, Functor.map_zsmul, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  change (∑ σ : Equiv.Perm (OrderedLabel.{u} n), (Equiv.Perm.sign σ : ℤ) •
    (eP) (((ρ) σ).asHom.app U x)) = _
  simp only [isospectralStructureDirectImageAction_app_chart]
  exact reducedOrderedChart_signedOrbit_eq_alternate_smul K D hn τ hτ ((eP) x)

/-- On actual chart sections the raw sign sum is the chart coefficient
multiplying the native Vandermonde frame. -/
theorem isospectralStructureAlternation_app_frame
    (τ : A →ₗ[R] R)
    (hτ : τ.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (x : Γ(P, U)) :
    (Alt).app U x = (eR).symm (τ ((eP) x)) • isospectralSignChartVandermonde K hn D := by
  apply (eS).injective
  apply Subtype.ext
  rw [isospectralStructureAlternation_app_chart K hn D τ hτ, map_smulₛₗ]
  change τ ((eP) x) • δ = (eR) ((eR).symm (τ ((eP) x))) •
    ((eS) (isospectralSignChartVandermonde K hn D) : A)
  rw [RingEquiv.apply_symm_apply, isospectralSignChartVandermonde_coordinate]

private theorem isospectralStructureChartSectionsEquiv_mul (x y : Γ(P, U)) :
    (eP) (structurePushforwardSectionMultiplication (p) U x y) = (eP) x * (eP) y := by
  have h : IsPullback (Spec.algebraMap R A) (isospectralChartInclusion K hn D) (j) (p) := by
    change IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) _ _ _
    rw [← reducedOrderedChartToChart_eq]
    exact (isospectralChartInclusion_isPullback K hn D).flip
  exact (graphChartSectionIso h).hom.hom.map_mul x y

variable [IsAlgClosed K]

private def isospectralSignFrameEquiv : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(S, U) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, U) Γ(S, U)
    (isospectralSignChartVandermonde K hn D)) (by
    have h := (isFrameOn_isospectralSignChartVandermonde K hn D).bijective le_rfl le_rfl
    rw [show (homOfLE (le_refl U)).op = 𝟙 _ from Subsingleton.elim _ _, (S).presheaf.map_id] at h
    exact h)

variable [Flat (isospectralToHilbert K hn)]

/-- The sign-valued pairing on actual ordered-chart sections is perfect. -/
theorem isospectralStructureSignSectionPairing_bijective (hSocle : punctualOrderedFiberSocleOne K) :
    Function.Bijective (structurePushforwardSectionProductPairing (p) (Alt) U) := by
  obtain ⟨τ, ⟨hτ, hPerfect⟩, _⟩ := reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K D hn hSocle
  let : RingHomInvPair (eR).toRingHom (eR).symm.toRingHom := RingHomInvPair.of_ringEquiv (eR)
  let : RingHomInvPair (eR).symm.toRingHom (eR).toRingHom := RingHomInvPair.of_ringEquiv_symm (eR)
  let e := isospectralSignFrameEquiv K hn D
  let er : Γ(X, U) ≃ₛₗ[(eR).toRingHom] R := (eR).toSemilinearEquiv
  let d : Γ(S, U) ≃ₛₗ[(eR).toRingHom] R := e.symm.trans er
  apply structurePushforwardSectionProductPairing_bijective_of_coordinates (p) (Alt) U
    (eR) (eP) d (splittingProductPairing τ) _ hPerfect
  intro x y
  change d ((Alt).app U (structurePushforwardSectionMultiplication (p) U x y)) =
    τ ((eP) x * (eP) y)
  rw [isospectralStructureAlternation_app_frame K hn D τ hτ, isospectralStructureChartSectionsEquiv_mul]
  change (eR) (e.symm (e ((eR).symm (τ ((eP) x * (eP) y))))) = _
  rw [e.symm_apply_apply, RingEquiv.apply_symm_apply]

omit D

/-- Multiplication followed by raw alternation is perfect with values
in any identified copy of the actual sign eigensheaf. -/
theorem isospectralStructureAlternationPairingAdjoint_isIso {N : (X).Modules}
    (e : S ≅ N) (hSocle : punctualOrderedFiberSocleOne K) :
    IsIso (structurePushforwardProductPairingAdjoint (p) ((Alt) ≫ e.hom)) := by
  let W (E : FerrersIndex.{u} n) := (ferrersChartInclusion K hn E).opensRange
  let : IsLocallyNoetherian (X) := LocallyOfFiniteType.isLocallyNoetherian (ferrersToBase K hn)
  let : (structureModule (isospectralHilbertScheme K hn)).IsQuasicoherent :=
    Cohomology.structureUnit_isQuasicoherent _
  let : (P).IsQuasicoherent := isQuasicoherent_affinePushforward (p) _
  let : N.IsQuasicoherent := (SheafOfModules.isQuasicoherent (X).ringCatSheaf).prop_of_iso e
    (isospectralStructureSignSheaf_isQuasicoherent K hn)
  let : (schemeModuleInternalHom (P) N).IsQuasicoherent :=
    finiteStructurePushforwardInternalHom_isQuasicoherent (p) N
  have hCover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    let cover := (glueData K ferrersWords (ferrersWords_hasOne hn)).openCover
    obtain ⟨E, y, hy⟩ := cover.exists_eq x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨E, y, hy⟩
  exact structurePushforwardProductPairingAdjoint_isIso_of_affineCover (p) ((Alt) ≫ e.hom) W hCover
    (fun E ↦ isAffineOpen_opensRange (ferrersChartInclusion K hn E))
    (fun E ↦ structurePushforwardSectionProductPairing_bijective_of_postcompIso (p) (Alt) e (W E)
      (isospectralStructureSignSectionPairing_bijective K hn E hSocle))

end Isospectral

section Determinant

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)

local notation "n" => (k + 1)
local notation "hn" => Nat.succ_pos k
local notation "P" => isospectralStructureDirectImage K hn
local notation "L" => ferrersTautologicalDeterminant K k
local notation "π" => isospectralToHilbert K hn
local notation "e" => ferrersTautologicalSignLineIso K k

/-- The actual alternation map from the ordered algebra into the top
exterior power of the universal family. -/
def ferrersTautologicalAlternation : P ⟶ L :=
  isospectralStructureAlternation K hn ≫ (e).inv

/-- The native determinant-valued pairing is multiplication followed by alternation. -/
def ferrersTautologicalDeterminantPairing : schemeModuleTensor P P ⟶ L :=
  structurePushforwardProductPairing (π) (ferrersTautologicalAlternation K k)

variable (D : FerrersIndex.{u} (k + 1))

local notation "U" => (ferrersChartInclusion K hn D).opensRange
local notation "eR" => isospectralSignChartScalarEquiv K hn D
local notation "eP" => isospectralStructureChartSectionsEquiv K hn D
local notation "Q" => orderedChartTautologicalQuotientAlgHom K D hn

/-- In tautological chart tensor coordinates, native alternation is exactly
the determinant functional in the basis wedge. -/
theorem ferrersTautologicalAlternation_app_quotient (z : orderedChartLabelledRing K D) :
    (ferrersTautologicalAlternation K k).app U ((eP).symm ((Q) z)) =
      (eR).symm (orderedChartAlternate K D z) • ferrersTautologicalWedgeOnChart K k D := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨τ, hτ⟩ := reducedOrderedChart_alternate_descends_charZero K D hn
  have hτz : τ ((Q) z) = orderedChartAlternate K D z := DFunLike.congr_fun hτ z
  rw [ferrersTautologicalAlternation, Hom.comp_app, ConcreteCategory.comp_apply,
    isospectralStructureAlternation_app_frame K hn D τ hτ, (eP).apply_symm_apply, hτz, Hom.app_smul]
  congr 1
  rw [← ferrersTautologicalSignLineIso_hom_frame K k D]
  change ((e).hom ≫ (e).inv).app U (ferrersTautologicalWedgeOnChart K k D) = _
  rw [Iso.hom_inv_id, Hom.id_app]
  rfl

omit D in
/-- The adjoint of the actual determinant-valued multiplication pairing is an isomorphism. -/
theorem ferrersTautologicalDeterminantPairingAdjoint_isIso
    [Flat (isospectralToHilbert K hn)] (hSocle : punctualOrderedFiberSocleOne K) :
    IsIso (schemeModuleTensorCurry (ferrersTautologicalDeterminantPairing K k)) :=
  isospectralStructureAlternationPairingAdjoint_isIso K hn (e).symm hSocle

end Determinant

end QtSelection.Geometry.Character
