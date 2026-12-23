import QtSelection.Geometry.Canonical.AffineChartSectionSpanning
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNormalizedChart

/-!
# Native determinant generators on the common ordered Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character QuadraticChart

universe u

set_option quotPrecheck false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "b" => Spec.algebraMap R A
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "Q₂[" D "," E "]" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  (orderedNestedTensorChartBasePoint K k D E ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂[D,E]).ideal)))
local notation "R'" => nestedChartRing K D' E'
local notation "A'" => nestedOrderedChartTensorRing K D' E'
local notation "H'" => ModuleCat.of R'
  (Module.Dual R' (⋀[R']^((k + 1) + 1) (MvPolynomial PlaneVar R' ⧸ (Q₂[D',E']).ideal)))
local notation "j'" => nestedChartToGlobal K D' E' hn hm
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- A composite of an inverse, a pushed-forward inverse and an inverse acts
on a section by the three inverse maps. -/
private theorem symm_trans_map_symm_app_apply {X Y : Scheme.{u}} (p : Y ⟶ X)
    {M₁ M₄ : X.Modules} {N₁ N₂ : Y.Modules}
    (a : (Scheme.Modules.pushforward p).obj N₁ ≅ M₁) (s : N₂ ≅ N₁)
    (c : M₄ ≅ (Scheme.Modules.pushforward p).obj N₂) (U : X.Opens) (x : Γ(M₁, U)) :
    (a.symm ≪≫ (Scheme.Modules.pushforward p).mapIso s.symm ≪≫ c.symm).hom.app U x =
      c.inv.app U (s.inv.app (p ⁻¹ᵁ U) (a.inv.app U x)) := rfl

/-- The native determinant generators span all actual determinant
direct-image sections on a principal open of a Ferrers chart. -/
theorem orderedCanonicalDualChartDeterminantGenerator_span_basicOpen (r : R) :
    let U := PrimeSpectrum.basicOpen r
    Submodule.span Γ(N, j ''ᵁ U)
      (Set.range fun v ↦ ((G).restrictAppIso j U).hom
        (orderedCanonicalDualChartDeterminantGenerator K k D E U v)) = ⊤ := by
  intro U
  let f := CommRingCat.ofHom (algebraMap R A)
  let L := ModuleCat.of A (A ⊗[R] (H))
  let L₀ := (ModuleCat.restrictScalars f.hom).obj L
  let i := tildePushforwardAffineIso f L
  let s := affineDeterminantPullbackTildeIso R A (H)
  let t := orderedCanonicalDualTargetChartCoordinates K k D E
  let e : tilde L₀ ≅ (G).restrict j :=
    i.symm ≪≫ (Scheme.Modules.pushforward b).mapIso s.symm ≪≫ t.symm
  have hs := affineChartSection_span_of_tildeIso j (G) L₀ e r (fun v : L₀ ↦ v)
    (by rw [show Set.range (fun v : L₀ ↦ v) = Set.univ from Set.range_id, Submodule.span_univ])
  have hGen : (fun v : L₀ ↦ ((G).restrictAppIso j U).hom (e.hom.app U (tilde.toOpen L₀ U v))) =
      (fun v ↦ ((G).restrictAppIso j U).hom (orderedCanonicalDualChartDeterminantGenerator K k D E U v)) := by
    funext v
    have hv := tildePushforwardAffineIso_inv_toOpen f L U v
    refine congrArg (ConcreteCategory.hom ((G).restrictAppIso j U).hom)
      ((symm_trans_map_symm_app_apply (b) i s t U (tilde.toOpen L₀ U v)).trans ?_)
    exact congrArg (fun z ↦ t.inv.app U (s.inv.app ((b) ⁻¹ᵁ U) z)) hv
  rw [← hGen]
  exact hs

private theorem determinantGeneratorImage_eq {Y X : Scheme.{u}} (a : X ⟶ Y) [IsOpenImmersion a]
    (V : Y.Opens) (hV : V ≤ a.opensRange) : a ''ᵁ a ⁻¹ᵁ V = V :=
  (a.image_preimage_eq_opensRange_inf V).trans (inf_eq_right.mpr hV)

variable (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))

local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "U₁" => (j) ⁻¹ᵁ (V)
local notation "U₂" => (j') ⁻¹ᵁ (V)

/-- A first-chart determinant generator as an actual section on the common open. -/
def orderedNestedOverlapDeterminantGenerator_first (v : A ⊗[R] (H)) : Γ(G, V) :=
  (G).presheaf.map (eqToHom (determinantGeneratorImage_eq (j) (V) inf_le_left).symm).op
    (orderedCanonicalDualChartDeterminantGenerator K k D E (U₁) v)

/-- A second-chart determinant generator as an actual section on the common open. -/
def orderedNestedOverlapDeterminantGenerator_second (v : A' ⊗[R'] (H')) : Γ(G, V) :=
  (G).presheaf.map (eqToHom (determinantGeneratorImage_eq (j') (V) inf_le_right).symm).op
    (orderedCanonicalDualChartDeterminantGenerator K k D' E' (U₂) v)

private theorem orderedCanonicalDualChartDeterminantGenerator_span_of_basicOpen_eq
    (V₀ : (N).Opens) (hV : V₀ ≤ (j).opensRange) (r : R)
    (hr : (j) ⁻¹ᵁ V₀ = PrimeSpectrum.basicOpen r) :
    Submodule.span Γ(N, V₀) (Set.range fun v ↦
      (G).presheaf.map (eqToHom (determinantGeneratorImage_eq (j) V₀ hV).symm).op
        (orderedCanonicalDualChartDeterminantGenerator K k D E ((j) ⁻¹ᵁ V₀) v)) = ⊤ := by
  let gen (U : (Spec (CommRingCat.of R)).Opens) (v : A ⊗[R] (H)) : Γ(G, (j) ''ᵁ U) :=
    ((G).restrictAppIso j U).hom (orderedCanonicalDualChartDeterminantGenerator K k D E U v)
  let P (U : (Spec (CommRingCat.of R)).Opens) : Prop := Submodule.span Γ(N, (j) ''ᵁ U) (Set.range (gen U)) = ⊤
  have hSpan : P (PrimeSpectrum.basicOpen r) := orderedCanonicalDualChartDeterminantGenerator_span_basicOpen K k D E r
  have hP : P ((j) ⁻¹ᵁ V₀) := hr ▸ hSpan
  have hid (U : (Spec (CommRingCat.of R)).Opens) (x : Γ((G).restrict j, U)) :
      ((G).restrictAppIso j U).hom x = x := rfl
  have hgen : gen ((j) ⁻¹ᵁ V₀) = orderedCanonicalDualChartDeterminantGenerator K k D E ((j) ⁻¹ᵁ V₀) :=
    funext fun v ↦ hid _ _
  exact Canonical.span_map_eqToHom_eq_top (G) (determinantGeneratorImage_eq (j) V₀ hV) _
    ((congrArg (fun g ↦ Submodule.span Γ(N, (j) ''ᵁ ((j) ⁻¹ᵁ V₀)) (Set.range g) = ⊤) hgen).mp hP)

/-- The first-chart determinant generators span the entire overlap section module. -/
theorem orderedNestedOverlapDeterminantGenerator_first_span :
    Submodule.span Γ(N, V) (Set.range (orderedNestedOverlapDeterminantGenerator_first K k D E D' E')) = ⊤ := by
  have h : U₁ = PrimeSpectrum.basicOpen (nestedChartOverlapDeterminant K D E D' E') := by
    rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_opensRange, top_inf_eq,
      nestedChart_preimage_opensRange]
  exact orderedCanonicalDualChartDeterminantGenerator_span_of_basicOpen_eq K k D E (V)
    inf_le_left _ h

/-- The second-chart determinant generators span the same overlap section module. -/
theorem orderedNestedOverlapDeterminantGenerator_second_span :
    Submodule.span Γ(N, V) (Set.range (orderedNestedOverlapDeterminantGenerator_second K k D E D' E')) = ⊤ := by
  have h : U₂ = PrimeSpectrum.basicOpen (nestedChartOverlapDeterminant K D' E' D E) := by
    rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_opensRange, inf_top_eq,
      nestedChart_preimage_opensRange]
  exact orderedCanonicalDualChartDeterminantGenerator_span_of_basicOpen_eq K k D' E' (V)
    inf_le_right _ h

end QtSelection.Geometry.MonomialChart.Atlas
