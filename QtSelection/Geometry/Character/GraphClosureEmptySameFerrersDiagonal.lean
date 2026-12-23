import QtSelection.Geometry.Character.GraphClosureEmptyInputChartQuotient
import QtSelection.Geometry.Character.ClosedImmersionStalkComparison

/-!
# The empty-input diagonal on the same Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Algebra.TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u


variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => PairRing K D D
local notation "S" => Spec (CommRingCat.of A)
local notation "P" => Spec (CommRingCat.of R)
local notation "j" => ferrersChartInclusion K hn D
local notation "c" => chartPairInclusion K D D hn hn
local notation "base" => ferrersToBase K hn
local notation "diag" => emptyInputGraphDiagonal K hn

local notation "p₁" => Spec.map (CommRingCat.ofHom (includeLeftRingHom («R» := K) : A →+* R))
local notation "p₂" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (includeRight («R» := K) : A →ₐ[K] R)))

local instance : IsOpenImmersion c := (chartPairOpenCover K hn hn).map_prop (D, D)

/-- The affine diagonal on the same chart is the spectrum of tensor
multiplication. -/
abbrev emptyInputSameFerrersDiagonalChart : S ⟶ P :=
  Spec.map (CommRingCat.ofHom ((lmul' K : R →ₐ[K] A).toRingHom))

local notation "q" => emptyInputSameFerrersDiagonalChart K D

@[reassoc (attr := simp)]
private theorem diagonalChart_fst : q ≫ p₁ = 𝟙 S := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom (((lmul' K : R →ₐ[K] A).comp includeLeft).toRingHom)) = _
  rw [lmul'_comp_includeLeft]
  exact Spec.map_id _

@[reassoc (attr := simp)]
private theorem diagonalChart_snd : q ≫ p₂ = 𝟙 S := by
  rw [spec_algHom_comp, lmul'_comp_includeRight]
  exact Spec.map_id _

@[reassoc]
theorem emptyInputSameFerrersDiagonalChart_comm : q ≫ c = j ≫ diag := by
  apply pullback.hom_ext
  · simp only [Category.assoc, chartPairInclusion_fst, diagonalChart_fst_assoc,
      pullback.diagonal_fst, Category.comp_id]
  · simp only [Category.assoc, chartPairInclusion_snd, diagonalChart_snd_assoc,
      pullback.diagonal_snd, Category.comp_id]

/-- Pulling the actual empty-input graph diagonal back to the same Ferrers
chart in both factors gives the literal affine diagonal. -/
theorem emptyInputSameFerrersDiagonalChart_isPullback : IsPullback q j c diag := by
  let w := emptyInputSameFerrersDiagonalChart_comm K D hn
  let lift (s : PullbackCone c diag) : s.pt ⟶ S := s.fst ≫ p₁
  have left (s : PullbackCone c diag) : s.fst ≫ p₁ ≫ j = s.snd := by
    simpa only [Category.assoc, chartPairInclusion_fst, pullback.diagonal_fst, Category.comp_id]
      using congrArg (fun f ↦ f ≫ pullback.fst base base) s.condition
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w lift ?_ ?_ ?_)
  · intro s
    apply (cancel_mono c).mp
    rw [Category.assoc, w, ← Category.assoc, show lift s ≫ j = s.snd from
      (Category.assoc _ _ _).trans (left s)]
    exact s.condition.symm
  · intro s
    simpa only [lift, Category.assoc] using left s
  · intro s m h₁ h₂
    apply (cancel_mono j).mp
    simpa only [lift, Category.assoc, left] using h₂

/-- The normalized chart with the two distinct tensor-factor algebra
structures specified even though both factors have the same ring. -/
abbrev emptyInputHilbertSameFerrersPairChart : P ⟶ emptyInputGraphAmbient K hn :=
  @emptyInputHilbertChart K _ n D D R _ leftAlgebra rightAlgebra _ (by infer_instance) right_isScalarTower hn

/-- The normalized chart uses the two projections of the actual open chart. -/
theorem emptyInputHilbertSameFerrersPairChart_eq : emptyInputHilbertSameFerrersPairChart K D hn = c :=
  emptyInputHilbertChart_eq_chartPairInclusion K D D hn

instance emptyInputHilbertSameFerrersPairChart_isOpenImmersion :
    IsOpenImmersion (emptyInputHilbertSameFerrersPairChart K D hn) :=
  (emptyInputHilbertSameFerrersPairChart_eq K D hn).symm ▸ (inferInstance : IsOpenImmersion c)

/-- The Cartesian diagonal description also uses the normalized
empty-input chart that occurs in the ordered graph comparison. -/
theorem emptyInputHilbertSameFerrersDiagonalChart_isPullback :
    IsPullback q j (emptyInputHilbertSameFerrersPairChart K D hn) diag := by
  exact (emptyInputHilbertSameFerrersPairChart_eq K D hn).symm ▸
    emptyInputSameFerrersDiagonalChart_isPullback K D hn

/-- The actual diagonal's restriction on regular functions in this
affine chart is tensor multiplication. -/
theorem emptyInputSameFerrersDiagonalChart_sections
    (x : Γ(emptyInputGraphAmbient K hn, (c).opensRange)) :
    (graphChartSectionIso (emptyInputSameFerrersDiagonalChart_isPullback K D hn)).hom
      ((diag).app (c).opensRange x) = (lmul' K : R →ₐ[K] A) ((graphAmbientChartSectionIso (c)).hom x) := by
  let : Algebra R A := (lmul' K : R →ₐ[K] A).toRingHom.toAlgebra
  exact graphChartSectionIso_base c (emptyInputSameFerrersDiagonalChart_isPullback K D hn) x

/-- At any point of the common chart, the actual diagonal stalk map is
the prime localization of tensor multiplication in both affine coordinates. -/
abbrev emptyInputSameFerrersDiagonalChart_stalkMap (x : PrimeSpectrum (CommRingCat.of A)) :=
  exists_stalkIso_closedImmersionLocalAlgHom («A» := CommRingCat.of R) (B := CommRingCat.of A)
    (diag) (c) (j) (lmul' K : R →ₐ[K] A)
    (emptyInputSameFerrersDiagonalChart_comm K D hn) x

end QtSelection.Geometry.Character
