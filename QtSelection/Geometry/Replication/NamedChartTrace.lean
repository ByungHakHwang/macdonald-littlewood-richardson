import QtSelection.Geometry.Replication.NamedChartDerivation
import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartTraceDerivation
import QtSelection.Geometry.MonomialTangent.TraceBridge.Intrinsic
import QtSelection.Geometry.MonomialTangent.TracePairingDiagram

/-!
# The trace isometry at a diagram point

The intrinsic pairing is independent of the chosen Ferrers basis. In the
chart indexed by the diagram's cells it is the monomial trace pairing.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialChart MonomialChart.Representable MonomialTangent RowPolynomials TraceBridge
open QuadraticChart (PlaneVar)


section Basis

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {w : ι → ℕ × ℕ}

local notation "A" => MvPolynomial PlaneVar K

private def tangentOfIdealEq (J L : Ideal A) (h : J = L) :
    (J →ₗ[A] A ⧸ J) ≃ₗ[K] (L →ₗ[A] A ⧸ L) := by
  subst L
  exact LinearEquiv.refl K _

private theorem matrixPoint_eq_of_ideal_eq (P Q : MatrixPoint K w)
    (h : P.toOperators.ideal = Q.toOperators.ideal) : P = Q := by
  apply (MatrixPoint.equivOperators (R := K) (exponents := w)).injective
  apply (Operators.equivChartIdeal (Pi.basisFun K ι) w).injective
  exact Subtype.ext h

private theorem affineChartTraceForm_apply_tangentOfIdealEq
    {n : ℕ} (F : AffineFamily PlaneVar K n) (hF : HasMonomialBasis w F.ideal)
    (P : MatrixPoint K w) (hP : P.toOperators.ideal = F.ideal)
    (u v : P.toOperators.ideal →ₗ[A] A ⧸ P.toOperators.ideal) :
    affineChartTraceForm F hF (tangentOfIdealEq _ _ hP u) (tangentOfIdealEq _ _ hP v) =
      chartTraceFormOfLift P u v := by
  have hp : P = affineTracePoint F hF :=
    matrixPoint_eq_of_ideal_eq _ _ (hP.trans (affineTracePoint_ideal F hF).symm)
  subst P
  rw [affineChartTraceForm, LinearMap.BilinForm.congr_apply]
  change chartTraceFormOfLift (affineTracePoint F hF)
    ((tangentOfIdealEq _ _ hP).symm (tangentOfIdealEq _ _ hP u))
    ((tangentOfIdealEq _ _ hP).symm (tangentOfIdealEq _ _ hP v)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private theorem tangentOfIdealEq_trans (I J L : Ideal A)
    (hIJ : I = J) (hJL : J = L) (f : I →ₗ[A] A ⧸ I) :
    tangentOfIdealEq J L hJL (tangentOfIdealEq I J hIJ f) =
      tangentOfIdealEq I L (hIJ.trans hJL) f := by
  subst J
  subst L
  rfl

private theorem chartTraceFormOfLift_eq_of_common_family
    {κ : Type*} [Fintype κ] [DecidableEq κ] {v : κ → ℕ × ℕ}
    {n : ℕ} (F : AffineFamily PlaneVar K n)
    (P : MatrixPoint K w) (Q : MatrixPoint K v)
    (hP : P.toOperators.ideal = F.ideal) (hQ : Q.toOperators.ideal = F.ideal)
    (h : P.toOperators.ideal = Q.toOperators.ideal)
    (φ ψ : P.toOperators.ideal →ₗ[A] A ⧸ P.toOperators.ideal) :
    chartTraceFormOfLift P φ ψ =
      chartTraceFormOfLift Q (tangentOfIdealEq _ _ h φ)
        (tangentOfIdealEq _ _ h ψ) := by
  let hF₀ : HasMonomialBasis w F.ideal := hP ▸ P.toOperators.toChartIdeal.property
  let hF₁ : HasMonomialBasis v F.ideal := hQ ▸ Q.toOperators.toChartIdeal.property
  calc
    chartTraceFormOfLift P φ ψ =
        affineChartTraceForm F hF₀ (tangentOfIdealEq _ _ hP φ) (tangentOfIdealEq _ _ hP ψ) :=
      (affineChartTraceForm_apply_tangentOfIdealEq F hF₀ P hP φ ψ).symm
    _ = affineChartTraceForm F hF₁ (tangentOfIdealEq _ _ hP φ) (tangentOfIdealEq _ _ hP ψ) :=
      congrArg (fun B : LinearMap.BilinForm K (F.ideal →ₗ[A] A ⧸ F.ideal) ↦
        B (tangentOfIdealEq _ _ hP φ) (tangentOfIdealEq _ _ hP ψ))
        (affineChartTraceForm_eq_of_basis F hF₀ hF₁)
    _ = affineChartTraceForm F hF₁
        (tangentOfIdealEq _ _ hQ (tangentOfIdealEq _ _ h φ))
        (tangentOfIdealEq _ _ hQ (tangentOfIdealEq _ _ h ψ)) :=
      congrArg₂ (fun x y ↦ affineChartTraceForm F hF₁ x y)
        (tangentOfIdealEq_trans _ _ _ h hQ φ).symm
        (tangentOfIdealEq_trans _ _ _ h hQ ψ).symm
    _ = _ := affineChartTraceForm_apply_tangentOfIdealEq F hF₁ Q hQ _ _

private theorem chartTraceFormOfLift_eq_of_transport
    {κ : Type*} [Fintype κ] [DecidableEq κ] {v : κ → ℕ × ℕ}
    {n : ℕ} (F : AffineFamily PlaneVar K n)
    (P : MatrixPoint K w) (Q : MatrixPoint K v)
    (hP : P.toOperators.ideal = F.ideal) (hQ : Q.toOperators.ideal = F.ideal)
    (h : P.toOperators.ideal = Q.toOperators.ideal)
    (φ ψ : P.toOperators.ideal →ₗ[A] A ⧸ P.toOperators.ideal)
    (t u : Q.toOperators.ideal →ₗ[A] A ⧸ Q.toOperators.ideal)
    (hφ : tangentOfIdealEq _ _ h φ = t) (hψ : tangentOfIdealEq _ _ h ψ = u) :
    chartTraceFormOfLift P φ ψ = chartTraceFormOfLift Q t u :=
  (chartTraceFormOfLift_eq_of_common_family F P Q hP hQ h φ ψ).trans
    (congrArg₂ (fun x y ↦ chartTraceFormOfLift Q x y) hφ hψ)

end Basis

section Diagram

variable {K : Type*} [Field K] (μ : YoungDiagram)

local notation "A" => MvPolynomial PlaneVar K
local notation "I" => diagramIdeal K μ
local notation "J" => Ideal.map (RingEquiv.toRingHom (AlgEquiv.toRingEquiv (namedPlaneEquiv K))) I
local notation "H" => I →ₗ[Plane K] Plane K ⧸ I
local notation "P" => diagramMatrixPoint K μ

private theorem tangentOfIdealEq_eq_renameTangentFrom (L M : Ideal A)
    (hL : L = J) (hM : M = J) (t : L →ₗ[A] A ⧸ L) :
    tangentOfIdealEq L M (hL.trans hM.symm) t =
      (transportRenamedIdealTangent (namedPlaneEquiv K) I M hM).symm (transportRenamedIdealTangent (namedPlaneEquiv K) I L hL t) := by
  subst L
  subst M
  exact (LinearEquiv.symm_apply_apply _ _).symm

private theorem tangentOfIdealEq_eq_symm_of_renames (L M : Ideal A)
    (hL : L = J) (hM : M = J) (d : L →ₗ[A] A ⧸ L)
    (E : (M →ₗ[A] A ⧸ M) ≃ₗ[K] H) (t : H)
    (hE : E = transportRenamedIdealTangent (namedPlaneEquiv K) I M hM) (ht : t = transportRenamedIdealTangent (namedPlaneEquiv K) I L hL d) :
    tangentOfIdealEq L M (hL.trans hM.symm) d = E.symm t := by
  rw [hE, ht]
  exact tangentOfIdealEq_eq_renameTangentFrom μ L M hL hM d

private theorem chartTraceFormOfLift_to_renamed_trace
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ} {n : ℕ}
    (F : AffineFamily PlaneVar K n) (hF : F.ideal = J)
    (X : MatrixPoint K w) (Y : MatrixPoint K v)
    (hX : X.toOperators.ideal = J) (hY : Y.toOperators.ideal = J)
    (E : (Y.toOperators.ideal →ₗ[A] A ⧸ Y.toOperators.ideal) ≃ₗ[K] H)
    (hE : E = transportRenamedIdealTangent (namedPlaneEquiv K) I Y.toOperators.ideal hY)
    (B : LinearMap.BilinForm K H)
    (hB : ∀ s t, chartTraceFormOfLift Y (E.symm s) (E.symm t) = B s t)
    (φ ψ : X.toOperators.ideal →ₗ[A] A ⧸ X.toOperators.ideal) :
    chartTraceFormOfLift X φ ψ =
      B (transportRenamedIdealTangent (namedPlaneEquiv K) I _ hX φ) (transportRenamedIdealTangent (namedPlaneEquiv K) I _ hX ψ) := by
  let tx := transportRenamedIdealTangent (namedPlaneEquiv K) I _ hX φ
  let ty := transportRenamedIdealTangent (namedPlaneEquiv K) I _ hX ψ
  have hx : tangentOfIdealEq _ _ (hX.trans hY.symm) φ = E.symm tx :=
    tangentOfIdealEq_eq_symm_of_renames μ _ _ hX hY φ E tx hE rfl
  have hy : tangentOfIdealEq _ _ (hX.trans hY.symm) ψ = E.symm ty :=
    tangentOfIdealEq_eq_symm_of_renames μ _ _ hX hY ψ E ty hE rfl
  exact (chartTraceFormOfLift_eq_of_transport F X Y (hX.trans hF.symm) (hY.trans hF.symm)
    (hX.trans hY.symm) φ ψ _ _ hx hy).trans (hB tx ty)

private theorem namedDiagramPlane_eq : namedPlaneEquiv K = diagramPlaneEquiv K := rfl

private theorem namedDiagramMatrixPoint_ideal : (P).toOperators.ideal = J := by
  rw [namedDiagramPlane_eq (K := K)]
  exact diagramMatrixPoint_ideal K μ

private theorem diagramMatrixTangentEquiv_eq_with
    (a : Plane K ≃ₐ[K] A) (ha : a = diagramPlaneEquiv K)
    (hp : (P).toOperators.ideal = (I).map a.toRingHom) :
    diagramMatrixTangentEquiv K μ = transportRenamedIdealTangent a I _ hp := by
  subst a
  exact diagramMatrixTangentEquiv_eq_transportRenamedIdealTangent K μ

private theorem namedDiagramMatrixTangentEquiv_eq :
    diagramMatrixTangentEquiv K μ = transportRenamedIdealTangent (namedPlaneEquiv K) I _ (namedDiagramMatrixPoint_ideal μ) :=
  diagramMatrixTangentEquiv_eq_with μ _ namedDiagramPlane_eq _

private theorem chartTraceFormOfLift_diagram (s t : H) :
    chartTraceFormOfLift P ((diagramMatrixTangentEquiv K μ).symm s)
        ((diagramMatrixTangentEquiv K μ).symm t) = monomialTraceForm K μ s t := by
  let : FiniteDimensional K ((P).toOperators.ideal →ₗ[A] A ⧸ (P).toOperators.ideal) :=
    finiteDimensional_chartIdealTangent P
  unfold monomialTraceForm
  change _ = LinearMap.BilinForm.congr (diagramMatrixTangentEquiv K μ)
    (chartTraceForm P (finrank_diagramMatrixTangent K μ)) s t
  rw [LinearMap.BilinForm.congr_apply]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℕ × ℕ}
variable (e : CoordinateRing K w →ₐ[K] K)

local notation "Q" => pointOfHom e

private theorem chartTraceFormOfLift_to_monomialTrace
    (he : (Q).toOperators.ideal = J)
    (φ ψ : (Q).toOperators.ideal →ₗ[A] A ⧸ (Q).toOperators.ideal) :
    type_of% (chartTraceFormOfLift_to_renamed_trace μ (namedDiagramAffineFamily K μ)
      (namedDiagramAffineFamily_ideal (R := K) μ) Q P he (namedDiagramMatrixPoint_ideal μ)
      (diagramMatrixTangentEquiv K μ) (namedDiagramMatrixTangentEquiv_eq μ)
      (monomialTraceForm K μ) (chartTraceFormOfLift_diagram μ) φ ψ) :=
  chartTraceFormOfLift_to_renamed_trace μ (namedDiagramAffineFamily K μ)
      (namedDiagramAffineFamily_ideal (R := K) μ) Q P he (namedDiagramMatrixPoint_ideal μ)
      (diagramMatrixTangentEquiv K μ) (namedDiagramMatrixTangentEquiv_eq μ)
      (monomialTraceForm K μ) (chartTraceFormOfLift_diagram μ) φ ψ

private theorem pointedChartTraceForm_apply_equiv (d d' : PointDerivation e) :
    pointedChartTraceForm e d d' =
      chartTraceFormOfLift Q (chartDerivationIdealTangentEquiv e d)
        (chartDerivationIdealTangentEquiv e d') := by
  rw [pointedChartTraceForm, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]

/-- A chart derivation and its transported diagram tangent have the same
trace pairing, independently of the Ferrers basis of the chart. -/
theorem pointedChartTraceForm_eq_monomialTraceForm
    (he : (Q).toOperators.ideal = J) (d d' : PointDerivation e) :
    type_of% ((pointedChartTraceForm_apply_equiv e d d').trans
      (chartTraceFormOfLift_to_monomialTrace μ e he
        (chartDerivationIdealTangentEquiv e d) (chartDerivationIdealTangentEquiv e d'))) :=
  (pointedChartTraceForm_apply_equiv e d d').trans
      (chartTraceFormOfLift_to_monomialTrace μ e he
        (chartDerivationIdealTangentEquiv e d) (chartDerivationIdealTangentEquiv e d'))

theorem monomialTraceForm_namedDiagramChartDerivationEquiv
    (he : (Q).toOperators.ideal = J) (d d' : PointDerivation e) :
    monomialTraceForm K μ (namedDiagramChartDerivationEquiv μ e he d)
      (namedDiagramChartDerivationEquiv μ e he d') = pointedChartTraceForm e d d' :=
  (congrArg₂ (fun s t ↦ monomialTraceForm K μ s t)
    (namedDiagramChartDerivationEquiv_apply_transport μ e he d)
    (namedDiagramChartDerivationEquiv_apply_transport μ e he d')).trans
    (pointedChartTraceForm_eq_monomialTraceForm μ e he d d').symm

end Diagram

end QtSelection.Geometry.Replication
