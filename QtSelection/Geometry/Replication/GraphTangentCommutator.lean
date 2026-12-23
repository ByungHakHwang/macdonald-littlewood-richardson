import QtSelection.Geometry.Replication.NamedCommutator
import QtSelection.Geometry.Replication.GraphTangentScale
import QtSelection.Geometry.AffineFamily.CoordinateChange.Commutator

/-!
# Horizontal multiplication of union-graph tangent maps

At a triple of monomial families the union graph is preserved by the
commutator with the strip vector field. On a homogeneous hook sector the
commutator differs from horizontal multiplication by a nonzero scalar.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent
open QuadraticChart (PlaneVar)
open MvPolynomial (C X)

universe u

variable (K : Type u) [Field K]

local notation "A" => MvPolynomial (Fin 2) K
local notation "B" => MvPolynomial PlaneVar K

section RankCast

variable (μ : YoungDiagram) {n : ℕ} (e : μ.card = n)

private def castNamedDiagramFamily : AffineFamily PlaneVar K n :=
  e ▸ namedDiagramAffineFamily K μ

local notation "F" => castNamedDiagramFamily K μ e
local notation "I" => diagramIdeal K μ
local notation "T" => I →ₗ[A] A ⧸ I

private theorem castNamedDerivation_stable (D : Derivation K A A)
    (hD : ∀ ⦃a⦄, a ∈ I → D a ∈ I) :
    ∀ ⦃b⦄, b ∈ (F).ideal → namedPlaneDerivation K D b ∈ (F).ideal := by
  subst n
  exact namedPlaneDerivation_stable K μ D hD

private def castNamedTangentHom (φ : T) : (F).ideal →ₗ[B] B ⧸ (F).ideal := by
  subst n
  exact (namedDiagramAffineFamily K μ).tangentEquiv (namedTangentFibre K μ φ)

private theorem castNamedTangentHom_family (φ : T) :
    ((F).tangentEquiv.symm (castNamedTangentHom K μ e φ)).val =
      (e ▸ namedTangentAffineFamily K μ φ : AffineFamily PlaneVar (DualNumber K) n) := by
  subst n
  exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)

private theorem castNamedTangentHom_commutator (D : Derivation K A A)
    (hD : ∀ ⦃a⦄, a ∈ I → D a ∈ I) (φ : T) :
    castNamedTangentHom K μ e (derivationCommutator D I hD φ) =
      derivationCommutator (namedPlaneDerivation K D) (F).ideal
        (castNamedDerivation_stable K μ e D hD) (castNamedTangentHom K μ e φ) := by
  subst n
  exact namedTangentFibre_commutator K μ D hD φ

end RankCast

section Graph

variable (D : Role → YoungDiagram) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
  (h : GraphDiagramSizes D n m)

/-- The tangent commutator with the strip vector field preserves membership in
the actual union graph at every monomial diagram triple. -/
theorem GlobalGraphTangentLifts.stripCommutator (i : ℕ) {φ : DiagramTangentFamily K D}
    (hφ : GlobalGraphTangentLifts K D hn hm h φ) :
    GlobalGraphTangentLifts K D hn hm h
      (fun r ↦ derivationCommutator (stripVectorField i) (diagramIdeal K (D r))
        (stripVectorField_stable_diagramIdeal K (D r) i) (φ r)) := by
  let d : Derivation K A A := stripVectorField i
  let h₁ := stripVectorField_stable_diagramIdeal K (D .left) i
  let h₂ := stripVectorField_stable_diagramIdeal K (D .right) i
  let h₃ := stripVectorField_stable_diagramIdeal K (D .output) i
  let F := castNamedDiagramFamily K (D .left) h.1
  let G := castNamedDiagramFamily K (D .right) h.2.1
  let H := castNamedDiagramFamily K (D .output) h.2.2
  let ψ₁ := castNamedTangentHom K (D .left) h.1 (φ .left)
  let ψ₂ := castNamedTangentHom K (D .right) h.2.1 (φ .right)
  let ψ₃ := castNamedTangentHom K (D .output) h.2.2 (φ .output)
  have hNamed : FactorsThroughUnionGraph (S := K) hn hm
      (F.tangentEquiv.symm ψ₁).val (G.tangentEquiv.symm ψ₂).val (H.tangentEquiv.symm ψ₃).val := by
    dsimp only [F, G, H, ψ₁, ψ₂, ψ₃]
    rw [castNamedTangentHom_family, castNamedTangentHom_family, castNamedTangentHom_family]
    exact hφ
  have hcomm := hNamed.derivationCommutator hn hm (namedPlaneDerivation K d) F G H
    (castNamedDerivation_stable K (D .left) h.1 d h₁)
    (castNamedDerivation_stable K (D .right) h.2.1 d h₂)
    (castNamedDerivation_stable K (D .output) h.2.2 d h₃) ψ₁ ψ₂ ψ₃
  dsimp only [F, G, H, ψ₁, ψ₂, ψ₃] at hcomm
  rw [← castNamedTangentHom_commutator K (D .left) h.1 d h₁,
    ← castNamedTangentHom_commutator K (D .right) h.2.1 d h₂,
    ← castNamedTangentHom_commutator K (D .output) h.2.2 d h₃,
    castNamedTangentHom_family, castNamedTangentHom_family, castNamedTangentHom_family] at hcomm
  exact hcomm

/-- On either homogeneous hook sector over a characteristic-zero field,
horizontal multiplication preserves tangent membership in the union graph. -/
theorem GlobalGraphTangentLifts.horizontalMultiple_of_hookSector [CharZero K]
    (i : ℕ) (u v : ℤ) {φ : DiagramTangentFamily K D}
    (hφ : GlobalGraphTangentLifts K D hn hm h φ)
    (hHom : ∀ r, φ r ∈ homogeneousSector K (D r) u v)
    (hSector : (u < 0 ∧ 0 ≤ v) ∨ (0 ≤ u ∧ v < 0)) :
    GlobalGraphTangentLifts K D hn hm h (fun r ↦ (X (0 : Fin 2) : A) ^ i • φ r) := by
  let c : K := (u : K) - (↑(i + 1 : ℕ) : K) * (v : K)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast stripVectorField_weight_ne_zero i u v hSector
  have hComm := hφ.stripCommutator K D hn hm h i
  have heq : (fun r ↦ derivationCommutator (stripVectorField i) (diagramIdeal K (D r))
          (stripVectorField_stable_diagramIdeal K (D r) i) (φ r)) =
      c • (fun r ↦ (X (0 : Fin 2) : A) ^ i • φ r) := by
    funext r
    rw [stripVectorField_commutator_homogeneous K (D r) i u v (φ r) (hHom r), mul_smul]
    change (C c : A) • ((X (0 : Fin 2) : A) ^ i • φ r) = c • ((X (0 : Fin 2) : A) ^ i • φ r)
    rw [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
  rw [heq] at hComm
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using GlobalGraphTangentLifts.smul hn hm D h c⁻¹ hComm

/-- Multiplication by a power of the first coordinate preserves every
homogeneous tangent triple of the actual union graph at a monomial point. -/
theorem GlobalGraphTangentLifts.horizontalMultiple [CharZero K]
    (i : ℕ) (u v : ℤ) {φ : DiagramTangentFamily K D}
    (hφ : GlobalGraphTangentLifts K D hn hm h φ)
    (hHom : ∀ r, φ r ∈ homogeneousSector K (D r) u v) :
    GlobalGraphTangentLifts K D hn hm h (fun r ↦ (X (0 : Fin 2) : A) ^ i • φ r) := by
  by_cases hSector : (u < 0 ∧ 0 ≤ v) ∨ (0 ≤ u ∧ v < 0)
  · exact hφ.horizontalMultiple_of_hookSector K D hn hm h i u v hHom hSector
  have hz : φ = 0 := by
    funext r
    have hr := hHom r
    rcases lt_or_ge u 0 with hu | hu <;> rcases lt_or_ge v 0 with hv | hv
    · rwa [homogeneousSector_eq_bot_of_neg K (D r) hu hv, Submodule.mem_bot] at hr
    · exact (hSector (Or.inl ⟨hu, hv⟩)).elim
    · exact (hSector (Or.inr ⟨hu, hv⟩)).elim
    · rwa [homogeneousSector_eq_bot_of_nonneg K (D r) hu hv, Submodule.mem_bot] at hr
  have hx : (fun r ↦ (X (0 : Fin 2) : A) ^ i • φ r) = (0 : DiagramTangentFamily K D) := by
    funext r
    simp only [hz, Pi.zero_apply, smul_zero]
  rw [hx]
  simpa only [hz] using hφ

end Graph

end QtSelection.Geometry.Replication
