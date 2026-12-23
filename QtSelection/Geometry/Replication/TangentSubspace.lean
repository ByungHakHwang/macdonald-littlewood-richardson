import QtSelection.Geometry.Replication.TangentGrade
import QtSelection.Geometry.MonomialTangent.WeightCount
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Subspaces of the stretched ambient tangent space

A tangent subspace preserved by horizontal multiplication contains all
horizontal residues of the original subspace if it contains the image of
pullback. If its dimension is the expected multiple, these residues fill it.
The statements use an indexed product of diagram tangent spaces, in particular
the ambient product for a triple of diagrams.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

variable {ι : Type*} (k : Type*) [Field k] (D : ι → YoungDiagram)
variable {N : ℕ} (hN : 0 < N)

/-- The ambient tangent family for an indexed collection of diagrams. -/
abbrev DiagramTangentFamily :=
  (i : ι) → diagramIdeal k (D i) →ₗ[Plane k] Plane k ⧸ diagramIdeal k (D i)

local notation "T" => DiagramTangentFamily k D
local notation "Tₙ" => DiagramTangentFamily k (fun i ↦ stretch N (D i))
local notation "x" => (X (0 : Fin 2) : Plane k)

/-- The horizontal residue decomposition on the product of the monomial tangent spaces. -/
def tangentFamilyResidueEquiv : (Fin N → T) ≃ₗ[k] Tₙ where
  toFun f i := tangentResidueEquiv k (D i) hN (fun r => f r i)
  invFun g r i := (tangentResidueEquiv k (D i) hN).symm (g i) r
  left_inv f := by
    funext r i
    simp
  right_inv g := by
    funext i
    simp
  map_add' f g := by
    funext i
    exact (tangentResidueEquiv k (D i) hN).map_add _ _
  map_smul' c f := by
    funext i
    exact (tangentResidueEquiv k (D i) hN).map_smul c _

/-- The product of the pullback tangent maps. -/
def tangentFamilyPullback : T →ₗ[k] Tₙ :=
  LinearMap.pi (fun i => (tangentPullback k (D i) hN).comp (LinearMap.proj i))

/-- The image of a single residue is the corresponding power of the horizontal
coordinate acting on the pullback. -/
theorem tangentFamilyResidueEquiv_single (r : Fin N) (φ : T) :
    tangentFamilyResidueEquiv k D hN (Pi.single r φ) = x ^ (r : ℕ) • tangentFamilyPullback k D hN φ := by
  funext i
  change tangentResidueEquiv k (D i) hN
      (fun s => (Pi.single (M := fun _ : Fin N => T) r φ s) i) =
    x ^ (r : ℕ) • tangentPullback k (D i) hN (φ i)
  have h : (fun s => (Pi.single (M := fun _ : Fin N => T) r φ s) i) = Pi.single r (φ i) := by
    funext s
    by_cases hs : s = r <;> simp [hs]
  rw [h, tangentResidueEquiv_single]

/-- The residue decomposition applied to a product of copies of a subspace. -/
def tangentReplicationMap (V : Submodule k T) : (Fin N → V) →ₗ[k] Tₙ :=
  (tangentFamilyResidueEquiv k D hN).toLinearMap.comp (LinearMap.piMap fun _ => V.subtype)

@[simp] theorem tangentReplicationMap_apply (V : Submodule k T) (f : Fin N → V) :
    tangentReplicationMap k D hN V f = tangentFamilyResidueEquiv k D hN (fun r => (f r : T)) := rfl

/-- The subspace spanned by the images of all residues of the original subspace. -/
def replicatedTangentSubspace (V : Submodule k T) : Submodule k Tₙ :=
  LinearMap.range (tangentReplicationMap k D hN V)

private theorem tangentReplicationMap_injective (V : Submodule k T) :
    Function.Injective (tangentReplicationMap k D hN V) := by
  intro f g h
  have heq := (tangentFamilyResidueEquiv k D hN).injective h
  funext r
  apply Subtype.ext
  exact congrFun heq r

/-- The replicated subspace is contained in any subspace containing each residue image of `V`. -/
theorem replicatedTangentSubspace_le_of_residue (V : Submodule k T) (W : Submodule k Tₙ)
    (hResidue : ∀ (r : Fin N) (φ : T), φ ∈ V →
      tangentFamilyResidueEquiv k D hN (Pi.single r φ) ∈ W) :
    replicatedTangentSubspace k D hN V ≤ W := by
  rintro _ ⟨f, rfl⟩
  have hMem (r : Fin N) : tangentReplicationMap k D hN V (Pi.single r (f r)) ∈ W := by
    rw [tangentReplicationMap_apply]
    have h : (fun s => ((Pi.single (M := fun _ : Fin N => V) r (f r) s : V) : T)) =
        Pi.single r (f r : T) := by
      funext s
      by_cases hs : s = r <;> simp [hs]
    rw [h]
    exact hResidue r (f r) (f r).property
  have hsum := W.sum_mem (t := Finset.univ) (fun r _ => hMem r)
  rw [← map_sum, Finset.univ_sum_single] at hsum
  exact hsum

/-- The residuewise copies have dimension exactly the original dimension times
the horizontal stretch factor. -/
theorem finrank_replicatedTangentSubspace (V : Submodule k T) :
    Module.finrank k (replicatedTangentSubspace k D hN V) = N * Module.finrank k V := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let _ : Module.Free k V := Module.Free.of_divisionRing k V
  let e := LinearEquiv.ofInjective (tangentReplicationMap k D hN V)
    (tangentReplicationMap_injective k D hN V)
  change Module.finrank k (LinearMap.range (tangentReplicationMap k D hN V)) = _
  rw [← e.finrank_eq, Module.finrank, rank_fun_eq_lift_mul]
  simp [Module.finrank]

/-- Membership in the replicated subspace can be read on each original residue. -/
theorem tangentFamilyResidueEquiv_mem_replicatedTangentSubspace (V : Submodule k T)
    (f : Fin N → T) :
    tangentFamilyResidueEquiv k D hN f ∈ replicatedTangentSubspace k D hN V ↔
      ∀ r, f r ∈ V := by
  constructor
  · rintro ⟨g, hg⟩ r
    have h := (tangentFamilyResidueEquiv k D hN).injective hg
    have hr : (g r : T) = f r := congrFun h r
    exact hr ▸ (g r).property
  · intro h
    exact ⟨fun r => ⟨f r, h r⟩, rfl⟩

/-- The simultaneous bidegree sector of the ambient product. -/
def tangentFamilySector (u v : ℤ) : Submodule k T :=
  Submodule.pi Set.univ fun i => homogeneousSector k (D i) u v

@[simp] theorem mem_tangentFamilySector (u v : ℤ) (φ : T) :
    φ ∈ tangentFamilySector k D u v ↔ ∀ i, φ i ∈ homogeneousSector k (D i) u v := by
  simp [tangentFamilySector, Submodule.mem_pi]

private theorem degreeTarget_same_residue (μ : YoungDiagram)
    (r s : Fin N) (u v : ℤ) (i : GeneratorRow μ) (c : StandardCell μ)
    (h : DegreeTarget (stretch N μ) ((N : ℤ) * u + (r.val : ℤ)) v
      (stretchGeneratorRow μ hN i) (residueCellEquiv μ hN (s, c))) : s = r := by
  have hCol := h.1
  simp only [residueCellEquiv_val, rowLen_stretch, stretchGeneratorRow_val,
    Nat.cast_add, Nat.cast_mul] at hCol
  have hCol' : (s.val : ℤ) + (N : ℤ) * (c.val.2 : ℤ) =
      (r.val : ℤ) + (N : ℤ) * ((μ.rowLen i : ℤ) + u) := by
    rw [mul_add]
    linarith
  have hRem := congrArg (fun a : ℤ => a % (N : ℤ)) hCol'
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr s.isLt),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)] at hRem
  exact Fin.ext (Int.ofNat_inj.mp hRem)

private theorem tangentResidueEquiv_mem_sector_iff (μ : YoungDiagram)
    (r : Fin N) (u v : ℤ)
    (f : Fin N → (diagramIdeal k μ →ₗ[Plane k] Plane k ⧸ diagramIdeal k μ)) :
    tangentResidueEquiv k μ hN f ∈ homogeneousSector k (stretch N μ)
        ((N : ℤ) * u + (r.val : ℤ)) v ↔
      f r ∈ homogeneousSector k μ u v ∧ ∀ s, s ≠ r → f s = 0 := by
  have hSingle (hOther : ∀ s, s ≠ r → f s = 0) : f = Pi.single r (f r) := by
    funext s
    by_cases hs : s = r
    · subst s
      simp
    · simp [hs, hOther s hs]
  constructor
  · intro h
    have hOther : ∀ s, s ≠ r → f s = 0 := by
      intro s hs
      apply hom_ext_rows k μ
      intro i
      apply (quotientCoefficients k μ).injective
      funext c
      have hCoeff := (mem_homogeneousSector k (stretch N μ) _ _ _).mp h
        (stretchGeneratorRow μ hN i) (residueCellEquiv μ hN (s, c))
        (fun ht => hs (degreeTarget_same_residue hN μ r s u v i c ht))
      rw [tangentResidueEquiv_rowGenerator, quotientCoefficients_residue] at hCoeff
      simpa using hCoeff
    rw [hSingle hOther] at h
    exact ⟨(tangentResidueEquiv_single_mem_homogeneousSector k μ hN r u v _).mp h, hOther⟩
  · rintro ⟨hr, hOther⟩
    rw [hSingle hOther]
    exact (tangentResidueEquiv_single_mem_homogeneousSector k μ hN r u v _).mpr hr

/-- A bidegree of the stretched ambient tangent family lies in exactly the
horizontal residue determined by that bidegree. -/
theorem tangentFamilyResidueEquiv_mem_sector_iff (r : Fin N) (u v : ℤ) (f : Fin N → T) :
    tangentFamilyResidueEquiv k D hN f ∈
        tangentFamilySector k (fun i ↦ stretch N (D i)) ((N : ℤ) * u + (r.val : ℤ)) v ↔
      f r ∈ tangentFamilySector k D u v ∧ ∀ s, s ≠ r → f s = 0 := by
  rw [mem_tangentFamilySector, mem_tangentFamilySector]
  constructor
  · intro h
    have hi (i : ι) := (tangentResidueEquiv_mem_sector_iff k hN (D i) r u v (fun s => f s i)).mp (h i)
    exact ⟨fun i => (hi i).1, fun s hs => funext fun i => (hi i).2 s hs⟩
  · rintro ⟨hR, hOther⟩ i
    exact (tangentResidueEquiv_mem_sector_iff k hN (D i) r u v (fun s => f s i)).mpr
      ⟨hR i, fun s hs => congrFun (hOther s hs) i⟩

/-- The dimension comparison on a chosen bidegree sector is induced by the
one-residue inclusion. -/
def tangentSectorReplicationEquiv (V : Submodule k T) (W : Submodule k Tₙ)
    (hW : replicatedTangentSubspace k D hN V = W) (r : Fin N) (u v : ℤ) :
    (V ⊓ tangentFamilySector k D u v : Submodule k T) ≃ₗ[k]
      (W ⊓ tangentFamilySector k (fun i ↦ stretch N (D i))
        ((N : ℤ) * u + (r.val : ℤ)) v : Submodule k Tₙ) := by
  let V₀ := V ⊓ tangentFamilySector k D u v
  let W₀ := W ⊓ tangentFamilySector k (fun i ↦ stretch N (D i))
    ((N : ℤ) * u + (r.val : ℤ)) v
  let e := tangentFamilyResidueEquiv k D hN
  let f : V₀ →ₗ[k] Tₙ := e.toLinearMap.comp ((LinearMap.single k (fun _ : Fin N => T) r).comp V₀.subtype)
  have hMem (φ : V₀) : f φ ∈ W₀ := by
    change e (Pi.single r (φ : T)) ∈ W ∧ e (Pi.single r (φ : T)) ∈ _
    constructor
    · rw [← hW, tangentFamilyResidueEquiv_mem_replicatedTangentSubspace]
      intro s
      by_cases hs : s = r
      · subst s
        simpa using φ.property.1
      · simp [hs]
    · exact (tangentFamilyResidueEquiv_mem_sector_iff k D hN r u v _).mpr
        ⟨by simpa using φ.property.2, fun s hs => by simp [hs]⟩
  refine LinearEquiv.ofBijective (f.codRestrict W₀ hMem) ⟨?_, ?_⟩
  · intro φ ψ h
    apply Subtype.ext
    have h' : e (Pi.single r (φ : T)) = e (Pi.single r (ψ : T)) := congrArg Subtype.val h
    have hSingle := e.injective h'
    simpa using congrFun hSingle r
  · intro ψ
    let g := e.symm (ψ : Tₙ)
    have hEq : e g = (ψ : Tₙ) := e.apply_symm_apply ψ
    have hWMem : e g ∈ W := hEq ▸ ψ.property.1
    have hSector : e g ∈
        tangentFamilySector k (fun i ↦ stretch N (D i)) ((N : ℤ) * u + (r.val : ℤ)) v :=
      hEq ▸ ψ.property.2
    have hV := (tangentFamilyResidueEquiv_mem_replicatedTangentSubspace k D hN V g).mp (hW.symm ▸ hWMem)
    obtain ⟨hr, hOther⟩ := (tangentFamilyResidueEquiv_mem_sector_iff k D hN r u v g).mp hSector
    refine ⟨⟨g r, hV r, hr⟩, ?_⟩
    apply Subtype.ext
    change e (Pi.single r (g r)) = (ψ : Tₙ)
    have hSingle : Pi.single r (g r) = g := by
      funext s
      by_cases hs : s = r
      · subst s
        simp
      · simp [hs, hOther s hs]
    rw [hSingle, hEq]

/-- The lower hook-weight rank at stretched arm `N*a+e` equals the original
lower rank at arm `a`. -/
theorem finrank_lowerSector_replication (V : Submodule k T) (W : Submodule k Tₙ)
    (hW : replicatedTangentSubspace k D hN V = W) (a l : ℕ) (e : Fin N) :
    Module.finrank k (W ⊓ tangentFamilySector k (fun i ↦ stretch N (D i))
        (-((N * a + e.val + 1 : ℕ) : ℤ)) l : Submodule k Tₙ) =
      Module.finrank k (V ⊓ tangentFamilySector k D (-((a + 1 : ℕ) : ℤ)) l : Submodule k T) := by
  let r : Fin N := ⟨N - 1 - e.val, by omega⟩
  have hSum : r.val + e.val + 1 = N := by dsimp [r]; omega
  have hDeg : (N : ℤ) * (-((a + 1 : ℕ) : ℤ)) + (r.val : ℤ) =
      -((N * a + e.val + 1 : ℕ) : ℤ) := by
    have hSum' : (r.val : ℤ) + (e.val : ℤ) + 1 = N := by exact_mod_cast hSum
    push_cast
    linarith only [hSum']
  have heq := (tangentSectorReplicationEquiv k D hN V W hW r (-((a + 1 : ℕ) : ℤ)) l).finrank_eq
  rw [hDeg] at heq
  exact heq.symm

end QtSelection.Geometry.Replication
