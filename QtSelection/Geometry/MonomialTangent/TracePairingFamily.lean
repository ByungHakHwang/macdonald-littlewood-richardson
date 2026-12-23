import QtSelection.Geometry.MonomialTangent.TracePairingDiagram
import QtSelection.Geometry.Replication.TangentSubspace

/-!
# The signed trace pairing on the ambient tangent of a diagram triple
-/

noncomputable section


namespace QtSelection.Geometry.MonomialTangent

open Replication

section CoordinateForms

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] {V : ι → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
  (B : (i : ι) → LinearMap.BilinForm K (V i)) (s : ι → K)

private def sumCoordinateForms : LinearMap.BilinForm K ((i : ι) → V i) :=
  ∑ i, s i • (B i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

private theorem sumCoordinateForms_apply (x y : (i : ι) → V i) :
    sumCoordinateForms B s x y = ∑ i, s i * B i (x i) (y i) := by
  simp [sumCoordinateForms, LinearMap.sum_apply]

variable [DecidableEq ι]

private theorem sumCoordinateForms_single_left (i : ι) (x : V i) (y : (i : ι) → V i) :
    sumCoordinateForms B s (Pi.single i x) y = s i * B i x (y i) := by
  rw [sumCoordinateForms_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]

private theorem sumCoordinateForms_single_right (x : (i : ι) → V i) (i : ι) (y : V i) :
    sumCoordinateForms B s x (Pi.single i y) = s i * B i (x i) y := by
  rw [sumCoordinateForms_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]

private theorem sumCoordinateForms_nondegenerate (hs : ∀ i, s i ≠ 0)
    (hB : ∀ i, (B i).Nondegenerate) : (sumCoordinateForms B s).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    change x i = 0
    apply (hB i).1
    intro y
    exact (mul_eq_zero.mp ((sumCoordinateForms_single_right B s x i y).symm.trans
      (hx (Pi.single i y)))).resolve_left (hs i)
  · intro y hy
    funext i
    change y i = 0
    apply (hB i).2
    intro x
    exact (mul_eq_zero.mp ((sumCoordinateForms_single_left B s i x y).symm.trans
      (hy (Pi.single i x)))).resolve_left (hs i)

end CoordinateForms

variable {ι : Type*} [Fintype ι] (K : Type*) [Field K] (D : ι → YoungDiagram)

local notation "T" => DiagramTangentFamily K D
local notation "diagramForms" => fun i => monomialTraceForm K (D i)

/-- The sum of the component trace forms with specified scalar signs. -/
def familyTraceForm (s : ι → K) : LinearMap.BilinForm K T :=
  sumCoordinateForms diagramForms s

@[simp] theorem familyTraceForm_apply (s : ι → K) (x y : T) :
    familyTraceForm K D s x y = ∑ i, s i * monomialTraceForm K (D i) (x i) (y i) :=
  sumCoordinateForms_apply diagramForms s x y

theorem familyTraceForm_nondegenerate [DecidableEq ι] (s : ι → K) (hs : ∀ i, s i ≠ 0) :
    type_of% (sumCoordinateForms_nondegenerate diagramForms s hs
      (fun i => monomialTraceForm_nondegenerate K (D i))) :=
  sumCoordinateForms_nondegenerate diagramForms s hs (fun i => monomialTraceForm_nondegenerate K (D i))

/-- The output factor has negative sign in the symplectic form on the graph ambient. -/
def roleTraceSign : Role → K
  | .left | .right => 1
  | .output => -1

theorem roleTraceSign_ne_zero (i : Role) : roleTraceSign K i ≠ 0 := by
  cases i <;> simp [roleTraceSign]

end QtSelection.Geometry.MonomialTangent
