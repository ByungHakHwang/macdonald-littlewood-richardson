import QtSelection.Geometry.MonomialTangent.TracePairingWeights
import QtSelection.Geometry.MonomialTangent.TracePairingFamily

/-!
# Complementary hook sectors of the signed trace pairing
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open Replication

section PairingFiniteSectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
  {L U : ι → Type*} [∀ i, AddCommMonoid (L i)] [∀ i, Module K (L i)]
  [∀ i, AddCommMonoid (U i)] [∀ i, Module K (U i)]
  {L₀ U₀ : Type*} [AddCommMonoid L₀] [Module K L₀] [AddCommMonoid U₀] [Module K U₀]
  (eL : L₀ ≃ₗ[K] ((i : ι) → L i)) (eU : U₀ ≃ₗ[K] ((i : ι) → U i))
  (e : (i : ι) → U i ≃ₗ[K] Module.Dual K (L i)) (s : ι → K) (hs : ∀ i, s i ≠ 0)

private def sumWeightedDuals : U₀ ≃ₗ[K] Module.Dual K L₀ :=
  eU.trans <| (LinearEquiv.piCongrRight fun i =>
    (e i).trans (LinearEquiv.smulOfUnit (Units.mk0 (s i) (hs i)))).trans <|
    (LinearMap.lsum K L K).trans (LinearEquiv.congrLeft K (M := K) eL.symm)

end PairingFiniteSectors

variable {ι : Type*} [Fintype ι] (K : Type*) [Field K] (D : ι → YoungDiagram)

local notation "T" => DiagramTangentFamily K D

theorem familyTraceForm_eq_zero_of_weight (s : ι → K) {d e : ℤ × ℤ} {x y : T}
    (hx : x ∈ tangentFamilySector K D d.1 d.2)
    (hy : y ∈ tangentFamilySector K D e.1 e.2) (h : d + e ≠ (-1, -1)) :
    familyTraceForm K D s x y = 0 := by
  rw [familyTraceForm_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [monomialTraceForm_eq_zero_of_weight K (D i)
    ((mem_tangentFamilySector K D _ _ x).mp hx i)
    ((mem_tangentFamilySector K D _ _ y).mp hy i) h, mul_zero]

private def familySectorEquiv (u v : ℤ) :
    tangentFamilySector K D u v ≃ₗ[K] ((i : ι) → homogeneousSector K (D i) u v) where
  toFun x i := ⟨x.val i, (mem_tangentFamilySector K D u v x.val).mp x.prop i⟩
  invFun f := ⟨fun i => (f i).val,
    (mem_tangentFamilySector K D u v _).mpr fun i => (f i).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
private theorem familySectorEquiv_val (u v : ℤ) (x : tangentFamilySector K D u v) (i : ι) :
    (familySectorEquiv K D u v x i).val = x.val i :=
  rfl

private theorem bilin_congr_args {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (B : LinearMap.BilinForm R V) {x x' y y' : V} (hx : x = x') (hy : y = y') :
    B x y = B x' y' := by
  rw [hx, hy]

section Hooks

variable (a l : ℕ) [DecidableEq ι]

local notation "L" => tangentFamilySector K D (Prod.fst (lowerWeight a l)) (Prod.snd (lowerWeight a l))
local notation "U" => tangentFamilySector K D (Prod.fst (upperWeight a l)) (Prod.snd (upperWeight a l))
private def lowerHookType (i : ι) : Type _ :=
  homogeneousSector K (D i) (lowerWeight a l).1 (lowerWeight a l).2

private def upperHookType (i : ι) : Type _ :=
  homogeneousSector K (D i) (upperWeight a l).1 (upperWeight a l).2

private instance (i : ι) : AddCommMonoid (lowerHookType K D a l i) := by
  unfold lowerHookType
  infer_instance

private instance (i : ι) : AddCommMonoid (upperHookType K D a l i) := by
  unfold upperHookType
  infer_instance

private instance (i : ι) : Module K (lowerHookType K D a l i) := by
  unfold lowerHookType
  infer_instance

private instance (i : ι) : Module K (upperHookType K D a l i) := by
  unfold upperHookType
  infer_instance

private def lowerHookFamilyEquiv : L ≃ₗ[K] ((i : ι) → lowerHookType K D a l i) :=
  familySectorEquiv K D (lowerWeight a l).1 (lowerWeight a l).2

private def upperHookFamilyEquiv : U ≃ₗ[K] ((i : ι) → upperHookType K D a l i) :=
  familySectorEquiv K D (upperWeight a l).1 (upperWeight a l).2

private def hookRoleDual (i : ι) :
    upperHookType K D a l i ≃ₗ[K] Module.Dual K (lowerHookType K D a l i) :=
  gradedUpperHookDualEquiv K (D i) a l (monomialTraceForm K (D i))
    (monomialTraceForm_nondegenerate K (D i)) (monomialTraceForm_pairsComplementaryDegrees K (D i))

omit [Fintype ι] [DecidableEq ι] in
private theorem hookRoleDual_eq (i : ι) :
    hookRoleDual K D a l i =
      gradedUpperHookDualEquiv K (D i) a l (monomialTraceForm K (D i))
        (monomialTraceForm_nondegenerate K (D i)) (monomialTraceForm_pairsComplementaryDegrees K (D i)) :=
  rfl

local notation "familyLowerEquiv" => lowerHookFamilyEquiv K D a l
local notation "familyUpperEquiv" => upperHookFamilyEquiv K D a l
local notation "familyPair" => hookRoleDual K D a l

/-- Each upper hook sector is dual to the lower sector of the same hook in
the ambient product. -/
def familyUpperHookTraceDualEquiv (s : ι → K) (hs : ∀ i, s i ≠ 0) :
    U ≃ₗ[K] Module.Dual K L :=
  sumWeightedDuals familyLowerEquiv familyUpperEquiv familyPair s hs


end Hooks

end QtSelection.Geometry.MonomialTangent
