import QtSelection.Geometry.Replication.MonomialConormalSectors

/-!
# Decomposition into the active hook sectors of a diagram triple
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialTangent

variable (K : Type*) [Field K] (D : Role → YoungDiagram)

local notation "T" => DiagramTangentFamily K D

/-- One of the lower or upper bidegrees of a hook occurring in the triple. -/
abbrev HookSectorIndex := (ambientHooks D) × Bool

/-- The lower sector is indexed by false, the upper sector by true. -/
def hookSectorDegree (j : HookSectorIndex D) : ℤ × ℤ :=
  if j.2 then upperWeight j.1.val.1 j.1.val.2 else lowerWeight j.1.val.1 j.1.val.2

private theorem hookSectorDegree_injective : Function.Injective (hookSectorDegree D) := by
  rintro ⟨⟨⟨a, l⟩, ha⟩, s⟩ ⟨⟨⟨a', l'⟩, ha'⟩, s'⟩ h
  cases s <;> cases s' <;>
    simp only [hookSectorDegree, Bool.false_eq_true, ite_false, ite_true, lowerWeight, upperWeight,
      Prod.mk.injEq, Nat.cast_add, Nat.cast_one] at h
  all_goals
    obtain ⟨hx, hy⟩ := h
    first
    | exfalso; omega
    | have ha₀ : a = a' := by omega
      have hl₀ : l = l' := by omega
      subst a'
      subst l'
      rfl

private theorem hookSectorDegree_mem (j : HookSectorIndex D) :
    hookSectorDegree D j ∈ tangentFamilyDegrees D := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp j.1.prop
  obtain ⟨c, hc, hj⟩ := Finset.mem_image.mp hi
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_univ i, ?_⟩
  cases hs : j.2
  · simpa [hookSectorDegree, hs, ← hj, hook, cellLowerWeight] using
      cellLowerWeight_mem_coordinateDegrees (D i) hc
  · simpa [hookSectorDegree, hs, ← hj, hook, cellUpperWeight] using
      cellUpperWeight_mem_coordinateDegrees (D i) hc

/-- The bidegree sector associated with the selected side of a hook. -/
abbrev hookTangentSector (j : HookSectorIndex D) : Submodule K T :=
  tangentFamilySector K D (hookSectorDegree D j).1 (hookSectorDegree D j).2

private theorem degreeProject_eq_zero_outside_hooks (d : ℤ × ℤ)
    (hd : d ∉ Set.range (hookSectorDegree D)) (x : T) :
    tangentFamilyDegreeProject K D d x = 0 := by
  funext i
  have hBot : homogeneousSector K (D i) d.1 d.2 = ⊥ := by
    by_contra h
    obtain ⟨c, hc, h | h⟩ := (homogeneousSector_ne_bot_iff_cell_weight K (D i) d).mp h
    · exact hd ⟨(⟨hook (D i) c, hook_mem_ambientHooks D i hc⟩, false), h⟩
    · exact hd ⟨(⟨hook (D i) c, hook_mem_ambientHooks D i hc⟩, true), h⟩
  have h : tangentFamilyDegreeProject K D d x i ∈ homogeneousSector K (D i) d.1 d.2 :=
    (degreeProject K (D i) d.1 d.2 (x i)).prop
  rw [hBot, Submodule.mem_bot] at h
  exact h

private theorem sum_hookDegreeProject (x : T) :
    ∑ j : HookSectorIndex D, tangentFamilyDegreeProject K D (hookSectorDegree D j) x = x := by
  let e : HookSectorIndex D → tangentFamilyDegrees D := fun j =>
    ⟨hookSectorDegree D j, hookSectorDegree_mem D j⟩
  have he : Function.Injective e := fun _ _ h => hookSectorDegree_injective D (congrArg Subtype.val h)
  calc
    _ = ∑ d : tangentFamilyDegrees D, tangentFamilyDegreeProject K D d.val x := by
      apply Fintype.sum_of_injective e he _ _
      · intro d hd
        apply degreeProject_eq_zero_outside_hooks K D
        rintro ⟨j, hj⟩
        exact hd ⟨j, Subtype.ext hj⟩
      · intro j
        rfl
    _ = _ := sum_tangentFamilyDegreeProject K D x

private def hookSectorSum : ((j : HookSectorIndex D) → hookTangentSector K D j) →ₗ[K] T :=
  LinearMap.lsum K _ K fun j => (hookTangentSector K D j).subtype

private theorem hookSectorSum_apply (x : (j : HookSectorIndex D) → hookTangentSector K D j) :
    hookSectorSum K D x = ∑ j, (x j : T) := by
  simp [hookSectorSum]

private theorem degreeProject_hookSectorSum (j : HookSectorIndex D)
    (x : (i : HookSectorIndex D) → hookTangentSector K D i) :
    tangentFamilyDegreeProject K D (hookSectorDegree D j) (hookSectorSum K D x) = x j := by
  rw [← tangentFamilyDegreeProjectLinear_apply, hookSectorSum_apply, map_sum]
  refine (Finset.sum_eq_single j ?_ (by simp)).trans ?_
  · intro i _ hi
    rw [tangentFamilyDegreeProjectLinear_apply,
      tangentFamilyDegreeProject_of_mem_sector K D _ _ _ (x i).prop, ite_eq_right]
    exact fun h => hi ((hookSectorDegree_injective D h).symm)
  · rw [tangentFamilyDegreeProjectLinear_apply,
      tangentFamilyDegreeProject_of_mem_sector K D _ _ _ (x j).prop, ite_eq_left rfl]

/-- The ambient tangent is the product of the sectors of the occurring hooks. -/
def hookSectorSumEquiv : ((j : HookSectorIndex D) → hookTangentSector K D j) ≃ₗ[K] T :=
  LinearEquiv.ofBijective (hookSectorSum K D)
    ⟨fun x y h => funext fun j => Subtype.ext <|
      (degreeProject_hookSectorSum K D j x).symm.trans ((congrArg
        (tangentFamilyDegreeProject K D (hookSectorDegree D j)) h).trans
          (degreeProject_hookSectorSum K D j y)),
      fun x => ⟨fun j => ⟨tangentFamilyDegreeProject K D (hookSectorDegree D j) x,
        tangentFamilyDegreeProject_mem_sector K D (hookSectorDegree D j) x⟩,
        (hookSectorSum_apply K D _).trans (sum_hookDegreeProject K D x)⟩⟩

theorem hookSectorSumEquiv_apply (x : (j : HookSectorIndex D) → hookTangentSector K D j) :
    hookSectorSumEquiv K D x = ∑ j, (x j : T) :=
  hookSectorSum_apply K D x

theorem hookSectorSumEquiv_symm_apply_val (x : T) (j : HookSectorIndex D) :
    ((hookSectorSumEquiv K D).symm x j : T) =
      tangentFamilyDegreeProject K D (hookSectorDegree D j) x := by
  have h := degreeProject_hookSectorSum K D j ((hookSectorSumEquiv K D).symm x)
  change tangentFamilyDegreeProject K D (hookSectorDegree D j)
    (hookSectorSumEquiv K D ((hookSectorSumEquiv K D).symm x)) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

end QtSelection.Geometry.Replication
