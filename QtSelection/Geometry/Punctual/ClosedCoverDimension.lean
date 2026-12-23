module

public import Mathlib.Topology.KrullDimension

/-!
# Krull dimension of finite closed covers
-/

public section

namespace QtSelection.Geometry.Punctual

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

private theorem irreducible_preimage_subtype_of_subset {C S : Set X} (hC : IsIrreducible C)
    (hCS : C ⊆ S) : IsIrreducible (Subtype.val ⁻¹' C : Set S) := by
  let : IrreducibleSpace C := Subtype.irreducibleSpace hC
  let f : C → S := fun z ↦ ⟨z.val, hCS z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hImage := (IrreducibleSpace.isIrreducible_univ C).image f hf.continuousOn
  have hRange : f '' univ = (Subtype.val ⁻¹' C : Set S) := by
    ext x
    constructor
    · rintro ⟨z, _, rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, mem_univ _, Subtype.ext rfl⟩
  exact hRange ▸ hImage

private theorem height_irreducibleClosed_le_subspace {Z : IrreducibleCloseds X} {S : Set X}
    (hZS : (Z : Set X) ⊆ S) : (Order.height Z : WithBot ENat) ≤ topologicalKrullDim S := by
  let f (W : Set.Iic Z) : IrreducibleCloseds S :=
    ⟨Subtype.val ⁻¹' (W.val : Set X), irreducible_preimage_subtype_of_subset W.val.isIrreducible
      (W.property.trans hZS), W.val.isClosed.preimage continuous_subtype_val⟩
  have hImage (W : Set.Iic Z) : Subtype.val '' (f W : Set S) = (W.val : Set X) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x, hZS (W.property hx)⟩, hx, rfl⟩
  have hInj : Function.Injective f := by
    intro U V hUV
    apply Subtype.ext
    apply IrreducibleCloseds.ext
    rw [← hImage U, ← hImage V, hUV]
  have hMono : Monotone f := by
    intro U V hUV
    change (Subtype.val ⁻¹' (U.val : Set X) : Set S) ⊆ Subtype.val ⁻¹' (V.val : Set X)
    exact Set.preimage_mono (show (U.val : Set X) ⊆ (V.val : Set X) from hUV)
  rw [Order.height_eq_krullDim_Iic, topologicalKrullDim]
  exact Order.krullDim_le_of_strictMono f (hMono.strictMono_of_injective hInj)

/-- The dimension of a space covered by finitely many closed subsets is
the supremum of the dimensions of those subsets. -/
theorem topologicalKrullDim_eq_iSup_of_finite_closedCover {ι : Type*} [Fintype ι]
    (S : ι → Set X) (hClosed : ∀ i, IsClosed (S i)) (hCover : ⋃ i, S i = univ) :
    topologicalKrullDim X = ⨆ i, topologicalKrullDim (S i) := by
  classical
  refine le_antisymm ?_ (iSup_le fun i ↦ topologicalKrullDim_subspace_le X (S i))
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_height]
  refine iSup_le fun Z ↦ ?_
  let F := Finset.univ.image S
  have hUnion : ⋃₀ (F : Set (Set X)) = univ := by
    rw [show (F : Set (Set X)) = Set.range S from by simp [F], Set.sUnion_range, hCover]
  have hFClosed (V : Set X) (hV : V ∈ F) : IsClosed V := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
    exact hClosed i
  have hCovered : (Z : Set X) ⊆ ⋃₀ (F : Set (Set X)) := by
    rw [hUnion]
    exact subset_univ _
  obtain ⟨V, hV, hSub⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible F hFClosed hCovered
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
  exact (height_irreducibleClosed_le_subspace hSub).trans (le_iSup (fun i ↦ topologicalKrullDim (S i)) i)

/-- The dimension of the union of finitely many closed subsets is the
supremum of their dimensions. -/
theorem topologicalKrullDim_iUnion_closed_eq_iSup {ι : Type*} [Fintype ι]
    (S : ι → Set X) (hClosed : ∀ i, IsClosed (S i)) :
    topologicalKrullDim (⋃ i, S i : Set X) = ⨆ i, topologicalKrullDim (S i) := by
  let T := ⋃ i, S i
  let U (i : ι) : Set T := Subtype.val ⁻¹' S i
  have hCover : ⋃ i, U i = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp x.property
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  rw [topologicalKrullDim_eq_iSup_of_finite_closedCover U
      (fun i ↦ (hClosed i).preimage continuous_subtype_val) hCover]
  congr 1
  funext i
  let e : U i ≃ₜ S i :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, mem_iUnion.mpr ⟨i, x.property⟩⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph

end QtSelection.Geometry.Punctual
