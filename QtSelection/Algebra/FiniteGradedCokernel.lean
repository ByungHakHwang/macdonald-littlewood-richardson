import QtSelection.Algebra.FiniteGradedFreeResolution

/-!
# Quotients and cokernels of finite graded modules
-/

noncomputable section

open CategoryTheory DirectSum

namespace QtSelection.Algebra

universe u

variable {R : Type u} [CommRing R] {ringGrade : ℕ → AddSubmonoid R} {lower : ℕ}

namespace FiniteGradedModule

variable (N : FiniteGradedModule ringGrade lower) (W : Submodule R N.obj)

local notation "Q" => (N.obj ⧸ W)
local notation "q" => W.mkQ

/-- The quotient piece is the image of the original homogeneous piece. -/
def quotientGrade (d : ℕ) : AddSubmonoid Q :=
  (N.grade d).map (q).toAddMonoidHom

local notation "G" => quotientGrade N W

private def quotientPieceMap (d : ℕ) : N.grade d →+ G d where
  toFun x := ⟨q x, ⟨x, x.2, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero q)
  map_add' x y := Subtype.ext (map_add q (x : N.obj) (y : N.obj))

private theorem quotientPieceMap_surjective (d : ℕ) :
    Function.Surjective (quotientPieceMap N W d) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

private def quotientDecomposeMap : N.obj →+ ⨁ d, G d :=
  (DirectSum.map (quotientPieceMap N W)).comp (DirectSum.decomposeAddEquiv N.grade).toAddMonoidHom

private theorem quotientDecomposeMap_apply (x : N.obj) (d : ℕ) :
    ((quotientDecomposeMap N W x d : G d) : Q) = q (decompose N.grade x d : N.obj) := rfl

variable (hW : SetLike.IsHomogeneous N.grade W)

include hW in
private theorem quotientDecomposeMap_eq_zero {x : N.obj} (hx : x ∈ W) :
    quotientDecomposeMap N W x = 0 := by
  apply DFinsupp.ext
  intro d
  apply Subtype.ext
  rw [quotientDecomposeMap_apply, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
  exact (Submodule.Quotient.mk_eq_zero W).2 (hW d hx)

private def liftQuotientDecompose : Q →+ ⨁ d, G d where
  toFun := Quotient.lift (quotientDecomposeMap N W) (fun x y h => by
    have hxy : x - y ∈ W := (Submodule.Quotient.eq W).1 (Quotient.sound h)
    calc
      quotientDecomposeMap N W x = quotientDecomposeMap N W (x - y + y) :=
        congrArg (quotientDecomposeMap N W) (sub_add_cancel x y).symm
      _ = quotientDecomposeMap N W y := by
        rw [map_add, quotientDecomposeMap_eq_zero N W hW hxy, zero_add])
  map_zero' := map_zero _
  map_add' x y := Quotient.inductionOn₂ x y (fun a b => map_add (quotientDecomposeMap N W) a b)

private theorem liftQuotientDecompose_apply (x : N.obj) :
    liftQuotientDecompose N W hW (q x) = quotientDecomposeMap N W x := rfl

private theorem recompose_quotientDecomposeMap (x : N.obj) :
    DirectSum.coeAddMonoidHom G (quotientDecomposeMap N W x) = q x := by
  have h : (DirectSum.coeAddMonoidHom G).comp (DirectSum.map (quotientPieceMap N W)) =
      (q).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom N.grade) := by
    apply DirectSum.addHom_ext
    intro d a
    simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  change ((DirectSum.coeAddMonoidHom G).comp (DirectSum.map (quotientPieceMap N W)))
    (decompose N.grade x) = q x
  rw [h, AddMonoidHom.comp_apply]
  exact congrArg q ((decompose N.grade).symm_apply_apply x)

@[instance_reducible]
private def quotientDecomposition : DirectSum.Decomposition G :=
  DirectSum.Decomposition.ofAddHom G (liftQuotientDecompose N W hW)
    (by
      ext x
      obtain ⟨y, rfl⟩ := W.mkQ_surjective x
      change DirectSum.coeAddMonoidHom G (liftQuotientDecompose N W hW (q y)) = q y
      rw [liftQuotientDecompose_apply, recompose_quotientDecomposeMap])
    (by
      apply DirectSum.addHom_ext
      intro d a
      obtain ⟨x, rfl⟩ := quotientPieceMap_surjective N W d a
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      change liftQuotientDecompose N W hW (q x) =
        DirectSum.of (fun i => G i) d (quotientPieceMap N W d x)
      rw [liftQuotientDecompose_apply]
      change DirectSum.map (quotientPieceMap N W) (decompose N.grade (x : N.obj)) = _
      rw [decompose_coe, DirectSum.map_of])

/-- Quotienting by a homogeneous submodule keeps the grading and its
vanishing below the prescribed lower bound. -/
def quotient : FiniteGradedModule ringGrade lower where
  obj := ModuleCat.of R Q
  grade := G
  decomposition := quotientDecomposition N W hW
  gradedSMul := by
    constructor
    intro i j r _ hr hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨r • y, SetLike.GradedSMul.smul_mem hr hy, map_smul q r y⟩
  finite := Module.Finite.of_surjective q W.mkQ_surjective
  eq_zero_of_degree_lt := by
    intro d hd _ hx
    obtain ⟨x, h, rfl⟩ := hx
    rw [N.eq_zero_of_degree_lt hd h, map_zero]

/-- The actual quotient projection as a map of finite graded modules. -/
def quotientHom : Hom N (quotient N W hW) where
  toLinearMap := q
  map_mem_grade _ x hx := ⟨x, hx, rfl⟩

theorem quotientHom_surjective : Function.Surjective (quotientHom N W hW).toLinearMap :=
  W.mkQ_surjective

namespace Hom

variable {N} {M : FiniteGradedModule ringGrade lower} (f : Hom M N)

theorem range_isHomogeneous : SetLike.IsHomogeneous N.grade f.toLinearMap.range := by
  intro d x hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨decompose M.grade y d, ?_⟩
  exact map_component_of_preserves_grade M.grade N.grade f.toLinearMap f.map_mem_grade d y

/-- The finite graded cokernel is the native quotient by the image. -/
def cokernel : FiniteGradedModule ringGrade lower :=
  quotient N f.toLinearMap.range f.range_isHomogeneous

/-- The canonical map to the cokernel, preserving every grade. -/
def cokernelProjection : Hom N f.cokernel :=
  quotientHom N f.toLinearMap.range f.range_isHomogeneous

@[simp] theorem cokernelProjection_surjective :
    Function.Surjective f.cokernelProjection.toLinearMap :=
  quotientHom_surjective N _ _

theorem cokernelProjection_exact : Function.Exact f.toLinearMap f.cokernelProjection.toLinearMap := by
  intro x
  change f.toLinearMap.range.mkQ x = 0 ↔ x ∈ f.toLinearMap.range
  exact Submodule.Quotient.mk_eq_zero _

end Hom

end FiniteGradedModule

end QtSelection.Algebra
