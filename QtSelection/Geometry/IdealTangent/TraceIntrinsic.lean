import QtSelection.Geometry.IdealTangent.TraceFrameChange

/-!
# Trace on the affine dual-number tangent fibre

The trace value is independent of the base and lifted frames used to
compute it. Compatible Chinese remainder frames compute its exact value
on the disjoint union.
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

open SymplecticReduction TrivSqZeroExt MvPolynomial

variable {K σ : Type*} [Field K] {n m : ℕ}
  {F : AffineFamily σ K n} {G : AffineFamily σ K m}

local notation "BaseQ" F => MvPolynomial σ K ⧸ AffineFamily.ideal F
local notation "LiftQ" H => MvPolynomial σ (DualNumber K) ⧸ AffineFamily.ideal (Subtype.val H)

section Reindex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem traceForm_reindex (e : ι ≃ κ) (p q : Matrix ι ι K × Matrix ι ι K) :
    traceForm (Matrix.reindex e e p.1, Matrix.reindex e e p.2)
      (Matrix.reindex e e q.1, Matrix.reindex e e q.2) = traceForm p q := by
  let R := Matrix.reindexAlgEquiv K K e
  have htrace (A : Matrix ι ι K) : (R A).trace = A.trace := by
    change (∑ j, A (e.symm j) (e.symm j)) = ∑ i, A i i
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  change (R p.1 * R q.2 - R q.1 * R p.2).trace = (p.1 * q.2 - q.1 * p.2).trace
  rw [← map_mul, ← map_mul, ← map_sub, htrace]

private theorem coordinateDerivatives_reindex (e : ι ≃ κ) (v w : σ) (H : F.TangentFibre)
    (b : Module.Basis ι (DualNumber K) (LiftQ H)) :
    coordinateDerivatives v w H (b.reindex e) =
      (Matrix.reindex e e (coordinateDerivatives v w H b).1,
        Matrix.reindex e e (coordinateDerivatives v w H b).2) := by
  have h (t : σ) :
      (Algebra.leftMulMatrix (b.reindex e) (Ideal.Quotient.mk H.val.ideal (X t))).map snd =
        Matrix.reindex e e ((Algebra.leftMulMatrix b (Ideal.Quotient.mk H.val.ideal (X t))).map snd) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  exact Prod.ext (h v) (h w)

/-- A common change of basis index leaves the frame trace unchanged. -/
theorem tangentFrameTrace_reindex (e : ι ≃ κ) (v w : σ) (H H' : F.TangentFibre)
    (b : Module.Basis ι (DualNumber K) (LiftQ H))
    (b' : Module.Basis ι (DualNumber K) (LiftQ H')) :
    tangentFrameTrace v w H H' (b.reindex e) (b'.reindex e) = tangentFrameTrace v w H H' b b' := by
  unfold tangentFrameTrace
  rw [coordinateDerivatives_reindex e v w H b, coordinateDerivatives_reindex e v w H' b']
  exact traceForm_reindex e (coordinateDerivatives v w H b) (coordinateDerivatives v w H' b')

end Reindex

private def specialFibreBasis (F : AffineFamily σ K n) : Module.Basis (Fin n) K (BaseQ F) :=
  Module.finBasisOfFinrankEq K (BaseQ F) F.finrank_quotient

private def liftedFibreBasis (H : F.TangentFibre) : Module.Basis (Fin n) (DualNumber K) (LiftQ H) :=
  (exists_tangentQuotientBasis H (specialFibreBasis F)).choose

private theorem liftedFibreBasis_reduces (H : F.TangentFibre) (i : Fin n) :
    tangentQuotientReduction H (liftedFibreBasis H i) = specialFibreBasis F i :=
  (exists_tangentQuotientBasis H (specialFibreBasis F)).choose_spec i

/-- The trace pairing evaluated on actual dual-number points with the same
special fibre and two chosen coordinate variables. -/
def tangentFibreTrace (v w : σ) (H H' : F.TangentFibre) : K :=
  tangentFrameTrace v w H H' (liftedFibreBasis H) (liftedFibreBasis H')

/-- Any lifted frames with a common reduction compute the intrinsic trace
value. Their index type can be any finite basis index. -/
theorem tangentFibreTrace_eq_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : σ) (H H' : F.TangentFibre)
    (b₀ : Module.Basis ι K (BaseQ F))
    (b : Module.Basis ι (DualNumber K) (LiftQ H))
    (b' : Module.Basis ι (DualNumber K) (LiftQ H'))
    (hb : ∀ i, tangentQuotientReduction H (b i) = b₀ i)
    (hb' : ∀ i, tangentQuotientReduction H' (b' i) = b₀ i) :
    tangentFibreTrace v w H H' = tangentFrameTrace v w H H' b b' := by
  have hcard : Fintype.card ι = Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← F.finrank_quotient]
    exact (Module.finrank_eq_card_basis b₀).symm
  let e := Fintype.equivOfCardEq hcard
  have hr (i : Fin n) : tangentQuotientReduction H (b.reindex e i) = b₀.reindex e i := by
    simpa only [Module.Basis.reindex_apply] using hb (e.symm i)
  have hr' (i : Fin n) : tangentQuotientReduction H' (b'.reindex e i) = b₀.reindex e i := by
    simpa only [Module.Basis.reindex_apply] using hb' (e.symm i)
  calc
    tangentFibreTrace v w H H' = tangentFrameTrace v w H H' (b.reindex e) (b'.reindex e) :=
      (tangentFrameTrace_changeBasis v w H H' (specialFibreBasis F) (b₀.reindex e)
        (liftedFibreBasis H) (b.reindex e) (liftedFibreBasis H') (b'.reindex e)
        (liftedFibreBasis_reduces H) hr (liftedFibreBasis_reduces H') hr').symm
    _ = _ := tangentFrameTrace_reindex e v w H H' b b'

end QtSelection.Geometry.AffineFamily
