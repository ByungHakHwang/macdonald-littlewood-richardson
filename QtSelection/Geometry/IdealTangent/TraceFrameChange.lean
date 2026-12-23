import QtSelection.Geometry.IdealTangent.TraceDisjointUnion
import QtSelection.Geometry.MonomialTangent.TraceGauge
import QtSelection.Geometry.MonomialTangent.TraceBridge.Frame

/-!
# Change of frame for the trace pairing of affine tangent points
-/

noncomputable section

namespace QtSelection.Geometry

section BasisChange

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι]

private def algebraBasisChangeMatrix (b c : Module.Basis ι R A) : Matrix ι ι R :=
  LinearMap.toMatrix b c LinearMap.id

private theorem algebraBasisChangeMatrix_prod (b c d : Module.Basis ι R A) :
    algebraBasisChangeMatrix c d * algebraBasisChangeMatrix b c = algebraBasisChangeMatrix b d := by
  unfold algebraBasisChangeMatrix
  rw [← LinearMap.toMatrix_comp b c d]
  simp

private theorem algebraBasisChangeMatrix_self (b : Module.Basis ι R A) :
    algebraBasisChangeMatrix b b = 1 :=
  LinearMap.toMatrix_id b

private def algebraBasisChangeUnit (b c : Module.Basis ι R A) : (Matrix ι ι R)ˣ where
  val := algebraBasisChangeMatrix b c
  inv := algebraBasisChangeMatrix c b
  val_inv := (algebraBasisChangeMatrix_prod c b c).trans (algebraBasisChangeMatrix_self c)
  inv_val := (algebraBasisChangeMatrix_prod b c b).trans (algebraBasisChangeMatrix_self b)

private theorem leftMulMatrix_basisChange (b c : Module.Basis ι R A) (x : A) :
    Algebra.leftMulMatrix c x = algebraBasisChangeMatrix b c * Algebra.leftMulMatrix b x *
      algebraBasisChangeMatrix c b := by
  simp only [Algebra.leftMulMatrix_apply, algebraBasisChangeMatrix]
  rw [← LinearMap.toMatrix_comp b b c, ← LinearMap.toMatrix_comp c b c]
  simp

/-- Multiplication matrices in two bases of the same algebra are conjugate
by the unit translating the basis coordinates. -/
theorem exists_leftMulMatrix_conjugacy (b c : Module.Basis ι R A) :
    ∃ g : (Matrix ι ι R)ˣ, ∀ x : A,
      Algebra.leftMulMatrix c x =
        (g : Matrix ι ι R) * Algebra.leftMulMatrix b x * (↑g⁻¹ : Matrix ι ι R) :=
  ⟨algebraBasisChangeUnit b c, leftMulMatrix_basisChange b c⟩

end BasisChange

namespace AffineFamily

open SymplecticReduction TrivSqZeroExt

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem matrixJet_unit_mul_inv (g : (Matrix ι ι K)ˣ) (H : Matrix ι ι K) :
    matrixJet (g : Matrix ι ι K) H *
      matrixJet (↑g⁻¹ : Matrix ι ι K) (-(↑g⁻¹ : Matrix ι ι K) * H * (↑g⁻¹ : Matrix ι ι K)) = 1 := by
  rw [matrixJet_mul, Units.mul_inv]
  have hs : (g : Matrix ι ι K) * (-(↑g⁻¹ : Matrix ι ι K) * H * (↑g⁻¹ : Matrix ι ι K)) +
      H * (↑g⁻¹ : Matrix ι ι K) = 0 := by
    simp only [neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
  rw [hs, matrixJet_one_zero]

section Coordinates

open MvPolynomial

variable {σ : Type*} {n : ℕ} {F : AffineFamily σ K n}

local notation "BaseQ" => MvPolynomial σ K ⧸ AffineFamily.ideal F
local notation "LiftQ" H => MvPolynomial σ (DualNumber K) ⧸ AffineFamily.ideal (Subtype.val H)
local notation "BaseBasis" => Module.Basis ι K BaseQ
local notation "LiftBasis" H => Module.Basis ι (DualNumber K) (LiftQ H)
local notation "Mat" => Matrix ι ι K
local notation "Matε" => Matrix ι ι (DualNumber K)

private def frameCoordinate (b₀ : BaseBasis) (v : σ) : Mat :=
  Algebra.leftMulMatrix b₀ (Ideal.Quotient.mk F.ideal (X v))

private def liftedFrameCoordinate (H : F.TangentFibre) (b : LiftBasis H) (v : σ) : Matε :=
  Algebra.leftMulMatrix b (Ideal.Quotient.mk H.val.ideal (X v))

private theorem liftedFrameCoordinate_jet (H : F.TangentFibre)
    (b₀ : BaseBasis) (b : LiftBasis H)
    (hb : ∀ i, tangentQuotientReduction H (b i) = b₀ i) (v : σ) :
    liftedFrameCoordinate H b v =
      matrixJet (frameCoordinate b₀ v) ((liftedFrameCoordinate H b v).map snd) := by
  have hv : (liftedFrameCoordinate H b v).map fst = frameCoordinate b₀ v := by
    simpa only [liftedFrameCoordinate, frameCoordinate, MvPolynomial.map_X] using
      fst_leftMulMatrix_eq_of_tangentQuotientReduction H b b₀ hb (X v)
  rw [← hv, matrixJet_map_fst_snd]

private theorem frameCoordinate_commute (b₀ : BaseBasis) (v w : σ) :
    Commute (frameCoordinate b₀ v) (frameCoordinate b₀ w) :=
  (Commute.all (Ideal.Quotient.mk F.ideal (X v)) (Ideal.Quotient.mk F.ideal (X w))).map
    (Algebra.leftMulMatrix b₀)

private def frameDirection (H : F.TangentFibre) (b₀ : BaseBasis) (b : LiftBasis H)
    (hb : ∀ i, tangentQuotientReduction H (b i) = b₀ i) (v w : σ) :
    commutingDeformations (frameCoordinate b₀ v) (frameCoordinate b₀ w) := by
  refine ⟨coordinateDerivatives v w H b, ?_⟩
  apply (matrixJet_commute_iff _ _ (frameCoordinate_commute b₀ v w) _).mp
  change Commute (matrixJet (frameCoordinate b₀ v) ((liftedFrameCoordinate H b v).map snd))
    (matrixJet (frameCoordinate b₀ w) ((liftedFrameCoordinate H b w).map snd))
  rw [← liftedFrameCoordinate_jet H b₀ b hb v, ← liftedFrameCoordinate_jet H b₀ b hb w]
  exact (Commute.all (Ideal.Quotient.mk H.val.ideal (X v))
    (Ideal.Quotient.mk H.val.ideal (X w))).map (Algebra.leftMulMatrix b)

private theorem basisChangeMatrix_fst (H : F.TangentFibre)
    (b₀ c₀ : BaseBasis) (b c : LiftBasis H)
    (hb : ∀ i, tangentQuotientReduction H (b i) = b₀ i)
    (hc : ∀ i, tangentQuotientReduction H (c i) = c₀ i) :
    (algebraBasisChangeMatrix b c).map fst = algebraBasisChangeMatrix b₀ c₀ := by
  ext i j
  simp only [algebraBasisChangeMatrix, Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.id_apply]
  rw [tangentQuotientReduction_repr H c c₀ hc (b j) i, hb j]

private def changeDirection (H : F.TangentFibre) (b₀ c₀ : BaseBasis) (b c : LiftBasis H) : Mat :=
  (algebraBasisChangeMatrix b c).map snd * (↑(algebraBasisChangeUnit b₀ c₀)⁻¹ : Mat)

private theorem coordinateDerivative_changeBasis (v : σ) (H : F.TangentFibre)
    (b₀ c₀ : BaseBasis) (b c : LiftBasis H)
    (hb : ∀ i, tangentQuotientReduction H (b i) = b₀ i)
    (hc : ∀ i, tangentQuotientReduction H (c i) = c₀ i) :
    let g := algebraBasisChangeUnit b₀ c₀
    let Z := conjugateMatrix g (frameCoordinate b₀ v)
    let Δ := changeDirection H b₀ c₀ b c
    (liftedFrameCoordinate H c v).map snd =
      conjugateMatrix g ((liftedFrameCoordinate H b v).map snd) + (Δ * Z - Z * Δ) := by
  dsimp only
  let g := algebraBasisChangeUnit b₀ c₀
  let h := (algebraBasisChangeMatrix b c).map snd
  let e := algebraBasisChangeUnit b c
  let inv := matrixJet (↑g⁻¹ : Mat) (-(↑g⁻¹ : Mat) * h * (↑g⁻¹ : Mat))
  have hE : (e : Matε) = matrixJet (g : Mat) h := by
    change algebraBasisChangeMatrix b c = matrixJet (algebraBasisChangeMatrix b₀ c₀) h
    rw [← basisChangeMatrix_fst H b₀ c₀ b c hb hc]
    exact (matrixJet_map_fst_snd _).symm
  have hI : (↑e⁻¹ : Matε) = inv := by
    have hInv : (e : Matε) * inv = 1 := by
      rw [hE]
      exact matrixJet_unit_mul_inv g h
    calc
      (↑e⁻¹ : Matε) = (↑e⁻¹ : Matε) * 1 := (mul_one _).symm
      _ = (↑e⁻¹ : Matε) * ((e : Matε) * inv) := congrArg ((↑e⁻¹ : Matε) * ·) hInv.symm
      _ = inv := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hL : liftedFrameCoordinate H c v =
      matrixJet (g : Mat) h * liftedFrameCoordinate H b v * inv := by
    rw [← hE, ← hI]
    exact leftMulMatrix_basisChange b c (Ideal.Quotient.mk H.val.ideal (X v))
  have hJet : liftedFrameCoordinate H c v =
      matrixJet (conjugateMatrix g (frameCoordinate b₀ v))
        (conjugateMatrix g ((liftedFrameCoordinate H b v).map snd) +
          (changeDirection H b₀ c₀ b c * conjugateMatrix g (frameCoordinate b₀ v) -
            conjugateMatrix g (frameCoordinate b₀ v) * changeDirection H b₀ c₀ b c)) := by
    conv_lhs => rw [hL, liftedFrameCoordinate_jet H b₀ b hb v]
    exact matrixJet_changeOfBasis_conjugation g h (frameCoordinate b₀ v)
      ((liftedFrameCoordinate H b v).map snd)
  exact congrArg (fun a : Matε => a.map snd) hJet

/-- Matrix trace on the actual dual-number fibre is independent of the lifted
frames and of their common special-fibre frame. -/
theorem tangentFrameTrace_changeBasis (v w : σ) (H H' : F.TangentFibre)
    (b₀ c₀ : BaseBasis) (b c : LiftBasis H) (b' c' : LiftBasis H')
    (hb : ∀ i, tangentQuotientReduction H (b i) = b₀ i)
    (hc : ∀ i, tangentQuotientReduction H (c i) = c₀ i)
    (hb' : ∀ i, tangentQuotientReduction H' (b' i) = b₀ i)
    (hc' : ∀ i, tangentQuotientReduction H' (c' i) = c₀ i) :
    tangentFrameTrace v w H H' c c' = tangentFrameTrace v w H H' b b' := by
  let g := algebraBasisChangeUnit b₀ c₀
  let p := frameDirection H b₀ b hb v w
  let q := frameDirection H' b₀ b' hb' v w
  have hd (P : F.TangentFibre) (d e : LiftBasis P)
      (hd : ∀ i, tangentQuotientReduction P (d i) = b₀ i)
      (he : ∀ i, tangentQuotientReduction P (e i) = c₀ i) :
      coordinateDerivatives v w P e =
        (conjugateMatrix g (coordinateDerivatives v w P d).1,
          conjugateMatrix g (coordinateDerivatives v w P d).2) +
          matrixGauge (conjugateMatrix g (frameCoordinate b₀ v))
            (conjugateMatrix g (frameCoordinate b₀ w)) (changeDirection P b₀ c₀ d e) := by
    exact Prod.ext (coordinateDerivative_changeBasis v P b₀ c₀ d e hd he)
      (coordinateDerivative_changeBasis w P b₀ c₀ d e hd he)
  unfold tangentFrameTrace
  rw [hd H b c hb hc, hd H' b' c' hb' hc']
  exact traceForm_conjugate_add_gauge g (frameCoordinate b₀ v) (frameCoordinate b₀ w)
    (frameCoordinate_commute b₀ v w) p q
    (changeDirection H b₀ c₀ b c) (changeDirection H' b₀ c₀ b' c')

end Coordinates

end AffineFamily

end QtSelection.Geometry
