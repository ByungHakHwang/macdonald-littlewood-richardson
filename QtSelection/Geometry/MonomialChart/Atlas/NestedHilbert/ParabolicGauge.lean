import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrame
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicTangent
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicTests

/-!
# Splitting infinitesimal changes of an adapted cyclic frame
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix LinearMap


variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "Par" => linePreserving (R := R) (ι := ι)
local notation "Vec" => Option ι → R

private def lineGaugePairRing (X Y : Par) : Par →ₗ[R] Par × Par :=
  (LinearMap.mulRight R X - LinearMap.mulLeft R X).prod
    (LinearMap.mulRight R Y - LinearMap.mulLeft R Y)

private theorem lineMoment_lineGaugePairRing (X Y : Par) (h : Commute X.val Y.val) (H : Par) :
    lineMoment X Y (lineGaugePairRing X Y H) = 0 := by
  rw [lineMoment_apply_formula]
  change (H.val * X.val - X.val * H.val) * Y.val - Y.val * (H.val * X.val - X.val * H.val) +
    (X.val * (H.val * Y.val - Y.val * H.val) - (H.val * Y.val - Y.val * H.val) * X.val) = 0
  calc
    _ = H.val * (X.val * Y.val - Y.val * X.val) - (X.val * Y.val - Y.val * X.val) * H.val := by
      noncomm_ring
    _ = 0 := by rw [h.eq, sub_self, mul_zero, zero_mul, sub_self]

/-- The infinitesimal change of frame over an arbitrary coefficient ring. -/
def lineFramedGaugeLinear (X Y : Par) (h : Commute X.val Y.val) (v : Vec) :
    Par →ₗ[R] LinearMap.ker (lineMoment X Y) × Vec :=
  ((lineGaugePairRing X Y).codRestrict _ fun H ↦ LinearMap.mem_ker.mpr
    (lineMoment_lineGaugePairRing X Y h H)).prod
    (((Matrix.mulVecBilin R R).flip v).comp (Par).toSubmodule.subtype)

theorem lineFramedGaugeLinear_apply (X Y : Par) (h : Commute X.val Y.val) (v : Vec) (H : Par) :
    ((lineFramedGaugeLinear X Y h v H).1.val, (lineFramedGaugeLinear X Y h v H).2) =
      ((H * X - X * H, H * Y - Y * H), H.val *ᵥ v) := rfl

/-- The differential of matrix exponentiation with respect to the matrix. -/
def matrixPowerDifferential (X : Mat) : ℕ → Mat →ₗ[R] Mat
  | 0 => 0
  | k + 1 => (LinearMap.mulRight R X).comp (matrixPowerDifferential X k) +
      LinearMap.mulLeft R (X ^ k)

theorem matrixPowerDifferential_commutator (X H : Mat) (k : ℕ) :
    matrixPowerDifferential X k (H * X - X * H) = H * X ^ k - X ^ k * H := by
  induction k with
  | zero => simp [matrixPowerDifferential]
  | succ k ih =>
    simp only [matrixPowerDifferential, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    rw [ih, pow_succ]
    noncomm_ring

/-- The differential of a cyclic word as a linear function of the matrix
perturbations. -/
def matrixWordDifferential (X Y : Mat) (w : ℕ × ℕ) : Mat × Mat →ₗ[R] Mat :=
  ((LinearMap.mulRight R (Y ^ w.2)).comp (matrixPowerDifferential X w.1)).comp
      (LinearMap.fst R Mat Mat) +
    ((LinearMap.mulLeft R (X ^ w.1)).comp (matrixPowerDifferential Y w.2)).comp
      (LinearMap.snd R Mat Mat)

theorem matrixWordDifferential_commutator (X Y H : Mat) (w : ℕ × ℕ) :
    matrixWordDifferential X Y w (H * X - X * H, H * Y - Y * H) =
      H * (X ^ w.1 * Y ^ w.2) - (X ^ w.1 * Y ^ w.2) * H := by
  simp only [matrixWordDifferential, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    matrixPowerDifferential_commutator]
  noncomm_ring

private def framedMatrices : ((Par × Par) × Vec) →ₗ[R] (Mat × Mat) :=
  ((Par).toSubmodule.subtype.prodMap (Par).toSubmodule.subtype).comp (LinearMap.fst R _ _)

/-- The differential of a cyclic word applied to the varying frame vector. -/
def lineWordVectorDifferential (X Y : Par) (v : Vec) (w : ℕ × ℕ) :
    ((Par × Par) × Vec) →ₗ[R] Vec :=
  (((Matrix.mulVecBilin R R).flip v).comp (matrixWordDifferential X.val Y.val w)).comp framedMatrices +
    (word X Y w).val.mulVecLin.comp (LinearMap.snd R _ _)

theorem lineWordVectorDifferential_apply (X Y : Par) (v : Vec) (w : ℕ × ℕ)
    (p : (Par × Par) × Vec) :
    lineWordVectorDifferential X Y v w p =
      matrixWordDifferential X.val Y.val w (p.1.1.val, p.1.2.val) *ᵥ v +
        (word X Y w).val *ᵥ p.2 := rfl

/-- The derivatives of all cyclic word vectors, recorded as columns. -/
def lineWordFrameDifferential (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ) :
    ((Par × Par) × Vec) →ₗ[R] Mat where
  toFun p := Matrix.of fun i j ↦ lineWordVectorDifferential X Y v (e j) p i
  map_add' p q := Matrix.ext fun i j ↦ congrFun (map_add (lineWordVectorDifferential X Y v (e j)) p q) i
  map_smul' r p := Matrix.ext fun i j ↦ congrFun (map_smul (lineWordVectorDifferential X Y v (e j)) r p) i

private theorem lineWordVectorDifferential_gauge (X Y : Par) (h : Commute X.val Y.val)
    (v : Vec) (w : ℕ × ℕ) (H : Par) :
    lineWordVectorDifferential X Y v w
        ((lineFramedGaugeLinear X Y h v H).1.val, (lineFramedGaugeLinear X Y h v H).2) =
      H.val *ᵥ ((word X Y w).val *ᵥ v) := by
  rw [lineFramedGaugeLinear_apply, lineWordVectorDifferential_apply]
  change matrixWordDifferential X.val Y.val w
    (H.val * X.val - X.val * H.val, H.val * Y.val - Y.val * H.val) *ᵥ v +
    (word X Y w).val *ᵥ (H.val *ᵥ v) = _
  rw [matrixWordDifferential_commutator]
  change (H.val * (word X Y w).val - (word X Y w).val * H.val) *ᵥ v +
    (word X Y w).val *ᵥ (H.val *ᵥ v) = _
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]

/-- The derivative of the word frame under a gauge direction is left
multiplication of the frame by the infinitesimal change of coordinates. -/
theorem lineWordFrameDifferential_gauge (X Y : Par) (h : Commute X.val Y.val)
    (v : Vec) (e : Option ι → ℕ × ℕ) (H : Par) :
    lineWordFrameDifferential X Y v e
        ((lineFramedGaugeLinear X Y h v H).1.val, (lineFramedGaugeLinear X Y h v H).2) =
      H.val * wordFrame e X.val Y.val v := by
  ext i j
  exact congrFun (lineWordVectorDifferential_gauge X Y h v (e j) H) i

/-- The inverse of the adapted word frame subtracts the ordinary
coordinates of the distinguished column. -/
def adaptedWordFrameInverse (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ) : Matˣ :=
  shearFrame fun i ↦ ((word X Y (e none)).val *ᵥ v) (some i)

theorem wordFrame_eq_adaptedWordFrameInverse_inv (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ)
    (hs : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1)
    (hn : ((word X Y (e none)).val *ᵥ v) none = 1) :
    wordFrame e X.val Y.val v = ↑((adaptedWordFrameInverse X Y v e)⁻¹) := by
  let a (i : ι) := ((word X Y (e none)).val *ᵥ v) (some i)
  ext i j
  change ((word X Y (e j)).val *ᵥ v) i =
    ((1 + vecMulVec (fun k : Option ι ↦ k.elim 0 a) (Pi.single none 1)) : Mat) i j
  cases j with
  | none =>
    cases i with
    | none => simpa [Matrix.vecMulVec_apply] using hn
    | some i => simp [Matrix.vecMulVec_apply, a]
  | some j =>
    rw [hs j]
    simp [Matrix.one_apply, Pi.single_apply, Matrix.vecMulVec_apply]

private def lineTangentDirections (X Y : Par) :
    (LinearMap.ker (lineMoment X Y) × Vec) →ₗ[R] ((Par × Par) × Vec) :=
  (LinearMap.ker (lineMoment X Y)).subtype.prodMap LinearMap.id

/-- Recover the infinitesimal frame change by expressing the derivative of
the word frame in the adapted basis and projecting to the line-preserving
matrices. -/
def lineFramedGaugeRetraction (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ) :
    LinearMap.ker (lineMoment X Y) × Vec →ₗ[R] Par :=
  linePreservingMask.comp ((LinearMap.mulRight R (↑(adaptedWordFrameInverse X Y v e) : Mat)).comp
    ((lineWordFrameDifferential X Y v e).comp (lineTangentDirections X Y)))

theorem lineFramedGaugeRetraction_comp (X Y : Par) (h : Commute X.val Y.val) (v : Vec)
    (e : Option ι → ℕ × ℕ)
    (hs : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1)
    (hn : ((word X Y (e none)).val *ᵥ v) none = 1) :
    (lineFramedGaugeRetraction X Y v e).comp (lineFramedGaugeLinear X Y h v) = LinearMap.id := by
  apply LinearMap.ext
  intro H
  let z := lineFramedGaugeLinear X Y h v H
  change linePreservingMask (lineWordFrameDifferential X Y v e (z.1.val, z.2) *
    (↑(adaptedWordFrameInverse X Y v e) : Mat)) = H
  rw [lineWordFrameDifferential_gauge X Y h v e H,
    wordFrame_eq_adaptedWordFrameInverse_inv X Y v e hs hn, mul_assoc, Units.inv_mul, mul_one,
    linePreservingMask_val]

private theorem linePreservingMask_eq_zero_iff (M : Mat) :
    linePreservingMask M = 0 ↔ (∀ i : ι, M.col (some i) = 0) ∧ M none none = 0 := by
  constructor
  · intro h
    have ht : M - lineExcludedSection (lineExcludedColumn M) = 0 := congrArg Subtype.val h
    have he := sub_eq_zero.mp ht
    constructor
    · intro i
      funext j
      rw [he]
      cases j <;> rfl
    · exact congrArg (fun D : Mat ↦ D none none) he
  · rintro ⟨hs, hn⟩
    apply Subtype.ext
    rw [linePreservingMask_val_apply]
    change M - lineExcludedSection (lineExcludedColumn M) = 0
    apply sub_eq_zero.mpr
    ext i j
    cases j with
    | none =>
      cases i with
      | none => exact hn
      | some i => rfl
    | some j =>
      have hj := congrFun (hs j) i
      cases i <;> exact hj

private theorem matrix_mul_adaptedWordFrameInverse_col_some (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ)
    (M : Mat) (i : ι) : (M * (↑(adaptedWordFrameInverse X Y v e) : Mat)).col (some i) = M.col (some i) := by
  let U := adaptedWordFrameInverse X Y v e
  have hU : (↑U : Mat) *ᵥ Pi.single (some i) 1 = Pi.single (some i) 1 := by
    rw [Matrix.mulVec_single_one]
    funext j
    let a (k : ι) := ((word X Y (e none)).val *ᵥ v) (some k)
    change ((1 - vecMulVec (fun k : Option ι ↦ k.elim 0 a) (Pi.single none 1)) : Mat) j (some i) =
      (Pi.single (some i) 1 : Vec) j
    simp [Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, hU, Matrix.mulVec_single_one]

private theorem matrix_mul_adaptedWordFrameInverse_eq_of_cols_zero
    (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ) (M : Mat) (hs : ∀ i : ι, M.col (some i) = 0) :
    M * (↑(adaptedWordFrameInverse X Y v e) : Mat) = M := by
  let a (i : ι) := ((word X Y (e none)).val *ᵥ v) (some i)
  let b : Vec := fun i ↦ i.elim 0 a
  change M * (1 - vecMulVec b (Pi.single none 1)) = M
  rw [mul_sub, mul_one, Matrix.mul_vecMulVec]
  have hMb : M *ᵥ b = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
    have h0 (j : ι) : M i (some j) = 0 := congrFun (hs j) i
    simp [b, h0]
  rw [hMb, Matrix.zero_vecMulVec, sub_zero]

/-- Recovery is zero exactly for deformations keeping all ordinary word
vectors fixed and keeping the distinguished component of the last word fixed. -/
theorem lineFramedGaugeRetraction_eq_zero_iff (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ)
    (z : LinearMap.ker (lineMoment X Y) × Vec) :
    lineFramedGaugeRetraction X Y v e z = 0 ↔
      (∀ i : ι, lineWordVectorDifferential X Y v (e (some i)) (z.1.val, z.2) = 0) ∧
        lineWordVectorDifferential X Y v (e none) (z.1.val, z.2) none = 0 := by
  let D := lineWordFrameDifferential X Y v e (z.1.val, z.2)
  let U := adaptedWordFrameInverse X Y v e
  change linePreservingMask (D * (↑U : Mat)) = 0 ↔ (∀ i : ι, D.col (some i) = 0) ∧ D none none = 0
  rw [linePreservingMask_eq_zero_iff]
  constructor
  · rintro ⟨hs, hn⟩
    have hs' (i : ι) : D.col (some i) = 0 :=
      (matrix_mul_adaptedWordFrameInverse_col_some X Y v e D i).symm.trans (hs i)
    exact ⟨hs', (matrix_mul_adaptedWordFrameInverse_eq_of_cols_zero X Y v e D hs') ▸ hn⟩
  · intro h
    rw [matrix_mul_adaptedWordFrameInverse_eq_of_cols_zero X Y v e D h.1]
    exact h

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- Change coefficients on the kernel of the linearized commutator. -/
def lineMomentKernelMap (X Y : Par) : LinearMap.ker (lineMoment X Y) →ₛₗ[f]
    LinearMap.ker (lineMoment (linePreservingMap f X) (linePreservingMap f Y)) :=
  ((linePreservingPairMap f).comp (LinearMap.ker (lineMoment X Y)).subtype).codRestrict _ fun z ↦ by
    apply LinearMap.mem_ker.mpr
    change lineMoment (linePreservingMap f X) (linePreservingMap f Y) (linePreservingPairMap f z.val) = 0
    rw [← lineMoment_map f X Y, LinearMap.mem_ker.mp z.prop]
    exact map_zero f.mapMatrix

/-- Entrywise reduction of a framed tangent. -/
def lineFramedDirectionsMap (X Y : Par) : (LinearMap.ker (lineMoment X Y) × Vec) →ₛₗ[f]
    LinearMap.ker (lineMoment (linePreservingMap f X) (linePreservingMap f Y)) × (Option ι → S) where
  toFun z := (lineMomentKernelMap f X Y z.1, f ∘ z.2)
  map_add' z w := Prod.ext (map_add (lineMomentKernelMap f X Y) z.1 w.1)
    (funext fun i ↦ map_add f (z.2 i) (w.2 i))
  map_smul' r z := Prod.ext (map_smulₛₗ (lineMomentKernelMap f X Y) r z.1)
    (funext fun i ↦ map_mul f r (z.2 i))

theorem lineFramedGaugeLinear_map (X Y : Par) (h : Commute X.val Y.val) (v : Vec) (H : Par) :
    lineFramedDirectionsMap f X Y (lineFramedGaugeLinear X Y h v H) =
      lineFramedGaugeLinear (linePreservingMap f X) (linePreservingMap f Y) (h.map f.mapMatrix)
        (f ∘ v) (linePreservingMap f H) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · change linePreservingMap f (H * X - X * H) =
        linePreservingMap f H * linePreservingMap f X - linePreservingMap f X * linePreservingMap f H
      simp only [map_sub, map_mul]
    · change linePreservingMap f (H * Y - Y * H) =
        linePreservingMap f H * linePreservingMap f Y - linePreservingMap f Y * linePreservingMap f H
      simp only [map_sub, map_mul]
  · funext i
    exact f.map_mulVec H.val v i

theorem matrixPowerDifferential_map (X D : Mat) (k : ℕ) :
    (matrixPowerDifferential X k D).map f = matrixPowerDifferential (X.map f) k (D.map f) := by
  change f.mapMatrix (matrixPowerDifferential X k D) =
    matrixPowerDifferential (f.mapMatrix X) k (f.mapMatrix D)
  induction k with
  | zero => exact map_zero f.mapMatrix
  | succ k ih =>
    simp only [matrixPowerDifferential, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_add, map_mul, map_pow, ih]

theorem matrixWordDifferential_map (X Y D E : Mat) (w : ℕ × ℕ) :
    (matrixWordDifferential X Y w (D, E)).map f =
      matrixWordDifferential (X.map f) (Y.map f) w (D.map f, E.map f) := by
  change f.mapMatrix (matrixWordDifferential X Y w (D, E)) = _
  simp only [matrixWordDifferential, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    map_add, map_mul, map_pow]
  change (matrixPowerDifferential X w.1 D).map f * (Y.map f) ^ w.2 +
    (X.map f) ^ w.1 * (matrixPowerDifferential Y w.2 E).map f = _
  rw [matrixPowerDifferential_map, matrixPowerDifferential_map]

theorem lineWordFrameDifferential_map (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ)
    (z : (Par × Par) × Vec) :
    (lineWordFrameDifferential X Y v e z).map f =
      lineWordFrameDifferential (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e
        (linePreservingPairMap f z.1, f ∘ z.2) := by
  ext i j
  change f (lineWordVectorDifferential X Y v (e j) z i) =
    lineWordVectorDifferential (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) (e j)
      (linePreservingPairMap f z.1, f ∘ z.2) i
  rw [lineWordVectorDifferential_apply, lineWordVectorDifferential_apply]
  simp only [Pi.add_apply, map_add]
  rw [f.map_mulVec, matrixWordDifferential_map]
  exact congrArg (fun a ↦ _ + a) (congrFun (word_mulVec_map f X Y z.2 (e j)) i).symm

theorem adaptedWordFrameInverse_map (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ) :
    Units.map f.mapMatrix.toMonoidHom (adaptedWordFrameInverse X Y v e) =
      adaptedWordFrameInverse (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e := by
  unfold adaptedWordFrameInverse
  rw [shearFrame_map]
  exact congrArg shearFrame (funext fun i ↦ (congrFun (word_mulVec_map f X Y v (e none)) (some i)).symm)

theorem lineFramedGaugeRetraction_map (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ)
    (z : LinearMap.ker (lineMoment X Y) × Vec) :
    linePreservingMap f (lineFramedGaugeRetraction X Y v e z) =
      lineFramedGaugeRetraction (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e
        (lineFramedDirectionsMap f X Y z) := by
  let X' := linePreservingMap f X
  let Y' := linePreservingMap f Y
  let d := lineWordFrameDifferential X Y v e (z.1.val, z.2)
  let d' := lineWordFrameDifferential X' Y' (f ∘ v) e (linePreservingPairMap f z.1.val, f ∘ z.2)
  let u := adaptedWordFrameInverse X Y v e
  let u' := adaptedWordFrameInverse X' Y' (f ∘ v) e
  change linePreservingMap f (linePreservingMask (d * (↑u : Mat))) =
    linePreservingMask (d' * (↑u' : Matrix (Option ι) (Option ι) S))
  rw [← linePreservingMask_map]
  have hd : f.mapMatrix d = d' := lineWordFrameDifferential_map f X Y v e (z.1.val, z.2)
  have hu : f.mapMatrix (↑u : Mat) = ↑u' := congrArg Units.val (adaptedWordFrameInverse_map f X Y v e)
  apply congrArg linePreservingMask
  change f.mapMatrix (d * (↑u : Mat)) = d' * (↑u' : Matrix (Option ι) (Option ι) S)
  rw [map_mul, hd, hu]

end Map

section DualNumbers

local notation "DualMat" => Matrix (Option ι) (Option ι) (DualNumber R)

private theorem dualMatrix_snd_mul (A B : DualMat) :
    (A * B).map TrivSqZeroExt.snd =
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst +
        A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd := by
  have h := congrArg TrivSqZeroExt.snd
    ((Matrix.dualNumberEquiv (R := R) (n := Option ι)).map_mul A B)
  change (A * B).map TrivSqZeroExt.snd = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
    A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst at h
  exact h.trans (add_comm _ _)

private theorem dualMatrix_fst_pow (A : DualMat) (k : ℕ) :
    (A ^ k).map TrivSqZeroExt.fst = (A.map TrivSqZeroExt.fst) ^ k :=
  map_pow (TrivSqZeroExt.fstHom R R R).toRingHom.mapMatrix A k

/-- The first-order coefficient of a power over the dual numbers is its
linearized power. -/
theorem matrixPowerDifferential_eq_dual_snd (A : DualMat) (k : ℕ) :
    (A ^ k).map TrivSqZeroExt.snd =
      matrixPowerDifferential (A.map TrivSqZeroExt.fst) k (A.map TrivSqZeroExt.snd) := by
  induction k with
  | zero =>
    rw [pow_zero, matrixPowerDifferential, LinearMap.zero_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> rfl
  | succ k ih =>
    rw [pow_succ, dualMatrix_snd_mul, dualMatrix_fst_pow, ih, matrixPowerDifferential]
    rfl

/-- The first-order coefficient of a word over the dual numbers is its
linearized word. -/
theorem matrixWordDifferential_eq_dual_snd (A B : DualMat) (w : ℕ × ℕ) :
    (A ^ w.1 * B ^ w.2).map TrivSqZeroExt.snd =
      matrixWordDifferential (A.map TrivSqZeroExt.fst) (B.map TrivSqZeroExt.fst) w
        (A.map TrivSqZeroExt.snd, B.map TrivSqZeroExt.snd) := by
  rw [dualMatrix_snd_mul, dualMatrix_fst_pow, dualMatrix_fst_pow,
    matrixPowerDifferential_eq_dual_snd, matrixPowerDifferential_eq_dual_snd]
  rfl

omit [DecidableEq ι] in
private theorem dualMatrix_mulVec_snd (A : DualMat) (u : Option ι → DualNumber R) :
    TrivSqZeroExt.snd ∘ (A *ᵥ u) = (A.map TrivSqZeroExt.snd) *ᵥ (TrivSqZeroExt.fst ∘ u) +
      (A.map TrivSqZeroExt.fst) *ᵥ (TrivSqZeroExt.snd ∘ u) := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.map_apply,
    TrivSqZeroExt.snd_sum, DualNumber.snd_mul, Finset.sum_add_distrib]
  exact add_comm _ _

/-- On actual dual-number deformations, the coefficient of the lifted word
vector agrees with its differential on the recovered matrix and vector data. -/
theorem lineWordVectorDifferential_eq_dual_snd (X Y : Par) (v : Vec) (w : ℕ × ℕ)
    (p : (Par × Par) × Vec) (A B : DualMat) (u : Option ι → DualNumber R)
    (hA : A.map TrivSqZeroExt.fst = X.val) (hB : B.map TrivSqZeroExt.fst = Y.val)
    (hAd : A.map TrivSqZeroExt.snd = p.1.1.val) (hBd : B.map TrivSqZeroExt.snd = p.1.2.val)
    (hu : TrivSqZeroExt.fst ∘ u = v) (hud : TrivSqZeroExt.snd ∘ u = p.2) :
    TrivSqZeroExt.snd ∘ ((A ^ w.1 * B ^ w.2) *ᵥ u) = lineWordVectorDifferential X Y v w p := by
  rw [dualMatrix_mulVec_snd, matrixWordDifferential_eq_dual_snd, lineWordVectorDifferential_apply,
    hA, hB, hAd, hBd, hu, hud]
  have he : (A ^ w.1 * B ^ w.2).map TrivSqZeroExt.fst = (word X Y w).val := by
    change (TrivSqZeroExt.fstHom R R R).toRingHom.mapMatrix (A ^ w.1 * B ^ w.2) = _
    rw [map_mul, map_pow, map_pow]
    change (A.map TrivSqZeroExt.fst) ^ w.1 * (B.map TrivSqZeroExt.fst) ^ w.2 = _
    rw [hA, hB, word_val]
  rw [he]

end DualNumbers

end QtSelection.Geometry.NestedCommutator
