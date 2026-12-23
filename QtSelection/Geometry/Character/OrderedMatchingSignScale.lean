import QtSelection.Geometry.Character.OrderedMatchingScaleOverBase
import QtSelection.Geometry.Punctual.OrderedMatchingSignFrame

/-!
# Scale eigenvalue of the normalized matching determinant line
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial Algebra.TensorProduct Character

section Fibre

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Fiber" => orderedChartFiberRing K D R
local notation "α" => orderedChartFiberScaleOver K D R a b σ h
set_option hygiene true

variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable (a b : Kˣ) (σ : R →+* R)

variable (h : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
  (algebraMap (CoordinateRing K (ferrersWords D)) R).comp
    (chartScale K (ferrersWords D) a b).toRingHom)

theorem orderedChartFiberScaleOver_commutes_relabel (g : Equiv.Perm (OrderedLabel.{u} n)) (z : Fiber) :
    α (orderedChartFiberRelabel K D R g z) = orderedChartFiberRelabel K D R g (α z) := by
  let π := orderedChartFiberEval K D R
  let ρ := orderedChartFiberRelabel K D R g
  have he :
      (α).comp (ρ.toRingHom.comp π.toRingHom) =
        ρ.toRingHom.comp ((α).comp π.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change α (ρ (π (algebraMap R _ r))) = ρ (α (π (algebraMap R _ r)))
      rw [AlgHom.commutes, AlgHom.commutes, orderedChartFiberScaleOver_algebraMap, AlgHom.commutes]
    · rintro ⟨i, j⟩
      change α (ρ (π (X (i, j)))) = ρ (α (π (X (i, j))))
      simp only [π, ρ, orderedChartFiberEval, aeval_X, orderedChartFiberRelabel_coordinate,
        orderedChartFiberScaleOver_coordinate, map_smul]
  obtain ⟨v, rfl⟩ := orderedChartFiberEval_surjective K D R z
  exact DFunLike.congr_fun he v

end Fibre

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

variable (a b : Kˣ) (σ : R →+* R)
variable {h₁ : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
  (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom}
variable {h₂ : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
  (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom}
variable {h₃ : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
  (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom}

variable (hn : 0 < n) (hm : 0 < m)

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "Q" => U ⧸ I
local notation "W" => orderedChartMatchingQuotientSignSpace K D E L R hn hm
local notation "G" => OrderedMatchingPerm n m

local instance scaleMatchingSignRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance scaleMatchingSignAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

local notation "s" => orderedChartInputScaleOver K D E R a b σ h₁ h₂
local notation "sQ" => orderedChartMatchingQuotientScaleOver K D E L R a b σ
  (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
local notation "ρ[" g "]" => orderedChartMatchingRelabel K D E R hn hm (Prod.fst g) (Prod.snd g)
local notation "ρQ[" g "]" => orderedChartMatchingQuotientRelabel K D E L R hn hm g

private theorem inputScale_commutes_relabel (g : G) (u : U) : s (ρ[g] u) = ρ[g] (s u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change s (orderedChartFiberRelabel K D R g.1 x ⊗ₜ[R] orderedChartFiberRelabel K E R g.2 y) = _
    rw [orderedChartInputScaleOver_tmul, orderedChartInputScaleOver_tmul,
      orderedChartFiberScaleOver_commutes_relabel, orderedChartFiberScaleOver_commutes_relabel]
    rfl

/-- The geometric scaling of the matching quotient commutes with the
independent label permutations. -/
theorem orderedChartMatchingQuotientScaleOver_commutes_relabel (g : G) (q : Q) :
    sQ (ρQ[g] q) = ρQ[g] (sQ q) := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [orderedChartMatchingQuotientRelabel_mk, orderedChartMatchingQuotientScaleOver_mk,
    orderedChartMatchingQuotientScaleOver_mk, orderedChartMatchingQuotientRelabel_mk,
    inputScale_commutes_relabel]

theorem orderedChartMatchingQuotientScaleOver_smul (r : R) (q : Q) :
    sQ (r • q) = σ r • sQ q := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmk (r' : R) (v : U) : Ideal.Quotient.mk I (r' • v) = r' • Ideal.Quotient.mk I v :=
    map_smul (Ideal.Quotient.mkₐ R I) r' v
  have hs : s (r • u) = σ r • s u := by
    rw [Algebra.smul_def, map_mul, orderedChartInputScaleOver_algebraMap, ← Algebra.smul_def]
  calc
    _ = Ideal.Quotient.mk I (s (r • u)) := by
      rw [← hmk r u, orderedChartMatchingQuotientScaleOver_mk]
    _ = Ideal.Quotient.mk I (σ r • s u) := congrArg (Ideal.Quotient.mk I) hs
    _ = _ := by rw [hmk, orderedChartMatchingQuotientScaleOver_mk]

/-- Actual scaling restricts to the sign eigenspace of the matching quotient. -/
theorem orderedChartMatchingQuotientScaleOver_mem_sign (q : Q) (hq : q ∈ W) : sQ q ∈ W := by
  rw [orderedChartMatchingQuotientSignSpace, SignIdeal.mem_commonCharacterEigenspace] at hq ⊢
  intro g
  change ρQ[g] (sQ q) = orderedMatchingBlockSign R g • sQ q
  have hqg : ρQ[g] q = orderedMatchingBlockSign R g • q := hq g
  rw [← orderedChartMatchingQuotientScaleOver_commutes_relabel, hqg,
    orderedChartMatchingQuotientScaleOver_smul]
  congr 1
  simp only [orderedMatchingBlockSign, map_mul, map_intCast]

/-- The semilinear action on the actual sign summand, as a map to
restriction of scalars along the base torus. -/
def orderedChartMatchingQuotientSignScale :
    ModuleCat.of R W ⟶ (ModuleCat.restrictScalars σ).obj (ModuleCat.of R W) := by
  let X := ModuleCat.of R W
  let Y := (ModuleCat.restrictScalars σ).obj X
  exact @ModuleCat.ofHom R _ X Y X.isAddCommGroup X.isModule Y.isAddCommGroup Y.isModule
    { toFun := fun q ↦ ⟨sQ q.val, orderedChartMatchingQuotientScaleOver_mem_sign
        K D E L R a b σ hn hm q.val q.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add sQ x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext
        (orderedChartMatchingQuotientScaleOver_smul K D E L R a b σ r x.val) }

/-- The two Ferrers determinants contribute this common scale weight. -/
def orderedMatchingDeterminantWeight : K :=
  (a : K) ^ ((∑ j, (ferrersWords D j).1) + (∑ j, (ferrersWords E j).1)) *
    (b : K) ^ ((∑ j, (ferrersWords D j).2) + (∑ j, (ferrersWords E j).2))

omit [Algebra K R] in
private theorem signNormalizer_inv_fixed (u : Rˣ)
    (hu : (u : R) = (n.factorial : R) * (m.factorial : R)) :
    σ (↑u⁻¹ : R) = (↑u⁻¹ : R) := by
  have hfix : Units.map σ.toMonoidHom u = u := by
    apply Units.ext
    change σ (u : R) = (u : R)
    rw [hu, map_mul, map_natCast, map_natCast]
  exact congrArg (fun v : Rˣ ↦ (v : R))
    (show Units.map σ.toMonoidHom u⁻¹ = u⁻¹ by rw [map_inv, hfix])

/-- The exact normalized determinant tensor generates the sign summand
with the product of the two Ferrers scale weights. -/
theorem orderedChartMatchingQuotientScaleOver_normalizedDeterminant (u : Rˣ)
    (hu : (u : R) = (n.factorial : R) * (m.factorial : R)) :
    let z := (↑u⁻¹ : R) • Ideal.Quotient.mk I
      (orderedChartBaseChangeSignVector K D hn R ⊗ₜ[R] orderedChartBaseChangeSignVector K E hm R)
    sQ z = algebraMap K R (orderedMatchingDeterminantWeight K D E a b) • z := by
  dsimp only
  rw [orderedChartMatchingQuotientScaleOver_smul, signNormalizer_inv_fixed R σ u hu,
    orderedChartMatchingQuotientScaleOver_mk,
    orderedChartInputScaleOver_tmul, orderedChartFiberScaleOver_signVector, orderedChartFiberScaleOver_signVector,
    TensorProduct.smul_tmul_smul]
  let z : U := orderedChartBaseChangeSignVector K D hn R ⊗ₜ[R] orderedChartBaseChangeSignVector K E hm R
  let w := orderedMatchingDeterminantWeight K D E a b
  have hw :
      (algebraMap K R (a : K) ^ ∑ j, (ferrersWords D j).1) *
        (algebraMap K R (b : K) ^ ∑ j, (ferrersWords D j).2) *
        ((algebraMap K R (a : K) ^ ∑ j, (ferrersWords E j).1) *
          (algebraMap K R (b : K) ^ ∑ j, (ferrersWords E j).2)) = algebraMap K R w := by
    simp only [w, orderedMatchingDeterminantWeight, pow_add, map_mul, map_pow]
    ac_rfl
  rw [hw]
  change (↑u⁻¹ : R) • (Ideal.Quotient.mkₐ R I (algebraMap K R w • z)) =
    algebraMap K R w • ((↑u⁻¹ : R) • Ideal.Quotient.mkₐ R I z)
  rw [map_smul, smul_comm]

end QtSelection.Geometry.MonomialChart.Atlas
