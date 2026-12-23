import QtSelection.Geometry.Character.HaimanPairingOfFlat
import QtSelection.Geometry.Punctual.OrderedChartSignFrame
import QtSelection.Geometry.Punctual.SignQuotientEigenspace

/-!
# The sign frame of a single ordered input and its matching quotient
-/

noncomputable section

open AlgebraicGeometry
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MonomialChart.Representable

universe u


variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)
  (R : Type u) [CommRing R] [Algebra (CoordinateRing K (ferrersWords D)) R]
  (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "A" => orderedChartFiberRing K D R
private abbrev emptyInputPermutations (_ : Type u) (n : ℕ) := Equiv.Perm (OrderedLabel.{u} n)
local notation "G" => emptyInputPermutations K n
local notation "ρ" => orderedChartFiberLabelRepresentation K D R hn
local notation "w" => (fun σ : G ↦ ((Equiv.Perm.sign σ : ℤ) : R))

/-- The sign line in the remaining ordered input ring. -/
abbrev emptyInputChartSignSpace : Submodule R A := SignIdeal.commonCharacterEigenspace (ρ) (w)

variable (I : Ideal (orderedChartFiberRing K D R))
variable (hI : ∀ σ : Equiv.Perm (OrderedLabel.{u} n),
  I.map (orderedChartFiberRelabel K D R σ).toRingHom = I)

/-- A permutation acts on the actual quotient by the invariant matching ideal. -/
def emptyInputChartQuotientRelabel (σ : G) : (A ⧸ I) ≃ₐ[R] (A ⧸ I) :=
  Ideal.quotientEquivAlg I I (orderedChartFiberRelabelEquiv K D R hn σ) (hI σ).symm

@[simp]
theorem emptyInputChartQuotientRelabel_mk (σ : G) (x : A) :
    emptyInputChartQuotientRelabel K D R hn I hI σ (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk I (orderedChartFiberRelabel K D R σ x) := rfl

/-- The sign space of the quotient with its induced label action. -/
abbrev emptyInputChartQuotientSignSpace : Submodule R (A ⧸ I) :=
  SignIdeal.commonCharacterEigenspace
    (fun σ : G ↦ (emptyInputChartQuotientRelabel K D R hn I hI σ).toLinearMap) (w)

variable [CharZero K] [Algebra K R]

/-- The normalized determinant frames the input sign line and its quotient.
In these frames the quotient acts by the coefficient-ring quotient map. -/
theorem emptyInputChart_exists_compatibleSignFrames
    (a : reducedOrderedChartRing K D →ₗ[Chart] Chart)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D) :
    ∃ eIn : R ≃ₗ[R] emptyInputChartSignSpace K D R hn,
      ∃ eOut : (R ⧸ SignIdeal.projectedIdeal (Module.Dual.baseChange R a) I)
          ≃ₗ[R] emptyInputChartQuotientSignSpace K D R hn I hI,
        ∀ r : R, (eOut (Ideal.Quotient.mk _ r) : A ⧸ I) = Ideal.Quotient.mk I (eIn r : A) := by
  let p : A →ₗ[R] R := Module.Dual.baseChange R a
  let v := orderedChartBaseChangeSignVector K D hn R
  have hFactorial : IsUnit (n.factorial : R) := by
    rw [← map_natCast (algebraMap K R)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).map (algebraMap K R)
  obtain ⟨c, hc⟩ := hFactorial
  let s : R := ↑c⁻¹
  let ℓ : A := s • v
  have hpℓ : p ℓ = 1 := by
    change p (s • v) = 1
    rw [map_smul, smul_eq_mul]
    change (↑c⁻¹ : R) * Module.Dual.baseChange R a (orderedChartBaseChangeSignVector K D hn R) = 1
    rw [orderedChartBaseChangeAlternate_vandermonde K D hn R a ha, ← hc]
    exact Units.inv_mul c
  have hLine (σ : G) : (ρ) σ ℓ = (w) σ • ℓ := by
    change (ρ) σ (s • v) = (w) σ • (s • v)
    rw [map_smul]
    change s • orderedChartFiberRelabel K D R σ (orderedChartBaseChangeSignVector K D hn R) = _
    rw [orderedChartBaseChangeSignVector_relabel, smul_comm s]
  have hSquare (σ : G) : (w) σ * (w) σ = 1 := by
    have hs := congrArg (fun t : ℤˣ ↦ ((t : ℤ) : R)) (Int.units_mul_self (Equiv.Perm.sign σ))
    simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using hs
  have hNorm : s * (Fintype.card G : R) = 1 := by
    change (↑c⁻¹ : R) * (Fintype.card G : R) = 1
    rw [Fintype.card_perm, Fintype.card_ulift, Fintype.card_fin, ← hc]
    exact Units.inv_mul c
  have hOrbit (x : A) : p x • ℓ = s • ∑ σ : G, (w) σ • (ρ) σ x := by
    have hv : p x • v = ∑ σ : G, (w) σ • (ρ) σ x := by
      calc
        _ = ∑ σ : G, Equiv.Perm.sign σ • (ρ) σ x :=
          (orderedChartBaseChange_signedOrbit_eq_alternate_smul K D hn R a ha x).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Units.smul_def]
          exact (Int.cast_smul_eq_zsmul R (Equiv.Perm.sign σ : ℤ) ((ρ) σ x)).symm
    change p x • (s • v) = _
    rw [smul_comm (p x) s, hv]
  have hPreserves (σ : G) (x : A) (hx : x ∈ I) : (ρ) σ x ∈ I := by
    change orderedChartFiberRelabel K D R σ x ∈ I
    rw [← hI σ]
    exact Ideal.mem_map_of_mem (orderedChartFiberRelabel K D R σ).toRingHom hx
  have hStable := SignIdeal.smul_mem_of_weightedOrbit I (fun (σ : G) x ↦ (ρ) σ x) (w) s p ℓ
    hPreserves hOrbit
  let ρq (σ : G) := (emptyInputChartQuotientRelabel K D R hn I hI σ).toLinearMap
  let eOut := SignIdeal.quotientCharacterEquiv p I (ℓ := ℓ) hpℓ hStable (ρ) ρq (w) s
    (emptyInputChartQuotientRelabel_mk K D R hn I hI) hLine hSquare hNorm hOrbit
  let ℓIn : emptyInputChartSignSpace K D R hn :=
    ⟨ℓ, (SignIdeal.mem_commonCharacterEigenspace (ρ) (w) ℓ).mpr hLine⟩
  let f := LinearMap.toSpanSingleton R (emptyInputChartSignSpace K D R hn) ℓIn
  have hf (r : R) : (f r : A) = r • ℓ := rfl
  have hInj : Function.Injective f := by
    intro r t he
    have hp := congrArg (fun y : emptyInputChartSignSpace K D R hn ↦ p y.val) he
    change p (r • ℓ) = p (t • ℓ) at hp
    simpa only [map_smul, hpℓ, smul_eq_mul, mul_one] using hp
  have hSurj : Function.Surjective f := by
    intro y
    refine ⟨p y.val, Subtype.ext ?_⟩
    rw [hf]
    have hy := (SignIdeal.mem_commonCharacterEigenspace (ρ) (w) y.val).mp y.property
    have hSum : (∑ σ : G, (w) σ • (ρ) σ y.val) = (Fintype.card G : R) • y.val := by
      simp_rw [hy, smul_smul, hSquare, one_smul]
      rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul R]
    calc
      _ = s • ∑ σ : G, (w) σ • (ρ) σ y.val := hOrbit y.val
      _ = _ := by rw [hSum, smul_smul, hNorm, one_smul]
  let eIn := LinearEquiv.ofBijective f ⟨hInj, hSurj⟩
  refine ⟨eIn, eOut, fun r ↦ ?_⟩
  change SignIdeal.nativeQuotientLine p I ℓ hStable (Ideal.Quotient.mk (SignIdeal.projectedIdeal p I) r) =
    Ideal.Quotient.mk I (r • ℓ)
  rfl

variable [IsAlgClosed K] [Flat (isospectralToHilbert K hn)]

/-- The compatible single-input sign frames can be chosen with a perfect
projection, under flatness and the punctual socle condition. -/
theorem emptyInputChart_exists_compatibleSignFrames_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ p : A →ₗ[R] R, SignIdeal.IsPerfect p ∧
      ∃ eIn : R ≃ₗ[R] emptyInputChartSignSpace K D R hn,
        ∃ eOut : (R ⧸ SignIdeal.projectedIdeal p I) ≃ₗ[R] emptyInputChartQuotientSignSpace K D R hn I hI,
          ∀ r : R, (eOut (Ideal.Quotient.mk _ r) : A ⧸ I) = Ideal.Quotient.mk I (eIn r : A) := by
  obtain ⟨a, ⟨ha, hp⟩, _⟩ :=
    reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_flat_of_socle K D hn hSocle R
  exact ⟨Module.Dual.baseChange R a, splittingProductPairing_isPerfect _ hp.surjective,
    emptyInputChart_exists_compatibleSignFrames K D R hn I hI a ha⟩

end QtSelection.Geometry.Character
