import QtSelection.Geometry.Canonical.ClosedQuotientConormalBaseChange

/-!
# Cotangent maps in a commuting square of closed quotients

The ambient differential map and the differential map of the quotients
commute with the native conormal inclusion and cotangent projection.
-/

noncomputable section

open KaehlerDifferential
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u


variable (K : Type u) {R S B D : Type u}
  [CommRing K] [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra K R] [Algebra K S]
  [Algebra R S] [Algebra R B] [Algebra S D] [Algebra B D] [Algebra R D]
  [IsScalarTower K R S] [IsScalarTower R B D] [IsScalarTower R S D]

local notation "I" => RingHom.ker (algebraMap R B)
local notation "J" => RingHom.ker (algebraMap S D)
local notation "T" => (B ⊗[R] Ω[R⁄K])
local notation "T'" => (D ⊗[S] Ω[S⁄K])
local notation "C" => (B ⊗[R] I)
local notation "C'" => (D ⊗[S] J)

/-- The ambient cotangent map with coefficients in the closed quotient. -/
def closedQuotientCotangentSpaceCoefficient : T →ₗ[B] T' :=
  closedQuotientTensorCoefficient (KaehlerDifferential.map K K R S)

@[simp]
theorem closedQuotientCotangentSpaceCoefficient_tmul (b : B) (w : Ω[R⁄K]) :
    closedQuotientCotangentSpaceCoefficient K (D := D) (b ⊗ₜ[R] w) =
      algebraMap B D b ⊗ₜ[S] KaehlerDifferential.map K K R S w := rfl

variable [Algebra K B] [Algebra K D] [IsScalarTower K B D]

/-- The native map on the absolute differentials of the closed quotients. -/
abbrev closedQuotientCotangentCoefficient : Ω[B⁄K] →ₗ[B] Ω[D⁄K] :=
  KaehlerDifferential.map K K B D

/-- For a formally étale refinement of the quotient, extension of scalars
identifies its differentials with the differentials on the refinement. -/
theorem closedQuotientCotangentCoefficient_isBaseChange [Algebra.FormallyEtale B D] :
    IsBaseChange D (closedQuotientCotangentCoefficient K (B := B) (D := D)) :=
  KaehlerDifferential.isBaseChange_of_formallyEtale K B D

variable [IsScalarTower K R B] [IsScalarTower K S D]

private theorem closedQuotientKaehlerSquare :
    (KaehlerDifferential.map K K S D).restrictScalars R ∘ₗ KaehlerDifferential.map K K R S =
      (KaehlerDifferential.map K K B D).restrictScalars R ∘ₗ KaehlerDifferential.map K K R B := by
  let : IsScalarTower K R D := IsScalarTower.of_algebraMap_eq fun k ↦ by
    calc
      algebraMap K D k = algebraMap S D (algebraMap K S k) := IsScalarTower.algebraMap_apply K S D k
      _ = algebraMap S D (algebraMap R S (algebraMap K R k)) :=
        congrArg (algebraMap S D) (IsScalarTower.algebraMap_apply K R S k)
      _ = algebraMap R D (algebraMap K R k) := (IsScalarTower.algebraMap_apply R S D _).symm
  apply Derivation.liftKaehlerDifferential_unique
  ext r
  change KaehlerDifferential.map K K S D (KaehlerDifferential.map K K R S (KaehlerDifferential.D K R r)) =
    KaehlerDifferential.map K K B D (KaehlerDifferential.map K K R B (KaehlerDifferential.D K R r))
  simp only [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply R S D,
    ← IsScalarTower.algebraMap_apply R B D]

/-- Passing from the ambient cotangent module to quotient differentials
commutes with the original coefficient maps. -/
theorem closedQuotientCotangentSpaceCoefficient_projection (w : T) :
    mapBaseChange K S D (closedQuotientCotangentSpaceCoefficient K (S := S) (D := D) w) =
      closedQuotientCotangentCoefficient K (D := D) (mapBaseChange K R B w) := by
  let f := closedQuotientCotangentSpaceCoefficient K (R := R) (S := S) (B := B) (D := D)
  let g := closedQuotientCotangentCoefficient K (B := B) (D := D)
  have h : (mapBaseChange K S D).restrictScalars B ∘ₗ f = g ∘ₗ mapBaseChange K R B := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b y
    change mapBaseChange K S D (f (b ⊗ₜ[R] y)) = g (mapBaseChange K R B (b ⊗ₜ[R] y))
    have hy := LinearMap.congr_fun (closedQuotientKaehlerSquare K (B := B) (S := S) (D := D)) y
    change KaehlerDifferential.map K K S D (KaehlerDifferential.map K K R S y) =
      g (KaehlerDifferential.map K K R B y) at hy
    rw [show f = closedQuotientCotangentSpaceCoefficient K from rfl,
      closedQuotientCotangentSpaceCoefficient_tmul, mapBaseChange_tmul,
      mapBaseChange_tmul, map_smul, hy, IsScalarTower.algebraMap_smul D]
  exact LinearMap.congr_fun h w

omit [IsScalarTower K B D] [IsScalarTower K R B] [IsScalarTower K S D] in
/-- A coefficient map carries the conormal summand with its native
normalization into the corresponding summand after changing coefficients. -/
theorem closedQuotientCotangentSpaceCoefficient_split_inl
    (e : T ≃ₗ[B] C × Ω[B⁄K]) (e' : T' ≃ₗ[D] C' × Ω[D⁄K])
    (he : ∀ (b : B) (a : I), e (b ⊗ₜ[R] KaehlerDifferential.D K R (a : R)) = (b ⊗ₜ[R] a, 0))
    (he' : ∀ (d : D) (a : J), e' (d ⊗ₜ[S] KaehlerDifferential.D K S (a : S)) = (d ⊗ₜ[S] a, 0))
    (x : C) :
    closedQuotientCotangentSpaceCoefficient K (R := R) (S := S) (B := B) (D := D) (e.symm (x, 0)) =
      e'.symm (closedQuotientConormalCoefficient (R := R) (S := S) (B := B) (D := D) x, 0) := by
  let f := closedQuotientCotangentSpaceCoefficient K (R := R) (S := S) (B := B) (D := D)
  let u := closedQuotientConormalCoefficient (R := R) (S := S) (B := B) (D := D)
  have h : f ∘ₗ (e.symm.toLinearMap ∘ₗ LinearMap.inl B C Ω[B⁄K]) =
      ((e'.symm.toLinearMap ∘ₗ LinearMap.inl D C' Ω[D⁄K]).restrictScalars B) ∘ₗ u := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b a
    change f (e.symm (b ⊗ₜ[R] a, 0)) = e'.symm (u (b ⊗ₜ[R] a), 0)
    have hb := e.symm_apply_eq.mpr (he b a).symm
    rw [hb, show f = closedQuotientCotangentSpaceCoefficient K (R := R) (S := S) (B := B) (D := D) from rfl,
      closedQuotientCotangentSpaceCoefficient_tmul, KaehlerDifferential.map_D,
      show u = closedQuotientConormalCoefficient (R := R) (S := S) (B := B) (D := D) from rfl,
      closedQuotientConormalCoefficient_tmul]
    exact (e'.symm_apply_eq.mpr (he' (algebraMap B D b)
      (closedQuotientKernelCoefficient (R := R) (S := S) (B := B) (D := D) a)).symm).symm
  exact LinearMap.congr_fun h x

/-- The second component of a normalized cotangent splitting is natural
for the native differential map on the quotient. -/
theorem closedQuotientCotangentSpaceCoefficient_split_snd
    (e : T ≃ₗ[B] C × Ω[B⁄K]) (e' : T' ≃ₗ[D] C' × Ω[D⁄K])
    (he : ∀ w, (e w).2 = mapBaseChange K R B w)
    (he' : ∀ w, (e' w).2 = mapBaseChange K S D w) (x : T) :
    (e' (closedQuotientCotangentSpaceCoefficient K (R := R) (S := S) (B := B) (D := D) x)).2 =
      closedQuotientCotangentCoefficient K (B := B) (D := D) (e x).2 := by
  exact (he' _).trans
    ((closedQuotientCotangentSpaceCoefficient_projection K (R := R) (S := S) (B := B) (D := D) x).trans
      (congrArg (closedQuotientCotangentCoefficient K (B := B) (D := D)) (he x).symm))

variable [Algebra.FormallySmooth K R] [Algebra.FormallySmooth K S]
  [Algebra.FormallySmooth K B] [Algebra.FormallySmooth K D]

/-- The native cotangent splittings preserve the conormal inclusion and
cotangent projection under coefficient change. -/
theorem closedQuotientCotangentSplit_coefficient
    (hB : Function.Surjective (algebraMap R B)) (hD : Function.Surjective (algebraMap S D)) :
    let eB := conormalCotangentSplit K R B hB
    let eD := conormalCotangentSplit K S D hD
    let f := closedQuotientCotangentSpaceCoefficient K (R := R) (S := S) (B := B) (D := D)
    let u := closedQuotientConormalCoefficient (R := R) (S := S) (B := B) (D := D)
    let g := closedQuotientCotangentCoefficient K (B := B) (D := D)
    (∀ x : C, f (eB.symm (x, 0)) = eD.symm (u x, 0)) ∧
      ∀ x : T, (eD (f x)).2 = g (eB x).2 :=
  ⟨closedQuotientCotangentSpaceCoefficient_split_inl K (R := R) (S := S) (B := B) (D := D) _ _
      (conormalCotangentSplit_equations K R B hB).1 (conormalCotangentSplit_equations K S D hD).1,
    closedQuotientCotangentSpaceCoefficient_split_snd K (R := R) (S := S) (B := B) (D := D) _ _
      (conormalCotangentSplit_equations K R B hB).2 (conormalCotangentSplit_equations K S D hD).2⟩

end QtSelection.Geometry.Canonical
