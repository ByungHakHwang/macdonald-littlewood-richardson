import QtSelection.Geometry.Character.OrderedMatchingPointTor
import QtSelection.Geometry.Character.PointComplexTrace
import QtSelection.Geometry.Character.PointTorInvariantTrace

/-!
# The affine point Euler trace of the actual matching sign submodule
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable Koszul

set_option quotPrecheck false

set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "P" => orderedChartMatchingIdeal K D E L R
local notation "c" => isospectralTripleHilbertChart K D E L R hn hm h
local notation "e" => orderedUnionTripleChartEquation K hn hm h (c)
local notation "N" => ModuleCat.of R (U ⧸ P)
local notation "ρ" => orderedChartMatchingQuotientRepresentation K D E L R hn hm
local notation "shape" => ComplexShape.down ℕ
local notation "point" => ModuleCat.of R K
local notation "F[" p "]" => (Tor (ModuleCat R) p).obj (point)
local notation "chain" => scalarTensorComplex R e (point)
local notation "lab[" g "]" => orderedTriplePointKoszulRelabel K D E L R hn hm h g
local notation "G" => OrderedMatchingPerm.{0} n m
local notation "W" => orderedChartMatchingQuotientSignSpace K D E L R hn hm
local notation "res" => ModuleCat.restrictScalars (algebraMap K R)
local notation "toChart" => ModuleCat.restrictScalars (algebraMap R K)
local notation "twist" => ModuleCat.restrictScalars σ.toRingHom
local notation "scale" => orderedChartMatchingQuotientScaleHom K D E L R a b σ h₁ h₂ h₃
local notation "signScale" => orderedChartMatchingQuotientSignScale K D E L R a b σ.toRingHom hn hm
  (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
local notation "torus" => orderedTriplePointKoszulScale K D E L R hn hm h a b σ h₁ h₂ h₃ hOpen hPoint
local notation "tN[" p "]" => pointTorSemilinearAction K σ.toRingEquiv hPoint (scale) p
local notation "tW[" p "]" => pointTorSemilinearAction K σ.toRingEquiv hPoint (signScale) p
local notation "homIso[" p "]" => torIsoOrderedMatchingQuotientKoszul K D E L R hn hm h hOpen p
local notation "relTor[" p "," g "]" => (F[p]).map (ModuleCat.ofHom ((ρ) g))
set_option hygiene true

variable (K : Type) [Field K] [CharZero K] {n m : ℕ}
variable (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m) (L : FerrersIndex.{0} (n + m))
variable (R : Type) [CommRing R] [Algebra K R]

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance orderedMatchingPointEulerInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedMatchingPointEulerInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedMatchingPointEulerRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedMatchingPointEulerAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)

variable (a b : Kˣ) (σ : R ≃ₐ[K] R)

variable
  (h₁ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
  (h₂ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
    (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom)
  (h₃ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom)

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)] [IsAlgClosed K] [IsNoetherianRing R] [Nontrivial R]

variable (hOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h))
variable [Algebra R K]

variable (hPoint : ∀ r, algebraMap R K (σ r) = algebraMap R K r)

omit [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
  [IsAlgClosed K] [IsNoetherianRing R] [Nontrivial R] in
private theorem trace_matchingSign_eq_average (p : ℕ)
    [FiniteDimensional K ((res).obj ((F[p]).obj N))] :
    LinearMap.trace K ((res).obj ((F[p]).obj (ModuleCat.of R W))) ((res).map (tW[p])).hom =
      (Fintype.card G : K)⁻¹ * ∑ g : G, orderedMatchingBlockSign K g *
        LinearMap.trace K ((res).obj ((F[p]).obj N))
          ((res).map ((F[p]).map (ModuleCat.ofHom ((ρ) g)) ≫ tN[p])).hom := by
  let τ' := orderedChartMatchingQuotientSignTwist K D E L R hn hm
  let χ := fun g : G ↦ orderedMatchingBlockSign K g
  have hCard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let : Invertible (Fintype.card G : K) := invertibleOfNonzero hCard
  let : Invertible (Fintype.card G : R) := by
    rw [← map_natCast (algebraMap K R)]
    exact Invertible.map (algebraMap K R) _
  have hTwist (g : G) : τ' g = algebraMap K R (χ g) • (ρ) g := by
    change orderedMatchingBlockSign R g • (ρ) g = _
    simp only [χ, orderedMatchingBlockSign, map_mul, map_intCast]
  have hh (P' : Submodule R (U ⧸ P)) (hP : τ'.invariants = P')
      (φ : ModuleCat.of R P' ⟶ (twist).obj (ModuleCat.of R P'))
      (hφ : ModuleCat.ofHom P'.subtype ≫ scale = φ ≫ (twist).map (ModuleCat.ofHom P'.subtype)) :
      LinearMap.trace K ((res).obj ((F[p]).obj (ModuleCat.of R P')))
        ((res).map (pointTorSemilinearAction K σ.toRingEquiv hPoint φ p)).hom =
      (Fintype.card G : K)⁻¹ * ∑ g : G, χ g * LinearMap.trace K ((res).obj ((F[p]).obj N))
        ((res).map ((F[p]).map (ModuleCat.ofHom ((ρ) g)) ≫ tN[p])).hom := by
    subst P'
    exact trace_pointTorInvariants_eq_weightedAverage K R τ' σ.toRingEquiv hPoint p
      (scale) φ hφ (ρ) χ hTwist hCard
  exact hh W (orderedChartMatchingQuotientSignTwist_invariants K D E L R hn hm) (signScale)
    (orderedChartMatchingQuotientScaleHom_inclusion K D E L R hn hm a b σ h₁ h₂ h₃)

variable [IsScalarTower K R K]

omit [IsScalarTower K R K] in
private theorem matchingQuotientJointTor_naturality (p : ℕ) (g : G) :
    (relTor[p,g] ≫ tN[p]) ≫ (homIso[p]).hom =
      (homIso[p]).hom ≫ HomologicalComplex.homologyMap (lab[g] ≫ torus) p := by
  let i := homIso[p]
  let relabel := relTor[p,g]
  let scaleHomology := HomologicalComplex.homologyMap (torus) p
  let relabelHomology := HomologicalComplex.homologyMap (lab[g]) p
  have hl : relabel ≫ i.hom = i.hom ≫ relabelHomology :=
    torIsoOrderedMatchingQuotientKoszul_relabel K D E L R hn hm h hOpen p g
  have hs : tN[p] ≫ i.hom = i.hom ≫ scaleHomology :=
    torIsoOrderedMatchingQuotientKoszul_scale K D E L R hn hm h a b σ h₁ h₂ h₃ hOpen hPoint p
  calc
    _ = relabel ≫ (tN[p] ≫ i.hom) := Category.assoc _ _ _
    _ = relabel ≫ (i.hom ≫ scaleHomology) := congrArg (relabel ≫ ·) hs
    _ = (relabel ≫ i.hom) ≫ scaleHomology := (Category.assoc _ _ _).symm
    _ = (i.hom ≫ relabelHomology) ≫ scaleHomology := congrArg (· ≫ scaleHomology) hl
    _ = i.hom ≫ (relabelHomology ≫ scaleHomology) := Category.assoc _ _ _
    _ = _ := congrArg (i.hom ≫ ·) (HomologicalComplex.homologyMap_comp (lab[g]) (torus) p).symm

private theorem trace_matchingQuotientJointTor_eq_homology
    {C' : ChainComplex (ModuleCat K) ℕ}
    (j' : (chain) ≅ ((toChart).mapHomologicalComplex shape).obj C')
    (p : ℕ) (g : G) (ψ : C' ⟶ C')
    (hψ : (lab[g] ≫ torus) ≫ j'.hom = j'.hom ≫ ((toChart).mapHomologicalComplex shape).map ψ) :
    LinearMap.trace K ((res).obj ((F[p]).obj N)) ((res).map (relTor[p,g] ≫ tN[p])).hom =
      LinearMap.trace K (C'.homology p) (HomologicalComplex.homologyMap ψ p).hom :=
  pointComplexHomology_trace R K j' ((F[p]).obj N) p (homIso[p])
    (relTor[p,g] ≫ tN[p]) (lab[g] ≫ torus) ψ
    (matchingQuotientJointTor_naturality K D E L R hn hm h a b σ h₁ h₂ h₃ hOpen hPoint p g) hψ

private theorem trace_matchingSignTor_eq_homologyAverage
    {C' : ChainComplex (ModuleCat K) ℕ}
    (j' : (chain) ≅ ((toChart).mapHomologicalComplex shape).obj C')
    (ψ : G → (C' ⟶ C'))
    (hψ : ∀ g, (lab[g] ≫ torus) ≫ j'.hom = j'.hom ≫ ((toChart).mapHomologicalComplex shape).map (ψ g))
    (p : ℕ) [FiniteDimensional K (C'.X p)] :
    LinearMap.trace K ((res).obj ((F[p]).obj (ModuleCat.of R W))) ((res).map (tW[p])).hom =
    ∑ g : G, ((Fintype.card G : K)⁻¹ * orderedMatchingBlockSign K g) *
      LinearMap.trace K (C'.homology p) (HomologicalComplex.homologyMap (ψ g) p).hom := by
  let : FiniteDimensional K ((res).obj ((F[p]).obj N)) :=
    pointComplexHomology_finite R K j' ((F[p]).obj N) p (homIso[p])
  rw [trace_matchingSign_eq_average K D E L R hn hm a b σ h₁ h₂ h₃ hPoint p, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hTrace := trace_matchingQuotientJointTor_eq_homology K D E L R hn hm h a b σ h₁ h₂ h₃
    hOpen hPoint j' p g (ψ g) (hψ g)
  exact (congrArg (fun z : K ↦ (Fintype.card G : K)⁻¹ * (orderedMatchingBlockSign K g * z)) hTrace).trans
    (mul_assoc _ _ _).symm

set_option maxHeartbeats 1000000 in
/-- The Euler trace on the native matching sign Tor is the sign average of
the weighted term traces on any equivariantly specialised point complex. -/
theorem orderedMatchingSignTor_eulerTrace_eq_termAverage
    {C' : ChainComplex (ModuleCat K) ℕ} [∀ p, FiniteDimensional K (C'.X p)]
    (j' : (chain) ≅ ((toChart).mapHomologicalComplex shape).obj C')
    (ψ : G → (C' ⟶ C'))
    (hψ : ∀ g, (lab[g] ≫ torus) ≫ j'.hom = j'.hom ≫ ((toChart).mapHomologicalComplex shape).map (ψ g))
    (r : ℕ) (hr : C'.d (r + 1) r = 0) :
    (∑ p ∈ Finset.range (r + 1), (-1 : K) ^ p *
      LinearMap.trace K ((res).obj ((F[p]).obj (ModuleCat.of R W))) ((res).map (tW[p])).hom) =
    ∑ p ∈ Finset.range (r + 1), (-1 : K) ^ p * ∑ g : G,
      ((Fintype.card G : K)⁻¹ * orderedMatchingBlockSign K g) *
        LinearMap.trace K (C'.X p) ((ψ g).f p).hom := by
  rw [chainComplex_weighted_alternating_trace_eq_homology C' ψ _ r hr]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (((-1 : K) ^ p) * ·)
    (trace_matchingSignTor_eq_homologyAverage K D E L R hn hm h a b σ h₁ h₂ h₃ hOpen hPoint j' ψ hψ p)

end QtSelection.Geometry.MonomialChart.Atlas
