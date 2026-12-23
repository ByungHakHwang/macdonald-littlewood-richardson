import QtSelection.Geometry.Character.ActualGraphTripleChartQuotient
import QtSelection.Geometry.HamiltonianFlow.AffineSmoothnessBridge
import QtSelection.Geometry.HamiltonianFlow.RegularHamiltonianGlobal
import QtSelection.Geometry.HamiltonianFlow.TripleChartHamiltonian
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.Integral

/-!
# The Hamiltonian derivation of an actual union-graph equation
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open scoped TensorProduct

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas MonomialChart.Representable TraceBridge SymplecticReduction
open Character (hilbertTripleChartLeft hilbertTripleChartRight hilbertTripleChartOutput)

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1500000

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "𝒜" => TripleChartRing K D E F
local notation "Y" => globalUnionGraphClosure K hn hm h
local notation "base" => globalUnionGraphClosureToBase K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "ambient" => chartTripleInclusion K D E F hn hm h
local notation "L" => (hilbertTripleChartLeft (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))
local notation "inclR" => (hilbertTripleChartRight (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))
local notation "O" => (hilbertTripleChartOutput (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))
local notation "signs" => tripleWedgeSign (K := K) D E F
local notation "formX" => tripleWedgeX (K := K) D E F
local notation "formY" => tripleWedgeY (K := K) D E F

include hn hm h in
omit [IsAlgClosed K] in
/-- The actual triple Ferrers affine chart is a smooth algebra. -/
theorem tripleChart_algebraSmooth : Algebra.Smooth K 𝒜 := by
  let p := pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h) ≫ ferrersToBase K h
  let : Smooth (inputPairToBase K hn hm) := by unfold inputPairToBase; infer_instance
  let : Smooth p := by dsimp [p]; infer_instance
  have hs : Smooth (Spec.algebraMap K 𝒜) :=
    chartTripleInclusion_over_base K D E F hn hm h ▸ inferInstanceAs (Smooth (ambient ≫ p))
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)

omit [CharZero K] in
/-- Orthogonality to all directions annihilating the graph equations forces
annihilation of the equations at every point in a smooth presentation. -/
theorem tripleChart_equations_annihilated_of_orthogonal
    {B : Type u} [CommRing B] [Algebra K B] [Algebra.IsStandardSmooth K B]
    (a : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion a]
    (p : 𝒜 →ₐ[K] B) (ha : a ≫ j = Spec.map (CommRingCat.ofHom p.toRingHom) ≫ ambient)
    (e : B →ₐ[K] K) (I : Ideal 𝒜) (hI : I ≤ RingHom.ker p.toRingHom) :
    ∀ v : PointDerivation (e.comp p),
      (∀ w : PointDerivation (e.comp p), (∀ z ∈ I, w z = 0) →
        pointedExactWedgeForm (e.comp p) signs formX formY w v = 0) → ∀ z ∈ I, v z = 0 := by
  intro v hv
  have hFamilies := ha.trans (specMap_chartTripleInclusion K D E F hn hm h p)
  let τ := tripleFerrersPointDerivationEquiv D E F (e.comp p)
  let T := unionGraphChartTangentMap (p.comp L) (p.comp inclR) (p.comp O) e
  have hLag := unionGraphChartTangentMap_range_eq_orthogonal hn hm h a
    (p.comp L) (p.comp inclR) (p.comp O) hFamilies e
  change LinearMap.range T = _ at hLag
  have hRe (w : PointDerivation e) : τ (restrictPointDerivation e p w) = T w := rfl
  have hKill (w : PointDerivation e) (z : 𝒜) (hz : z ∈ I) : restrictPointDerivation e p w z = 0 := by
    rw [restrictPointDerivation_apply, show p z = 0 from hI hz, map_zero]
  have hMem : τ v ∈ LinearMap.range T := by
    rw [hLag, LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨w, rfl⟩
    rw [← hRe]
    exact (pointedExactWedgeForm_tripleWedge_eq D E F (e.comp p) (restrictPointDerivation e p w) v).symm.trans
      (hv _ (hKill w))
  obtain ⟨w, hw⟩ := hMem
  have heq : restrictPointDerivation e p w = v := τ.injective ((hRe w).trans hw)
  exact heq ▸ hKill w

/-- The previous orthogonality criterion holds at all smooth rational
points of a quotient graph chart, through a standard smooth localization. -/
theorem tripleChart_equations_annihilated_of_smooth_orthogonal
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap K (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (e : (𝒜 ⧸ I) →ₐ[K] K)
    (he : b ⟨RingHom.ker e.toRingHom, RingHom.ker_isPrime e.toRingHom⟩ ∈ (base).smoothLocus) :
    let q : 𝒜 →ₐ[K] (𝒜 ⧸ I) := Ideal.Quotient.mkₐ K I
    ∀ v : PointDerivation (e.comp q),
      (∀ w : PointDerivation (e.comp q), (∀ z ∈ I, w z = 0) →
        pointedExactWedgeForm (e.comp q) signs formX formY w v = 0) → ∀ z ∈ I, v z = 0 := by
  intro q
  let : Algebra.Smooth K 𝒜 := tripleChart_algebraSmooth D E F hn hm h
  let : Algebra.FinitePresentation K (𝒜 ⧸ I) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let P := RingHom.ker e.toRingHom
  let : P.IsPrime := RingHom.ker_isPrime e.toRingHom
  have hSmooth : Algebra.IsSmoothAt K P := (mem_smoothLocus_openAffine_iff base b hb _).mp he
  obtain ⟨s, hs, hStd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K P
  let B := Localization.Away s
  let l : (𝒜 ⧸ I) →ₐ[K] B := IsScalarTower.toAlgHom K (𝒜 ⧸ I) B
  let p : 𝒜 →ₐ[K] B := l.comp q
  let a := Spec.algebraMap (𝒜 ⧸ I) B ≫ b
  let : IsOpenImmersion (Spec.algebraMap (𝒜 ⧸ I) B) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (𝒜 ⧸ I)) s
  let : IsOpenImmersion a := inferInstance
  let : Algebra.IsStandardSmooth K B := hStd
  let e' : B →ₐ[K] K := IsLocalization.Away.liftAlgHom s (isUnit_iff_ne_zero.mpr hs)
  have hE : e'.comp p = e.comp q := by
    apply AlgHom.ext
    intro x
    exact IsLocalization.Away.lift_eq (S := B) (g := e.toRingHom) s (isUnit_iff_ne_zero.mpr hs) (q x)
  have ha : a ≫ j = Spec.map (CommRingCat.ofHom p.toRingHom) ≫ ambient := by
    change (Spec.algebraMap (𝒜 ⧸ I) B ≫ b) ≫ j = _
    rw [Category.assoc, hi, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hI : I ≤ RingHom.ker p.toRingHom := by
    intro z hz
    change l (Ideal.Quotient.mk I z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  rw [← hE]
  exact tripleChart_equations_annihilated_of_orthogonal D E F hn hm h a p ha e' I hI


/-- A graph equation in a specified triple Ferrers chart yields an exact
regular Hamiltonian derivation preserving the ideal of the actual closure. -/
theorem exists_regularHamiltonian_preserving_unionGraphChart
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap K (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (f : 𝒜) (hf : f ∈ I) : ∃ V : Derivation K 𝒜 𝒜,
      regularContraction (K := K) signs formX formY V.liftKaehlerDifferential =
        KaehlerDifferential.D K 𝒜 f ∧ ∀ z ∈ I, V z ∈ I := by
  let : Algebra.Smooth K 𝒜 := tripleChart_algebraSmooth D E F hn hm h
  obtain ⟨V, hV⟩ := exists_regularHamiltonian_of_nondegenerate signs formX formY
    (tripleWedge_nondegenerate D E F) f
  refine ⟨V, hV, ?_⟩
  let : IsIntegral Y := globalUnionGraphClosure_isIntegral K hn hm h
  have hRed : _root_.IsReduced (𝒜 ⧸ I) :=
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion b)
  have hRad := (Ideal.isRadical_iff_quotient_reduced I).mpr hRed
  let q := Ideal.Quotient.mkₐ K I
  let rational (e : (𝒜 ⧸ I) →ₐ[K] K) : PrimeSpectrum (𝒜 ⧸ I) :=
    ⟨RingHom.ker e.toRingHom, RingHom.ker_isPrime e.toRingHom⟩
  let U : Set (PrimeSpectrum (𝒜 ⧸ I)) := (fun x ↦ b x) ⁻¹' ((base).smoothLocus : Set Y)
  let S : Set (𝒜 →ₐ[K] K) := Set.range fun e : {e : (𝒜 ⧸ I) →ₐ[K] K // rational e ∈ U} ↦ e.val.comp q
  have hOpen : IsOpen U := (base).smoothLocus.isOpen.preimage b.continuous
  have hDense : Dense U := (base).dense_smoothLocus_of_perfectField.preimage b.isOpenEmbedding.isOpenMap
  refine regularHamiltonian_preserves_radicalIdeal_of_dense_lagrangian (K := K)
    signs formX formY V 1 f (by simpa only [one_smul] using hV) I hRad hf (S := S) ?_ ?_
  · apply (zeroLocus_subset_closure_rational_points (K := K) I U hOpen hDense).trans (closure_mono ?_)
    rintro x ⟨e, he, hx⟩
    refine ⟨e.comp q, ⟨⟨e, he⟩, rfl⟩, ?_⟩
    exact PrimeSpectrum.ext hx.symm
  · rintro _ ⟨⟨e, he⟩, rfl⟩
    exact tripleChart_equations_annihilated_of_smooth_orthogonal D E F hn hm h I b hb hi e he

end QtSelection.Geometry.HamiltonianFlow
