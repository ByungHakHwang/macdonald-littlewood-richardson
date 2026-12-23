import QtSelection.ContentRule.GraphTangents
import QtSelection.ContentRule.UnionArc
import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphClosureKernel
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Tangent vectors of the union graph and arcs

Let `T` be a triple of diagrams with Littlewood–Richardson coefficient one. We prove that every
tangent vector of the union graph at the monomial point of `T` is the tangent vector of an arc
over the formal power series in `t` whose general point is a disjoint union. Conversely, for every
triple, the tangent vector of such an arc is tangent to the union graph.

The union graph is smooth at the monomial point, so a neighborhood has étale coordinates. A
first-order point extends to a power series point whose coordinates are arbitrary modulo `t ^ 2`.
Since power series form an infinite domain, the coordinates can be chosen such that a given nonzero
divisor does not vanish. For the converse, a family over the power series which is a disjoint union
over a dense open subset gives a point of the schematic closure of the union graph.
-/

noncomputable section

namespace QtSelection.ContentRule

/-! ### Power series points of smooth algebras -/

section SmoothArcs

open TrivSqZeroExt

variable {K : Type*} [Field K]

/-- The first two coefficients of a power series as a dual number. -/
private def arcResidue (K : Type*) [Field K] : PowerSeries K →ₐ[K] DualNumber K where
  toFun f := ⟨f.constantCoeff, f.coeff 1⟩
  map_one' := TrivSqZeroExt.ext (map_one _)
    ((PowerSeries.coeff_one 1).trans (ite_eq_right one_ne_zero))
  map_mul' f g := TrivSqZeroExt.ext (map_mul _ f g) <| (PowerSeries.coeff_one_mul f g).trans <| by
    change _ = f.constantCoeff * g.coeff 1 + f.coeff 1 * g.constantCoeff
    ring
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_add' f g := TrivSqZeroExt.ext (map_add _ f g) (map_add _ f g)
  commutes' c := TrivSqZeroExt.ext (PowerSeries.constantCoeff_C c)
    ((PowerSeries.coeff_C 1 c).trans (ite_eq_right one_ne_zero))

private theorem arcResidue_fst (f : PowerSeries K) : (arcResidue K f).fst = f.constantCoeff := rfl

private theorem arcResidue_C (c : K) : arcResidue K (PowerSeries.C c) = inl c :=
  (arcResidue K).commutes c

private theorem arcResidue_X : arcResidue K PowerSeries.X = inr 1 :=
  TrivSqZeroExt.ext PowerSeries.constantCoeff_X PowerSeries.coeff_one_X

private theorem arcResidue_surjective : Function.Surjective (arcResidue K) := fun c ↦
  ⟨.C c.fst + .X * .C c.snd, by
    rw [map_add, map_mul, arcResidue_C, arcResidue_C, arcResidue_X]
    ext <;> simp⟩

private theorem ker_arcResidue :
    RingHom.ker (arcResidue K).toRingHom = Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h m hm
    interval_cases m
    · exact (PowerSeries.coeff_zero_eq_constantCoeff_apply f).trans
        (congrArg TrivSqZeroExt.fst h)
    · exact congrArg TrivSqZeroExt.snd h
  · exact fun h ↦ TrivSqZeroExt.ext
      ((PowerSeries.coeff_zero_eq_constantCoeff_apply f).symm.trans (h 0 (by simp))) (h 1 (by simp))

/-- A nonzero divisor of an étale algebra over a domain divides a nonzero element of the
domain. -/
private theorem exists_dvd_algebraMap {P R : Type*} [CommRing P] [IsDomain P]
    [IsNoetherianRing P] [CommRing R] [Algebra P R] [Algebra.Etale P R] {s : R}
    (hs : s ∈ nonZeroDivisors R) : ∃ p : P, p ≠ 0 ∧ s ∣ algebraMap P R p := by
  have : Module.Finite (FractionRing P) (TensorProduct P (FractionRing P) R) :=
    Algebra.FormallyUnramified.finite_of_free _ _
  have h : IsAlgebraic P (Algebra.TensorProduct.includeRight (R := P) (A := FractionRing P) s) :=
    (IsFractionRing.isAlgebraic_iff P (FractionRing P) _).mpr (.of_finite _ _)
  exact ((isAlgebraic_algHom_iff _ (Algebra.TensorProduct.includeRight_injective
    (IsFractionRing.injective P (FractionRing P)))).mp h).exists_nonzero_dvd hs

/-- A first-order point of an étale algebra `R` over `P` lifts to a power series point which
extends a given lift of its restriction to `P`. -/
private theorem exists_lift_of_etale {P R : Type*} [CommRing P] [CommRing R] [Algebra K P]
    [Algebra K R] (g : P →ₐ[K] R) (hg : g.toRingHom.Etale) (α : R →ₐ[K] DualNumber K)
    (θ : P →ₐ[K] PowerSeries K) (hθ : (arcResidue K).comp θ = α.comp g) :
    ∃ β : R →ₐ[K] PowerSeries K, (arcResidue K).comp β = α ∧ β.comp g = θ := by
  let := g.toRingHom.toAlgebra
  have : Algebra.Etale P R := hg
  let := θ.toRingHom.toAlgebra
  let := (α.comp g).toRingHom.toAlgebra
  replace hθ (q : P) : arcResidue K (θ q) = α (g q) := congrArg (fun f ↦ f q) hθ
  let I : Ideal (PowerSeries K) := .span {.X}
  let f : R →ₐ[P] PowerSeries K ⧸ I :=
    { (Ideal.Quotient.mk I).comp (PowerSeries.C.comp ((fstHom K K K).comp α).toRingHom) with
      commutes' q := by
        change Ideal.Quotient.mk I (.C (α (g q)).fst) = Ideal.Quotient.mk I (θ q)
        rw [← hθ, arcResidue_fst, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton,
          PowerSeries.X_dvd_iff]
        simp }
  obtain ⟨β, hβ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  have hβg (q : P) : β (g q) = θ q := β.commutes q
  let β' : R →ₐ[K] PowerSeries K :=
    { β.toRingHom with
      commutes' k := by
        change β (algebraMap K R k) = _
        rw [← g.commutes, hβg]
        exact θ.commutes k }
  refine ⟨β', ?_, AlgHom.ext hβg⟩
  let g₁ : R →ₐ[P] DualNumber K :=
    { ((arcResidue K).comp β').toRingHom with
      commutes' q := (congrArg (arcResidue K) (hβg q)).trans (hθ q) }
  let g₂ : R →ₐ[P] DualNumber K := { α.toRingHom with commutes' _ := rfl }
  have h : g₁ = g₂ := by
    refine Algebra.FormallyUnramified.ext' (fstHom K K K).toRingHom ⟨2, ?_⟩ _ _ fun x ↦ ?_
    · rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      exact TrivSqZeroExt.ext (by simp [show x.fst = 0 from hx])
        (by simp [show x.fst = 0 from hx, show y.fst = 0 from hy])
    · have hx : Ideal.Quotient.mk I (β x) = Ideal.Quotient.mk I (.C (α x).fst) :=
        congrArg (fun f : R →ₐ[P] PowerSeries K ⧸ I ↦ f x) hβ
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
        PowerSeries.constantCoeff_C, sub_eq_zero] at hx
      exact hx
  exact AlgHom.ext fun x ↦ congrArg (fun f ↦ f x) h

/-- A first-order point of a standard smooth algebra is the residue of a power series point
at which a given nonzero divisor does not vanish. -/
private theorem exists_powerSeries_point {R : Type*} [CommRing R] [Algebra K R]
    [Algebra.IsStandardSmooth K R] (α : R →ₐ[K] DualNumber K) {s : R}
    (hs : s ∈ nonZeroDivisors R) :
    ∃ β : R →ₐ[K] PowerSeries K, (arcResidue K).comp β = α ∧ β s ≠ 0 := by
  obtain ⟨_, _, _, _, ⟨Q⟩⟩ := ‹Algebra.IsStandardSmooth K R›
  have := Q.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial
    Q.dimension K R
  obtain ⟨p, hp, hsp⟩ : ∃ p, p ≠ 0 ∧ s ∣ g p := by
    let := g.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin Q.dimension) K) R := hg
    exact exists_dvd_algebraMap hs
  -- a general lift of the coordinates
  obtain ⟨c, hc, hcp⟩ : ∃ c : Fin Q.dimension → PowerSeries K,
      (∀ i, arcResidue K (c i) = α (g (.X i))) ∧ MvPolynomial.aeval c p ≠ 0 := by
    choose c hc using fun i ↦ arcResidue_surjective (α (g (.X i)))
    have : Infinite (PowerSeries K) := .of_injective _ (Polynomial.coe_injective K)
    by_contra! h
    refine hp (MvPolynomial.map_injective _ PowerSeries.C_injective ?_)
    refine MvPolynomial.funext_set (fun i ↦ Set.range fun a ↦ c i + .X ^ 2 * a)
      (fun i ↦ Set.infinite_range_of_injective ?_) fun x hx ↦ ?_
    · exact (add_right_injective _).comp (mul_right_injective₀ (by simp))
    · rw [map_zero, map_zero, MvPolynomial.eval_map]
      refine h x fun i ↦ ?_
      obtain ⟨a, ha⟩ := hx i trivial
      have h2 : arcResidue K (.X ^ 2) = 0 :=
        (ker_arcResidue (K := K)).ge (Ideal.mem_span_singleton_self _)
      rw [← ha, map_add, map_mul, h2, zero_mul, add_zero, hc]
  obtain ⟨β, hβ, hβg⟩ := exists_lift_of_etale g hg α (MvPolynomial.aeval c)
    (MvPolynomial.algHom_ext fun i ↦ by simp [hc])
  refine ⟨β, hβ, fun h ↦ hcp ?_⟩
  rw [← hβg, ← zero_dvd_iff, ← h]
  exact map_dvd β hsp

end SmoothArcs

/-! ### Families over a domain and the closure of the union graph -/

section Closure

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Geometry Geometry.MonomialChart.Atlas
open Geometry.QuadraticChart (PlaneVar)

variable {k R R' : Type} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  {n m l : ℕ}

private theorem familyToHilbert_natural (F : AffineFamily PlaneVar R n) (a : R →ₐ[k] R') :
    familyToHilbert k (F.baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ familyToHilbert k F :=
  congrArg Subtype.val <| congrArg (fun f ↦ f F) <|
    (hilbertFamilyNaturalIso k n).hom.naturality (CommAlgCat.ofHom a)

/-- The points of three families are compatible with a change of the base. -/
private theorem hilbertFamilyTriple_natural (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (H : AffineFamily PlaneVar R l) (a : R →ₐ[k] R') :
    hilbertFamilyTriple k (F.baseChange a.toRingHom) (G.baseChange a.toRingHom)
        (H.baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ hilbertFamilyTriple k F G H := by
  apply pullback.hom_ext
  · rw [Category.assoc, hilbertFamilyTriple_fst, hilbertFamilyTriple_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, hilbertFamilyPair_fst, hilbertFamilyPair_fst, familyToHilbert_natural]
    · rw [Category.assoc, hilbertFamilyPair_snd, hilbertFamilyPair_snd, familyToHilbert_natural]
  · rw [Category.assoc, hilbertFamilyTriple_snd, hilbertFamilyTriple_snd, familyToHilbert_natural]

/-- Three families are determined by their point. -/
private theorem hilbertFamilyTriple_inj {F F' : AffineFamily PlaneVar R n}
    {G G' : AffineFamily PlaneVar R m} {H H' : AffineFamily PlaneVar R l}
    (h : hilbertFamilyTriple k F G H = hilbertFamilyTriple k F' G' H') :
    F = F' ∧ G = G' ∧ H = H' := by
  have h₁ := congrArg (· ≫ pullback.fst _ _) h
  have h₂ := congrArg (· ≫ pullback.snd _ _) h
  simp only [hilbertFamilyTriple_fst, hilbertFamilyTriple_snd] at h₁ h₂
  have h₃ := congrArg (· ≫ pullback.fst _ _) h₁
  have h₄ := congrArg (· ≫ pullback.snd _ _) h₁
  simp only [hilbertFamilyPair_fst, hilbertFamilyPair_snd] at h₃ h₄
  exact ⟨familyToHilbert_injective k h₃, familyToHilbert_injective k h₄,
    familyToHilbert_injective k h₂⟩

private theorem exists_factor_image_of_dominant {X Y Z U : Scheme} (f : X ⟶ Z) (j : U ⟶ Y)
    [IsSchemeTheoreticallyDominant j] (p : Y ⟶ Z) (q : U ⟶ X) (hq : q ≫ f = j ≫ p) :
    ∃ a : Y ⟶ f.image, a ≫ f.imageι = p := by
  have hker : f.ker ≤ p.ker := calc
    f.ker ≤ (q ≫ f).ker := q.le_ker_comp f
    _ = (j ≫ p).ker := congrArg Scheme.Hom.ker hq
    _ = p.ker := by rw [Scheme.Hom.ker_comp, j.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  refine ⟨p.toImage ≫ Scheme.IdealSheafData.inclusion hker, ?_⟩
  change (p.toImage ≫ Scheme.IdealSheafData.inclusion hker) ≫ f.imageι = p
  rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]

/-- Three families over a domain, where the output lies in the inputs and the inputs are disjoint
over the complement of `r = 0`, give a point of the closure of the union graph. -/
private theorem exists_factor_hilbertUnionGraph [IsDomain R] (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (H : AffineFamily PlaneVar R (n + m)) {r : R} (hr : r ≠ 0)
    (hc : MvPolynomial.C r ∈ F.ideal ⊔ G.ideal) (hF : H.ideal ≤ F.ideal) (hG : H.ideal ≤ G.ideal) :
    ∃ a : Spec (CommRingCat.of R) ⟶ (hilbertUnionGraphMap k n m).image,
      a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k F G H := by
  let a : R →ₐ[k] Localization.Away r := IsScalarTower.toAlgHom k R _
  have hc' : IsCoprime (F.baseChange a.toRingHom).ideal (G.baseChange a.toRingHom).ideal := by
    rw [Ideal.isCoprime_iff_sup_eq, AffineFamily.baseChange_ideal, AffineFamily.baseChange_ideal,
      ← Ideal.map_sup]
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hc) ?_
    rw [MvPolynomial.map_C]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).map _
  have hH : (H.baseChange a.toRingHom).ideal =
      (F.baseChange a.toRingHom).ideal ⊓ (G.baseChange a.toRingHom).ideal :=
    congrArg AffineFamily.ideal (AffineFamily.eq_disjointUnion_of_ideal_le _ _ _ hc'
      (Ideal.map_mono (f := MvPolynomial.map a.toRingHom) hF)
      (Ideal.map_mono (f := MvPolynomial.map a.toRingHom) hG))
  obtain ⟨q, hq⟩ := (hilbertUnionGraph_factor_iff k _ _ _).mpr ⟨hc', hH⟩
  rw [hilbertFamilyTriple_natural] at hq
  have := principalMap_isSchemeTheoreticallyDominant hr
  exact exists_factor_image_of_dominant (hilbertUnionGraphMap k n m) (principalMap r)
    (hilbertFamilyTriple k F G H) q hq

private theorem isOpenImmersion_toImage_openGraph {U X Y S : Scheme} [Y.IsSeparated] (i : U ⟶ X)
    [IsOpenImmersion i] (s : X ⟶ S) (t : Y ⟶ S) (g : U ⟶ Y) (h : i ≫ s = g ≫ t)
    (f : U ⟶ pullback s t) [QuasiCompact f] (h₁ : f ≫ pullback.fst s t = i)
    (h₂ : f ≫ pullback.snd s t = g) : IsOpenImmersion f.toImage := by
  obtain rfl : f = openGraph i s t g h := pullback.hom_ext
    (h₁.trans (pullback.lift_fst _ _ _).symm) (h₂.trans (pullback.lift_snd _ _ _).symm)
  exact openGraph_toImage_isOpenImmersion i s t g h

private theorem isOpenImmersion_toImage {k : Type} [Field k] :
    IsOpenImmersion (hilbertUnionGraphMap k n m).toImage := by
  have : (hilbertScheme k (n + m)).IsSeparated := ⟨by
    rw [← terminal.comp_from (hilbertToBase k (n + m))]
    infer_instance⟩
  exact isOpenImmersion_toImage_openGraph (hilbertDisjointPairOpen k n m).ι
    (hilbertInputPairToBase k n m) (hilbertToBase k (n + m)) (hilbertDisjointUnion k n m)
    (hilbertDisjointUnion_over_base k n m).symm _
    (hilbertUnionGraphMap_fst k n m) (hilbertUnionGraphMap_snd k n m)

private theorem mem_of_C_mul_mem [IsDomain R] (F : AffineFamily PlaneVar R n) {r : R} (hr : r ≠ 0)
    {p : MvPolynomial PlaneVar R} (h : MvPolynomial.C r * p ∈ F.ideal) : p ∈ F.ideal := by
  have : Module.IsTorsionFree R (MvPolynomial PlaneVar R ⧸ F.ideal) := inferInstance
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  rw [← MvPolynomial.smul_eq_C_mul] at h
  exact (smul_eq_zero.mp h).resolve_left hr

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem mem_map_away {σ : Type*} (I : Ideal (MvPolynomial σ R)) (r : R)
    (p : MvPolynomial σ R) :
    MvPolynomial.map (algebraMap R (Localization.Away r)) p ∈
      I.map (MvPolynomial.map (algebraMap R (Localization.Away r))) ↔
        ∃ N, MvPolynomial.C r ^ N * p ∈ I := by
  refine (IsLocalization.algebraMap_mem_map_algebraMap_iff (S := MvPolynomial σ _)
    ((Submonoid.powers r).map (MvPolynomial.C (σ := σ))) I p).trans ?_
  simp [Submonoid.mem_powers_iff]

/-- Suppose that three families over a domain give a point of the closure of the union graph that
maps the complement of `r = 0` to the graph. Then the output lies in the union of the inputs and
contains the inputs, and the inputs are disjoint over the complement of `r = 0`. -/
private theorem of_factor_hilbertUnionGraph {k : Type} [Field k] [Algebra k R] [IsDomain R]
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) {r : R} (hr : r ≠ 0)
    (a : Spec (CommRingCat.of R) ⟶ (hilbertUnionGraphMap k n m).image)
    (ha : a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k F G H)
    (hra : (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆
      a ⁻¹' Set.range (hilbertUnionGraphMap k n m).toImage) :
    (∃ N, MvPolynomial.C r ^ N ∈ F.ideal ⊔ G.ideal) ∧ F.ideal * G.ideal ≤ H.ideal ∧
      H.ideal ≤ F.ideal ⊓ G.ideal := by
  let f := hilbertUnionGraphMap k n m
  have : IsOpenImmersion f.toImage := isOpenImmersion_toImage
  have hRange : Set.range (principalMap r ≫ a) ⊆ Set.range f.toImage := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    apply hra
    rw [← principalMap_opensRange]
    exact ⟨x, rfl⟩
  let b : R →ₐ[k] Localization.Away r := IsScalarTower.toAlgHom k R _
  have hq : IsOpenImmersion.lift f.toImage (principalMap r ≫ a) hRange ≫ f =
      hilbertFamilyTriple k (F.baseChange b.toRingHom) (G.baseChange b.toRingHom)
        (H.baseChange b.toRingHom) := by
    rw [hilbertFamilyTriple_natural, ← ha]
    calc
      _ = IsOpenImmersion.lift f.toImage (principalMap r ≫ a) hRange ≫ f.toImage ≫ f.imageι := by
        rw [Scheme.Hom.toImage_imageι]
      _ = _ := by rw [IsOpenImmersion.lift_fac_assoc, Category.assoc]; rfl
  obtain ⟨hc, hH⟩ := (hilbertUnionGraph_factor_iff k _ _ _).mp ⟨_, hq⟩
  replace hH : H.ideal.map (MvPolynomial.map (algebraMap R (Localization.Away r))) =
    F.ideal.map (MvPolynomial.map (algebraMap R (Localization.Away r))) ⊓
      G.ideal.map (MvPolynomial.map (algebraMap R (Localization.Away r))) := hH
  have hmem {l : ℕ} (E : AffineFamily PlaneVar R l) {p : MvPolynomial PlaneVar R}
      (hp : MvPolynomial.map (algebraMap R (Localization.Away r)) p ∈
        E.ideal.map (MvPolynomial.map (algebraMap R (Localization.Away r)))) : p ∈ E.ideal := by
    obtain ⟨N, hN⟩ := (mem_map_away _ _ _).mp hp
    rw [← map_pow] at hN
    exact mem_of_C_mul_mem E (pow_ne_zero N hr) hN
  refine ⟨?_, Ideal.mul_le.mpr fun p hp q hq ↦ hmem H ?_,
    fun p hp ↦ ⟨hmem F ?_, hmem G ?_⟩⟩
  · rw [Ideal.isCoprime_iff_sup_eq, AffineFamily.baseChange_ideal, AffineFamily.baseChange_ideal,
      ← Ideal.map_sup, Ideal.eq_top_iff_one, ← map_one (MvPolynomial.map b.toRingHom)] at hc
    simpa using (mem_map_away _ r 1).mp hc
  · rw [hH, map_mul]
    exact ⟨Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hp),
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hq)⟩
  · exact (hH.le (Ideal.mem_map_of_mem _ hp)).1
  · exact (hH.le (Ideal.mem_map_of_mem _ hp)).2

end Closure

/-! ### Families over the power series -/

section Families

open MvPolynomial TrivSqZeroExt DualPolynomial
open Geometry Geometry.MonomialTangent Geometry.Replication

variable {n : ℕ} {μ : YoungDiagram}

private theorem mem_sup_ker_iff {S R : Type*} [CommRing S] [CommRing R] (f : S →+* R)
    (hf : Function.Surjective f) {s : S} (hs : RingHom.ker f = .span {s})
    (I : Ideal (MvPolynomial (Fin 2) S)) (p : MvPolynomial (Fin 2) S) :
    p ∈ I ⊔ .span {C s} ↔ MvPolynomial.map f p ∈ I.map (MvPolynomial.map f) := by
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (MvPolynomial.map_surjective f hf),
    MvPolynomial.ker_map, hs, Ideal.map_span, Set.image_singleton]

private theorem split_arcResidue (g q : MvPolynomial (Fin 2) ℂ) :
    splitDualCoefficients (MvPolynomial.map (arcResidue ℂ).toRingHom
      (arcLift g - arcParameter * arcLift q)) = components g (-q) := by
  have h (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial.map (arcResidue ℂ).toRingHom (arcLift p) =
      MvPolynomial.map (inlHom ℂ ℂ) p := by
    rw [arcLift, MvPolynomial.map_map]
    exact congrArg (fun f ↦ MvPolynomial.map f p) (RingHom.ext arcResidue_C)
  have hX : MvPolynomial.map (arcResidue ℂ).toRingHom arcParameter = C DualNumber.eps :=
    (MvPolynomial.map_C _ _).trans (congrArg C arcResidue_X)
  rw [map_sub, map_mul, h, h, hX, map_sub, splitDualCoefficients_C_eps_mul_map_inl,
    splitDualCoefficients_map_inl]
  ext <;> simp

/-- The first-order condition on an ideal over the power series says that its reduction modulo
`t ^ 2` contains the first-order deformation. -/
private theorem tangent_le_iff (φ : diagramIdeal ℂ μ →ₗ[Plane ℂ] Plane ℂ ⧸ diagramIdeal ℂ μ)
    (I : Ideal ArcPlane) :
    (tangentAffineFamily ℂ μ φ).ideal ≤ I.map (MvPolynomial.map (arcResidue ℂ).toRingHom) ↔
      ∀ (g : diagramIdeal ℂ μ) (q : MvPolynomial (Fin 2) ℂ), Ideal.Quotient.mk _ q = φ g →
        arcLift g - arcParameter * arcLift q ∈ I ⊔ Ideal.span {arcParameter ^ 2} := by
  have hmem (p : MvPolynomial (Fin 2) (DualNumber ℂ)) :
      p ∈ (tangentAffineFamily ℂ μ φ).ideal ↔
        splitDualCoefficients p ∈ idealOfHom (diagramIdeal ℂ μ) φ := by
    rw [← tangentAffineFamily_splitIdeal]
    refine ⟨Ideal.mem_map_of_mem _, fun h ↦ ?_⟩
    obtain ⟨x, hx, hxp⟩ := (Ideal.mem_map_iff_of_surjective
      (splitDualCoefficients (σ := Fin 2) (K := ℂ)) splitDualCoefficients_surjective).mp h
    exact splitDualCoefficients_injective hxp ▸ hx
  have hker (p : ArcPlane) := mem_sup_ker_iff (arcResidue ℂ).toRingHom arcResidue_surjective
    ker_arcResidue I p
  simp only [map_pow] at hker
  constructor
  · intro h g q hq
    refine (hker _).mpr (h ((hmem _).mpr ?_))
    rw [split_arcResidue]
    exact ⟨g.2, by rw [components_snd, map_neg, hq]; rfl⟩
  · intro h p hp
    obtain ⟨hg, hq⟩ := (hmem p).mp hp
    have := (hker _).mp (h ⟨_, hg⟩ (-(splitDualCoefficients p).snd) (by rw [map_neg, hq, neg_neg]))
    convert this using 1
    refine splitDualCoefficients_injective ?_
    rw [split_arcResidue, neg_neg]
    rfl

/-- The family over the power series given by an ideal for which the standard monomials are a
basis of the quotient. -/
private theorem exists_family {I : Ideal ArcPlane}
    (hli : LinearIndependent (PowerSeries ℂ) fun c : μ.cells ↦
      Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1))
    (hsp : Submodule.span (PowerSeries ℂ) (Set.range fun c : μ.cells ↦
      Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1 : ArcPlane)) = ⊤) :
    ∃ F : AffineFamily (Fin 2) (PowerSeries ℂ) μ.card, F.ideal = I := by
  let b := Module.Basis.mk hli hsp.ge
  refine ⟨⟨I, Module.Finite.of_basis b, Module.Projective.of_basis b, fun p ↦ ?_⟩, rfl⟩
  have := Module.Free.of_basis b
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_eq_card_basis b]
  exact congrArg _ (Fintype.card_coe μ.cells)

/-- The standard monomials span the quotient of a family over the power series whose special
fiber is the monomial subscheme. -/
private theorem span_eq_top (F : AffineFamily (Fin 2) (PowerSeries ℂ) n)
    (h : F.ideal.map (MvPolynomial.map (PowerSeries.constantCoeff (R := ℂ))) = diagramIdeal ℂ μ) :
    Submodule.span (PowerSeries ℂ) (Set.range fun c : μ.cells ↦
      Ideal.Quotient.mk F.ideal (X 0 ^ c.1.2 * X 1 ^ c.1.1 : ArcPlane)) = ⊤ := by
  rw [← top_le_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := .span {PowerSeries.X})
    Module.Finite.fg_top ?_ fun y _ ↦ ?_
  · rw [← PowerSeries.maximalIdeal_eq_span_X]
    exact IsLocalRing.maximalIdeal_le_jacobson _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  let p₀ := MvPolynomial.map (PowerSeries.constantCoeff (R := ℂ)) p
  let b := standardMonomialBasis ℂ μ
  let c := b.repr (Ideal.Quotient.mk _ p₀)
  let q : ArcPlane := ∑ i : StandardCell μ, C (.C (c i)) * (X 0 ^ i.1.2 * X 1 ^ i.1.1)
  have hker : RingHom.ker (PowerSeries.constantCoeff (R := ℂ)) = .span {PowerSeries.X} :=
    PowerSeries.ker_coeff_eq_max_ideal.trans PowerSeries.maximalIdeal_eq_span_X
  have hq : p - q ∈ F.ideal ⊔ .span {C PowerSeries.X} := by
    rw [mem_sup_ker_iff PowerSeries.constantCoeff PowerSeries.constantCoeff_surj hker, h,
      ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero,
      ← b.sum_repr (Ideal.Quotient.mk _ p₀)]
    simp only [q, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [standardMonomialBasis_apply, map_mul (MvPolynomial.map _), MvPolynomial.map_C,
      PowerSeries.constantCoeff_C, ← MvPolynomial.smul_eq_C_mul]
    simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul, map_monomial, map_one]
    rfl
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hq
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hs
  have hp : Ideal.Quotient.mk F.ideal p = Ideal.Quotient.mk F.ideal q +
      (PowerSeries.X : PowerSeries ℂ) • Ideal.Quotient.mk F.ideal s := by
    rw [← sub_eq_iff_eq_add', ← map_sub, ← hrs, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hr,
      zero_add, ← MvPolynomial.smul_eq_C_mul]
    rfl
  rw [hp]
  refine Submodule.add_mem_sup ?_
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (⟨i.1, i.2⟩ : μ.cells)))

/-- The standard monomials are independent in the quotient of a family over the power series
whose special fiber is the monomial subscheme. -/
private theorem independent_of_specialFiber (F : AffineFamily (Fin 2) (PowerSeries ℂ) μ.card)
    (h : F.ideal.map (MvPolynomial.map (PowerSeries.constantCoeff (R := ℂ))) = diagramIdeal ℂ μ) :
    LinearIndependent (PowerSeries ℂ) fun c : μ.cells ↦
      Ideal.Quotient.mk F.ideal (X 0 ^ c.1.2 * X 1 ^ c.1.1) := by
  have : Module.Free (PowerSeries ℂ) (ArcPlane ⧸ F.ideal) := Module.free_of_flat_of_isLocalRing
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (span_eq_top F h).ge ?_
  have hr := F.rankAtStalk_eq (IsLocalRing.closedPoint _)
  rw [Module.rankAtStalk_eq_finrank_of_free] at hr
  exact (Fintype.card_coe μ.cells).trans (Nat.cast_injective hr).symm

private theorem specialFiber_eq {φ : diagramIdeal ℂ μ →ₗ[Plane ℂ] Plane ℂ ⧸ diagramIdeal ℂ μ}
    {F : AffineFamily (Fin 2) (PowerSeries ℂ) μ.card}
    (h : F.baseChange (arcResidue ℂ).toRingHom = tangentAffineFamily ℂ μ φ) :
    F.ideal.map (MvPolynomial.map (PowerSeries.constantCoeff (R := ℂ))) = diagramIdeal ℂ μ := by
  have h₀ := (AffineFamily.baseChange_comp (fstHom ℂ ℂ ℂ).toRingHom _ F).symm.trans
    ((congrArg _ h).trans (tangentAffineFamily_specialFiber ℂ μ φ))
  exact congrArg AffineFamily.ideal h₀

private theorem exists_toNamedPlaneFamily {R : Type} [CommRing R]
    (F : AffineFamily QuadraticChart.PlaneVar R n) : ∃ E, toNamedPlaneFamily E = F := by
  let e := (RowPolynomials.namedPlaneEquiv R).symm
  let q := (Ideal.quotientEquivAlg F.ideal (F.ideal.map e.toRingHom) e rfl).toLinearEquiv
  refine ⟨⟨F.ideal.map e.toRingHom, Module.Finite.equiv q, Module.Projective.of_equiv' q,
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv q.symm) p).trans (F.rankAtStalk_eq p)⟩, ?_⟩
  apply AffineFamily.ext
  exact Ideal.map_of_equiv e.toRingEquiv

end Families

/-! ### Arcs in the union graph -/

section Arcs

open AlgebraicGeometry CategoryTheory
open MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication
open Geometry.MonomialChart.Atlas RowPolynomials
open Geometry.QuadraticChart (PlaneVar)

variable {T : DiagramTriple} {φ : DiagramTangentFamily ℂ T.diagram}

section Triple

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra ℂ R] [Algebra ℂ R']
  (hs : T.output.card = T.left.card + T.right.card)

/-- The point of the product of the three Hilbert schemes given by families for the three
diagrams. -/
private def triplePoint (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card) :
    Spec (CommRingCat.of R) ⟶ hilbertTriple ℂ T.left.card T.right.card
      (T.left.card + T.right.card) :=
  hilbertFamilyTriple ℂ (E .left : AffineFamily PlaneVar R T.left.card)
    (E .right : AffineFamily PlaneVar R T.right.card)
    (hs ▸ (E .output : AffineFamily PlaneVar R T.output.card))

private theorem triplePoint_natural (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card)
    (a : R →ₐ[ℂ] R') : triplePoint hs (fun r ↦ (E r).baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ triplePoint hs E := by
  have h {b : ℕ} (e : T.output.card = b) (F : AffineFamily PlaneVar R T.output.card) :
      (e ▸ F.baseChange a.toRingHom : AffineFamily PlaneVar R' b) =
        (e ▸ F : AffineFamily PlaneVar R b).baseChange a.toRingHom := by
    subst e
    rfl
  exact (congrArg _ (h hs _)).trans (hilbertFamilyTriple_natural _ _ _ a)

private theorem triplePoint_injective : Function.Injective
    (triplePoint hs : (∀ r, AffineFamily PlaneVar R (T.diagram r).card) → _) := fun E E' h ↦ by
  obtain ⟨hl, hr, ho⟩ := hilbertFamilyTriple_inj h
  have h' {b : ℕ} (e : T.output.card = b) (F F' : AffineFamily PlaneVar R T.output.card)
      (hF : (e ▸ F : AffineFamily PlaneVar R b) = e ▸ F') : F = F' := by
    subst e
    exact hF
  funext r
  cases r
  exacts [hl, hr, h' hs _ _ ho]

private theorem exists_triplePoint_eq (x : Spec (CommRingCat.of R) ⟶
      hilbertTriple ℂ T.left.card T.right.card (T.left.card + T.right.card))
    (hx : x ≫ hilbertTripleToBase ℂ _ _ _ = Spec.algebraMap ℂ R) :
    ∃ E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card, triplePoint hs E = x := by
  obtain ⟨F, G, H, rfl⟩ := exists_hilbertFamilyTriple_eq ℂ x hx
  have h {b : ℕ} (e : T.output.card = b) (F : AffineFamily PlaneVar R b) :
      ∃ F' : AffineFamily PlaneVar R T.output.card, e ▸ F' = F := by
    subst e
    exact ⟨F, rfl⟩
  obtain ⟨H', hH⟩ := h hs H
  exact ⟨fun | .left => F | .right => G | .output => H', congrArg (hilbertFamilyTriple ℂ F G) hH⟩

private theorem triplePoint_over_base (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card) :
    triplePoint hs E ≫ hilbertTripleToBase ℂ _ _ _ = Spec.algebraMap ℂ R :=
  (hilbertFamilyTriple_fst_assoc ℂ _ _ _ _).trans <|
    (hilbertFamilyPair_fst_assoc ℂ _ _ _).trans (familyToHilbert_over_base ℂ _)

private theorem exists_factor_triplePoint [IsDomain R]
    (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card) {r : R} (hr : r ≠ 0)
    (hc : C r ∈ (E .left).ideal ⊔ (E .right).ideal)
    (hO : (E .output).ideal ≤ (E .left).ideal ⊓ (E .right).ideal) :
    ∃ a : Spec (CommRingCat.of R) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image,
      a ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι = triplePoint hs E :=
  have h := (AffineFamily.cast_ideal hs (E .output)).trans_le hO
  exists_factor_hilbertUnionGraph _ _ _ hr hc (h.trans inf_le_left) (h.trans inf_le_right)

private theorem of_factor_triplePoint [IsDomain R]
    (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card) {r : R} (hr : r ≠ 0)
    (a : Spec (CommRingCat.of R) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image)
    (ha : a ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι = triplePoint hs E)
    (hra : (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆
      a ⁻¹' Set.range (hilbertUnionGraphMap ℂ T.left.card T.right.card).toImage) :
    (∃ N, C r ^ N ∈ (E .left).ideal ⊔ (E .right).ideal) ∧
      (E .left).ideal * (E .right).ideal ≤ (E .output).ideal ∧
        (E .output).ideal ≤ (E .left).ideal ⊓ (E .right).ideal := by
  have h := AffineFamily.cast_ideal hs (E .output)
  obtain ⟨h₁, h₂, h₃⟩ := of_factor_hilbertUnionGraph _ _ _ hr a ha hra
  exact ⟨h₁, h₂.trans_eq h, h.ge.trans h₃⟩

end Triple

private theorem map_named_le_iff {R : Type} [CommRing R] {I J : Ideal (MvPolynomial (Fin 2) R)} :
    I.map (namedPlaneEquiv R).toRingHom ≤ J.map (namedPlaneEquiv R).toRingHom ↔ I ≤ J := by
  rw [Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (I ≤ ·)
    (Ideal.comap_map_of_bijective (namedPlaneEquiv R).toRingHom (namedPlaneEquiv R).bijective))

private theorem graphTangent_iff : GraphTangent T φ ↔
    ∃ hs : T.output.card = T.left.card + T.right.card,
      ∃ a : Spec (CommRingCat.of (DualNumber ℂ)) ⟶
          (hilbertUnionGraphMap ℂ T.left.card T.right.card).image,
        a ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι =
          triplePoint hs fun r ↦ namedTangentAffineFamily ℂ (T.diagram r) (φ r) :=
  Iff.rfl

/-- The tangent vector of an arc whose general point is a disjoint union is tangent to the union
graph. -/
theorem IsUnionArc.mem_graphTangentSpace {I : Role → Ideal ArcPlane} (h : IsUnionArc T φ I) :
    φ ∈ graphTangentSpace T := by
  choose E hE using fun r ↦ exists_family (h.independent r) (h.span r)
  have hφ : (fun r ↦ (toNamedPlaneFamily (E r)).baseChange (arcResidue ℂ).toRingHom) =
      fun r ↦ namedTangentAffineFamily ℂ (T.diagram r) (φ r) := funext fun r ↦ by
    rw [toNamedPlaneFamily_baseChange]
    refine congrArg toNamedPlaneFamily (AffineFamily.eq_of_ideal_le _ _ ?_).symm
    rw [AffineFamily.baseChange_ideal, hE, tangent_le_iff]
    exact h.first r
  have hI (r) : (toNamedPlaneFamily (E r)).ideal = (I r).map (namedPlaneEquiv _).toRingHom :=
    congrArg (Ideal.map _) (hE r)
  obtain ⟨N, hN⟩ := h.coprime
  obtain ⟨a, ha⟩ := exists_factor_triplePoint h.card (fun r ↦ toNamedPlaneFamily (E r))
    (pow_ne_zero N PowerSeries.X_ne_zero) (by
      rw [hI, hI, ← Ideal.map_sup]
      convert Ideal.mem_map_of_mem (namedPlaneEquiv (PowerSeries ℂ)).toRingHom hN
      exact ((map_pow C _ _).trans (congrArg (· ^ N) ((namedPlaneEquiv _).commutes _).symm)).trans
        (map_pow _ _ _).symm)
    (by
      rw [hI, hI, hI]
      exact (Ideal.map_mono h.le_inf).trans (Ideal.map_inf_le _))
  refine Submodule.subset_span (graphTangent_iff.mpr ⟨h.card,
    Spec.map (CommRingCat.ofHom (arcResidue ℂ).toRingHom) ≫ a, ?_⟩)
  rw [Category.assoc, ha, ← triplePoint_natural, hφ]

private theorem toNamedPlaneFamily_injective {R : Type} [CommRing R] {n : ℕ} :
    Function.Injective (toNamedPlaneFamily : AffineFamily (Fin 2) R n → _) := fun E E' h ↦ by
  have h := congrArg AffineFamily.ideal h
  exact AffineFamily.ext (le_antisymm (map_named_le_iff.mp h.le) (map_named_le_iff.mp h.ge))

private theorem mem_nonZeroDivisors_of_dense {R : Type*} [CommRing R] [IsReduced R] {s : R}
    (h : Dense (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R))) : s ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦
    algebraMap_injective_of_dense_basicOpen (Localization.Away s) s h ?_
  rw [map_zero]
  refine (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).mul_left_eq_zero.mp ?_
  rw [← map_mul, hx, map_zero]

private theorem exists_mul_eq_X_pow {f : PowerSeries ℂ} (hf : f ≠ 0) :
    ∃ (M : ℕ) (u : PowerSeries ℂ), f * u = PowerSeries.X ^ M := by
  refine ⟨f.order.toNat, PowerSeries.Inv_divided_by_X_pow_order hf, ?_⟩
  refine (congrArg (· * _) (PowerSeries.X_pow_order_mul_divXPowOrder (f := f)).symm).trans ?_
  rw [mul_assoc, PowerSeries.Inv_divided_by_X_pow_order_rightInv, mul_one]

/-- Every tangent vector at the smooth monomial point is the tangent vector of an arc whose
general point is a disjoint union. -/
theorem exists_isUnionArc (hOne : LR.coefficient T.left T.right T.output = 1)
    (hφ : φ ∈ graphTangentSpace T) : ∃ I, IsUnionArc T φ I := by
  obtain ⟨hs, c, hc⟩ := (mem_graphTangentSpace hOne).mp hφ
  replace hc : _ = triplePoint hs fun r ↦ namedTangentAffineFamily ℂ (T.diagram r) (φ r) := hc
  obtain ⟨z, hz, hzs⟩ := (MainResults.monomialUnionGraphGeometry T hs).2.2.1.mpr hOne
  replace hz : _ = triplePoint hs fun r ↦ namedDiagramAffineFamily ℂ (T.diagram r) := hz
  let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
  have hzc : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ c = z := by
    rw [← cancel_mono f.imageι, Category.assoc, hc, hz, ← triplePoint_natural]
    exact congrArg _ (funext fun r ↦ namedTangentAffineFamily_specialFiber ℂ _ _)
  -- a smooth affine chart at the monomial point
  obtain ⟨R, _, j, hR, _, hj, hx, -⟩ := exists_standardSmoothAffine_neighborhood
    (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card) _ hzs ⊤ trivial
  have hzr : Set.range z ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  obtain ⟨α, hα, -⟩ := existsUnique_dualNumber_affineChartLift (K := ℂ) (R := R)
    (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card) j hj c
    (by rw [← Category.assoc, hc, triplePoint_over_base])
    (IsOpenImmersion.lift j z hzr) ((IsOpenImmersion.lift_fac j z hzr).trans hzc.symm)
  -- the disjoint pairs contain a dense principal open of the chart
  have : IsOpenImmersion f.toImage := isOpenImmersion_toImage
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have : IsReduced R := isReduced_of_isStandardSmooth ℂ R
  obtain ⟨s, hsd, hsW⟩ := exists_dense_basicOpen_subset
    ((IsOpenImmersion.isOpen_range f.toImage).preimage j.continuous)
    (dense_preimage_range_toImage_of_isOpenImmersion f j)
  obtain ⟨β, hβ, hβs⟩ := exists_powerSeries_point α (mem_nonZeroDivisors_of_dense hsd)
  let b := Spec.map (CommRingCat.ofHom β.toRingHom) ≫ j
  have hb : b ≫ hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card =
      Spec.algebraMap ℂ (PowerSeries ℂ) := by
    rw [Category.assoc, hj]
    exact (Spec.homEquivAlgHom.symm β).2
  have hbc : Spec.map (CommRingCat.ofHom (arcResidue ℂ).toRingHom) ≫ b = c := by
    rw [← hα, ← hβ, ← Category.assoc, ← Spec.map_comp]
    rfl
  -- the three families of the arc
  obtain ⟨F, hF⟩ := exists_triplePoint_eq hs (b ≫ f.imageι) ((Category.assoc _ _ _).trans hb)
  choose E hE using fun r ↦ exists_toNamedPlaneFamily (F r)
  obtain rfl : (fun r ↦ toNamedPlaneFamily (E r)) = F := funext hE
  obtain ⟨⟨N, hN⟩, hmul, hinf⟩ := of_factor_triplePoint hs _ hβs b hF.symm fun x hx ↦
    hsW (show PrimeSpectrum.comap β.toRingHom x ∈ _ from hx)
  have hEφ : (fun r ↦ (toNamedPlaneFamily (E r)).baseChange (arcResidue ℂ).toRingHom) =
      fun r ↦ namedTangentAffineFamily ℂ (T.diagram r) (φ r) :=
    triplePoint_injective hs (by
      rw [triplePoint_natural, hF, ← hc, ← hbc]
      exact (Category.assoc _ _ _).symm)
  replace hEφ (r) : (E r).baseChange (arcResidue ℂ).toRingHom =
      tangentAffineFamily ℂ (T.diagram r) (φ r) :=
    toNamedPlaneFamily_injective ((toNamedPlaneFamily_baseChange _ _).symm.trans (congrFun hEφ r))
  refine ⟨fun r ↦ (E r).ideal, hs, fun r ↦ independent_of_specialFiber _ (specialFiber_eq (hEφ r)),
    fun r ↦ span_eq_top _ (specialFiber_eq (hEφ r)), fun r ↦ ?_, ?_, ?_, ?_⟩
  · rw [← tangent_le_iff, ← hEφ r]
    exact le_rfl
  · obtain ⟨M, u, hu⟩ := exists_mul_eq_X_pow hβs
    refine ⟨M * N, ?_⟩
    have h : C (β s) ^ N ∈ (E .left).ideal ⊔ (E .right).ideal := by
      have he : (namedPlaneEquiv _).toRingHom (C (β s) ^ N) = C (β s) ^ N :=
        (map_pow _ _ _).trans (congrArg (· ^ N) ((namedPlaneEquiv _).commutes (β s)))
      refine (Ideal.span_singleton_le_iff_mem _).mp (map_named_le_iff.mp ?_)
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_sup, Ideal.span_singleton_le_iff_mem, he]
      exact hN
    rw [arcParameter, pow_mul, ← map_pow, ← hu, map_mul, mul_pow]
    exact Ideal.mul_mem_right _ _ h
  · rw [← map_named_le_iff, Ideal.map_mul]
    exact hmul
  · exact le_inf (map_named_le_iff.mp (hinf.trans inf_le_left))
      (map_named_le_iff.mp (hinf.trans inf_le_right))

end Arcs

end QtSelection.ContentRule
