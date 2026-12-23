import QtSelection.Geometry.Character.GraphClosureEmptyOriginalAmbientLocalTorus

/-!
# Rational evaluation on the actual original Hilbert local ring
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Algebra.TensorProduct
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Affine

set_option hygiene false
local notation "f" => Spec.map (CommRingCat.ofHom e.toRingHom)
set_option hygiene true

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
  {X : Scheme.{u}} (c : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion c] (e : R →ₐ[K] K)

/-- Evaluating the native stalk at an affine rational point agrees with
local affine evaluation after the canonical change of point index. -/
theorem openAffine_rationalPoint_stalkClosedPointTo_at
    (x : PrimeSpectrum (CommRingCat.of R)) (hx : (f) (IsLocalRing.closedPoint K) = x)
    (hI : x.asIdeal = RingHom.ker e.toRingHom) :
    (X.presheaf.stalkCongr (.of_eq (congrArg c hx).symm)).hom ≫ Scheme.stalkClosedPointTo ((f) ≫ c) =
      (openAffineStalkIso c x).hom ≫ CommRingCat.ofHom (rationalPointAtPrime x.asIdeal e hI).toRingHom := by
  subst x
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp,
    openAffineStalkIso, Iso.trans_hom, asIso_hom, Category.assoc]
  exact openAffine_rationalPoint_stalkClosedPointTo e c

end Affine

section Original

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
  {X : Scheme.{u}} (eX : X ≅ emptyInputGraphAmbient K hn)
  (e : CoordinateRing K (ferrersWords D) →ₐ[K] K)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => A ⊗[K] A
local instance : CommRing R :=
  @Algebra.TensorProduct.instCommRing K A A inferInstance inferInstance inferInstance inferInstance inferInstance
local notation "c₀" => emptyInputOriginalSameFerrersPairChart K D hn eX
local notation "q" => RingHom.ker e.toRingHom
local notation "m" => (lmul' K : R →ₐ[K] A)
local notation "p" => (Ideal.comap (AlgHom.toRingHom (m)) (q) : Ideal R)
local notation "S" => Localization.AtPrime (p)
local notation "x" => emptyInputSameFerrersPairPrime K D e
local notation "y" => emptyInputOriginalSameFerrersPairPoint K D hn eX e
local notation "v" => e.comp (m)
local notation "f" => Spec.map (CommRingCat.ofHom (v).toRingHom)
local instance : (q).IsPrime := RingHom.ker_isPrime e.toRingHom

/-- The rational point on the literal original Hilbert triple. -/
abbrev emptyInputOriginalSameFerrersPairRationalPoint : Spec (CommRingCat.of K) ⟶ X := (f) ≫ (c₀)

local notation "p₀" => emptyInputOriginalSameFerrersPairRationalPoint K D hn eX e

private theorem sameFerrersPairPrime_eq_eval_kernel :
    (x).asIdeal = RingHom.ker (v).toRingHom :=
  RingHom.comap_ker _ _

private theorem sameFerrersPairPrime_eq_closedPoint :
    (f) (IsLocalRing.closedPoint K) = (x) := by
  apply PrimeSpectrum.ext
  exact ((@spec_rationalPoint_asIdeal K R _ _ _ (v)).trans (sameFerrersPairPrime_eq_eval_kernel K D e).symm)

theorem emptyInputOriginalSameFerrersPairRationalPoint_closedPoint :
    (p₀) (IsLocalRing.closedPoint K) = (y) :=
  congrArg (c₀) (sameFerrersPairPrime_eq_closedPoint K D e)

/-- The exact local evaluation map for the original Hilbert pair, computed on
the literal affine diagonal. -/
abbrev emptyInputSameFerrersPairLocalEval : (S) →ₐ[K] K :=
  (rationalPointAtPrime (q) e rfl).comp
    (closedImmersionLocalAlgHom (K := K) («A» := R) (B := A) (m) (q))

theorem emptyInputOriginalSameFerrersPairStalkIso_eval :
    (X.presheaf.stalkCongr
      (.of_eq (emptyInputOriginalSameFerrersPairRationalPoint_closedPoint K D hn eX e).symm)).hom ≫
        Scheme.stalkClosedPointTo (p₀) =
      (emptyInputOriginalSameFerrersPairStalkIso K D hn eX e).hom ≫
        CommRingCat.ofHom (emptyInputSameFerrersPairLocalEval K D e).toRingHom := by
  let hI := sameFerrersPairPrime_eq_eval_kernel K D e
  have h := openAffine_rationalPoint_stalkClosedPointTo_at (c₀) (v) (x)
    (sameFerrersPairPrime_eq_closedPoint K D e) hI
  have hEval : rationalPointAtPrime (x).asIdeal (v) hI = emptyInputSameFerrersPairLocalEval K D e := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (x).asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change rationalPointAtPrime (x).asIdeal (v) hI (algebraMap R _ r) =
      rationalPointAtPrime (q) e rfl (closedImmersionLocalAlgHom (m) (q) (algebraMap R _ r))
    simp only [closedImmersionLocalAlgHom_algebraMap, rationalPointAtPrime_algebraMap,
      AlgHom.comp_apply]
  exact h.trans (congrArg (fun s : (S) →ₐ[K] K ↦
    (emptyInputOriginalSameFerrersPairStalkIso K D hn eX e).hom ≫ CommRingCat.ofHom s.toRingHom) hEval)

end Original

end QtSelection.Geometry.Character
