import QtSelection.Geometry.AffineFamily.ProjectiveLineChart
import QtSelection.Geometry.AffineFamily.ResidualSocleFrame

/-!
# Base change of residual lines in the fixed socle frame
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

section Linear

variable {R T M A N B : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module T B]

private theorem map_baseChange_eq (f : M →ₗ[R] A) (U : Submodule R M) :
    (U.baseChange T).map (f.baseChange T) = (U.map f).baseChange T := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.baseChange_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, (LinearMap.baseChange_tmul f (1 : T) v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ[R] v, ⟨v, hv, rfl⟩, LinearMap.baseChange_tmul f (1 : T) v⟩

/-- For a submodule lying in a coordinate frame, extension of its coordinate
preimage is its new preimage in the extended frame. -/
theorem baseChange_coordinateComap_eq
    (f : M →ₗ[R] A) (g : N →ₗ[T] B) (hg : Function.Injective g)
    (e : T ⊗[R] M ≃ₗ[T] N) (q : T ⊗[R] A →ₗ[T] B)
    (h : q.comp (f.baseChange T) = g.comp e.toLinearMap)
    (U : Submodule R A) (hU : U ≤ LinearMap.range f) :
    ((U.comap f).baseChange T).map e.toLinearMap = ((U.baseChange T).map q).comap g := by
  have hm : (((U.comap f).baseChange T).map e.toLinearMap).map g =
      (U.baseChange T).map q := by
    rw [← Submodule.map_comp, ← h, Submodule.map_comp, map_baseChange_eq,
      Submodule.map_comap_eq_self hU]
  rw [← hm, Submodule.comap_map_eq_of_injective hg]

/-- A linear map on coordinate vectors commutes with extension of scalars when it
does so on the vectors that come from the base ring. -/
private theorem baseChange_comp_piScalarRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module R B] [IsScalarTower R T B]
    (f : (ι → R) →ₗ[R] A) (g : (ι → T) →ₗ[T] B) (q : T ⊗[R] A →ₗ[T] B)
    (h : ∀ v, q (1 ⊗ₜ[R] f v) = g (fun j ↦ algebraMap R T (v j))) :
    q.comp (f.baseChange T) = g.comp (TensorProduct.piScalarRight R T T ι).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro t v
  have hπ : TensorProduct.piScalarRight R T T ι (t ⊗ₜ[R] v) = t • fun j ↦ algebraMap R T (v j) := by
    funext j
    simp [TensorProduct.piScalarRight_apply, Algebra.smul_def, mul_comm]
  have ht : t ⊗ₜ[R] f v = t • ((1 : T) ⊗ₜ[R] f v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, ht, map_smul, h,
    LinearEquiv.coe_coe, hπ, map_smul]

end Linear

section Fixed

open MvPolynomial

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {K R T : Type u} {σ : Type v} {ι : Type w} [Field K] [CommRing R] [CommRing T]
  [Algebra K R] [Algebra K T] [Algebra R T] [IsScalarTower K R T]
  [Finite σ] [Fintype ι] [DecidableEq ι] {n : ℕ}
  (G : AffineFamily σ K (n + 1)) (c : σ → K)
  (b : Module.Basis ι K (residualPointSocle G c))

local notation "GR" => G.baseChange (algebraMap K R)
local notation "GT" => G.baseChange (algebraMap K T)
local notation "GRT" => AffineFamily.baseChange (algebraMap R T) (G.baseChange (algebraMap K R))
local notation "q" => fixedFamilyBaseChangeTowerQuotientEquiv (R := R) (T := T) G
local notation "Q" => AlgEquiv.toLinearMap (fixedFamilyBaseChangeTowerQuotientEquiv (R := R) (T := T) G)
local notation "q₀" => quotientBaseChangeEquiv (S := T) (AffineFamily.ideal GR)
local notation "fR" => fixedResidualSocleCoordinates G c b R
local notation "fT" => fixedResidualSocleCoordinates G c b T
local notation "e" => TensorProduct.piScalarRight R T T ι

private theorem fixedResidualSocleCoordinates_baseChange_comp :
    ((Q).comp (AlgEquiv.toLinearMap q₀)).comp (LinearMap.baseChange T fR) =
      (fT).comp (LinearEquiv.toLinearMap e) :=
  baseChange_comp_piScalarRight fR fT ((Q).comp (AlgEquiv.toLinearMap q₀))
    (fixedResidualSocleCoordinates_baseChange G c b)

variable (F : AffineFamily σ R n)

local notation "FT" => F.baseChange (algebraMap R T)

omit [Finite σ] [Fintype ι] [DecidableEq ι] in
private theorem containmentKernel_tower_map_eq
    (h : (AffineFamily.ideal GR) ≤ F.ideal)
    (hT : (AffineFamily.ideal GT) ≤ (AffineFamily.ideal FT)) :
    (containmentKernel FT GRT (baseChange_ideal_le F GR h (algebraMap R T))).map Q =
      containmentKernel FT GT hT := by
  let hRT := baseChange_ideal_le F GR h (algebraMap R T)
  apply (Submodule.comap_injective_of_surjective
    (f := Q) (fixedFamilyBaseChangeTowerQuotientEquiv (R := R) (T := T) G).surjective)
  rw [Submodule.comap_map_eq_of_injective (q).injective]
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp : q (Ideal.Quotient.mk (AffineFamily.ideal GRT) p) =
      Ideal.Quotient.mk (AffineFamily.ideal GT) p := Ideal.quotientEquivAlgOfEq_mk _ _ _
  rw [Submodule.mem_comap]
  change Ideal.Quotient.mk (AffineFamily.ideal GRT) p ∈ containmentKernel FT GRT hRT ↔
    q (Ideal.Quotient.mk (AffineFamily.ideal GRT) p) ∈ containmentKernel FT GT hT
  rw [hp, LinearMap.mem_ker, LinearMap.mem_ker]
  change containmentQuotient FT GRT hRT (Ideal.Quotient.mk (AffineFamily.ideal GRT) p) = 0 ↔
    containmentQuotient FT GT hT (Ideal.Quotient.mk (AffineFamily.ideal GT) p) = 0
  rw [containmentQuotient_mk, containmentQuotient_mk]

/-- Extension of the difference line, expressed in the fixed residual frame.
The range condition specifies that the residual point remains the chosen
point over the base field. -/
theorem containmentKernel_coordinateLine_baseChange_of_le
    (h : (AffineFamily.ideal GR) ≤ F.ideal)
    (hSupported : containmentKernel F GR h ≤ LinearMap.range fR)
    (hT : (AffineFamily.ideal GT) ≤ (AffineFamily.ideal FT)) :
    lineBaseChange T ((containmentKernel F GR h).comap fR) =
      (containmentKernel FT GT hT).comap fT := by
  have hU : ((containmentKernel F GR h).baseChange T).map ((Q).comp (AlgEquiv.toLinearMap q₀)) =
      containmentKernel FT GT hT := by
    rw [Submodule.map_comp, Submodule.baseChange, ← LinearMap.range_comp,
      ← containmentKernel_baseChange_eq_range T F GR h]
    exact containmentKernel_tower_map_eq G F h hT
  change (((containmentKernel F GR h).comap fR).baseChange T).map (LinearEquiv.toLinearMap e) = _
  rw [baseChange_coordinateComap_eq fR fT (fixedResidualSocleCoordinates_injective G c b T) e
    ((Q).comp (AlgEquiv.toLinearMap q₀)) (fixedResidualSocleCoordinates_baseChange_comp G c b)
    (containmentKernel F GR h) hSupported, hU]

/-- At a specified residual point the exact coordinate line of the nested
family commutes with arbitrary scalar extension. -/
theorem containmentKernel_coordinateLine_baseChange
    (h : (AffineFamily.ideal GR) ≤ F.ideal)
    (hc : residualPointFamily GR h = ofPoint (fun i ↦ algebraMap K R (c i)))
    (hT : (AffineFamily.ideal GT) ≤ (AffineFamily.ideal FT)) :
    lineBaseChange T ((containmentKernel F GR h).comap fR) =
      (containmentKernel FT GT hT).comap fT := by
  apply containmentKernel_coordinateLine_baseChange_of_le G c b F h _ hT
  rw [fixedResidualSocleCoordinates_range]
  let W := ResidualSubline.ofSubfamily
    (G := GR) (c := fun i ↦ algebraMap K R (c i)) ⟨F, h, hc⟩
  intro z hz
  have hz' : z ∈ W.line := hz
  exact (mem_residualPointSocle GR _ z).2 (W.annihilated z hz')

end Fixed

end QtSelection.Geometry.AffineFamily
