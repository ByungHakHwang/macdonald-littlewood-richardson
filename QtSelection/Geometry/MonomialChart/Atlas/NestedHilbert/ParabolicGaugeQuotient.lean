import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicGauge
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The quotient of framed tangents by adapted gauge directions
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix LinearMap

set_option backward.isDefEq.respectTransparency false

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "Par" => linePreserving (R := R) (ι := ι)
local notation "Vec" => Option ι → R

/-- The tangent module of line-preserving commuting matrices with a cyclic vector. -/
abbrev lineFramedTangentModule (X Y : Par) : Type _ :=
  (LinearMap.ker (lineMoment X Y) : Type _) × Vec

/-- The framed tangent modulo infinitesimal change of basis. -/
abbrev lineFramedGaugeQuotient (X Y : Par) (h : Commute X.val Y.val) (v : Vec) : Type _ :=
  @HasQuotient.Quotient (lineFramedTangentModule (R := R) (ι := ι) X Y) (Submodule R (lineFramedTangentModule (R := R) (ι := ι) X Y))
    (Submodule.hasQuotient (R := R) (M := lineFramedTangentModule (R := R) (ι := ι) X Y))
    (LinearMap.range (lineFramedGaugeLinear (R := R) (ι := ι) X Y h v))

/-- The ordinary word vectors are the corresponding basis vectors, and the
last word vector has distinguished coordinate one. -/
structure IsAdaptedWordFrame (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ) : Prop where
  someWord : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1
  distinguished : ((word X Y (e none)).val *ᵥ v) none = 1

/-- Remove the gauge recovered from a framed tangent. This gives its
canonical representative in the kernel of the recovery map. -/
def lineFramedGaugeSliceProjection (X Y : Par) (h : Commute X.val Y.val)
    (v : Vec) (e : Option ι → ℕ × ℕ)
    (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e) :
    lineFramedTangentModule (R := R) (ι := ι) X Y →ₗ[R] LinearMap.ker (lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e) := by
  let g : Par →ₗ[R] lineFramedTangentModule (R := R) (ι := ι) X Y := lineFramedGaugeLinear (R := R) (ι := ι) X Y h v
  let r : lineFramedTangentModule (R := R) (ι := ι) X Y →ₗ[R] Par := lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e
  have hr : r.comp g = LinearMap.id := lineFramedGaugeRetraction_comp X Y h v e b.someWord b.distinguished
  refine
    { toFun := fun z ↦ ⟨z + (-1 : R) • g (r z), ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
  · change r (z + (-1 : R) • g (r z)) = 0
    rw [map_add, map_smul, ← LinearMap.comp_apply, hr, LinearMap.id_apply, neg_one_smul, add_neg_cancel]
  · intro z w
    apply Subtype.ext
    change (z + w) + (-1 : R) • g (r (z + w)) = (z + (-1 : R) • g (r z)) + (w + (-1 : R) • g (r w))
    rw [map_add r, map_add g, smul_add]
    abel
  · intro a z
    apply Subtype.ext
    change a • z + (-1 : R) • g (r (a • z)) = a • (z + (-1 : R) • g (r z))
    rw [map_smul r, map_smul g, smul_add, smul_smul, smul_smul, mul_comm (-1 : R) a]

@[simp] theorem lineFramedGaugeSliceProjection_val (X Y : Par) (h : Commute X.val Y.val)
    (v : Vec) (e : Option ι → ℕ × ℕ) (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e) (z : lineFramedTangentModule (R := R) (ι := ι) X Y) :
    (lineFramedGaugeSliceProjection (R := R) (ι := ι) X Y h v e b z).val =
      z + (-1 : R) • lineFramedGaugeLinear (R := R) (ι := ι) X Y h v (lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e z) := rfl

@[simp] theorem lineFramedGaugeSliceProjection_restrict (X Y : Par) (h : Commute X.val Y.val)
    (v : Vec) (e : Option ι → ℕ × ℕ) (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e)
    (z : LinearMap.ker (lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e)) :
    lineFramedGaugeSliceProjection (R := R) (ι := ι) X Y h v e b z.val = z := by
  apply Subtype.ext
  rw [lineFramedGaugeSliceProjection_val, LinearMap.mem_ker.mp z.property, map_zero, smul_zero, add_zero]

theorem ker_lineFramedGaugeSliceProjection (X Y : Par) (h : Commute X.val Y.val)
    (v : Vec) (e : Option ι → ℕ × ℕ) (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e) :
    LinearMap.ker (lineFramedGaugeSliceProjection (R := R) (ι := ι) X Y h v e b) =
      LinearMap.range (lineFramedGaugeLinear (R := R) (ι := ι) X Y h v) := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    let r := lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e
    let g := lineFramedGaugeLinear (R := R) (ι := ι) X Y h v
    have hval := congrArg Subtype.val hz
    rw [lineFramedGaugeSliceProjection_val] at hval
    change z + (-1 : R) • g (r z) = 0 at hval
    refine ⟨r z, ?_⟩
    symm
    calc
      z = z + ((-1 : R) + 1) • g (r z) := by rw [neg_add_cancel, zero_smul, add_zero]
      _ = (z + (-1 : R) • g (r z)) + (1 : R) • g (r z) := by rw [add_smul, add_assoc]
      _ = g (r z) := by rw [hval, zero_add, one_smul]
  · rintro ⟨H, rfl⟩
    apply Subtype.ext
    have hr : lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e
        (lineFramedGaugeLinear (R := R) (ι := ι) X Y h v H) = H :=
      LinearMap.congr_fun (lineFramedGaugeRetraction_comp X Y h v e b.someWord b.distinguished) H
    rw [lineFramedGaugeSliceProjection_val, hr]
    let z := lineFramedGaugeLinear (R := R) (ι := ι) X Y h v H
    change z + (-1 : R) • z = 0
    calc
      _ = (1 : R) • z + (-1 : R) • z := by rw [one_smul]
      _ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]

private def quotientEquivOfProjection {W Z : Type*} [AddCommGroup W] [AddCommGroup Z]
    [Module R W] [Module R Z] (p : W →ₗ[R] Z) (hp : Function.Surjective p)
    (N : Submodule R W) (hker : LinearMap.ker p = N) : (W ⧸ N) ≃ₗ[R] Z :=
  (Submodule.quotEquivOfEq N _ hker.symm).trans (p.quotKerEquivOfSurjective hp)

@[simp] private theorem quotientEquivOfProjection_apply_mk {W Z : Type*} [AddCommGroup W] [AddCommGroup Z]
    [Module R W] [Module R Z] (p : W →ₗ[R] Z) (hp : Function.Surjective p)
    (N : Submodule R W) (hker : LinearMap.ker p = N) (z : W) :
    quotientEquivOfProjection p hp N hker (Submodule.Quotient.mk z) = p z := by
  simp only [quotientEquivOfProjection, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The framed tangent modulo frame changes is the canonical linear slice
 determined by the adapted word frame. -/
def lineFramedGaugeQuotientEquivSlice (X Y : Par) (h : Commute X.val Y.val)
    (v : Vec) (e : Option ι → ℕ × ℕ) (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e) :=
  let W := lineFramedTangentModule (R := R) (ι := ι) X Y
  let K : Submodule R W := LinearMap.ker (lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e)
  let _ : AddCommGroup K := Submodule.addCommGroup (R := R) (M := W) K
  quotientEquivOfProjection (R := R) (W := W) (Z := K)
    (lineFramedGaugeSliceProjection (R := R) (ι := ι) X Y h v e b)
    (fun z ↦ ⟨z.val, lineFramedGaugeSliceProjection_restrict (R := R) (ι := ι) X Y h v e b z⟩)
    (LinearMap.range (lineFramedGaugeLinear (R := R) (ι := ι) X Y h v))
    (ker_lineFramedGaugeSliceProjection (R := R) (ι := ι) X Y h v e b)

@[simp] theorem lineFramedGaugeQuotientEquivSlice_apply_mk (X Y : Par) (h : Commute X.val Y.val)
    (v : Vec) (e : Option ι → ℕ × ℕ) (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e)
    (z : lineFramedTangentModule (R := R) (ι := ι) X Y) :
    lineFramedGaugeQuotientEquivSlice (R := R) (ι := ι) X Y h v e b (Submodule.Quotient.mk z) =
      lineFramedGaugeSliceProjection (R := R) (ι := ι) X Y h v e b z := by
  simp only [lineFramedGaugeQuotientEquivSlice, quotientEquivOfProjection_apply_mk]


private theorem linePreserving_finite_projective : Module.Finite R Par ∧ Module.Projective R Par := by
  let : Module.Free R Mat := Module.Free.of_basis (Matrix.stdBasis R (Option ι) (Option ι))
  let : Module.Finite R Mat := Module.Finite.of_basis (Matrix.stdBasis R (Option ι) (Option ι))
  exact ⟨Module.Finite.of_surjective linePreservingMask (fun z ↦ ⟨z.val, linePreservingMask_val z⟩),
    Module.Projective.of_split (Par).toSubmodule.subtype linePreservingMask
      (LinearMap.ext linePreservingMask_val)⟩

theorem lineMomentKernel_finite_projective (X Y : Par) (h : Commute X.val Y.val) (v : Vec)
    (e : Option ι → ℕ × ℕ)
    (hs : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1)
    (hn : ((word X Y (e none)).val *ᵥ v) none = 1) :
    Module.Finite R (LinearMap.ker (lineMoment X Y)) ∧
      Module.Projective R (LinearMap.ker (lineMoment X Y)) := by
  let μ := lineMoment X Y
  let U := LinearMap.range μ
  have hU : U = LinearMap.ker (lineMomentFullTest X Y e) :=
    range_lineMoment_eq_ker_fullTest X Y h v e hs hn
  let ρ := (lineMomentFullProjection X Y v e).codRestrict U fun C ↦
    hU.symm ▸ lineMomentFullProjection_mem_ker X Y v e hs C
  have hρ (z : U) : ρ z.val = z := by
    apply Subtype.ext
    exact lineMomentFullProjection_fix X Y v e (hU ▸ z.property)
  let : Module.Free R Mat := Module.Free.of_basis (Matrix.stdBasis R (Option ι) (Option ι))
  let : Module.Projective R U := Module.Projective.of_split U.subtype ρ (LinearMap.ext hρ)
  let π := μ.rangeRestrict
  obtain ⟨s, hSplit⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict μ)
  let p := (LinearMap.id - s.comp π).codRestrict (LinearMap.ker μ) fun z ↦ by
    apply LinearMap.mem_ker.mpr
    change μ (z - s (π z)) = 0
    have hsz : μ (s (π z)) = μ z := congrArg Subtype.val (LinearMap.congr_fun hSplit (π z))
    rw [map_sub, hsz, sub_self]
  have hp (z : LinearMap.ker μ) : p z.val = z := by
    have hz : π z.val = 0 := Subtype.ext (LinearMap.mem_ker.mp z.property)
    apply Subtype.ext
    change z.val - s (π z.val) = z.val
    rw [hz, map_zero, sub_zero]
  let : Module.Finite R Par := linePreserving_finite_projective.1
  let : Module.Projective R Par := linePreserving_finite_projective.2
  exact ⟨Module.Finite.of_surjective p (fun z ↦ ⟨z.val, hp z⟩),
    Module.Projective.of_split (LinearMap.ker μ).subtype p (LinearMap.ext hp)⟩

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- Change coefficients on the canonical slice. -/
def lineFramedGaugeSliceMap (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ) :
    LinearMap.ker (lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e) →ₛₗ[f]
      LinearMap.ker (lineFramedGaugeRetraction (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e) :=
  ((lineFramedDirectionsMap f X Y).comp (LinearMap.ker (lineFramedGaugeRetraction (R := R) (ι := ι) X Y v e)).subtype).codRestrict
    _ (fun z ↦ LinearMap.mem_ker.mpr <| by
      change lineFramedGaugeRetraction (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e
        (lineFramedDirectionsMap f X Y z.val) = 0
      rw [← lineFramedGaugeRetraction_map f X Y v e, LinearMap.mem_ker.mp z.property, map_zero])

theorem IsAdaptedWordFrame.map (X Y : Par) (v : Vec) (e : Option ι → ℕ × ℕ)
    (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e) :
    IsAdaptedWordFrame (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e := by
  constructor
  · intro i
    rw [word_mulVec_map, b.someWord i]
    funext j
    by_cases hji : j = some i <;> simp [Function.comp_apply, hji]
  · rw [word_mulVec_map, Function.comp_apply, b.distinguished, map_one]

/-- Change coefficients on the quotient by infinitesimal frame changes. -/
def lineFramedGaugeQuotientMap (X Y : Par) (h : Commute X.val Y.val) (v : Vec)
    (e : Option ι → ℕ × ℕ) (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e) : lineFramedGaugeQuotient (R := R) (ι := ι) X Y h v →ₛₗ[f]
    lineFramedGaugeQuotient (R := S) (ι := ι) (linePreservingMap f X) (linePreservingMap f Y) (h.map f.mapMatrix) (f ∘ v) :=
  (lineFramedGaugeQuotientEquivSlice (R := S) (ι := ι) (linePreservingMap f X) (linePreservingMap f Y) (h.map f.mapMatrix)
    (f ∘ v) e (b.map f X Y v e)).symm.toLinearMap.comp
      ((lineFramedGaugeSliceMap f X Y v e).comp (lineFramedGaugeQuotientEquivSlice (R := R) (ι := ι) X Y h v e b).toLinearMap)

/-- The equivalence with the canonical slice commutes with coefficient change. -/
theorem lineFramedGaugeQuotientEquivSlice_map (X Y : Par) (h : Commute X.val Y.val) (v : Vec)
    (e : Option ι → ℕ × ℕ) (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e) (z : lineFramedGaugeQuotient (R := R) (ι := ι) X Y h v) :
    lineFramedGaugeQuotientEquivSlice (R := S) (ι := ι) (linePreservingMap f X) (linePreservingMap f Y) (h.map f.mapMatrix)
        (f ∘ v) e (b.map f X Y v e) (lineFramedGaugeQuotientMap f X Y h v e b z) =
      lineFramedGaugeSliceMap f X Y v e (lineFramedGaugeQuotientEquivSlice (R := R) (ι := ι) X Y h v e b z) :=
  (lineFramedGaugeQuotientEquivSlice (R := S) (ι := ι) (linePreservingMap f X) (linePreservingMap f Y) (h.map f.mapMatrix)
    (f ∘ v) e (b.map f X Y v e)).apply_symm_apply _

set_option maxHeartbeats 900000 in
@[simp] theorem lineFramedGaugeQuotientMap_apply_mk (X Y : Par) (h : Commute X.val Y.val) (v : Vec)
    (e : Option ι → ℕ × ℕ) (b : IsAdaptedWordFrame (R := R) (ι := ι) X Y v e) (z : lineFramedTangentModule (R := R) (ι := ι) X Y) :
    lineFramedGaugeQuotientMap f X Y h v e b (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (lineFramedDirectionsMap f X Y z) := by
  apply (lineFramedGaugeQuotientEquivSlice (R := S) (ι := ι) (linePreservingMap f X) (linePreservingMap f Y) (h.map f.mapMatrix)
    (f ∘ v) e (b.map f X Y v e)).injective
  rw [lineFramedGaugeQuotientEquivSlice_map, lineFramedGaugeQuotientEquivSlice_apply_mk,
    lineFramedGaugeQuotientEquivSlice_apply_mk]
  apply Subtype.ext
  change lineFramedDirectionsMap f X Y (lineFramedGaugeSliceProjection (R := R) (ι := ι) X Y h v e b z).val = _
  simp only [lineFramedGaugeSliceProjection_val, map_add, map_smulₛₗ, map_neg, map_one, lineFramedGaugeLinear_map,
    lineFramedGaugeRetraction_map]

end Map

end QtSelection.Geometry.NestedCommutator
