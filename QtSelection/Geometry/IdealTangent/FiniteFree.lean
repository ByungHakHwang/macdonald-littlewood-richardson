import QtSelection.Geometry.IdealTangent
import QtSelection.Geometry.StableRadical
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.LocalRing.Module

/-!
# Finite free quotients of first-order ideal lifts

A lift of a finite-dimensional quotient to the dual numbers is free precisely
when its nilpotent part is the copy of the original quotient. The finite basis
can be obtained by lifting any chosen basis of the original quotient.
-/

-- The dual-number and quotient scalar actions have reducible presentations.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QtSelection.Geometry

open TrivSqZeroExt

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- Dual scalar extension along the base algebra map. -/
scoped instance dualNumberAlgebra : Algebra (DualNumber K) (DualNumber B) :=
  (dualScalarMap (K := K) (A := B)).toRingHom.toAlgebra

private theorem dualScalarMap_components (z : DualNumber K) :
    dualScalarMap (K := K) (A := B) z =
      (⟨algebraMap K B z.fst, algebraMap K B z.snd⟩ : DualNumber B) := by
  apply TrivSqZeroExt.ext <;>
    simp [dualScalarMap, DualNumber.lift_apply_apply, TrivSqZeroExt.algebraMap_eq_inl']

variable (J : Ideal (DualNumber B))

private theorem smul_mk_inl (z : DualNumber K) (b : B) :
    z • Ideal.Quotient.mk J (inl b : DualNumber B) =
      Ideal.Quotient.mk J (⟨z.fst • b, z.snd • b⟩ : DualNumber B) := by
  change Ideal.Quotient.mk J (dualScalarMap (K := K) (A := B) z) *
    Ideal.Quotient.mk J (inl b : DualNumber B) = _
  rw [← map_mul, dualScalarMap_components]
  congr 1
  apply TrivSqZeroExt.ext <;> simp [Algebra.smul_def]

private theorem eps_smul_mk (p : DualNumber B) :
    (DualNumber.eps : DualNumber K) • Ideal.Quotient.mk J p =
      Ideal.Quotient.mk J (inr p.fst : DualNumber B) := by
  change Ideal.Quotient.mk J (dualScalarMap (K := K) (A := B) DualNumber.eps) *
    Ideal.Quotient.mk J p = _
  rw [← map_mul, dualScalarMap_components]
  congr 1
  apply TrivSqZeroExt.ext <;> simp

section LiftBasis

variable {ι : Type*} [Fintype ι]
variable {I : Ideal B} (e : Module.Basis ι K (B ⧸ I)) (v : ι → B)
variable (hv : ∀ i, Ideal.Quotient.mk I (v i) = e i)

private def liftCombination : (ι → DualNumber K) →ₗ[DualNumber K] (DualNumber B ⧸ J) :=
  ∑ i, (LinearMap.proj i).smulRight (Ideal.Quotient.mk J (inl (v i) : DualNumber B))

private theorem liftCombination_apply (s : ι → DualNumber K) :
    liftCombination J v s = Ideal.Quotient.mk J
      (⟨∑ i, (s i).fst • v i, ∑ i, (s i).snd • v i⟩ : DualNumber B) := by
  simp only [liftCombination, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  simp_rw [smul_mk_inl, ← map_sum]
  congr 1
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]

include hv in
private theorem mk_sum_smul (s : ι → K) :
    Ideal.Quotient.mk I (∑ i, s i • v i) = ∑ i, s i • e i := by
  change Ideal.Quotient.mkₐ K I (∑ i, s i • v i) = _
  rw [map_sum]
  simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk, hv]

include hv in
private theorem liftCombination_injective
    (h : IsTangentLift I J) :
    Function.Injective (liftCombination (K := K) J v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs
  rw [liftCombination_apply, Ideal.Quotient.eq_zero_iff_mem] at hs
  -- Reduction detects the scalar coefficients before the square-zero part.
  have hfmem : (∑ i, (s i).fst • v i) ∈ I := (h.exists_mem_iff _).mp ⟨_, hs⟩
  have hfzero : ∑ i, (s i).fst • e i = 0 := by
    rw [← mk_sum_smul e v hv]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfmem
  have hf (i : ι) : (s i).fst = 0 := by
    simpa only [e.repr_sum_self, map_zero, Finsupp.zero_apply] using congrArg (fun q => e.repr q i) hfzero
  have hsmem : (∑ i, (s i).snd • v i) ∈ I := by
    apply (h.inr_mem_iff _).mp
    change (⟨0, ∑ i, (s i).snd • v i⟩ : DualNumber B) ∈ J
    simpa only [hf, zero_smul, Finset.sum_const_zero] using hs
  have hszero : ∑ i, (s i).snd • e i = 0 := by
    rw [← mk_sum_smul e v hv]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hsmem
  have hz (i : ι) : (s i).snd = 0 := by
    simpa only [e.repr_sum_self, map_zero, Finsupp.zero_apply] using congrArg (fun q => e.repr q i) hszero
  funext i
  exact TrivSqZeroExt.ext (hf i) (hz i)

include hv in
private theorem liftCombination_surjective
    (h : IsTangentLift I J) :
    Function.Surjective (liftCombination (K := K) J v) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) q
  let a (i : ι) := e.repr (Ideal.Quotient.mk I p.fst) i
  have hfst : Ideal.Quotient.mk I (∑ i, a i • v i) = Ideal.Quotient.mk I p.fst := by
    rw [mk_sum_smul e v hv]
    exact e.sum_repr _
  obtain ⟨t, ht⟩ := (h.exists_mem_iff _).mpr (Ideal.Quotient.eq.mp hfst)
  -- The chosen element of the ideal corrects the first component of the lift.
  let b (i : ι) := e.repr (Ideal.Quotient.mk I (p.snd + t)) i
  have hsnd : Ideal.Quotient.mk I (∑ i, b i • v i) =
      Ideal.Quotient.mk I (p.snd + t) := by
    rw [mk_sum_smul e v hv]
    exact e.sum_repr _
  refine ⟨fun i => ⟨a i, b i⟩, ?_⟩
  rw [liftCombination_apply, Ideal.Quotient.eq]
  have hz : (inr ((∑ i, b i • v i) - (p.snd + t)) : DualNumber B) ∈ J :=
    (h.inr_mem_iff _).mpr (Ideal.Quotient.eq.mp hsnd)
  convert J.add_mem ht hz using 1
  apply TrivSqZeroExt.ext
  · simp
  · change (∑ i, b i • v i) - p.snd = t + ((∑ i, b i • v i) - (p.snd + t))
    abel

/-- Representatives of a finite basis of the special fiber give a basis of the lift. -/
def liftQuotientBasis (h : IsTangentLift I J) :
    Module.Basis ι (DualNumber K) (DualNumber B ⧸ J) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (liftCombination J v)
    ⟨liftCombination_injective J e v hv h, liftCombination_surjective J e v hv h⟩).symm

@[simp] theorem liftQuotientBasis_apply (h : IsTangentLift I J) (i : ι) :
    liftQuotientBasis J e v hv h i = Ideal.Quotient.mk J (inl (v i) : DualNumber B) := by
  classical
  simp only [liftQuotientBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change liftCombination J v (Pi.single i (1 : DualNumber K)) = _
  simp only [liftCombination, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    exact one_smul (DualNumber K) (Ideal.Quotient.mk J (inl (v i) : DualNumber B))
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    exact zero_smul (DualNumber K) (Ideal.Quotient.mk J (inl (v j) : DualNumber B))
  · exact fun h => False.elim (h (Finset.mem_univ i))

end LiftBasis

section FreeConverse

variable {M : Type*} [AddCommGroup M] [Module (DualNumber K) M]

/-- On a free module over dual numbers, the vectors killed by epsilon are its image. -/
theorem eps_smul_eq_zero_iff [Module.Free (DualNumber K) M] (q : M) :
    (DualNumber.eps : DualNumber K) • q = 0 ↔
      ∃ q' : M, (DualNumber.eps : DualNumber K) • q' = q := by
  constructor
  · intro hq
    let e := Module.Free.chooseBasis (DualNumber K) M
    let p := (e.repr q).mapRange (fun s => (inl s.snd : DualNumber K)) rfl
    refine ⟨e.repr.symm p, ?_⟩
    apply e.repr.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    apply Finsupp.ext
    intro i
    have hi : (DualNumber.eps : DualNumber K) * e.repr q i = 0 := by
      simpa only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
        using congrArg (fun x => e.repr x i) hq
    have hfst : (e.repr q i).fst = 0 := by
      simpa using congrArg TrivSqZeroExt.snd hi
    simp only [Finsupp.smul_apply, p, Finsupp.mapRange_apply, smul_eq_mul]
    apply TrivSqZeroExt.ext <;> simp [hfst]
  · rintro ⟨q', rfl⟩
    rw [smul_smul, DualNumber.eps_mul_eps]
    exact zero_smul (DualNumber K) q'

variable {I : Ideal B}

/-- Freeness forces the nilpotent membership condition once the special fiber is fixed. -/
theorem inr_mem_iff_of_free [Module.Free (DualNumber K) (DualNumber B ⧸ J)]
    (hfirst : ∀ b : B, (∃ c : B, (⟨b, c⟩ : DualNumber B) ∈ J) ↔ b ∈ I) (b : B) :
    (inr b : DualNumber B) ∈ J ↔ b ∈ I := by
  constructor
  · intro hb
    have hzero : (DualNumber.eps : DualNumber K) •
        Ideal.Quotient.mk J (inl b : DualNumber B) = 0 := by
      rw [eps_smul_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
    obtain ⟨q', hq'⟩ := (eps_smul_eq_zero_iff (K := K) (M := DualNumber B ⧸ J) _).mp hzero
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) q'
    rw [eps_smul_mk] at hq'
    apply (hfirst b).mp
    refine ⟨-p.fst, ?_⟩
    have hp : (inl b : DualNumber B) - inr p.fst = ⟨b, -p.fst⟩ := by
      apply TrivSqZeroExt.ext <;> simp
    rw [← hp]
    exact Ideal.Quotient.eq.mp hq'.symm
  · intro hb
    obtain ⟨c, hc⟩ := (hfirst b).mpr hb
    have hm := J.mul_mem_left (DualNumber.eps : DualNumber B) hc
    convert hm using 1
    exact Eq.symm <| TrivSqZeroExt.ext (by simp) (by simp)

end FreeConverse

section FiniteFree

variable {I : Ideal B}

/-- The ideal lift conditions preserve finite freeness of the special fiber. -/
theorem IsTangentLift.finite_free [Module.Free K (B ⧸ I)] [Module.Finite K (B ⧸ I)]
    (h : IsTangentLift I J) :
    Module.Finite (DualNumber K) (DualNumber B ⧸ J) ∧
      Module.Free (DualNumber K) (DualNumber B ⧸ J) := by
  let e := Module.Free.chooseBasis K (B ⧸ I)
  let v i := (Ideal.Quotient.mk_surjective (I := I) (e i)).choose
  have hv (i) : Ideal.Quotient.mk I (v i) = e i :=
    (Ideal.Quotient.mk_surjective (I := I) (e i)).choose_spec
  let b := liftQuotientBasis J e v hv h
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩

/-- An ideal with the given special fiber and free quotient satisfies the ideal lift
conditions. -/
theorem isTangentLift_of_free [Module.Free (DualNumber K) (DualNumber B ⧸ J)]
    (hred : J.map (fstHom B B B).toRingHom = I) : IsTangentLift I J := by
  have hf (b : B) : (∃ c : B, (⟨b, c⟩ : DualNumber B) ∈ J) ↔ b ∈ I := by
    rw [← hred, Ideal.mem_map_iff_of_surjective _ fst_surjective]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨⟨b, c⟩, hc, rfl⟩
    · rintro ⟨⟨x, c⟩, hxc, rfl⟩
      exact ⟨c, hxc⟩
  exact ⟨hf, inr_mem_iff_of_free (K := K) J hf⟩

/-- For a fixed finite free special fiber, the ideal lift conditions characterize finite
free quotients over the dual numbers. -/
theorem isTangentLift_iff_finite_free [Module.Free K (B ⧸ I)] [Module.Finite K (B ⧸ I)]
    (hred : J.map (fstHom B B B).toRingHom = I) :
    IsTangentLift I J ↔
      Module.Finite (DualNumber K) (DualNumber B ⧸ J) ∧
        Module.Free (DualNumber K) (DualNumber B ⧸ J) := by
  constructor
  · exact IsTangentLift.finite_free J
  · intro h
    let _ := h.2
    exact isTangentLift_of_free (K := K) J hred

end FiniteFree

section FiniteFlat

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {I : Ideal A}
variable [Module.Finite k (A ⧸ I)]

/-- Over a field, the ideal lift conditions characterize finite flat quotients with a fixed
special fiber. -/
theorem isTangentLift_iff_finite_flat (L : Ideal (DualNumber A))
    (hred : L.map (fstHom A A A).toRingHom = I) :
    IsTangentLift I L ↔
      Module.Finite (DualNumber k) (DualNumber A ⧸ L) ∧
        Module.Flat (DualNumber k) (DualNumber A ⧸ L) := by
  rw [isTangentLift_iff_finite_free (K := k) L hred]
  constructor
  · rintro ⟨hfinite, hfree⟩
    let _ := hfree
    exact ⟨hfinite, inferInstance⟩
  · rintro ⟨hfinite, hflat⟩
    let _ := hfinite
    let _ := hflat
    exact ⟨hfinite, Module.free_of_flat_of_isLocalRing⟩

/-- Finite flat first-order quotient deformations of the fixed ideal correspond to the
tangent homomorphisms. -/
def finiteFlatIdealLiftEquiv (I : Ideal A) [Module.Finite k (A ⧸ I)] :
    {L : Ideal (DualNumber A) // L.map (fstHom A A A).toRingHom = I ∧
      Module.Finite (DualNumber k) (DualNumber A ⧸ L) ∧
        Module.Flat (DualNumber k) (DualNumber A ⧸ L)} ≃ (I →ₗ[A] A ⧸ I) :=
  (Equiv.subtypeEquivRight fun L => by
    constructor
    · rintro ⟨hred, h⟩
      exact (isTangentLift_iff_finite_flat (k := k) L hred).mpr h
    · intro h
      exact ⟨h.map_fst_eq, (isTangentLift_iff_finite_flat (k := k) L h.map_fst_eq).mp h⟩).trans
    (tangentLiftEquiv I)

end FiniteFlat

end QtSelection.Geometry
