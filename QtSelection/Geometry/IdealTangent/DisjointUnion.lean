import QtSelection.Geometry.AffineFamily.Split
import QtSelection.Geometry.IdealTangent.AffineFamily

/-!
# Disjoint unions of first-order affine families

The tangent fibre over a disjoint union splits into the two input tangent
fibres. In the Chinese remainder basis of the union, the coordinate
multiplication matrices and their first-order coefficients have the two input
matrices as diagonal blocks.
-/

noncomputable section

namespace QtSelection.Geometry

section Matrices

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {I J : Ideal A}

/-- In the basis coming from the Chinese remainder isomorphism, multiplication
by an ambient element is block diagonal. -/
theorem leftMulMatrix_disjointUnionBasis (h : IsCoprime I J)
    (bI : Module.Basis ι R (A ⧸ I)) (bJ : Module.Basis κ R (A ⧸ J)) (a : A) :
    Algebra.leftMulMatrix (disjointUnionBasis h bI bJ) (Ideal.Quotient.mk (I ⊓ J) a) =
      Matrix.fromBlocks (Algebra.leftMulMatrix bI (Ideal.Quotient.mk I a)) 0 0
        (Algebra.leftMulMatrix bJ (Ideal.Quotient.mk J a)) := by
  let e := disjointUnionAlgEquiv (R := R) I J h
  let q := Ideal.Quotient.mk (I ⊓ J) a
  have hprod : Algebra.leftMulMatrix (bI.prod bJ) (e q) =
      Matrix.fromBlocks (Algebra.leftMulMatrix bI (Ideal.Quotient.mk I a)) 0 0
        (Algebra.leftMulMatrix bJ (Ideal.Quotient.mk J a)) := by
    rw [show e q = (Ideal.Quotient.mk I a, Ideal.Quotient.mk J a) from
      disjointUnionAlgEquiv_mk I J h a]
    simp only [Algebra.leftMulMatrix_apply]
    have hm : Algebra.lmul R ((A ⧸ I) × (A ⧸ J))
        (Ideal.Quotient.mk I a, Ideal.Quotient.mk J a) =
        (Algebra.lmul R (A ⧸ I) (Ideal.Quotient.mk I a)).prodMap
          (Algebra.lmul R (A ⧸ J) (Ideal.Quotient.mk J a)) :=
      LinearMap.ext (fun _ ↦ rfl)
    rw [hm, LinearMap.toMatrix_prodMap]
  rw [← hprod]
  ext i j
  simp only [Algebra.leftMulMatrix_eq_repr_mul, disjointUnionBasis, Module.Basis.map_apply]
  change (bI.prod bJ).repr (e (q * e.symm ((bI.prod bJ) j))) i = _
  rw [map_mul, e.apply_symm_apply]

end Matrices

namespace AffineFamily

open TrivSqZeroExt DualPolynomial

variable {K σ ι : Type*} [Field K] {n m : ℕ}

local notation "A" => MvPolynomial σ K
local notation "Aε" => MvPolynomial σ (DualNumber K)
local notation "incP" => MvPolynomial.map (σ := σ) (inlHom K K)
local notation "split" => polynomialDualAlgEquiv (σ := σ) (R := K)
local notation "red" => AlgHom.toRingHom (fstHom K K K)
local notation "redP" => MvPolynomial.map (σ := σ) (AlgHom.toRingHom (fstHom K K K))

private theorem dualRed_surjective : Function.Surjective (fstHom K K K) :=
  fun c ↦ ⟨inl c, rfl⟩

private theorem dualRed_nil {x : DualNumber K} (h : x ∈ RingHom.ker red) : IsNilpotent x := by
  have hx : x.fst = 0 := h
  refine ⟨2, ?_⟩
  rw [pow_two]
  ext <;> simp [hx]

private theorem polynomialDualRed_nil {x : MvPolynomial σ (DualNumber K)}
    (h : redP x = 0) : IsNilpotent x := by
  let e := DualPolynomial.polynomialDualEquiv (σ := σ) (K := K)
  have he : (e x).fst = 0 := (DualPolynomial.splitDualCoefficients_fst x).trans h
  refine ⟨2, e.injective ?_⟩
  rw [map_pow, map_zero, pow_two]
  ext <;> simp [he]

private theorem isCoprime_of_map_of_nilpotent_kernel {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : Function.Surjective f) (hnil : ∀ x, f x = 0 → IsNilpotent x)
    {I J : Ideal B} (hIJ : IsCoprime (I.map f) (J.map f)) : IsCoprime I J := by
  have hmap : (I ⊔ J).map f = ⊤ := by rw [Ideal.map_sup, hIJ.sup_eq]
  have h1 : (1 : C) ∈ (I ⊔ J).map f := by
    rw [hmap]
    exact Submodule.mem_top
  obtain ⟨x, hx, hfx⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp h1
  have hnx := hnil (1 - x) (by rw [map_sub, map_one, hfx, sub_self])
  have hu : IsUnit x := by simpa using hnx.isUnit_one_sub
  exact Ideal.isCoprime_iff_sup_eq.mpr ((I ⊔ J).eq_top_of_isUnit_mem hx hu)

variable {F : AffineFamily σ K n} {G : AffineFamily σ K m}

/-- Deforming two disjoint embedded families preserves their disjointness. -/
theorem tangentFibre_coprime (h : IsCoprime F.ideal G.ideal)
    (H : F.TangentFibre) (L : G.TangentFibre) : IsCoprime H.val.ideal L.val.ideal := by
  apply isCoprime_of_map_of_nilpotent_kernel redP
    (MvPolynomial.map_surjective _ dualRed_surjective) (fun _ ↦ polynomialDualRed_nil)
  change IsCoprime (H.val.baseChange red).ideal (L.val.baseChange red).ideal
  rw [H.property, L.property]
  exact h

/-- The union of two first-order lifts is a first-order lift of their union. -/
def disjointUnionTangentFibre (h : IsCoprime F.ideal G.ideal)
    (H : F.TangentFibre) (L : G.TangentFibre) : (F.disjointUnion G h).TangentFibre :=
  ⟨H.val.disjointUnion L.val (tangentFibre_coprime h H L), by
    rw [baseChange_disjointUnion]
    exact AffineFamily.ext (by
      simp only [disjointUnion_ideal, congrArg AffineFamily.ideal H.property,
        congrArg AffineFamily.ideal L.property])⟩

private theorem disjointUnionTangentFibre_bijective (h : IsCoprime F.ideal G.ideal) :
    Function.Bijective (fun P : F.TangentFibre × G.TangentFibre ↦
      disjointUnionTangentFibre h P.1 P.2) := by
  constructor
  · intro P Q hpq
    have hP := (disjointUnionTangentFibre h P.1 P.2).property
    obtain ⟨_, _, hUnique⟩ := lift_disjointUnion_of_nil_extension red dualRed_surjective
      (fun _ ↦ dualRed_nil) _ F G h hP
    have hp : _ = _ := hUnique (P.1.val, P.2.val)
      ⟨P.1.property, P.2.property, tangentFibre_coprime h P.1 P.2, rfl⟩
    have hq : _ = _ := hUnique (Q.1.val, Q.2.val)
      ⟨Q.1.property, Q.2.property, tangentFibre_coprime h Q.1 Q.2,
        congrArg Subtype.val hpq⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (hp.trans hq.symm)))
      (Subtype.ext (congrArg Prod.snd (hp.trans hq.symm)))
  · intro M
    obtain ⟨⟨H, L⟩, ⟨hH, hL, ⟨hHL, heq⟩⟩, _⟩ := lift_disjointUnion_of_nil_extension
      red dualRed_surjective (fun _ ↦ dualRed_nil) M.val F G h M.property
    exact ⟨(⟨H, hH⟩, ⟨L, hL⟩), Subtype.ext heq.symm⟩

/-- A deformation of the union determines its two component deformations. -/
def disjointUnionTangentFibreEquiv (h : IsCoprime F.ideal G.ideal) :
    F.TangentFibre × G.TangentFibre ≃ (F.disjointUnion G h).TangentFibre :=
  Equiv.ofBijective _ (disjointUnionTangentFibre_bijective h)

@[simp] theorem disjointUnionTangentFibreEquiv_apply (h : IsCoprime F.ideal G.ideal)
    (H : F.TangentFibre) (L : G.TangentFibre) :
    disjointUnionTangentFibreEquiv h (H, L) = disjointUnionTangentFibre h H L := rfl

/-- The quotient map from a first-order lift to its specified special fibre. -/
def tangentQuotientReduction (H : F.TangentFibre) :
    (MvPolynomial σ (DualNumber K) ⧸ H.val.ideal) →+*
      (MvPolynomial σ K ⧸ F.ideal) :=
  Ideal.quotientMap F.ideal redP (by
    apply Ideal.map_le_iff_le_comap.mp
    exact (congrArg AffineFamily.ideal H.property).le)

@[simp] theorem tangentQuotientReduction_mk (H : F.TangentFibre)
    (p : MvPolynomial σ (DualNumber K)) :
    tangentQuotientReduction H (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (redP p) := rfl

/-- A chosen quotient basis on the special fibre lifts over the dual numbers. -/
theorem exists_tangentQuotientBasis [Fintype ι] (H : F.TangentFibre)
    (b : Module.Basis ι K (A ⧸ F.ideal)) :
    ∃ bε : Module.Basis ι (DualNumber K) (Aε ⧸ H.val.ideal),
      ∀ i, tangentQuotientReduction H (bε i) = b i := by
  let v (i : ι) := (Ideal.Quotient.mk_surjective (I := F.ideal) (b i)).choose
  have hv (i : ι) : Ideal.Quotient.mk F.ideal (v i) = b i :=
    (Ideal.Quotient.mk_surjective (I := F.ideal) (b i)).choose_spec
  let J := H.val.ideal.map (split).toRingHom
  have hJ : IsTangentLift F.ideal J := by
    change IsTangentLift F.ideal (H.val.ideal.map (split).toRingHom)
    rw [← F.idealOfHom_tangentEquiv H]
    exact IsTangentLift.idealOfHom _ _
  let e := Ideal.quotientEquivAlg H.val.ideal J split rfl
  let bε := liftQuotientBasis J b v hv hJ
  refine ⟨bε.map e.symm.toLinearEquiv, ?_⟩
  intro i
  have hi : e (Ideal.Quotient.mk H.val.ideal (incP (v i))) = bε i := by
    rw [show bε i = Ideal.Quotient.mk J (inl (v i)) from liftQuotientBasis_apply J b v hv hJ i]
    change Ideal.Quotient.mk J (splitDualCoefficients (incP (v i))) = _
    rw [splitDualCoefficients_map_inl]
  rw [Module.Basis.map_apply, show e.symm.toLinearEquiv (bε i) =
    Ideal.Quotient.mk H.val.ideal (incP (v i)) from e.symm_apply_eq.mpr hi.symm]
  rw [tangentQuotientReduction_mk, MvPolynomial.map_map]
  have hr : (AlgHom.toRingHom (fstHom K K K)).comp (inlHom K K) = RingHom.id K := rfl
  rw [hr, MvPolynomial.map_id, hv]

/-- Specializing a compatible lifted basis specializes the coordinate
multiplication matrices. -/
theorem fst_leftMulMatrix_eq_of_tangentQuotientReduction [Fintype ι] [DecidableEq ι]
    (H : F.TangentFibre) (bε : Module.Basis ι (DualNumber K) (Aε ⧸ H.val.ideal))
    (b : Module.Basis ι K (A ⧸ F.ideal)) (hb : ∀ i, tangentQuotientReduction H (bε i) = b i)
    (a : Aε) :
    (Algebra.leftMulMatrix bε (Ideal.Quotient.mk H.val.ideal a)).map TrivSqZeroExt.fst =
      Algebra.leftMulMatrix b (Ideal.Quotient.mk F.ideal (redP a)) := by
  let ρ := tangentQuotientReduction H
  have hsmul (r : DualNumber K) (q : Aε ⧸ H.val.ideal) : ρ (r • q) = r.fst • ρ q := by
    calc
      ρ (r • q) = ρ (algebraMap (DualNumber K) (Aε ⧸ H.val.ideal) r * q) :=
        congrArg ρ (Algebra.smul_def r q)
      _ = algebraMap K (A ⧸ F.ideal) r.fst * ρ q := by
        rw [map_mul]
        change ρ (Ideal.Quotient.mk H.val.ideal (MvPolynomial.C r)) * ρ q = _
        rw [show ρ (Ideal.Quotient.mk H.val.ideal (MvPolynomial.C r)) = _ from
          tangentQuotientReduction_mk H _, MvPolynomial.map_C]
        rfl
      _ = _ := (Algebra.smul_def r.fst (ρ q)).symm
  have hrepr (q : Aε ⧸ H.val.ideal) (i : ι) : (bε.repr q i).fst = b.repr (ρ q) i := by
    have hs := congrArg ρ (bε.sum_repr q)
    change ρ (∑ j, bε.repr q j • bε j) = ρ q at hs
    simp only [map_sum, hsmul, show ∀ i, ρ (bε i) = b i from hb] at hs
    rw [← hs, map_sum]
    simp [Finsupp.single_apply]
  ext i j
  simp only [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [hrepr, map_mul]
  change b.repr (tangentQuotientReduction H (Ideal.Quotient.mk _ a) *
    tangentQuotientReduction H (bε j)) i = _
  rw [tangentQuotientReduction_mk, hb]

variable {κ : Type*}

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

end AffineFamily

end QtSelection.Geometry
