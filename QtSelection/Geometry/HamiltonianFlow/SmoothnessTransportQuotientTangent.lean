import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransport
import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportSmoothTarget

/-!
# Polynomial tangent vectors at smooth rational points

The tangent kernel of a finite list generating the ideal maps into the
space of point-valued derivations of the quotient. Hence at a smooth
rational point its dimension is at most the local Krull dimension.
-/

noncomputable section

open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

universe u w

variable {K σ : Type u} [NontriviallyNormedField K]
    {J : Type w}

private def descendPointDerivation (I : Ideal (MvPolynomial σ K))
    (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K) :
    letI : Algebra (MvPolynomial σ K) K := (e.comp (Ideal.Quotient.mkₐ K I)).toAlgebra
    letI : Algebra (MvPolynomial σ K ⧸ I) K := e.toAlgebra
    (d : Derivation K (MvPolynomial σ K) K) → (∀ q ∈ I, d q = 0) →
      Derivation K (MvPolynomial σ K ⧸ I) K := by
  let : Algebra (MvPolynomial σ K) K := (e.comp (Ideal.Quotient.mkₐ K I)).toAlgebra
  let : Algebra (MvPolynomial σ K ⧸ I) K := e.toAlgebra
  intro d hd
  let F := (I.restrictScalars K).liftQ d.toLinearMap (fun q hq ↦ hd q hq)
  apply Derivation.mk' F
  intro a b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact d.leibniz p q

variable [Fintype σ]

private theorem mkDerivation_eq_polynomialDerivative
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (v : σ → K) (q : MvPolynomial σ K) :
    let x : σ → K := fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))
    letI : Algebra (MvPolynomial σ K) K := (e.comp (Ideal.Quotient.mkₐ K I)).toAlgebra
    MvPolynomial.mkDerivation K v q = polynomialDerivative q x v := by
  intro x
  classical
  let P := MvPolynomial σ K
  let eP : P →ₐ[K] K := e.comp (Ideal.Quotient.mkₐ K I)
  let : Algebra P K := eP.toAlgebra
  let : IsScalarTower K P K := IsScalarTower.of_algebraMap_eq fun k ↦ (eP.commutes k).symm
  let d : Derivation K P K := MvPolynomial.mkDerivation K v
  change d q = polynomialDerivative q x v
  let d' : Derivation K P K := ∑ i, v i •
    (Algebra.linearMap P K).compDer (MvPolynomial.pderiv i)
  have hdd : d = d' := by
    apply MvPolynomial.derivation_ext
    intro j
    simp [d, d']
    symm
    calc
      _ = v j * algebraMap P K (MvPolynomial.pderiv j (MvPolynomial.X j)) := by
        apply Finset.sum_eq_single j
        · intro i _ hij
          rw [MvPolynomial.pderiv_X_of_ne hij.symm, map_zero, mul_zero]
        · simp
      _ = _ := by simp
  rw [hdd, polynomialDerivative_apply]
  simp [d', mul_comm]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (fun z ↦ v i * z) (eval_rationalPoint_eq I e _).symm

private def polynomialPointTangentDerivation
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (p : J → MvPolynomial σ K) (hI : Ideal.span (Set.range p) = I)
    (v : (polynomialJacobianDerivative p
      (fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i)))).toLinearMap.ker) :
    letI : Algebra (MvPolynomial σ K ⧸ I) K := e.toAlgebra
    Derivation K (MvPolynomial σ K ⧸ I) K := by
  classical
  let P := MvPolynomial σ K
  let eP : P →ₐ[K] K := e.comp (Ideal.Quotient.mkₐ K I)
  let : Algebra P K := eP.toAlgebra
  let : IsScalarTower K P K := IsScalarTower.of_algebraMap_eq fun k ↦ (eP.commutes k).symm
  let x : σ → K := fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))
  let d : Derivation K P K := MvPolynomial.mkDerivation K (v : σ → K)
  have hd (q : P) : d q = polynomialDerivative q x (v : σ → K) :=
    mkDerivation_eq_polynomialDerivative I e (v : σ → K) q
  have hKill (q : P) (hq : q ∈ I) : d q = 0 := by
    rw [← hI] at hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨j, rfl⟩ := hq
      have hvj : polynomialJacobianDerivative p x (v : σ → K) j = 0 :=
        congrFun (LinearMap.mem_ker.mp v.property) j
      rwa [hd]
    | zero => exact map_zero _
    | add q r _ _ hq hr => simp [map_add, hq, hr]
    | smul q r hr hdr =>
      change d (q * r) = 0
      rw [d.leibniz, hdr, smul_zero, zero_add]
      have he : e (Ideal.Quotient.mk I r) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ hr), map_zero]
      change e (Ideal.Quotient.mk I r) * d q = 0
      rw [he, zero_mul]
  exact descendPointDerivation I e d hKill

/-- Polynomial tangent vectors at a rational point define point-valued
derivations of its coordinate algebra. -/
def polynomialTangentToDerivation
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (p : J → MvPolynomial σ K) (hI : Ideal.span (Set.range p) = I) :
    let x : σ → K := fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))
    letI : Algebra (MvPolynomial σ K ⧸ I) K := e.toAlgebra
    (polynomialJacobianDerivative p x).toLinearMap.ker →ₗ[K]
      Derivation K (MvPolynomial σ K ⧸ I) K := by
  intro x
  let : Algebra (MvPolynomial σ K ⧸ I) K := e.toAlgebra
  let eP := e.comp (Ideal.Quotient.mkₐ K I)
  let : Algebra (MvPolynomial σ K) K := eP.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) K :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (eP.commutes k).symm
  exact
    { toFun := polynomialPointTangentDerivation I e p hI
      map_add' := fun v w ↦ by
        ext a
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        change MvPolynomial.mkDerivation K ((v : σ → K) + (w : σ → K)) q = _
        exact DFunLike.congr_fun
          ((MvPolynomial.mkDerivationEquiv K).map_add (v : σ → K) (w : σ → K)) q
      map_smul' := fun c v ↦ by
        ext a
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        change MvPolynomial.mkDerivation K (c • (v : σ → K)) q = _
        exact DFunLike.congr_fun ((MvPolynomial.mkDerivationEquiv K).map_smul c (v : σ → K)) q }

@[simp] theorem polynomialTangentToDerivation_X
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (p : J → MvPolynomial σ K) (hI : Ideal.span (Set.range p) = I)
    (v : (polynomialJacobianDerivative p
      (fun k ↦ e (Ideal.Quotient.mk I (MvPolynomial.X k)))).toLinearMap.ker) (i : σ) :
    polynomialTangentToDerivation I e p hI v (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      (v : σ → K) i := by
  let eP := e.comp (Ideal.Quotient.mkₐ K I)
  let : Algebra (MvPolynomial σ K) K := eP.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) K :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (eP.commutes k).symm
  change MvPolynomial.mkDerivation K (v : σ → K) (MvPolynomial.X i) = _
  exact MvPolynomial.mkDerivation_X K _ i

/-- The tangent kernel of ideal generators is the space of point-valued
derivations of the coordinate ring. -/
def polynomialTangentEquivDerivation
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (p : J → MvPolynomial σ K) (hI : Ideal.span (Set.range p) = I) :
    let x : σ → K := fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))
    letI : Algebra (MvPolynomial σ K ⧸ I) K := e.toAlgebra
    (polynomialJacobianDerivative p x).toLinearMap.ker ≃ₗ[K]
      Derivation K (MvPolynomial σ K ⧸ I) K := by
  intro x
  let A := MvPolynomial σ K ⧸ I
  let P := MvPolynomial σ K
  let : Algebra A K := e.toAlgebra
  let eP : P →ₐ[K] K := e.comp (Ideal.Quotient.mkₐ K I)
  let : Algebra P K := eP.toAlgebra
  let : IsScalarTower P A K := ⟨fun r a z ↦ by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change e (Ideal.Quotient.mk I (r * q)) * z =
      e (Ideal.Quotient.mk I r) * (e (Ideal.Quotient.mk I q) * z)
    rw [map_mul, map_mul, mul_assoc]⟩
  apply LinearEquiv.ofBijective (polynomialTangentToDerivation I e p hI)
  constructor
  · intro v w hvw
    apply Subtype.ext
    funext i
    exact (polynomialTangentToDerivation_X I e p hI v i).symm.trans
      ((DFunLike.congr_fun hvw _).trans (polynomialTangentToDerivation_X I e p hI w i))
  · intro d
    let D := d.compAlgebraMap P
    let v : σ → K := fun i ↦ D (MvPolynomial.X i)
    have hv : MvPolynomial.mkDerivation K v = D :=
      MvPolynomial.derivation_ext fun i ↦ MvPolynomial.mkDerivation_X K v i
    have hvKer : v ∈ (polynomialJacobianDerivative p x).toLinearMap.ker := by
      apply LinearMap.mem_ker.mpr
      funext j
      change polynomialDerivative (p j) x v = 0
      rw [← mkDerivation_eq_polynomialDerivative I e, hv]
      change d (Ideal.Quotient.mk I (p j)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.subset_span (Set.mem_range_self j)),
        map_zero]
    refine ⟨⟨v, hvKer⟩, ?_⟩
    ext a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change MvPolynomial.mkDerivation K v q = D q
    exact DFunLike.congr_fun hv q

/-- At a smooth rational point, the dimension of the tangent kernel of an
ideal-generating equation list equals the local Krull dimension. -/
theorem polynomialTangentFinrank_eq_localDimension_of_isSmoothAt [Fintype J]
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (p : J → MvPolynomial σ K) (hI : Ideal.span (Set.range p) = I) :
    let x : σ → K := fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) →
      (Module.finrank K (polynomialJacobianDerivative p x).toLinearMap.ker : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime (RingHom.ker e.toRingHom)) := by
  intro x hSmooth
  let : Algebra.FinitePresentation K (MvPolynomial σ K ⧸ I) :=
    Algebra.FinitePresentation.quotient (hI ▸ Submodule.fg_span (Set.finite_range p))
  obtain ⟨d, ⟨j⟩, hd⟩ := exists_derivationEquiv_at_smooth_rational e hSmooth
  have h := ((polynomialTangentEquivDerivation I e p hI).trans j).finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin] at h
  rw [h, hd]

/-- At a smooth rational point, the dimension of the tangent kernel of an
ideal-generating list of equations is at most the local Krull dimension. -/
theorem polynomialTangentFinrank_le_localDimension_of_isSmoothAt [Fintype J]
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (p : J → MvPolynomial σ K) (hI : Ideal.span (Set.range p) = I) :
    let x : σ → K := fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) →
      (Module.finrank K (polynomialJacobianDerivative p x).toLinearMap.ker : WithBot ℕ∞) ≤
        ringKrullDim (Localization.AtPrime (RingHom.ker e.toRingHom)) := by
  intro x hSmooth
  exact (polynomialTangentFinrank_eq_localDimension_of_isSmoothAt I e p hI hSmooth).le

end QtSelection.Geometry.HamiltonianFlow
