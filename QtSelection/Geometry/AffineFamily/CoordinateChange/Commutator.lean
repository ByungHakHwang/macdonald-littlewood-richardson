import QtSelection.Geometry.AffineFamily.CoordinateChange.MixedFamily
import QtSelection.Geometry.AffineFamily.CoordinateChange.UnionTangent
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.MixedCoefficients

/-!
# Commutators on first-order points of the union graph

Apply the inner-parameter coordinate change to a family in the outer
parameter. If the derivation preserves the base ideals, the outer reduction
is constant. The mixed coefficient then gives the commutator tangent point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TrivSqZeroExt (inl inlHom inr fstHom)
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Replication MixedDual DualPolynomial
open QuadraticChart (PlaneVar)

universe u

variable {K : Type u} [Field K] {σ : Type*}

local notation "Aₚ" => MvPolynomial σ K
local notation "Rmix" => constantOuterReduction K
local notation "DD" => DoubleDual K
local notation "spl" => polynomialDualAlgEquiv (σ := σ) (R := K)
local notation "red" => AlgHom.toRingHom (fstHom K K K)

private def outerParameter : Rmix :=
  ⟨⟨0, inl (1 : K)⟩, rfl⟩

private def mixedParameter : Rmix :=
  ⟨⟨0, inr (1 : K)⟩, rfl⟩

private def witnessPolynomial (b c d : Aₚ) : MvPolynomial σ Rmix :=
  map (R := K) (S₁ := Rmix) (algebraMap K Rmix) b + C (outerParameter (K := K)) * map (R := K) (S₁ := Rmix) (algebraMap K Rmix) c +
    C (mixedParameter (K := K)) * map (R := K) (S₁ := Rmix) (algebraMap K Rmix) d

private theorem doublePolynomialSplit_map_mixed_constant (b : Aₚ) :
    doublePolynomialSplit σ K (map (mixedScalarInclusion K) (map (R := K) (S₁ := Rmix) (algebraMap K Rmix) b)) =
      (inl (inl b) : DualNumber (DualNumber Aₚ)) := by
  have h : (doublePolynomialSplit σ K).toRingHom.comp
      (map (σ := σ) ((mixedScalarInclusion K).comp (algebraMap K Rmix))) =
      (inlHom (DualNumber Aₚ) (DualNumber Aₚ)).comp (inlHom Aₚ Aₚ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, map_C]
      rw [show mixedScalarInclusion K ((algebraMap K Rmix) c) = (inl (inl c) : DD) from rfl]
      change doublePolynomialSplit σ K (C (inl (inl c) : DD)) = (inl (inl (C c)) : DualNumber (DualNumber Aₚ))
      rw [doublePolynomialSplit_C]
      apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
    · intro i
      simp [RingHom.comp_apply, doublePolynomialSplit_X]
  rw [map_map]
  exact DFunLike.congr_fun h b

private theorem doublePolynomialSplit_witnessPolynomial (b c d : Aₚ) :
    doublePolynomialSplit σ K (map (mixedScalarInclusion K) (witnessPolynomial b c d)) =
      (⟨inl b, ⟨c, d⟩⟩ : DualNumber (DualNumber Aₚ)) := by
  simp only [witnessPolynomial, map_add, map_mul, MvPolynomial.map_C,
    doublePolynomialSplit_map_mixed_constant, doublePolynomialSplit_C]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [outerParameter, mixedParameter, mixedScalarInclusion] <;> rfl

private theorem splitDualCoefficients_project_witnessPolynomial (b c d : Aₚ) :
    spl (map (project K) (witnessPolynomial b c d)) = (⟨b, d⟩ : DualNumber Aₚ) := by
  have hbase : (project K).comp (algebraMap K Rmix) = inlHom K K :=
    RingHom.ext fun _ ↦ rfl
  have hconst (p : Aₚ) : splitDualCoefficients (map (project K) (map (R := K) (S₁ := Rmix) (algebraMap K Rmix) p)) = inl p := by
    rw [map_map, hbase, splitDualCoefficients_map_inl]
  have hOuter : project K (outerParameter (K := K)) = 0 := rfl
  have hMixed : project K (mixedParameter (K := K)) = inr 1 := rfl
  change splitDualCoefficients (map (project K) (witnessPolynomial b c d)) = _
  simp only [witnessPolynomial, map_add, map_mul, MvPolynomial.map_C, hOuter, hMixed,
    hconst, splitDualCoefficients_C]
  apply TrivSqZeroExt.ext <;> simp

private theorem baseChange_mem_ideal_iff {R : Type*} {S : Type*} {τ : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (F : AffineFamily τ R n) (f : R →+* S) (hf : Function.Injective f) (p : MvPolynomial τ R) :
    MvPolynomial.map f p ∈ (F.baseChange f).ideal ↔ p ∈ F.ideal := by
  refine ⟨?_, fun hp ↦ Ideal.mem_map_of_mem _ hp⟩
  intro hp
  let _ : Algebra R S := f.toAlgebra
  let q := AffineFamily.quotientBaseChangeEquiv (S := S) F.ideal
  let incl : (MvPolynomial τ R ⧸ F.ideal) →ₐ[R]
      S ⊗[R] (MvPolynomial τ R ⧸ F.ideal) := Algebra.TensorProduct.includeRight
  have hi : Function.Injective incl := Algebra.TensorProduct.includeRight_injective hf
  have hq : q (incl (Ideal.Quotient.mk F.ideal p)) =
      Ideal.Quotient.mk (F.baseChange f).ideal (MvPolynomial.map f p) := by
    change q (1 ⊗ₜ[R] Ideal.Quotient.mk F.ideal p) = _
    rw [show q = AffineFamily.quotientBaseChangeEquiv (S := S) F.ideal from rfl,
      AffineFamily.quotientBaseChangeEquiv, AlgEquiv.trans_apply,
      Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul,
      Ideal.quotientEquivAlg_mk, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rfl
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  apply q.injective
  rw [map_zero, map_zero, hq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

private theorem projectedMixedFamily_reduction {n : ℕ}
    (F : AffineFamily σ K n) (D : Derivation K Aₚ Aₚ) (φ : F.ideal →ₗ[Aₚ] Aₚ ⧸ F.ideal)
    (hD : ∀ ⦃b⦄, b ∈ F.ideal → D b ∈ F.ideal) (M : AffineFamily σ Rmix n)
    (hM : M.baseChange (mixedScalarInclusion K) = F.mixedDerivationFamily D φ) :
    (M.baseChange (project K)).baseChange red = F := by
  let out := (fstHom K (DualNumber K) (DualNumber K)).toRingHom
  have hbase : RingHom.comp red (project K) = (RingHom.comp red out).comp (mixedScalarInclusion K) :=
    RingHom.ext fun _ ↦ rfl
  let inc := map (σ := σ) (R := ↥(constantOuterReduction K)) (S₁ := DoubleDual K) (mixedScalarInclusion K)
  have hMIA : M.ideal.map inc = (F.mixedDerivationFamily D φ).ideal :=
    congrArg AffineFamily.ideal hM
  have hOuter : (F.mixedDerivationFamily D φ).ideal.map (map out) =
      F.ideal.map (map (inlHom K K)) :=
    congrArg AffineFamily.ideal (F.mixedDerivationFamily_outerResidue D hD φ)
  have hMaps :
      (map (σ := σ) red).comp (map (project K)) =
        ((map (σ := σ) red).comp (map out)).comp inc := by
    apply RingHom.ext
    intro p
    change map red (map (project K) p) = map red (map out (inc p))
    dsimp only [inc]
    rw [map_map (R := ↥(constantOuterReduction K)) (S₁ := DualNumber K) (project K) red,
      map_map (R := DoubleDual K) (S₁ := DualNumber K) out red,
      map_map (R := ↥(constantOuterReduction K)) (S₁ := DoubleDual K) (mixedScalarInclusion K),
      hbase]
  have hId : (map (σ := σ) red).comp (map (inlHom K K)) = RingHom.id Aₚ := by
    apply RingHom.ext
    intro p
    change map red (map (inlHom K K) p) = p
    rw [map_map, show RingHom.comp red (inlHom K K) = RingHom.id K from RingHom.ext fun _ ↦ rfl, map_id]
  apply AffineFamily.ext
  simp only [AffineFamily.baseChange_ideal]
  rw [Ideal.map_map, hMaps, ← Ideal.map_map, hMIA, ← Ideal.map_map, hOuter, Ideal.map_map,
    hId, Ideal.map_id]

private theorem projectedMixedFamily_eq_commutator {n : ℕ}
    (F : AffineFamily σ K n) (D : Derivation K Aₚ Aₚ) (φ : F.ideal →ₗ[Aₚ] Aₚ ⧸ F.ideal)
    (hD : ∀ ⦃b⦄, b ∈ F.ideal → D b ∈ F.ideal) (M : AffineFamily σ Rmix n)
    (hM : M.baseChange (mixedScalarInclusion K) = F.mixedDerivationFamily D φ) :
    M.baseChange (project K) = (F.tangentEquiv.symm (derivationCommutator D F.ideal hD φ)).val := by
  let p := M.baseChange (project K)
  have hp : p.baseChange red = F :=
    projectedMixedFamily_reduction (K := K) (σ := σ) (n := n) F D φ hD M hM
  let E : F.TangentFibre := ⟨p, hp⟩
  let ψ := derivationCommutator D F.ideal hD φ
  have hComm : F.tangentEquiv E = ψ := by
    ext b
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (-φ b)
    obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (-φ ⟨D b, hD b.prop⟩)
    have hw := F.mixedDerivationFamily_splitWitness_mem D φ b (hD b.prop) c c' hc hc'
    rw [← hM, ← doublePolynomialSplit_witnessPolynomial b c (D c - c')] at hw
    have hW : witnessPolynomial b c (D c - c') ∈ M.ideal := by
      have hi : Function.Injective (mixedScalarInclusion K) := Subtype.val_injective
      apply (baseChange_mem_ideal_iff (S := DoubleDual K) M (mixedScalarInclusion K) hi _).mp
      exact (Ideal.apply_mem_of_equiv_iff (f := doublePolynomialSplit σ K)).mp hw
    have hProj : map (project K) (witnessPolynomial b c (D c - c')) ∈ E.val.ideal :=
      Ideal.mem_map_of_mem _ hW
    have hSplit := Ideal.mem_map_of_mem (spl).toRingHom hProj
    change (spl) (map (project K) (witnessPolynomial b c (D c - c'))) ∈ _ at hSplit
    rw [splitDualCoefficients_project_witnessPolynomial, ← F.idealOfHom_tangentEquiv E] at hSplit
    obtain ⟨_, hEq⟩ := (mem_idealOfHom_iff _ _).mp hSplit
    change Ideal.Quotient.mk F.ideal (D c - c') = -(F.tangentEquiv E) b at hEq
    exact (neg_injective (hEq.symm.trans (mixedDerivationWitness_quotientCoefficient D F.ideal hD φ b c c' hc hc')))
  have hE : E = F.tangentEquiv.symm ψ :=
    F.tangentEquiv.injective (hComm.trans (Equiv.apply_symm_apply F.tangentEquiv ψ).symm)
  exact congrArg (fun z : F.TangentFibre ↦ z.val) hE


section UnionGraph

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

local notation "P" => MvPolynomial PlaneVar K

private def outerParameterInclusion (K : Type u) [Field K] : DualNumber K →ₐ[K] DoubleDual K where
  __ := mapDualRingHom (inlHom K K)
  commutes' _ := rfl

private theorem mixedDerivationFamily_outerTriple
    (D : Derivation K P P) (F : AffineFamily PlaneVar K n)
    (G : AffineFamily PlaneVar K m) (H : AffineFamily PlaneVar K (n + m))
    (hF : ∀ ⦃b⦄, b ∈ F.ideal → D b ∈ F.ideal)
    (hG : ∀ ⦃b⦄, b ∈ G.ideal → D b ∈ G.ideal)
    (hH : ∀ ⦃b⦄, b ∈ H.ideal → D b ∈ H.ideal)
    (φ : F.ideal →ₗ[P] P ⧸ F.ideal) (ψ : G.ideal →ₗ[P] P ⧸ G.ideal)
    (χ : H.ideal →ₗ[P] P ⧸ H.ideal) :
    Spec.map (CommRingCat.ofHom (R := DoubleDual K) (S := DualNumber K) (outerResidue K)) ≫
          familyTripleToFerrers (S := K) hn hm
            (F.mixedDerivationFamily D φ) (G.mixedDerivationFamily D ψ) (H.mixedDerivationFamily D χ) =
        Spec.map (CommRingCat.ofHom (R := K) (S := DualNumber K) (inlHom K K)) ≫
          familyTripleToFerrers (S := K) hn hm F G H := by

  let out : DoubleDual K →ₐ[K] DualNumber K := fstHom K (DualNumber K) (DualNumber K)
  let inn : K →ₐ[K] DualNumber K := Algebra.ofId K (DualNumber K)
  have hOut : out.toRingHom = outerResidue K := rfl
  have hInn : inn.toRingHom = inlHom K K := rfl
  rw [← hOut, ← hInn,
    familyTripleToFerrers_comp_baseChange (A := DoubleDual K) (B := DualNumber K) hn hm out,
    familyTripleToFerrers_comp_baseChange (A := K) (B := DualNumber K) hn hm inn,
    F.mixedDerivationFamily_outerResidue D hF φ, G.mixedDerivationFamily_outerResidue D hG ψ,
    H.mixedDerivationFamily_outerResidue D hH χ, hInn]

/-- If a common derivation stabilizes the three special-fibre ideals, the
tangent commutator of a graph triple is again a tangent triple of the actual
scheme-theoretic union graph over the original field. -/
theorem FactorsThroughUnionGraph.derivationCommutator
    (D : Derivation K P P) (F : AffineFamily PlaneVar K n)
    (G : AffineFamily PlaneVar K m) (H : AffineFamily PlaneVar K (n + m))
    (hF : ∀ ⦃b⦄, b ∈ F.ideal → D b ∈ F.ideal)
    (hG : ∀ ⦃b⦄, b ∈ G.ideal → D b ∈ G.ideal)
    (hH : ∀ ⦃b⦄, b ∈ H.ideal → D b ∈ H.ideal)
    (φ : F.ideal →ₗ[P] P ⧸ F.ideal) (ψ : G.ideal →ₗ[P] P ⧸ G.ideal)
    (χ : H.ideal →ₗ[P] P ⧸ H.ideal)
    (h : FactorsThroughUnionGraph (S := K) hn hm
      (F.tangentEquiv.symm φ).val (G.tangentEquiv.symm ψ).val (H.tangentEquiv.symm χ).val) :
    FactorsThroughUnionGraph (S := K) hn hm
      (F.tangentEquiv.symm (Geometry.derivationCommutator D F.ideal hF φ)).val
      (G.tangentEquiv.symm (Geometry.derivationCommutator D G.ideal hG ψ)).val
      (H.tangentEquiv.symm (Geometry.derivationCommutator D H.ideal hH χ)).val := by
  let _ : Algebra (DualNumber K) (DoubleDual K) :=
    TrivSqZeroExt.instAlgebra (DualNumber K) (DualNumber K)
  have : IsScalarTower K (DualNumber K) (DoubleDual K) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := DualNumber K) (A := DoubleDual K) fun _ ↦ rfl
  let δ := outerParameterInclusion K
  have hBase := FactorsThroughUnionGraph.baseChange_algHom (A := DualNumber K) (B := DoubleDual K)
    hn hm δ h
  have hMix : FactorsThroughUnionGraph (S := K) hn hm (F.mixedDerivationFamily D φ)
      (G.mixedDerivationFamily D ψ) (H.mixedDerivationFamily D χ) := by
    exact (factorsThroughUnionGraph_coordinateChange_flat_iff (A := DoubleDual K) K (DualNumber K) hn hm
      ((F.tangentEquiv.symm φ).val.baseChange δ.toRingHom)
      ((G.tangentEquiv.symm ψ).val.baseChange δ.toRingHom)
      ((H.tangentEquiv.symm χ).val.baseChange δ.toRingHom)
      (derivationPolynomialAutomorphism D)).2 hBase
  have hOuter := mixedDerivationFamily_outerTriple hn hm D F G H hF hG hH φ ψ χ
  obtain ⟨FM, GM, HM, hFM, hGM, hHM, hp⟩ := exists_mixedGraphFamilies hn hm
    (F.mixedDerivationFamily D φ) (G.mixedDerivationFamily D ψ) (H.mixedDerivationFamily D χ)
    F G H hOuter hMix
  rw [show (projectAlgHom K).toRingHom = project K from rfl,
    projectedMixedFamily_eq_commutator F D φ hF FM hFM,
    projectedMixedFamily_eq_commutator G D ψ hG GM hGM,
    projectedMixedFamily_eq_commutator H D χ hH HM hHM] at hp
  exact hp

end UnionGraph

end QtSelection.Geometry.MonomialChart.Atlas
