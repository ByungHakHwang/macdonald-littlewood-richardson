import QtSelection.Geometry.Replication.GlobalTangent

/-!
# Rescaling a graph tangent

Changing the dual-number parameter by multiplication with a scalar
rescales the tangent maps of embedded families. Precomposing a lift to
the graph closure gives the lift of the rescaled tangent.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TrivSqZeroExt

namespace QtSelection.Geometry

open DualPolynomial

section DualNumber

variable {R : Type*} [CommRing R]

/-- The endomorphism of the dual numbers sending the infinitesimal to its
multiple by `a`, including when `a` is zero. -/
def dualRescale (a : R) : DualNumber R →ₐ[R] DualNumber R where
  toFun z := components z.fst (a * z.snd)
  map_zero' := TrivSqZeroExt.ext rfl (mul_zero a)
  map_one' := TrivSqZeroExt.ext rfl (mul_zero a)
  map_add' z w := TrivSqZeroExt.ext rfl (mul_add a z.snd w.snd)
  map_mul' z w := by
    apply TrivSqZeroExt.ext
    · rfl
    · change a * (z.fst * w.snd + z.snd * w.fst) =
        z.fst * (a * w.snd) + (a * z.snd) * w.fst
      ring
  commutes' b := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact mul_zero a

@[simp] theorem dualRescale_fst (a : R) (z : DualNumber R) :
    (dualRescale a z).fst = z.fst := rfl

@[simp] theorem dualRescale_snd (a : R) (z : DualNumber R) :
    (dualRescale a z).snd = a * z.snd := rfl

/-- Rescaling the parameter multiplies the corresponding ideal tangent.
The image ideal contains every infinitesimal lift of an element of the
special-fibre ideal, even when the coefficient map is not surjective. -/
theorem map_idealOfHom_dualRescale (I : Ideal R) (a : R) (φ : I →ₗ[R] R ⧸ I) :
    (idealOfHom I φ).map (dualRescale a).toRingHom = idealOfHom I (a • φ) := by
  let L := (idealOfHom I φ).map (dualRescale a).toRingHom
  have hInr (b : R) (hb : b ∈ I) : (inr b : DualNumber R) ∈ L := by
    obtain ⟨d, hd⟩ := ((IsTangentLift.idealOfHom I φ).exists_mem_iff b).mpr hb
    have hm : dualRescale a (components b d) ∈ L :=
      Ideal.mem_map_of_mem (dualRescale a).toRingHom hd
    have heq : (DualNumber.eps : DualNumber R) * dualRescale a (components b d) = inr b := by
      apply TrivSqZeroExt.ext
      · change 0 * b = 0
        rw [zero_mul]
      · change 0 * (a * d) + 1 * b = b
        rw [zero_mul, one_mul, zero_add]
    rw [← heq]
    exact L.mul_mem_left _ hm
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    obtain ⟨hz, hφ⟩ := (mem_idealOfHom_iff φ z).mp hz
    apply (mem_idealOfHom_iff (a • φ) _).mpr
    refine ⟨hz, ?_⟩
    change Ideal.Quotient.mk I (a * z.snd) = -(Ideal.Quotient.mk I a * φ ⟨z.fst, hz⟩)
    rw [map_mul, hφ, mul_neg]
  · intro z hz
    obtain ⟨hb, hφ⟩ := (mem_idealOfHom_iff (a • φ) z).mp hz
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (-φ ⟨z.fst, hb⟩)
    have hm : dualRescale a (components z.fst d) ∈ L :=
      Ideal.mem_map_of_mem (dualRescale a).toRingHom ((mem_idealOfHom_iff φ _).mpr ⟨hb, hd⟩)
    have hr : z.snd - a * d ∈ I := by
      apply Ideal.Quotient.eq.mp
      rw [map_mul, hd]
      change Ideal.Quotient.mk I z.snd = Ideal.Quotient.mk I a * -φ ⟨z.fst, hb⟩
      rw [mul_neg]
      exact hφ
    have heq : dualRescale a (components z.fst d) + inr (z.snd - a * d) = z := by
      apply TrivSqZeroExt.ext
      · change z.fst + 0 = z.fst
        rw [add_zero]
      · change a * d + (z.snd - a * d) = z.snd
        abel
    rw [← heq]
    exact L.add_mem hm (hInr _ hr)

private theorem splitDualCoefficients_rescale {σ : Type*} (a : R) :
    (splitDualCoefficients (σ := σ) (K := R)).comp
        (MvPolynomial.map (dualRescale a).toRingHom) =
      (dualRescale (C a : MvPolynomial σ R)).toRingHom.comp splitDualCoefficients := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change splitDualCoefficients (MvPolynomial.map (dualRescale a).toRingHom (C z)) =
      dualRescale (C a : MvPolynomial σ R) (splitDualCoefficients (C z))
    rw [MvPolynomial.map_C, splitDualCoefficients_C, splitDualCoefficients_C]
    apply TrivSqZeroExt.ext
    · rfl
    · change C (a * z.snd) = (C a : MvPolynomial σ R) * C z.snd
      exact map_mul C a z.snd
  · intro i
    change splitDualCoefficients (MvPolynomial.map (dualRescale a).toRingHom (X i)) =
      dualRescale (C a : MvPolynomial σ R) (splitDualCoefficients (X i))
    rw [MvPolynomial.map_X, splitDualCoefficients_X]
    apply TrivSqZeroExt.ext
    · rfl
    · change 0 = (C a : MvPolynomial σ R) * 0
      rw [mul_zero]

end DualNumber

namespace Replication

open MonomialTangent MonomialChart.Atlas
open QuadraticChart (PlaneVar)

universe u

section Family

variable {k : Type*} [CommRing k] (μ : YoungDiagram)
variable (c : k) (φ : diagramIdeal k μ →ₗ[Plane k] Plane k ⧸ diagramIdeal k μ)

/-- With unnamed coordinates, rescaling the parameter rescales the family tangent. -/
theorem tangentAffineFamily_baseChange_rescale :
    (tangentAffineFamily k μ φ).baseChange (dualRescale c).toRingHom =
      tangentAffineFamily k μ (c • φ) := by
  apply AffineFamily.ext
  rw [AffineFamily.baseChange_ideal]
  let e : Plane (DualNumber k) ≃+* DualNumber (Plane k) := polynomialDualEquiv
  let L := (tangentAffineFamily k μ φ).ideal.map (MvPolynomial.map (dualRescale c).toRingHom)
  let M := (tangentAffineFamily k μ (c • φ)).ideal
  have hc : (C c : Plane k) • φ = c • φ := by
    apply LinearMap.ext
    intro p
    change (C c : Plane k) • φ p = c • φ p
    rw [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
  have h : L.map e.toRingHom = M.map e.toRingHom := by
    change ((tangentAffineFamily k μ φ).ideal.map (MvPolynomial.map (dualRescale c).toRingHom)).map
        splitDualCoefficients =
      (tangentAffineFamily k μ (c • φ)).ideal.map splitDualCoefficients
    rw [Ideal.map_map, splitDualCoefficients_rescale, ← Ideal.map_map, tangentAffineFamily_splitIdeal,
      tangentAffineFamily_splitIdeal, map_idealOfHom_dualRescale, hc]
  change L = M
  exact (Ideal.map_of_equiv e (I := L)).symm.trans
    ((congrArg (Ideal.map e.symm.toRingHom) h).trans (Ideal.map_of_equiv e (I := M)))

/-- The named family has the same parameter-rescaling rule. -/
theorem namedTangentAffineFamily_baseChange_rescale :
    (namedTangentAffineFamily k μ φ).baseChange (dualRescale c).toRingHom =
      namedTangentAffineFamily k μ (c • φ) := by
  simp only [namedTangentAffineFamily, toNamedPlaneFamily_baseChange, tangentAffineFamily_baseChange_rescale]

private theorem cast_namedTangentAffineFamily_baseChange_rescale
    {a : ℕ} (ha : μ.card = a) :
    (ha ▸ namedTangentAffineFamily k μ φ : AffineFamily PlaneVar (DualNumber k) a).baseChange
        (dualRescale c).toRingHom =
      (ha ▸ namedTangentAffineFamily k μ (c • φ) : AffineFamily PlaneVar (DualNumber k) a) := by
  subst a
  exact namedTangentAffineFamily_baseChange_rescale μ c φ

end Family

section Graph

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

private theorem familyTripleToFerrers_baseChange (f : R →ₐ[k] S)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ familyTripleToFerrers (S := k) hn hm F G H =
      familyTripleToFerrers (S := k) hn hm (F.baseChange f.toRingHom)
        (G.baseChange f.toRingHom) (H.baseChange f.toRingHom) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, familyTripleToFerrers_fst_assoc, familyPairToFerrers_fst]
      exact (familyToFerrers_natural hn F f).symm
    · simp only [Category.assoc, familyTripleToFerrers_fst_assoc, familyPairToFerrers_snd]
      exact (familyToFerrers_natural hm G f).symm
  · simp only [Category.assoc, familyTripleToFerrers_snd]
    exact (familyToFerrers_natural (Nat.add_pos_left hn m) H f).symm

variable (D : Role → YoungDiagram) (h : GraphDiagramSizes D n m)

/-- The rescaled ambient point is the original point precomposed with
the rescaling of the dual-number parameter. -/
theorem globalGraphTangentFamilyPoint_rescale (c : k) (φ : DiagramTangentFamily k D) :
    Spec.map (CommRingCat.ofHom (dualRescale c).toRingHom) ≫
        globalGraphTangentFamilyPoint k D hn hm h φ =
      globalGraphTangentFamilyPoint k D hn hm h (c • φ) := by
  unfold globalGraphTangentFamilyPoint
  rw [familyTripleToFerrers_baseChange,
    cast_namedTangentAffineFamily_baseChange_rescale (D .left) c (φ .left) h.1,
    cast_namedTangentAffineFamily_baseChange_rescale (D .right) c (φ .right) h.2.1,
    cast_namedTangentAffineFamily_baseChange_rescale (D .output) c (φ .output) h.2.2]
  rfl

/-- Tangents that lift to the actual graph closure are closed under scalar
multiplication. -/
theorem GlobalGraphTangentLifts.smul {φ : DiagramTangentFamily k D} (c : k)
    (hp : GlobalGraphTangentLifts k D hn hm h φ) :
    GlobalGraphTangentLifts k D hn hm h (c • φ) := by
  obtain ⟨p, hp⟩ := hp
  refine ⟨Spec.map (CommRingCat.ofHom (dualRescale c).toRingHom) ≫ p, ?_⟩
  rw [Category.assoc, hp, globalGraphTangentFamilyPoint_rescale]

end Graph

end Replication

end QtSelection.Geometry
