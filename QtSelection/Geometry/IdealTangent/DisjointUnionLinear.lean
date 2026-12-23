import QtSelection.Geometry.IdealTangent.DisjointUnion

/-!
# The differential of disjoint union on embedded affine families

The ideal Hom for the union is obtained by restricting both component maps
and identifying the quotient algebra of the union with their product.
-/

noncomputable section

namespace QtSelection.Geometry

open TrivSqZeroExt

section Ideal

variable {A : Type*} [CommRing A] {I J : Ideal A}

/-- The restriction map from component ideal tangents to the ideal tangent of
the union, using the Chinese remainder identification of the target. -/
def disjointUnionIdealTangent (h : IsCoprime I J) :
    ((I →ₗ[A] A ⧸ I) × (J →ₗ[A] A ⧸ J)) →ₗ[A] ((I ⊓ J : Ideal A) →ₗ[A] A ⧸ (I ⊓ J)) where
  toFun p := (disjointUnionAlgEquiv (R := A) I J h).symm.toLinearMap.comp
    ((p.1.comp (Submodule.inclusion inf_le_left)).prod
      (p.2.comp (Submodule.inclusion inf_le_right)))
  map_add' p q := by
    apply LinearMap.ext
    intro t
    change (disjointUnionAlgEquiv (R := A) I J h).symm
      ((p.1 ⟨t, t.prop.1⟩, p.2 ⟨t, t.prop.2⟩) + (q.1 ⟨t, t.prop.1⟩, q.2 ⟨t, t.prop.2⟩)) = _
    exact map_add _ _ _
  map_smul' c p := by
    apply LinearMap.ext
    intro t
    change (disjointUnionAlgEquiv (R := A) I J h).symm.toLinearMap
      (c • (p.1 ⟨t, t.prop.1⟩, p.2 ⟨t, t.prop.2⟩)) = _
    exact map_smul _ _ _

@[simp] theorem disjointUnionAlgEquiv_idealTangent (h : IsCoprime I J)
    (p : (I →ₗ[A] A ⧸ I) × (J →ₗ[A] A ⧸ J)) (t : (I ⊓ J : Ideal A)) :
    disjointUnionAlgEquiv (R := A) I J h (disjointUnionIdealTangent h p t) =
      (p.1 ⟨t, t.prop.1⟩, p.2 ⟨t, t.prop.2⟩) :=
  (disjointUnionAlgEquiv (R := A) I J h).apply_symm_apply _

/-- Combining the two ideal Hom maps gives the intersection of their dual
number ideals. -/
theorem idealOfHom_disjointUnionIdealTangent (h : IsCoprime I J)
    (p : (I →ₗ[A] A ⧸ I) × (J →ₗ[A] A ⧸ J)) :
    idealOfHom (I ⊓ J) (disjointUnionIdealTangent h p) =
      idealOfHom I p.1 ⊓ idealOfHom J p.2 := by
  ext v
  rw [Ideal.mem_inf, mem_idealOfHom_iff, mem_idealOfHom_iff, mem_idealOfHom_iff]
  let e := disjointUnionAlgEquiv (R := A) I J h
  have he (hv : v.fst ∈ I ⊓ J) :
      Ideal.Quotient.mk (I ⊓ J) v.snd = -disjointUnionIdealTangent h p ⟨v.fst, hv⟩ ↔
        Ideal.Quotient.mk I v.snd = -p.1 ⟨v.fst, hv.1⟩ ∧
          Ideal.Quotient.mk J v.snd = -p.2 ⟨v.fst, hv.2⟩ := by
    calc
      _ ↔ e (Ideal.Quotient.mk (I ⊓ J) v.snd) =
          e (-disjointUnionIdealTangent h p ⟨v.fst, hv⟩) := e.injective.eq_iff.symm
      _ ↔ _ := by
        rw [map_neg e]
        change disjointUnionAlgEquiv (R := A) I J h (Ideal.Quotient.mk (I ⊓ J) v.snd) =
          -disjointUnionAlgEquiv (R := A) I J h (disjointUnionIdealTangent h p ⟨v.fst, hv⟩) ↔ _
        rw [disjointUnionAlgEquiv_mk, disjointUnionAlgEquiv_idealTangent]
        exact Prod.ext_iff
  constructor
  · rintro ⟨hv, hc⟩
    obtain ⟨hI, hJ⟩ := (he hv).mp hc
    exact ⟨⟨hv.1, hI⟩, ⟨hv.2, hJ⟩⟩
  · rintro ⟨⟨hvI, hcI⟩, ⟨hvJ, hcJ⟩⟩
    exact ⟨⟨hvI, hvJ⟩, (he ⟨hvI, hvJ⟩).mpr ⟨hcI, hcJ⟩⟩

end Ideal

namespace AffineFamily

open DualPolynomial

variable {σ K : Type*} [Field K] {n m : ℕ}
variable {F : AffineFamily σ K n} {G : AffineFamily σ K m}

local notation "A" => MvPolynomial σ K
local notation "split" => polynomialDualAlgEquiv (σ := σ) (R := K)

/-- Taking the actual disjoint union of deformations induces the restriction
formula on their ideal Hom maps. -/
theorem tangentEquiv_disjointUnion (h : IsCoprime F.ideal G.ideal)
    (H : F.TangentFibre) (L : G.TangentFibre) :
    (F.disjointUnion G h).tangentEquiv (disjointUnionTangentFibre h H L) =
      disjointUnionIdealTangent h (F.tangentEquiv H, G.tangentEquiv L) := by
  apply (tangentLiftEquiv (F.ideal ⊓ G.ideal)).symm.injective
  apply Subtype.ext
  change idealOfHom (F.disjointUnion G h).ideal
      ((F.disjointUnion G h).tangentEquiv (disjointUnionTangentFibre h H L)) = _
  rw [idealOfHom_tangentEquiv]
  change (H.val.ideal ⊓ L.val.ideal).map (split).toRingHom =
    idealOfHom (F.ideal ⊓ G.ideal) (disjointUnionIdealTangent h (F.tangentEquiv H, G.tangentEquiv L))
  rw [map_inf_of_isCoprime _ (tangentFibre_coprime h H L),
    idealOfHom_disjointUnionIdealTangent, idealOfHom_tangentEquiv, idealOfHom_tangentEquiv]

/-- The differential of taking the disjoint union is a linear equivalence
with the product of the two input ideal Hom spaces. -/
def disjointUnionIdealTangentEquiv (h : IsCoprime F.ideal G.ideal) :
    ((F.ideal →ₗ[A] A ⧸ F.ideal) × (G.ideal →ₗ[A] A ⧸ G.ideal)) ≃ₗ[A]
      ((F.disjointUnion G h).ideal →ₗ[A] A ⧸ (F.disjointUnion G h).ideal) := by
  refine LinearEquiv.ofBijective (disjointUnionIdealTangent h) ?_
  let e := ((F.tangentEquiv.symm.prodCongr G.tangentEquiv.symm).trans
    (disjointUnionTangentFibreEquiv h)).trans (F.disjointUnion G h).tangentEquiv
  have he (p : (F.ideal →ₗ[A] A ⧸ F.ideal) × (G.ideal →ₗ[A] A ⧸ G.ideal)) :
      e p = disjointUnionIdealTangent h p := by
    change (F.disjointUnion G h).tangentEquiv
      (disjointUnionTangentFibre h (F.tangentEquiv.symm p.1) (G.tangentEquiv.symm p.2)) = _
    rw [tangentEquiv_disjointUnion, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (funext he : (e : _ → _) = _) ▸ e.bijective

@[simp] theorem disjointUnionIdealTangentEquiv_apply (h : IsCoprime F.ideal G.ideal)
    (p : (F.ideal →ₗ[A] A ⧸ F.ideal) × (G.ideal →ₗ[A] A ⧸ G.ideal)) :
    disjointUnionIdealTangentEquiv h p = disjointUnionIdealTangent h p := rfl

end AffineFamily

end QtSelection.Geometry
