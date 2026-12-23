import QtSelection.Geometry.Replication.NamedFamilyTangent
import QtSelection.Geometry.MonomialTangent.Commutator
import QtSelection.Geometry.IdealTangent.AffineFamily
import QtSelection.Geometry.IdealTangent.MixedDerivation


/-!
# Derivation commutators in the named plane coordinates

The two plane variables can be named using the row coordinates or the
Ferrers chart coordinates. This transports the vector field and the
commutator on tangent families between those conventions.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialTangent RowPolynomials TrivSqZeroExt DualPolynomial
open QuadraticChart (PlaneVar)

universe u

variable (K : Type u) [Field K]

local notation "A" => MvPolynomial (Fin 2) K
local notation "B" => MvPolynomial PlaneVar K
local notation "e" => namedPlaneEquiv K
local notation "eε" => namedPlaneEquiv (DualNumber K)

/-- Transport a plane derivation along the equivalence of variable names. -/
def namedPlaneDerivation (D : Derivation K A A) : Derivation K B B :=
  Derivation.mk' ((e).toLinearMap.comp (D.toLinearMap.comp (e).symm.toLinearMap)) (by
    intro a b
    change e (D ((e).symm (a * b))) = a • e (D ((e).symm b)) + b • e (D ((e).symm a))
    simp only [map_mul, D.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply])

@[simp] theorem namedPlaneDerivation_apply (D : Derivation K A A) (b : A) :
    namedPlaneDerivation K D (e b) = e (D b) := by
  change e (D ((e).symm (e b))) = _
  rw [AlgEquiv.symm_apply_apply]

private theorem splitDualCoefficients_namedPlane :
    (splitDualCoefficients : MvPolynomial PlaneVar (DualNumber K) →+* DualNumber B).comp (eε).toRingHom =
      (mapDualRingHom (e).toRingHom).comp
        (splitDualCoefficients : MvPolynomial (Fin 2) (DualNumber K) →+* DualNumber A) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change splitDualCoefficients (eε (MvPolynomial.C c)) =
      mapDualRingHom (e).toRingHom (splitDualCoefficients (MvPolynomial.C c))
    rw [show eε (MvPolynomial.C c) = MvPolynomial.C c from (eε).commutes c]
    rw [splitDualCoefficients_C, splitDualCoefficients_C]
    apply TrivSqZeroExt.ext
    · exact ((e).commutes c.fst).symm
    · exact ((e).commutes c.snd).symm
  · intro i
    fin_cases i <;> simp [RingHom.comp_apply, splitDualCoefficients_X, mapDualRingHom_apply] <;> rfl

variable (μ : YoungDiagram)

local notation "I" => diagramIdeal K μ
local notation "F" => namedDiagramAffineFamily K μ
local notation "J" => AffineFamily.ideal (namedDiagramAffineFamily K μ)
local notation "T" => I →ₗ[A] A ⧸ I

/-- A stable monomial diagram ideal remains stable in the named coordinates. -/
theorem namedPlaneDerivation_stable (D : Derivation K A A)
    (hD : ∀ ⦃a⦄, a ∈ I → D a ∈ I) :
    ∀ ⦃b⦄, b ∈ J → namedPlaneDerivation K D b ∈ J := by
  intro b hb
  rw [namedDiagramAffineFamily_ideal] at hb ⊢
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_of_equiv e b).mp hb
  rw [namedPlaneDerivation_apply]
  exact Ideal.mem_map_of_mem (e).toRingHom (hD ha)

/-- The named tangent family as an element of the fixed-special-fibre typ(e). -/
def namedTangentFibre (φ : T) : (F).TangentFibre :=
  ⟨namedTangentAffineFamily K μ φ, namedTangentAffineFamily_specialFiber K μ φ⟩

private theorem namedTangentFibre_quotient_mk (φ : T)
    (b : I) (c : A) (hc : Ideal.Quotient.mk I c = -φ b) :
    Ideal.Quotient.mk J (e c) =
      -((F).tangentEquiv (namedTangentFibre K μ φ))
        ⟨e b, Ideal.mem_map_of_mem (e).toRingHom b.prop⟩ := by
  let w : DualNumber A := ⟨b, c⟩
  have hw : w ∈ idealOfHom I φ := (mem_idealOfHom_iff φ w).mpr ⟨b.prop, hc⟩
  have hm : mapDualRingHom (e).toRingHom w ∈
      (idealOfHom I φ).map (mapDualRingHom (e).toRingHom) := Ideal.mem_map_of_mem _ hw
  have hmap : (idealOfHom I φ).map (mapDualRingHom (e).toRingHom) =
      (namedTangentAffineFamily K μ φ).ideal.map
        (splitDualCoefficients : MvPolynomial PlaneVar (DualNumber K) →+* DualNumber B) := by
    rw [← tangentAffineFamily_splitIdeal K μ φ, namedTangentAffineFamily_ideal,
      Ideal.map_map, Ideal.map_map, splitDualCoefficients_namedPlane]
  rw [hmap] at hm
  change mapDualRingHom (e).toRingHom w ∈
    (namedTangentFibre K μ φ).val.ideal.map (polynomialDualAlgEquiv (σ := PlaneVar) (R := K)).toRingHom at hm
  rw [← (F).idealOfHom_tangentEquiv (namedTangentFibre K μ φ)] at hm
  exact ((mem_idealOfHom_iff _ _).mp hm).2

/-- Taking a derivation commutator commutes with renaming plane variables. -/
theorem namedTangentFibre_commutator (D : Derivation K A A)
    (hD : ∀ ⦃a⦄, a ∈ I → D a ∈ I) (φ : T) :
    (F).tangentEquiv (namedTangentFibre K μ (derivationCommutator D I hD φ)) =
      derivationCommutator (namedPlaneDerivation K D) J
        (namedPlaneDerivation_stable K μ D hD) ((F).tangentEquiv (namedTangentFibre K μ φ)) := by
  ext y
  have hy : (y : B) ∈ (I).map (e).toRingHom := y.prop
  obtain ⟨b, hb, hby⟩ := (Ideal.mem_map_of_equiv e (y : B)).mp hy
  let bI : I := ⟨b, hb⟩
  have hy' : y = ⟨e b, Ideal.mem_map_of_mem (e).toRingHom hb⟩ := Subtype.ext hby.symm
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (-φ bI)
  obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (-(φ (⟨D b, hD hb⟩ : I)))
  have h1 := namedTangentFibre_quotient_mk K μ φ bI c hc
  have h2 := namedTangentFibre_quotient_mk K μ φ ⟨D b, hD hb⟩ c' hc'
  have h3 := namedTangentFibre_quotient_mk K μ (derivationCommutator D I hD φ) bI (D c - c')
    (mixedDerivationWitness_quotientCoefficient D I hD φ bI c c' hc hc')
  rw [hy', derivationCommutator_apply]
  apply neg_injective
  rw [← h3, neg_sub, map_sub, map_sub]
  have h1' : ((F).tangentEquiv (namedTangentFibre K μ φ)) ⟨e b, Ideal.mem_map_of_mem (e).toRingHom hb⟩ =
      -Ideal.Quotient.mk J (e c) := by rw [h1, neg_neg]
  have hDb : namedPlaneDerivation K D (e b) ∈ J :=
    namedPlaneDerivation_stable K μ D hD (Ideal.mem_map_of_mem (e).toRingHom hb)
  have hDVal : (⟨namedPlaneDerivation K D (e b), hDb⟩ : J) =
      ⟨e (D b), Ideal.mem_map_of_mem (e).toRingHom (hD hb)⟩ := by
    apply Subtype.ext
    exact namedPlaneDerivation_apply K D b
  rw [hDVal, h1', map_neg, quotientDerivation_mk, namedPlaneDerivation_apply, h2, sub_neg_eq_add]
  abel

end QtSelection.Geometry.Replication
