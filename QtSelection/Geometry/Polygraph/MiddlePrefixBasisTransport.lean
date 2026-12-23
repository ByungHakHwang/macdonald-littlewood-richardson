import QtSelection.Algebra.SemilinearBasis
import QtSelection.Geometry.Polygraph.MiddlePrefixKernelCompatibility
import QtSelection.Geometry.Polygraph.MiddlePrefixKernelDegree
import QtSelection.Geometry.Polygraph.MiddlePrefixKernelRelabel
import QtSelection.Geometry.Polygraph.SpecialArrangementCutDegree
import QtSelection.Geometry.Polygraph.SpecialArrangementCutKernel
import QtSelection.Geometry.Polygraph.SpecialArrangementNestedDescent

/-!
# The common special-arrangement basis in the middle prefix

The corrected special basis is transported to the actual middle kernel.
Its representative and cut properties survive each coordinate change.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix prefixArrangementIdeal)

universe u

variable (K : Type u) [Field K] (n l : ℕ) (t : Fin (l + 1))

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin (l + 1)
local notation "V" => VerticalRing K ι
local notation "D" => CoordinateRing K ι (Fin l)
local notation "base" => labelPrefix l t.val
local notation "large" => labelPrefix (n + 1) (n + 1)
local notation "small" => labelPrefix (n + 1) n
local notation "earlier" => labelPrefix (l + 1) t.val
local notation "C" => SpecialArrangementRing K ι (Fin l) large base
local notation "I" => prefixArrangementIdeal K (n + 1) (l + 1)
local notation "I'" => prefixArrangementIdeal K (n + 1) l
local notation "I₀" => arrangementIdeal K ι κ 1 (Singleton.singleton 0 : Finset ι) earlier
local notation "I₁" => arrangementIdeal K ι κ 1 (Singleton.singleton 0 : Finset ι) (insert t earlier)
local notation "Zlarge" => middlePrefixLargerSpecialIdeal K ι κ earlier t
local notation "Zsmall" => middlePrefixSmallerSpecialIdeal K ι κ 0 earlier t
local notation "J" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk I₀) I₁))
local notation "J'" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk Zlarge) Zsmall))
local notation "eV" => verticalRelabelEquiv K (finRotate (n + 1))

variable (h : labelPrefix (n + 1) n ⊆ labelPrefix (n + 1) (n + 1))

local notation "F" => LinearMap.ker (AlgHom.toLinearMap (specialArrangementRestriction K ι (Fin l) h base))
local notation "uCut" => specialArrangementCutKernelEquiv K ι (Fin l) base h
local notation "vRelabel" => middlePrefixSpecialKernelRelabel K n l t

local instance : RingHomInvPair (eV).toRingHom (eV).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv eV
local instance : RingHomInvPair (eV).symm.toRingHom (eV).toRingHom :=
  RingHomInvPair.of_ringEquiv (eV).symm
local instance : RingHomSurjective (eV).toRingHom := ⟨(eV).surjective⟩

/-- The semilinear comparison from the polynomial special kernel to its
presentation in the original middle-prefix coordinates. -/
def middlePrefixRotateSpecialKernel : F ≃ₛₗ[(eV).toRingHom] J' :=
  (uCut).trans vRelabel

local notation "φ" => middlePrefixRotateSpecialKernel K n l t h

theorem middlePrefixRotateSpecialKernel_exists_homogeneousRepresentative
    (degree : ℕ) (x : F) (p : Polynomial D)
    (hp : ∀ k : ℕ, p.coeff k ∈ horizontalDegreeModule K ι (Fin l) degree)
    (hx : Ideal.Quotient.mk (specialArrangementIdeal K ι (Fin l) large base) p = x.val) :
    ∃ a : horizontalDegreeModule K ι κ degree,
      Ideal.Quotient.mk Zlarge a.val = (φ x).val := by
  let b := specialArrangementLift K ι (Fin l) p
  let E := polygraphRelabelEquiv K (Unit ⊕ Fin l) (finRotate (n + 1)) (middlePrefixAddedEquiv t)
  have hb := specialArrangementLift_mem_horizontalDegreeModule K ι (Fin l) degree p hp
  let a : horizontalDegreeModule K ι κ degree :=
    ⟨E b, middlePrefixRelabel_mem_horizontalDegreeModule K n l t degree hb⟩
  have hq := specialArrangementCutEquiv_mk_lift K ι (Fin l) large base p
  rw [hx] at hq
  have hRep :
      (uCut x).val =
        Ideal.Quotient.mk (assignmentFamilyCutIdeal K ι (Unit ⊕ Fin l)
          (specialArrangementFamily ι (Fin l) large base) (Sum.inr (Sum.inl ()))) b :=
    (specialArrangementCutVerticalEquiv K ι (Fin l) large base).symm_apply_eq.mpr hq.symm
  refine ⟨a, ?_⟩
  change Ideal.Quotient.mk Zlarge (E b) = (vRelabel (uCut x)).val
  rw [middlePrefixSpecialKernelRelabel_apply, hRep, middlePrefixSpecialQuotientRelabel_mk]

variable (hPair : ∃ i j : Fin (n + 1), i < j) (ht : t ∉ labelPrefix (l + 1) t.val)
private abbrev middlePrefixActualKernel := J
private abbrev middlePrefixRotatedKernel := J'

set_option quotPrecheck false
set_option hygiene false
local notation "w" => middlePrefixKernelEquiv K ι κ 0 earlier t hPair ht
set_option hygiene true

variable [Module.Projective (VerticalRing K (Fin (n + 1))) (middlePrefixActualKernel K n l t)]
variable [Module.Projective (VerticalRing K (Fin (n + 1))) (middlePrefixRotatedKernel K n l t)]

/-- The polynomial special kernel with a common basis identifies with the
kernel of restriction from the earlier prefix to the next prefix. -/
def middlePrefixTransportSpecialKernel : F ≃ₛₗ[(eV).toRingHom] J :=
  (φ).trans (w).symm

local notation "ψ" => middlePrefixTransportSpecialKernel K n l t h hPair ht

theorem middlePrefixTransportSpecialKernel_exists_homogeneousRepresentative
    (degree : ℕ) (x : F) (p : Polynomial D)
    (hp : ∀ k : ℕ, p.coeff k ∈ horizontalDegreeModule K ι (Fin l) degree)
    (hx : Ideal.Quotient.mk (specialArrangementIdeal K ι (Fin l) large base) p = x.val) :
    ∃ a : horizontalDegreeModule K ι κ degree,
      Ideal.Quotient.mk I₀ a.val = (ψ x).val := by
  obtain ⟨b, hb⟩ :=
    middlePrefixRotateSpecialKernel_exists_homogeneousRepresentative K n l t h degree x p hp hx
  exact middlePrefixKernelEquiv_symm_exists_homogeneousRepresentative
    K ι κ 0 earlier t hPair ht degree (φ x) b hb

/-- The cut on the transported basis vector is tested by extended ground
ideal membership in the reduced quotient of the larger special arrangement. -/
theorem middlePrefixTransportSpecialKernel_mem_prefix (m r k : ℕ) (hr : 0 < r) (hrn : r ≤ n + 1)
    (x : F) :
    let L := I' (if t.val < k then m else m - 1) (r - 1) (deletedPrefixLength t k)
    IsReduced (C ⧸ L.map (algebraMap D C)) →
    ((ψ x).val ∈ (I m r k ⊔ I₀).radical.map (Ideal.Quotient.mk I₀) ↔
      x.val ∈ L.map (algebraMap D C)) := by
  intro L hReduced
  let : IsReduced (C ⧸ L.map (algebraMap D C)) := hReduced
  have hAct := middlePrefixKernelEquiv_mem_prefix K n l t hPair m r k hr hrn (ψ x)
  change _ ↔ (w (ψ x)).val ∈ _ at hAct
  have hw : w (ψ x) = φ x := (w).apply_symm_apply _
  rw [hw] at hAct
  refine hAct.trans ((middlePrefixSpecialKernelRelabel_mem_ground K n l t L (uCut x)).trans
    ((specialArrangementCutKernelEquiv_mem_radicalSup_groundIdeal_iff K ι (Fin l) base h L x).trans ?_))
  constructor
  · rintro ⟨d, hd⟩
    refine Ideal.Quotient.eq_zero_iff_mem.mp (IsNilpotent.eq_zero ⟨d, ?_⟩)
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hd
  · intro hx
    exact ⟨1, by simpa using hx⟩

end QtSelection.Geometry.Polygraph
