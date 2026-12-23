import QtSelection.Geometry.Polygraph.MiddlePrefixBasisInputs
import QtSelection.Geometry.Polygraph.MiddlePrefixBasisTransport
import QtSelection.Geometry.Polygraph.MiddlePrefixHomogeneousLift
import QtSelection.Geometry.Polygraph.MiddlePrefixZeroCompatibility

/-!
# Common bases and vertical freeness of polygraphs

The special kernel basis supplies the homogeneous middle lift required by
the double induction on original and added labels.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix prefixArrangementIdeal)

universe u

section Middle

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
local notation "Key" => Fin (n + 2) × Fin (n + 2) × Fin (l + 2)

local instance : RingHomInvPair (eV).toRingHom (eV).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv eV
local instance : RingHomInvPair (eV).symm.toRingHom (eV).toRingHom :=
  RingHomInvPair.of_ringEquiv (eV).symm
local instance : RingHomSurjective (eV).toRingHom := ⟨(eV).surjective⟩

private theorem smallPrefix_subset_largePrefix :
    labelPrefix (n + 1) n ⊆ labelPrefix (n + 1) (n + 1) := by
  intro i _
  exact (mem_labelPrefix _ _).mpr i.isLt

private theorem hasHomogeneousMiddlePrefixKernelBasis_of_rawIdealMaps {α : Type u}
    (B : Module.Basis α V J) (degree : α → ℕ)
    (hDegree : ∀ i, ∃ a : horizontalDegreeModule K ι κ (degree i),
      Ideal.Quotient.mk I₀ a.val = (B i).val)
    (hB : ∀ key : Key, ∃ s : Set α,
      ((Ideal.map (Ideal.Quotient.mk I₀)
          (I key.1.val key.2.1.val key.2.2.val ⊔ I₀).radical).restrictScalars V).comap (J).subtype =
        Submodule.span V (B '' s)) :
    HasHomogeneousMiddlePrefixKernelBasis K n l t := by
  revert B
  rw [middlePrefix_laterArrangement_eq_prefix K n l t, middlePrefix_earlierArrangement_eq_prefix K n l t]
  intro B hDegree hB
  exact hasHomogeneousMiddlePrefixKernelBasis_of_idealMaps K n l t B degree hDegree hB

/-- The common basis of the smaller ground polygraph constructs the native
common middle-kernel basis at each step of the prefix induction. -/
theorem hasHomogeneousMiddlePrefixKernelBasis_of_commonGroundBasis
    (hn : 0 < n) (hGround : HasHomogeneousPrefixBasis K n l)
    (hLater : HasHomogeneousPrefixQuotientBasis K n (l + 1) (I 1 1 (t.val + 1))) :
    HasHomogeneousMiddlePrefixKernelBasis K n l t := by
  classical
  obtain ⟨β, ground, degree, hDegree, hGround⟩ :=
    exists_homogeneousGroundBasis_of_prefixBasis K n l hGround
  let h := smallPrefix_subset_largePrefix n
  let hLarge := hasSpecialArrangementGroundBasis_of_prefixSelections K n l ground hGround (n + 1) t.val
  let hSmall := hasSpecialArrangementGroundBasis_of_prefixSelections K n l ground hGround n t.val
  let α : Type u := {j : Σ i : β, Fin (specialArrangementBasisCutoff K ι (Fin l) ground large base i) //
    j ∉ Set.range (cutoffIndexEmbedding (specialArrangementBasisCutoff_monotone K ι (Fin l) ground base h))}
  let F := (specialArrangementRestriction K ι (Fin l) h base).toLinearMap.ker
  let b : Module.Basis α V F :=
    specialArrangementKernelBasisOfCommonBasis K ι (Fin l) ground h base hLarge hSmall
  let : Module.Projective V J :=
    (middlePrefix_basisInputs_of_commonGroundBasis K n l t hn ground hGround hLater).2
  let eSpecial := middlePrefixRotateSpecialKernel K n l t h
  let bSpecial := QtSelection.Algebra.transportBasis eV eSpecial b
  let : Module.Free V J' := Module.Free.of_basis bSpecial
  let : Module.Projective V J' := inferInstance
  let hPair := middlePrefix_exists_originalPair hn
  let ht := middlePrefix_not_mem_earlier t
  let e := middlePrefixTransportSpecialKernel K n l t h hPair ht
  let B := QtSelection.Algebra.transportBasis eV e b
  refine hasHomogeneousMiddlePrefixKernelBasis_of_rawIdealMaps K n l t B
    (fun i ↦ degree i.val.1) ?_ ?_
  · intro i
    obtain ⟨p, hp, hi⟩ := specialArrangementKernelBasisOfCommonBasis_exists_homogeneousCoefficients
      K ι (Fin l) ground h base hLarge hSmall degree hDegree i
    have hBi : B i = e (b i) := QtSelection.Algebra.transportBasis_apply eV e b i
    rw [hBi]
    exact middlePrefixTransportSpecialKernel_exists_homogeneousRepresentative K n l t h hPair ht
      (degree i.val.1) (b i) p hp hi
  · rintro ⟨m, r, k⟩
    change ∃ s : Set α, (((I m.val r.val k.val ⊔ I₀).radical.map
      (Ideal.Quotient.mk I₀)).restrictScalars V).comap (J).subtype = Submodule.span V (B '' s)
    by_cases hr : r.val = 0
    · rw [hr]
      exact middlePrefix_basis_span_zeroOriginalPrefix K n l t B m.val k.val
    let m' := if t.val < k.val then m.val else m.val - 1
    let r' := r.val - 1
    let k' := deletedPrefixLength t k.val
    obtain ⟨s, hs⟩ := hGround m' r' k'
    let L := (I' m' r' k').map (algebraMap D C)
    let s' : Set α := {j | j.val.1 ∈ s}
    have hReduced : IsReduced (C ⧸ L) :=
      specialArrangementPreimage_isReduced_of_commonBasis K ι (Fin l) ground large base hLarge
        m' (labelPrefix (n + 1) r') (labelPrefix l k') s hs
    have hSpan : ((L.restrictScalars V).comap F.subtype) = Submodule.span V (b '' s') := by
      apply Submodule.map_injective_of_injective F.injective_subtype
      rw [Submodule.map_comap_eq, Submodule.range_subtype, Submodule.map_span, Set.image_image]
      symm
      rw [inf_comm]
      exact specialArrangementKernelBasisOfCommonBasis_span_extendedArrangement
        K ι (Fin l) ground h base hLarge hSmall m' (labelPrefix (n + 1) r') (labelPrefix l k') s hs
    let G := ((I m.val r.val k.val ⊔ I₀).radical.map (Ideal.Quotient.mk I₀)).restrictScalars V
    have hG : ((L.restrictScalars V).comap F.subtype).map e.toLinearMap = G.comap (J).subtype := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx := middlePrefixTransportSpecialKernel_mem_prefix K n l t h hPair ht
        m.val r.val k.val (Nat.pos_of_ne_zero hr) (Nat.le_of_lt_succ r.isLt) x hReduced
      constructor
      · rintro ⟨z, hz, he⟩
        have he' : z = x := e.injective he
        subst z
        exact hx.mpr hz
      · intro hy
        exact ⟨x, hx.mp hy, rfl⟩
    refine ⟨s', ?_⟩
    change G.comap (J).subtype = _
    rw [← hG, hSpan]
    exact QtSelection.Algebra.map_span_eq_span_transportBasis eV e b s'

end Middle

/-- Haiman's homogeneous common basis theorem for all finite ordinal
polygraphs and all arrangement ideals indexed by prefixes. -/
theorem hasHomogeneousPrefixBasis (K : Type u) [Field K] (n l : ℕ) :
    HasHomogeneousPrefixBasis K n l :=
  hasHomogeneousPrefixBasis_of_middleKernelBases K
    (hasHomogeneousMiddlePrefixKernelBasis_of_commonGroundBasis K) n l

/-- The finite ordinal polygraph is free over the original vertical coordinates. -/
theorem polygraph_free_vertical (K : Type u) [Field K] (n l : ℕ) :
    Module.Free (VerticalRing K (Fin (n + 1))) (CoordinateRing K (Fin (n + 1)) (Fin l)) := by
  obtain ⟨_, B, _, _, _⟩ := hasHomogeneousPrefixBasis K n l
  exact Module.Free.of_basis B

end QtSelection.Geometry.Polygraph
