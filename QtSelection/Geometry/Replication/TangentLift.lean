import QtSelection.Algebra.DualPolynomial
import QtSelection.Geometry.IdealTangent
import QtSelection.Geometry.Replication.TangentGrade

/-!
# Pullback of first-order diagram ideals

Extending a first-order ideal along the horizontal power map gives the
first-order ideal corresponding to the residue-zero tangent summand.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialTangent TrivSqZeroExt

variable (k : Type*) [CommRing k] (μ : YoungDiagram) {N : ℕ} (hN : 0 < N)

local notation "A" => Plane k
local notation "I" => diagramIdeal k μ
local notation "Iₙ" => diagramIdeal k (stretch N μ)
local notation "Q" => A ⧸ I
local notation "Qₙ" => A ⧸ Iₙ
local notation "T" => I →ₗ[A] Q

private def horizontalIdealLinear : I →ₛₗ[(horizontalMap k N).toRingHom] Iₙ where
  toFun p := ⟨horizontalMap k N p, horizontalMap_mem_diagramIdeal k N μ p.property⟩
  map_add' p q := Subtype.ext (map_add (horizontalMap k N) (p : A) (q : A))
  map_smul' a p := Subtype.ext (map_mul (horizontalMap k N) a (p : A))

private def horizontalQuotientLinear : Q →ₛₗ[(horizontalMap k N).toRingHom] Qₙ where
  toFun := horizontalQuotientMap k N μ
  map_add' := map_add (horizontalQuotientMap k N μ)
  map_smul' := horizontalQuotientMap_smul k μ

private theorem horizontalIdealLinear_row (i : GeneratorRow μ) :
    horizontalIdealLinear k μ (N := N) (rowGenerator k μ i) =
      rowGenerator k (stretch N μ) (stretchGeneratorRow μ hN i) :=
  Subtype.ext (horizontalMap_rowGenerator k μ hN i)

/-- Evaluating the residue-zero tangent map on a pulled-back element
is pullback of the original quotient value. -/
theorem tangentPullback_horizontalMap [IsDomain k] (φ : T) (p : I) :
    tangentPullback k μ hN φ
      ⟨horizontalMap k N p, horizontalMap_mem_diagramIdeal k N μ p.property⟩ =
      horizontalQuotientMap k N μ (φ p) := by
  change tangentPullback k μ hN φ (horizontalIdealLinear k μ p) =
    horizontalQuotientLinear k μ (φ p)
  obtain ⟨f, rfl⟩ := idealRowCombination_surjective k μ p
  simp only [idealRowCombination, Fintype.linearCombination_apply, map_sum, map_smulₛₗ,
    horizontalIdealLinear_row k μ hN, tangentPullback_rowGenerator]
  rfl

/-- The horizontal power map on the two components of the dual numbers. -/
def horizontalDualMap (N : ℕ) : DualNumber A →+* DualNumber A :=
  DualPolynomial.mapDualRingHom (horizontalMap k N).toRingHom

private theorem horizontalDualMap_map_fst (φ : T) :
    ((idealOfHom I φ).map (horizontalDualMap k N)).map (fstHom A A A).toRingHom = Iₙ := by
  rw [Ideal.map_map, show (fstHom A A A).toRingHom.comp (horizontalDualMap k N) =
      (horizontalMap k N).toRingHom.comp (fstHom A A A).toRingHom from rfl,
    ← Ideal.map_map, (IsTangentLift.idealOfHom I φ).map_fst_eq, horizontalMap_diagramIdeal]

private theorem inr_mem_horizontalDualMap (φ : T) (c : A) (hc : c ∈ Iₙ) :
    (inr c : DualNumber A) ∈ (idealOfHom I φ).map (horizontalDualMap k N) := by
  let J := (idealOfHom I φ).map (horizontalDualMap k N)
  let M : Ideal A :=
    { carrier := {b | (inr b : DualNumber A) ∈ J}
      zero_mem' := by
        change (inr (0 : A) : DualNumber A) ∈ J
        rw [inr_zero]
        exact J.zero_mem
      add_mem' := by
        intro b b' hb hb'
        change (inr (b + b') : DualNumber A) ∈ J
        rw [inr_add]
        exact J.add_mem hb hb'
      smul_mem' := by
        intro a b hb
        change (inr (a • b) : DualNumber A) ∈ J
        rw [← inl_mul_inr]
        exact J.mul_mem_left _ hb }
  change c ∈ M
  apply (show Iₙ ≤ M from ?_) hc
  rw [← horizontalMap_diagramIdeal, Ideal.map_le_iff_le_comap]
  intro b hb
  change (inr (horizontalMap k N b) : DualNumber A) ∈ J
  exact Ideal.mem_map_of_mem (horizontalDualMap k N)
    ((IsTangentLift.idealOfHom I φ).inr_mem_iff b |>.mpr hb)

/-- The first-order ideal obtained by horizontal pullback has tangent map
in residue zero. This is equality of the embedded deformation ideals. -/
theorem horizontalDualMap_idealOfHom [IsDomain k] (φ : T) :
    (idealOfHom I φ).map (horizontalDualMap k N) = idealOfHom Iₙ (tangentPullback k μ hN φ) := by
  let J := (idealOfHom I φ).map (horizontalDualMap k N)
  let J' := idealOfHom Iₙ (tangentPullback k μ hN φ)
  have hLe : J ≤ J' := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    obtain ⟨hpFst, hpSnd⟩ := (mem_idealOfHom_iff φ p).mp hp
    apply (mem_idealOfHom_iff (tangentPullback k μ hN φ) (horizontalDualMap k N p)).mpr
    refine ⟨horizontalMap_mem_diagramIdeal k N μ hpFst, ?_⟩
    change Ideal.Quotient.mk Iₙ (horizontalMap k N p.snd) =
      -tangentPullback k μ hN φ ⟨horizontalMap k N p.fst, _⟩
    rw [tangentPullback_horizontalMap k μ hN φ ⟨p.fst, hpFst⟩,
      ← horizontalQuotientMap_mk, hpSnd, map_neg]
  refine le_antisymm hLe ?_
  intro p hp
  let hLift := IsTangentLift.idealOfHom Iₙ (tangentPullback k μ hN φ)
  have hpFst : p.fst ∈ Iₙ := ((mem_idealOfHom_iff (tangentPullback k μ hN φ) p).mp hp).1
  rw [← horizontalDualMap_map_fst k μ (N := N) φ,
    Ideal.mem_map_iff_of_surjective _ fst_surjective] at hpFst
  obtain ⟨p', hp', hFst⟩ := hpFst
  have hEq : p - p' = (inr (p.snd - p'.snd) : DualNumber A) :=
    TrivSqZeroExt.ext (sub_eq_zero.mpr hFst.symm) rfl
  have hDiff : p.snd - p'.snd ∈ Iₙ :=
    (hLift.inr_mem_iff _).mp (hEq ▸ J'.sub_mem hp (hLe hp'))
  have hMem := inr_mem_horizontalDualMap k μ (N := N) φ _ hDiff
  rw [← hEq] at hMem
  simpa only [sub_add_cancel] using J.add_mem hMem hp'

end QtSelection.Geometry.Replication
