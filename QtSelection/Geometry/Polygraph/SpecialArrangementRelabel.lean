import QtSelection.Geometry.Polygraph.FamilyCutRelabel
import QtSelection.Geometry.Polygraph.SpecialArrangement

/-!
# Relabelling a special arrangement and its bounded relations
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] {ι κ ι' κ' : Type*} [DecidableEq ι] [DecidableEq ι']
variable (e : ι ≃ ι') (d : κ ≃ κ')

local notation "A" => CoordinateRing K ι κ
local notation "A'" => CoordinateRing K ι' κ'
local notation "E" => polygraphRelabelEquiv K κ e d
local notation "O" => originalOrderedRelabelEquiv K e

private theorem specialArrangementEval_map_polygraphRelabel (f : κ → ι) (j : ι) (p : Polynomial A) :
    specialArrangementEval K ι' κ' (e ∘ f ∘ d.symm) (e j) (p.map (E).toRingHom) =
      O (specialArrangementEval K ι κ f j p) := by
  change (p.map (E).toRingHom).eval₂ (((eraseHorizontal K ι' {e j}).comp
    (restrict K ι' κ' (e ∘ f ∘ d.symm))).toRingHom) (X (e j, true)) =
      (O).toRingHom (p.eval₂ (((eraseHorizontal K ι {j}).comp (restrict K ι κ f)).toRingHom)
        (X (j, true)))
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂ _ _ (O).toRingHom]
  congr 1
  · apply RingHom.ext
    intro a
    change eraseHorizontal K ι' {e j} (restrict K ι' κ' (e ∘ f ∘ d.symm) (E a)) =
      O (eraseHorizontal K ι {j} (restrict K ι κ f a))
    rw [restrict_polygraphRelabelEquiv]
    change eraseHorizontal K ι' {e j} ((O).toAlgHom (restrict K ι κ f a)) =
      (O).toAlgHom (eraseHorizontal K ι {j} (restrict K ι κ f a))
    have he := DFunLike.congr_fun (eraseHorizontal_originalOrderedRelabel K e ({j} : Finset ι))
      (restrict K ι κ f a)
    simpa only [Finset.map_singleton, Equiv.toEmbedding_apply, AlgHom.comp_apply] using he
  · exact (originalOrderedRelabelEquiv_X K e j true).symm

private theorem specialArrangement_mem_of_map_polygraphRelabel
    (original : Finset ι) (added : Finset κ) (p : Polynomial A)
    (hp : p.map (E).toRingHom ∈ specialArrangementIdeal K ι' κ'
      (original.map e.toEmbedding) (added.map d.toEmbedding)) :
    p ∈ specialArrangementIdeal K ι κ original added := by
  classical
  apply (mem_specialArrangementIdeal_iff K ι κ original added p).mpr
  intro s
  let f' := e ∘ s.val.1 ∘ d.symm
  have hNotMem : e s.val.2 ∉ (added.map d.toEmbedding).image f' := by
    intro hm
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
    simp only [f', Equiv.toEmbedding_apply, Function.comp_apply, Equiv.symm_apply_apply] at he
    exact s.property.2 (Finset.mem_image.mpr ⟨j₀, hj₀, e.injective he⟩)
  let s' : SpecialArrangementSection ι' κ' (original.map e.toEmbedding) (added.map d.toEmbedding) :=
    ⟨(f', e s.val.2), Finset.mem_map.mpr ⟨_, s.property.1, rfl⟩, hNotMem⟩
  apply (O).injective
  rw [map_zero, ← specialArrangementEval_map_polygraphRelabel K e d s.val.1 s.val.2 p]
  exact (mem_specialArrangementIdeal_iff K ι' κ' _ _ _).mp hp s'

/-- A bounded relation pulls back across a relabelling of the polygraph. -/
theorem mem_specialArrangement_partialEliminationIdeal_of_polygraphRelabel
    (original : Finset ι) (added : Finset κ) (m : ℕ) {a : A}
    (ha : E a ∈ partialEliminationIdeal (specialArrangementIdeal K ι' κ'
      (original.map e.toEmbedding) (added.map d.toEmbedding)) m) :
    a ∈ partialEliminationIdeal (specialArrangementIdeal K ι κ original added) m := by
  cases m with
  | zero =>
    rw [partialEliminationIdeal_zero, Ideal.mem_bot] at ha ⊢
    exact (E).injective (ha.trans (map_zero E).symm)
  | succ n =>
    obtain ⟨p', hp', hd, hc⟩ := mem_partialEliminationIdeal_succ.mp ha
    let p := p'.map (E).symm.toRingHom
    have hComp : (E).toRingHom.comp (E).symm.toRingHom = RingHom.id A' :=
      RingHom.ext fun a' ↦ (E).apply_symm_apply a'
    have he : p.map (E).toRingHom = p' := by
      change (p'.map (E).symm.toRingHom).map (E).toRingHom = p'
      rw [Polynomial.map_map, hComp, Polynomial.map_id]
    refine mem_partialEliminationIdeal_succ.mpr ⟨p, ?_, Polynomial.natDegree_map_le.trans hd, ?_⟩
    · apply specialArrangement_mem_of_map_polygraphRelabel K e d original added p
      rwa [he]
    · apply (E).injective
      change (E).toRingHom (p.coeff n) = _
      rw [← Polynomial.coeff_map, he, hc]

end QtSelection.Geometry.Polygraph
