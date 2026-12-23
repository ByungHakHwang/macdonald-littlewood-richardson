import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalRestriction
import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceTopology

/-!
# Closedness of supported pencil incidence

The support, tail, and normalized pencil restrictions are simultaneous
linear equations with continuous coefficients. Their incidence is
closed by upper semicontinuity of the dimension of a moving kernel
inside a Grassmannian plane.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vec (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

private abbrev OutsideSupport (S : Finset (Fin n)) := {i : Fin n // i ∉ S}
private abbrev BeforeCut (S : Finset (Fin n)) (i : ℕ) := {k : Fin S.card // k.val < i}

private def supportedPencilKernelMap (S : Finset (Fin n)) (i l : ℕ) (u : ℂ) :
    Vec n →ₗ[ℂ] (OutsideSupport S → ℂ) × ((BeforeCut S i → ℂ) × ℂ) :=
  (LinearMap.pi fun k : OutsideSupport S ↦ LinearMap.proj k.val).prod
    ((LinearMap.pi fun k : BeforeCut S i ↦
      (LinearMap.proj k.val).comp (pieriCoordinateRead S)).prod
      ((pieriPencilCovector ℂ i l u 1).comp (pieriCoordinateRead S)))

private theorem ker_supportedPencilKernelMap (S : Finset (Fin n)) (i l : ℕ) (u : ℂ) :
    (supportedPencilKernelMap S i l u).ker = coordinatePieriSection S i l u := by
  ext v
  change ((fun k : OutsideSupport S ↦ v k.val),
    ((fun k : BeforeCut S i ↦ pieriCoordinateRead S v k.val),
      pieriPencilCovector ℂ i l u 1 (pieriCoordinateRead S v))) = 0 ↔
    v ∈ coordinatePieriSection S i l u
  constructor
  · intro h
    have hS : v ∈ flagCoordinateSubspace S := (mem_flagCoordinateSubspace S v).mpr
      (fun k hk ↦ congrFun (congrArg Prod.fst h) ⟨k,hk⟩)
    let w : flagCoordinateSubspace S := ⟨v,hS⟩
    have hFrame : pieriCoordinateFrame S w = pieriCoordinateRead S v :=
      funext (fun k ↦ pieriCoordinateFrame_apply S w k)
    refine ⟨w, ?_, rfl⟩
    change pieriCoordinateFrame S w ∈ pieriPencilSection ℂ S.card i l u 1
    rw [hFrame]
    exact ⟨(mem_pieriTail ℂ).mpr (fun k hk ↦ congrFun (congrArg Prod.fst (congrArg Prod.snd h)) ⟨k,hk⟩),
      congrArg Prod.snd (congrArg Prod.snd h)⟩
  · rintro ⟨w,hw,rfl⟩
    have hFrame : pieriCoordinateFrame S w = pieriCoordinateRead S w.val :=
      funext (fun k ↦ pieriCoordinateFrame_apply S w k)
    change pieriCoordinateFrame S w ∈ pieriPencilSection ℂ S.card i l u 1 at hw
    rw [hFrame] at hw
    exact Prod.ext (funext fun k ↦ (mem_flagCoordinateSubspace S w.val).mp w.property k.val k.property)
      (Prod.ext (funext fun k ↦ (mem_pieriTail ℂ).mp hw.1 k.val k.property) hw.2)

private theorem continuous_supportedPencilKernelMap_eval {X : Type*} [TopologicalSpace X]
    (S : Finset (Fin n)) (i l : ℕ) (u : X → ℂ) (hu : Continuous u)
    (v : X → Vec n) (hv : Continuous v) :
    Continuous (fun x ↦ supportedPencilKernelMap S i l (u x) (v x)) := by
  have hRead (k : Fin S.card) : Continuous (fun x ↦ pieriCoordinateRead S (v x) k) :=
    (continuous_apply (position S k)).comp hv
  have hPencil : Continuous (fun x ↦ pieriPencilCovector ℂ i l (u x) 1 (pieriCoordinateRead S (v x))) := by
    simp only [pieriPencilCovector_apply, one_pow, mul_one]
    apply continuous_finsetSum
    intro k _
    by_cases hk : i ≤ k.val ∧ k.val < l
    · simp only [ite_eq_left hk]
      exact (hu.pow _).mul (hRead k)
    · simp only [ite_eq_right hk, zero_mul]
      exact continuous_const
  change Continuous (fun x ↦ ((fun k : OutsideSupport S ↦ v x k.val),
    ((fun k : BeforeCut S i ↦ pieriCoordinateRead S (v x) k.val),
      pieriPencilCovector ℂ i l (u x) 1 (pieriCoordinateRead S (v x)))))
  exact (continuous_pi (fun k : OutsideSupport S ↦ (continuous_apply k.val).comp hv)).prodMk
    ((continuous_pi (fun k : BeforeCut S i ↦ hRead k.val)).prodMk hPencil)

/-- A moving plane meeting a pulled-back supported pencil section
defines a closed incidence, including at the special pencil parameter. -/
theorem isClosed_inf_comap_coordinatePieriSection_ne_bot
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X]
    (S : Finset (Fin n)) (i l r : ℕ)
    (F : X → E →ₗ[ℂ] Vec n) (hF : Continuous (fun z : X × E ↦ F z.1 z.2))
    (u : X → ℂ) (hu : Continuous u) :
    IsClosed {z : GrassmannianSpace E r × X |
      z.1.val ⊓ (coordinatePieriSection S i l (u z.2)).comap (F z.2) ≠ ⊥} := by
  let Q (x : X) := (supportedPencilKernelMap S i l (u x)).comp (F x)
  have hQ : Continuous (fun z : X × E ↦ Q z.1 z.2) :=
    continuous_supportedPencilKernelMap_eval S i l (u ∘ Prod.fst) (hu.comp continuous_fst)
      (fun z : X × E ↦ F z.1 z.2) hF
  have hClosed := isClosed_le_finrank_inf_moving_ker (r := r) Q hQ 1
  have hSet : {z : GrassmannianSpace E r × X | 1 ≤ Module.finrank ℂ ↥(z.1.val ⊓ (Q z.2).ker)} =
      {z : GrassmannianSpace E r × X |
        z.1.val ⊓ (coordinatePieriSection S i l (u z.2)).comap (F z.2) ≠ ⊥} := by
    ext z
    change (1 ≤ Module.finrank ℂ ↥(z.1.val ⊓ (Q z.2).ker)) ↔ _
    rw [show (Q z.2).ker = _ from (LinearMap.ker_comp _ _).trans
      (congrArg (Submodule.comap (F z.2)) (ker_supportedPencilKernelMap S i l (u z.2))),
      Nat.one_le_iff_ne_zero]
    exact not_congr Submodule.finrank_eq_zero
  exact hSet ▸ hClosed

/-- When the moving map is injective, meeting the section after mapping
the plane is also a closed incidence. -/
theorem isClosed_map_inf_coordinatePieriSection_ne_bot
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X]
    (S : Finset (Fin n)) (i l r : ℕ)
    (F : X → E →ₗ[ℂ] Vec n) (hF : Continuous (fun z : X × E ↦ F z.1 z.2))
    (hInj : ∀ x, Function.Injective (F x)) (u : X → ℂ) (hu : Continuous u) :
    IsClosed {z : GrassmannianSpace E r × X |
      (z.1.val.map (F z.2)) ⊓ coordinatePieriSection S i l (u z.2) ≠ ⊥} := by
  have h := isClosed_inf_comap_coordinatePieriSection_ne_bot S i l r F hF u hu
  convert h using 1
  ext z
  change ((z.1.val.map (F z.2)) ⊓ coordinatePieriSection S i l (u z.2) ≠ ⊥) ↔
    z.1.val ⊓ (coordinatePieriSection S i l (u z.2)).comap (F z.2) ≠ ⊥
  rw [Submodule.map_inf_eq_map_inf_comap]
  apply not_congr
  rw [← Submodule.map_bot (F z.2), (Submodule.map_injective_of_injective (hInj z.2)).eq_iff]

end QtSelection.LR.Horn
