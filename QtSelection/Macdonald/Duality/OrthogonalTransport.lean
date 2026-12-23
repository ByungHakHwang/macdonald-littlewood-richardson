module

public import QtSelection.Macdonald.Duality.Triangular

/-!
# Transporting the dual family by conjugation

An isometry that carries the generating basis to a family monic and triangular
with respect to conjugate indices carries the normalized dual orthogonal basis
to the orthogonal basis of the target pairing.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open Module

variable {ι K V : Type*} [PartialOrder ι] [WellFoundedLT ι] [DecidableEq ι]
  [Field K] [AddCommGroup V] [Module K V]

/-- Normalize each orthogonal vector by its squared norm. -/
def normalizedDual (B : LinearMap.BilinForm K V) (p : ι → V) (i : ι) : V :=
  (B (p i) (p i))⁻¹ • p i

omit [PartialOrder ι] [WellFoundedLT ι] [DecidableEq ι] in
theorem normalizedDual_orthogonal (B : LinearMap.BilinForm K V) (p : ι → V)
    (ho : ∀ i j, i ≠ j → B (p i) (p j) = 0) (i j : ι) (hij : i ≠ j) :
    B (normalizedDual B p i) (normalizedDual B p j) = 0 := by
  simp [normalizedDual, ho i j hij]

omit [PartialOrder ι] [WellFoundedLT ι] in
theorem pairing_normalizedDual (B : LinearMap.BilinForm K V) (p : ι → V)
    (ho : ∀ i j, i ≠ j → B (p i) (p j) = 0)
    (hn : ∀ i, B (p i) (p i) ≠ 0) (i j : ι) :
    B (normalizedDual B p i) (p j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [normalizedDual, hn]
  · simp [normalizedDual, h, ho i j h]

/-- A change of pairing that sends the generating family to conjugate triangular
vectors sends the dual of the source orthogonal basis to the target orthogonal basis. -/
theorem normalizedDual_map_eq_of_conjugate_triangular
    (c : ι ≃ ι) (hc : ∀ i j, i < j → c j < c i)
    (B B' : LinearMap.BilinForm K V) (A : V →ₗ[K] V)
    (hA : ∀ x y, B' (A x) (A y) = B x y)
    (m g p p' : Module.Basis ι K V)
    (hmg : ∀ i j, B (g i) (m j) = if i = j then 1 else 0)
    (hp : ∀ i, p i - m i ∈ Submodule.span K (m '' Set.Iio i))
    (hp' : ∀ i, p' i - m i ∈ Submodule.span K (m '' Set.Iio i))
    (ho : ∀ i j, i ≠ j → B (p i) (p j) = 0)
    (ho' : ∀ i j, i ≠ j → B' (p' i) (p' j) = 0)
    (hn : ∀ i, B (p i) (p i) ≠ 0)
    (hn' : ∀ i, B' (p' i) (p' i) ≠ 0)
    (hG : ∀ i, A (g i) - m (c i) ∈ Submodule.span K (m '' Set.Iio (c i)))
    (i : ι) : A (normalizedDual B p i) = p' (c i) := by
  let q : ι → V := fun j ↦ A (normalizedDual B p (c.symm j))
  have hQ (j : ι) : normalizedDual B p j - g j ∈ Submodule.span K (g '' Set.Ioi j) :=
    dual_sub_mem_span_upper B m g p (normalizedDual B p) hmg
      (pairing_normalizedDual B p ho hn) hp j
  have hspan (j : ι) :
      (Submodule.span K (g '' Set.Ioi j)).map A ≤ Submodule.span K (m '' Set.Iio (c j)) := by
    rw [Submodule.map_span, Set.image_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hkj, rfl⟩
    have hck : c k ∈ Set.Iio (c j) := hc j k hkj
    have hmk : m (c k) ∈ Submodule.span K (m '' Set.Iio (c j)) :=
      Submodule.subset_span ⟨c k, hck, rfl⟩
    have hle : Set.Iio (c k) ⊆ Set.Iio (c j) := Set.Iio_subset_Iio (le_of_lt hck)
    change A (g k) ∈ Submodule.span K (m '' Set.Iio (c j))
    simpa only [sub_add_cancel] using
      Submodule.add_mem _ (Submodule.span_mono (Set.image_mono hle) (hG k)) hmk
  have htri (j : ι) : q j - m j ∈ Submodule.span K (m '' Set.Iio j) := by
    let k := c.symm j
    have h := hspan k (Submodule.mem_map_of_mem (f := A) (hQ k))
    rw [map_sub] at h
    have hsum := Submodule.add_mem _ h (hG k)
    simpa only [q, k, Equiv.apply_symm_apply, sub_add_sub_cancel] using hsum
  have hqo (j k : ι) (hjk : j ≠ k) : B' (q j) (q k) = 0 := by
    change B' (A (normalizedDual B p (c.symm j))) (A (normalizedDual B p (c.symm k))) = 0
    rw [hA]
    exact normalizedDual_orthogonal B p ho _ _ (fun h ↦ hjk (c.symm.injective h))
  have h := QtSelection.eq_of_triangular_of_orthogonal B' m p' q hp' htri ho' hqo hn' (c i)
  simpa only [q, Equiv.symm_apply_apply] using h.symm

end QtSelection.Macdonald
