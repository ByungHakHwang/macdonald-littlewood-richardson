import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Prime stalks in a product of fields

An embedded ring containing the coordinate idempotents of a finite product
of fields has domain stalks.
-/

namespace QtSelection

variable {B ι : Type*} [CommRing B] [Fintype ι] [DecidableEq ι]
variable {F : ι → Type*} [∀ i, Field (F i)]

/-- If an injection into a finite product of fields contains all the
coordinate idempotents in its image, each prime stalk embeds into one
of the factors. -/
theorem isDomain_atPrime_of_lifted_coordinate_idempotents
    (g : B →+* (∀ i, F i)) (hg : Function.Injective g)
    (hlift : ∀ i, ∃ b : B, g b = Pi.single i 1) (p : Ideal B) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) := by
  choose e he using hlift
  have hSum : (∑ i, e i) = 1 := by
    apply hg
    rw [map_sum, map_one]
    funext i
    simp [he, Finset.sum_apply]
  have hOutside : ∃ i, e i ∉ p := by
    by_contra! h
    have hOne : (1 : B) ∈ p := hSum ▸ p.sum_mem (fun i _ ↦ h i)
    exact (Ideal.IsPrime.ne_top (I := p) inferInstance) (p.eq_top_of_isUnit_mem hOne isUnit_one)
  obtain ⟨i, hi⟩ := hOutside
  let k := (Pi.evalRingHom F i).comp g
  have hAnn (x : B) (hx : k x = 0) : e i * x = 0 := by
    change g x i = 0 at hx
    apply hg
    rw [map_mul, map_zero, he i]
    funext j
    by_cases hj : j = i
    · subst j
      simp [hx]
    · simp [Ne.symm hj]
  have hu (x : p.primeCompl) : IsUnit (k x) := by
    apply isUnit_iff_ne_zero.mpr
    intro hx
    have hmem : e i * (x : B) ∈ p := (hAnn x hx).symm ▸ p.zero_mem
    exact x.property ((Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left hi)
  have hinj : Function.Injective
      (IsLocalization.lift (S := Localization.AtPrime p) hu : Localization.AtPrime p →+* F i) := by
    apply (IsLocalization.lift_injective_iff (S := Localization.AtPrime p) hu).mpr
    intro x y
    constructor
    · intro h
      have h' := congrArg (IsLocalization.lift (S := Localization.AtPrime p) hu) h
      simpa only [IsLocalization.lift_eq] using h'
    · intro h
      apply (IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)).mpr
      exact ⟨⟨e i, hi⟩, by
        have hs : k (x - y) = 0 := by rw [map_sub, h, sub_self]
        simpa only [mul_sub, sub_eq_zero] using hAnn (x - y) hs⟩
  exact hinj.isDomain (IsLocalization.lift (S := Localization.AtPrime p) hu)

end QtSelection
