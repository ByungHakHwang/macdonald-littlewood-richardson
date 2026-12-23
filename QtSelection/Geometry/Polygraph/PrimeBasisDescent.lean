import QtSelection.Geometry.Polygraph.PrimeDenominators
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# A basis checked away from each prime divisor

A candidate basis of a torsion-free module descends from the fraction
field once its coefficients have denominators avoiding each prime.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {R F M N β : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field F] [Algebra R F] [IsFractionRing R F] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module F N]

omit [IsDomain R] [UniqueFactorizationMonoid R] [IsFractionRing R F] in
private theorem map_linearCombination (g : M →+ N)
    (hg : ∀ r x, g (r • x) = (algebraMap R F r) • g x) (b : β → M) (a : β →₀ R) :
    Finsupp.linearCombination F (fun i ↦ g (b i))
        (a.mapRange (algebraMap R F) (map_zero _)) =
      g (Finsupp.linearCombination R b a) := by
  calc
    _ = a.sum (fun i r ↦ (algebraMap R F r) • g (b i)) := by
      rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_mapRange_index (fun _ ↦ zero_smul _ _)
    _ = _ := by simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, hg]

/-- A vector lies in the original span if its fraction-field coefficients can be
cleared away from each prime. -/
theorem mem_span_of_clears_away_from_primes (g : M →+ N) (hginj : Function.Injective g)
    (hg : ∀ r x, g (r • x) = (algebraMap R F r) • g x) (b : β → M)
    (hI : LinearIndependent F (fun i ↦ g (b i)))
    (x : M) (hF : g x ∈ Submodule.span F (Set.range fun i ↦ g (b i)))
    (hClears : ∀ p : R, Prime p → ∃ s : R, ¬p ∣ s ∧
      s • x ∈ Submodule.span R (Set.range b)) :
    x ∈ Submodule.span R (Set.range b) := by
  classical
  let lc := Finsupp.linearCombination F (fun i ↦ g (b i))
  obtain ⟨z, hz⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := fun i ↦ g (b i))).mp hF
  have hz' : lc z = g x := by simpa only [lc, Finsupp.linearCombination_apply] using hz
  have hCoeff (i : β) : IsLocalization.IsInteger R (z i) := by
    apply isInteger_of_clears_away_from_primes R (z i)
    intro p hp
    obtain ⟨s, hs, hspan⟩ := hClears p hp
    obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := b)).mp hspan
    have ha' : Finsupp.linearCombination R b a = s • x := by
      simpa only [Finsupp.linearCombination_apply] using ha
    have he : lc (a.mapRange (algebraMap R F) (map_zero _)) = lc ((algebraMap R F s) • z) := by
      rw [map_smul, hz', show lc (a.mapRange (algebraMap R F) (map_zero _)) =
        g (Finsupp.linearCombination R b a) from map_linearCombination g hg b a, ha', hg]
    refine ⟨s, hs, a i, ?_⟩
    exact congrArg (fun f : β →₀ F ↦ f i) (hI he)
  choose r hr using hCoeff
  let a : β →₀ R := Finsupp.onFinset z.support r (fun i hi ↦
    Finsupp.mem_support_iff.mpr (fun hz₀ ↦ hi
      (IsFractionRing.injective R F ((hr i).trans (hz₀.trans (map_zero _).symm)))))
  have ha : a.mapRange (algebraMap R F) (map_zero _) = z := by
    ext i
    exact hr i
  have hx : Finsupp.linearCombination R b a = x := by
    apply hginj
    rw [← map_linearCombination g hg b a, ha]
    exact hz'
  exact (Finsupp.mem_span_range_iff_exists_finsupp (v := b)).mpr
    ⟨a, by simpa only [Finsupp.linearCombination_apply] using hx⟩

/-- A fraction-field basis spans a torsion-free module if each vector admits
denominator clearing away from every prime. -/
theorem span_eq_top_of_clears_away_from_primes (g : M →+ N) (hginj : Function.Injective g)
    (hg : ∀ r x, g (r • x) = (algebraMap R F r) • g x) (b : β → M)
    (hI : LinearIndependent F (fun i ↦ g (b i)))
    (hF : ∀ x, g x ∈ Submodule.span F (Set.range fun i ↦ g (b i)))
    (hClears : ∀ x (p : R), Prime p → ∃ s : R, ¬p ∣ s ∧
      s • x ∈ Submodule.span R (Set.range b)) :
    Submodule.span R (Set.range b) = ⊤ :=
  top_unique fun x _ ↦ mem_span_of_clears_away_from_primes g hginj hg b hI x (hF x) (hClears x)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- The fraction-field independent vectors remain independent over the original domain. -/
theorem linearIndependent_of_generic_image (g : M →+ N)
    (hg : ∀ r x, g (r • x) = (algebraMap R F r) • g x) (b : β → M)
    (hI : LinearIndependent F (fun i ↦ g (b i))) : LinearIndependent R b := by
  rw [linearIndependent_iff]
  intro a ha
  apply Finsupp.mapRange_injective (algebraMap R F) (map_zero _) (IsFractionRing.injective R F)
  apply hI
  rw [map_linearCombination g hg b a, ha, map_zero, Finsupp.mapRange_zero, map_zero]

/-- A global basis from a generic basis of a torsion-free module and spanning
after clearing away from each prime divisor. -/
def basisOfClearsAwayFromPrimes (g : M →+ N) (hginj : Function.Injective g)
    (hg : ∀ r x, g (r • x) = (algebraMap R F r) • g x) (b : β → M)
    (hI : LinearIndependent F (fun i ↦ g (b i)))
    (hF : ∀ x, g x ∈ Submodule.span F (Set.range fun i ↦ g (b i)))
    (hClears : ∀ x (p : R), Prime p → ∃ s : R, ¬p ∣ s ∧
      s • x ∈ Submodule.span R (Set.range b)) : Module.Basis β R M :=
  Module.Basis.mk (linearIndependent_of_generic_image g hg b hI)
    (span_eq_top_of_clears_away_from_primes g hginj hg b hI hF hClears).ge

end QtSelection.Geometry.Polygraph
