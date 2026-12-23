import QtSelection.LR.Horn.Spectra.MonicRootNeighborhood

/-!
# Local lifting from a finite polynomial projection

Suppose one scalar coordinate separates a chosen point from its fiber, each
nearby root has a lift, and those lifts lie in a compact set. Then every
neighborhood of the chosen point contains a lift over each nearby parameter.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

/-- A closed relation with compact lifts and a separating scalar
coordinate has local lifting along the roots of a monic polynomial. -/
theorem eventually_exists_near_point_of_monic_root_lifts {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z]
    (S : Set (Y × Z)) (hS : IsClosed S) (K : Set Z) (hK : IsCompact K)
    (f : Z → ℂ) (hf : Continuous f) (y₀ : Y) (z₀ : Z)
    (p : Y → Polynomial ℂ) (d : ℕ)
    (hm : ∀ᶠ y in 𝓝 y₀, (p y).Monic) (hd : ∀ᶠ y in 𝓝 y₀, (p y).natDegree = d)
    (hRoot : (p y₀).IsRoot (f z₀))
    (hCont : ContinuousAt (fun y ↦ (p y).eval (f z₀)) y₀)
    (hLift : ∀ᶠ y in 𝓝 y₀, ∀ t, (p y).IsRoot t →
      ∃ z ∈ K, (y, z) ∈ S ∧ f z = t)
    (hUnique : ∀ z ∈ K, (y₀, z) ∈ S → f z = f z₀ → z = z₀)
    (U : Set Z) (hU : IsOpen U) (hz₀ : z₀ ∈ U) :
    ∀ᶠ y in 𝓝 y₀, ∃ z ∈ U, (y, z) ∈ S := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Bad : Set ((Y × ℂ) × K) :=
    {r | (r.1.1, r.2.val) ∈ S ∧ f r.2.val = r.1.2 ∧ r.2.val ∉ U}
  have hBad : IsClosed Bad :=
    (hS.preimage (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (hU.isClosed_compl.preimage (by fun_prop)))
  let BadImage := Prod.fst '' Bad
  have hImage : IsClosed BadImage := isClosedMap_fst_of_compactSpace Bad hBad
  have hNoBad : (y₀, f z₀) ∈ BadImageᶜ := by
    rintro ⟨⟨⟨y, t⟩, z⟩, hz, he⟩
    change (y, t) = (y₀, f z₀) at he
    cases he
    have h := hUnique z.val z.property hz.1 hz.2.1
    exact hz.2.2 (h.symm ▸ hz₀)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hImage.isOpen_compl.mem_nhds hNoBad)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hW
  have hRoots := eventually_exists_root_dist_lt_of_continuousAt_eval p y₀ (f z₀) d hm hd
    hRoot hCont ε hε
  filter_upwards [hV, hRoots, hLift] with y hy ⟨t, ht, hdist⟩ hyl
  obtain ⟨z, hz, hSyz, hft⟩ := hyl t ht
  have hPair : (y, t) ∈ BadImageᶜ := hVW ⟨hy, hBall hdist⟩
  refine ⟨z, ?_, hSyz⟩
  by_contra hzU
  exact hPair ⟨((y, t), ⟨z, hz⟩), ⟨hSyz, hft, hzU⟩, rfl⟩

end QtSelection.LR.Horn
