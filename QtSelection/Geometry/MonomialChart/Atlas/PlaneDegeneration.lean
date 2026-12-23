import QtSelection.Geometry.MonomialChart.Atlas.AffineRepresentability
import QtSelection.Geometry.MonomialChart.PlaneFiltered

/-!
# Plane families specializing to a monomial ideal
-/

open AlgebraicGeometry CategoryTheory

universe u v

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

variable {K : Type u} [Field K] {n : ℕ}

private theorem chartFamily_homOfPoint_ideal {ι : Type v} [Fintype ι] [DecidableEq ι]
    {T : Type u} [CommRing T] [Algebra K T] {w : ι → ℕ × ℕ}
    (P : MatrixPoint T w) (hcard : Fintype.card ι = n) :
    (chartAffineFamily (homOfPoint (S := K) P) hcard).ideal = P.toOperators.ideal := by
  change (pointOfHom (homOfPoint (S := K) P)).toOperators.ideal = _
  rw [pointOfHom_homOfPoint]

private theorem chartFamily_baseChange_of_matrixPoint {ι : Type v} [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ × ℕ} (P : MatrixPoint (Polynomial K) w) (hcard : Fintype.card ι = n)
    (t : K) {origin : ι} (hOrigin : w origin = (0, 0)) :
    (chartAffineFamily (homOfPoint (S := K) P) hcard).baseChange (Polynomial.evalRingHom t) =
      chartAffineFamily (homOfPoint (S := K) (P.map (Polynomial.evalRingHom t))) hcard := by
  let q : Polynomial K →ₐ[K] K := Polynomial.aeval t
  have hq : q.comp (homOfPoint (S := K) P) = homOfPoint (S := K) (P.map q.toRingHom) := by
    apply homEquivMatrixPoint.injective
    change pointOfHom (q.comp (homOfPoint (S := K) P)) = pointOfHom (homOfPoint (S := K) (P.map q.toRingHom))
    rw [pointOfHom_comp, pointOfHom_homOfPoint, pointOfHom_homOfPoint]
  have h := chartAffineFamily_comp q (homOfPoint (S := K) P) hcard hOrigin
  rw [hq] at h
  exact h.symm

/-- A field-valued plane family degenerates to its standard monomial ideal
with the weight selected by any admissible vertical exponent bound. -/
theorem exists_planeFamily_weightedSpecialization_of_bound
    (hn : 0 < n) (F : AffineFamily PlaneVar K n) (N : ℕ)
    (hN : ∀ i ∈ (ferrersDiagram F.ideal).cells, i.1 ≤ N) :
    ∃ G : AffineFamily PlaneVar (Polynomial K) n,
      (ferrersDiagram F.ideal).card = n ∧
      G.baseChange (Polynomial.evalRingHom 1) = F ∧
      (G.baseChange (Polynomial.evalRingHom 0)).ideal =
        TraceBridge.renamedDiagramIdeal K (ferrersDiagram F.ideal) ∧
      ∀ u : Kˣ, (G.baseChange (Polynomial.evalRingHom (u : K))).ideal =
        F.ideal.comap (namedChartPlaneScale (u ^ (N + 1)) u).toRingHom := by
  let I := F.ideal
  have hDim : Module.finrank K (QuadraticChart.Plane (R := K) ⧸ I) = n := by
    let p : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
    have h := F.rankAtStalk_eq p
    rw [Module.rankAtStalk_eq_finrank_of_free] at h
    exact h
  have hPos : 0 < Module.finrank K (QuadraticChart.Plane (R := K) ⧸ I) := hDim.symm ▸ hn
  let D := ferrersDiagram I
  have hD : D.card = n := (ferrersDiagram_card I).trans hDim
  have hCard : Fintype.card ↥D.cells = n :=
    (Fintype.card_ofFinset D.cells (fun _ ↦ Iff.rfl)).trans hD
  let origin : ↥D.cells := ⟨(0, 0), origin_mem_ferrersDiagram I hPos⟩
  obtain ⟨P, hOne, hZero, hOrbit⟩ :=
    exists_planeStandardPoint_weightedDeformation_of_bound I hPos N (fun i ↦ hN i.val i.property)
  let G := chartAffineFamily (homOfPoint (S := K) P) hCard
  refine ⟨G, hD, ?_, ?_, ?_⟩
  · rw [show G.baseChange (Polynomial.evalRingHom (1 : K)) = _ from
      chartFamily_baseChange_of_matrixPoint P hCard (1 : K) (origin := origin) rfl, hOne]
    apply AffineFamily.ext
    rw [chartFamily_homOfPoint_ideal, planeStandardPoint_ideal]
  · rw [show G.baseChange (Polynomial.evalRingHom (0 : K)) = _ from
      chartFamily_baseChange_of_matrixPoint P hCard (0 : K) (origin := origin) rfl, hZero]
    exact (chartFamily_homOfPoint_ideal (TraceBridge.diagramMatrixPoint K D) hCard).trans
      (TraceBridge.diagramMatrixPoint_ideal K D)
  · intro u
    rw [show G.baseChange (Polynomial.evalRingHom (u : K)) = _ from
      chartFamily_baseChange_of_matrixPoint P hCard (u : K) (origin := origin) rfl, hOrbit u]
    refine (chartFamily_homOfPoint_ideal _ hCard).trans ?_
    change (MatrixPoint.ofOperators (rescaleChartOperators (planeStandardPoint I).toOperators
      (u ^ (N + 1)) u)).toOperators.ideal = _
    rw [show (MatrixPoint.ofOperators (rescaleChartOperators (planeStandardPoint I).toOperators
      (u ^ (N + 1)) u)).toOperators = rescaleChartOperators (planeStandardPoint I).toOperators (u ^ (N + 1)) u from
      MatrixPoint.equivOperators.apply_symm_apply _, rescaleChartOperators_ideal, planeStandardPoint_ideal]

/-- A field-valued plane family degenerates to its standard monomial ideal.
Every unit specialization is a coordinate rescaling of the original family. -/
theorem exists_planeFamily_weightedSpecialization (hn : 0 < n) (F : AffineFamily PlaneVar K n) :
    ∃ (d : ℕ) (D : YoungDiagram) (G : AffineFamily PlaneVar (Polynomial K) n), 0 < d ∧ D.card = n ∧
      G.baseChange (Polynomial.evalRingHom 1) = F ∧
      (G.baseChange (Polynomial.evalRingHom 0)).ideal = TraceBridge.renamedDiagramIdeal K D ∧
      ∀ u : Kˣ, (G.baseChange (Polynomial.evalRingHom (u : K))).ideal =
        F.ideal.comap (namedChartPlaneScale (u ^ d) u).toRingHom := by
  let D := ferrersDiagram F.ideal
  let N := D.cells.sup Prod.fst
  obtain ⟨G, hD, hOne, hZero, hOrbit⟩ :=
    exists_planeFamily_weightedSpecialization_of_bound hn F N (fun _ hi ↦ Finset.le_sup hi)
  exact ⟨N + 1, D, G, Nat.zero_lt_succ N, hD, hOne, hZero, hOrbit⟩

/-- Every positive-length field-valued plane family has a specialization to the
monomial ideal of its standard diagram. -/
theorem exists_planeFamily_monomialSpecialization (hn : 0 < n) (F : AffineFamily PlaneVar K n) :
    ∃ (D : YoungDiagram) (G : AffineFamily PlaneVar (Polynomial K) n), D.card = n ∧
      G.baseChange (Polynomial.evalRingHom 1) = F ∧
      (G.baseChange (Polynomial.evalRingHom 0)).ideal = TraceBridge.renamedDiagramIdeal K D := by
  obtain ⟨_, D, G, _, hD, hOne, hZero, _⟩ := exists_planeFamily_weightedSpecialization hn F
  exact ⟨D, G, hD, hOne, hZero⟩

end QtSelection.Geometry.MonomialChart.Atlas
