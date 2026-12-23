import QtSelection.Geometry.Punctual.NestedFramedDimension
import QtSelection.Geometry.Punctual.FramedFractionField
import QtSelection.Geometry.Punctual.OriginChart
import QtSelection.Geometry.MonomialChart.Representable.AffineFamily

/-!
# Dimension of the affine punctual Hilbert charts

At the generic point of a prime quotient of a Ferrers chart, conjugation by
a generic frame adds `n²` independent parameters. The transported cyclic
triple determines the frame and the original chart point.
-/

namespace QtSelection.Geometry.Punctual

universe u

open Matrix MvPolynomial MonomialChart.Representable

noncomputable section

private theorem frame_mul {ι L : Type*} [CommRing L] [Fintype ι] [DecidableEq ι]
    (g : (Matrix ι ι L)ˣ) (A B : Matrix ι ι L) :
    ((g : Matrix ι ι L) * A * (↑g⁻¹ : Matrix ι ι L)) *
      ((g : Matrix ι ι L) * B * (↑g⁻¹ : Matrix ι ι L)) =
      (g : Matrix ι ι L) * (A * B) * (↑g⁻¹ : Matrix ι ι L) := by
  calc
    _ = (g : Matrix ι ι L) * A * ((↑g⁻¹ : Matrix ι ι L) * g) * B * (↑g⁻¹ : Matrix ι ι L) := by
      simp only [mul_assoc]
    _ = _ := by rw [g.inv_mul, mul_one, mul_assoc (g : Matrix ι ι L) A B]

/-- A domain quotient of a chart on which both coordinate matrices are
nilpotent has dimension at most one less than the chart's length. -/
theorem ringKrullDim_le_of_nilpotent_chart_domain_quotient {K Q ι : Type u}
    [Field K] [Infinite K] [CommRing Q] [IsDomain Q] [Algebra K Q]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {w : ι → ℕ × ℕ}
    (f : CoordinateRing K w →ₐ[K] Q) (hf : Function.Surjective f)
    (hx : IsNilpotent (pointOfHom f).x) (hy : IsNilpotent (pointOfHom f).y) :
    ringKrullDim Q ≤ (Fintype.card ι - 1 : ℕ) := by
  let L := FramedFractionRing Q ι
  let R := MvPolynomial (ι × ι) Q
  let a : Q →ₐ[K] L := IsScalarTower.toAlgHom K Q L
  let P := (pointOfHom f).map a.toRingHom
  let G₀ := Matrix.mvPolynomialX ι ι Q
  let B := G₀.map (algebraMap R L)
  have hDet : B.det ≠ 0 := by
    change ((algebraMap R L).mapMatrix G₀).det ≠ 0
    rw [← RingHom.map_det]
    intro h
    exact Matrix.det_mvPolynomialX_ne_zero ι Q
      (IsFractionRing.injective R L (h.trans (map_zero (algebraMap R L)).symm))
  let g := Matrix.nonsingInvUnit B (isUnit_iff_ne_zero.mpr hDet)
  let C : Matrix ι ι L := ↑g⁻¹
  have hBC : B * C = 1 := g.mul_inv
  have hCB : C * B = 1 := g.inv_mul
  let X := B * P.x * C
  let Y := B * P.y * C
  let v := B *ᵥ P.vector
  have hPX : IsNilpotent P.x := hx.map a.toRingHom.mapMatrix
  have hPY : IsNilpotent P.y := hy.map a.toRingHom.mapMatrix
  have hX : IsNilpotent X := by
    obtain ⟨d, hd⟩ := hPX
    refine ⟨d, ?_⟩
    change ((g : Matrix ι ι L) * P.x * (↑g⁻¹ : Matrix ι ι L)) ^ d = 0
    rw [g.conj_pow, hd, mul_zero, zero_mul]
  have hY : IsNilpotent Y := by
    obtain ⟨d, hd⟩ := hPY
    refine ⟨d, ?_⟩
    change ((g : Matrix ι ι L) * P.y * (↑g⁻¹ : Matrix ι ι L)) ^ d = 0
    rw [g.conj_pow, hd, mul_zero, zero_mul]
  have hXY : Commute X Y := by
    change ((g : Matrix ι ι L) * P.x * (↑g⁻¹ : Matrix ι ι L)) *
        ((g : Matrix ι ι L) * P.y * (↑g⁻¹ : Matrix ι ι L)) =
      ((g : Matrix ι ι L) * P.y * (↑g⁻¹ : Matrix ι ι L)) *
        ((g : Matrix ι ι L) * P.x * (↑g⁻¹ : Matrix ι ι L))
    rw [frame_mul, frame_mul, P.commute.eq]
  obtain ⟨E, hXE, hYE, hvE, hTrdeg⟩ :=
    exists_framedNilpotentPair_field_trdeg_le (K := K) X Y v hX hY hXY
  have hXframe : X * B = B * P.x := by dsimp [X]; rw [mul_assoc (B * P.x), hCB, mul_one]
  have hYframe : Y * B = B * P.y := by dsimp [Y]; rw [mul_assoc (B * P.y), hCB, mul_one]
  obtain ⟨hBmem, _, hxmem, hymem, hvmem⟩ := frame_and_chart_entries_mem_of_cyclic_entries_mem
    P E.toSubfield (Equiv.refl ι) X Y v B C hBC hCB hXframe hYframe rfl hXE hYE hvE
  have hTop : E = ⊤ := intermediateField_eq_top_of_chart_and_frame f hf E hxmem hymem hvmem hBmem
  let hChartFinite : Algebra.FiniteType K (CoordinateRing K w) :=
    Algebra.FiniteType.quotient K (equationIdeal K w)
  let hFinite : Algebra.FiniteType K Q := Algebra.FiniteType.of_surjective f hf
  apply ringKrullDim_le_of_trdeg_framedFractionRing_le (K := K) (ι := ι) (Fintype.card ι - 1)
  rw [hTop, IntermediateField.topEquiv.trdeg_eq] at hTrdeg
  have hCard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ‹Nonempty ι›
  exact hTrdeg.trans (by exact_mod_cast (show Fintype.card ι * Fintype.card ι + Fintype.card ι - 1 ≤
    Fintype.card ι - 1 + Fintype.card ι * Fintype.card ι by omega))

open MonomialChart.Atlas

/-- The affine chart of the actual punctual Hilbert–Chow fibre has
Krull dimension at most `n-1`, including its scheme structure. -/
theorem ringKrullDim_punctualCycleChart_le (K : Type u) [Field K] [Infinite K] {n : ℕ}
    (hn : 0 < n) (D : FerrersIndex.{u} n) :
    ringKrullDim (CoordinateRing K (ferrersWords D) ⧸ punctualCycleIdeal K D) ≤ (n - 1 : ℕ) := by
  let R := CoordinateRing K (ferrersWords D)
  let A := R ⧸ punctualCycleIdeal K D
  refine ringKrullDim_le_of_prime_quotients (A := A) (n - 1) ?_
  intro p
  let Q := A ⧸ p.asIdeal
  let q : R →ₐ[K] A := Ideal.Quotient.mkₐ K (punctualCycleIdeal K D)
  let f : R →ₐ[K] Q := (Ideal.Quotient.mkₐ K p.asIdeal).comp q
  have hf : Function.Surjective f := (Ideal.Quotient.mkₐ_surjective K p.asIdeal).comp
    (Ideal.Quotient.mkₐ_surjective K (punctualCycleIdeal K D))
  have hKer : punctualCycleIdeal K D ≤ RingHom.ker f.toRingHom := by
    intro x hx
    change (Ideal.Quotient.mk p.asIdeal) ((Ideal.Quotient.mk (punctualCycleIdeal K D)) x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hCycle := (punctualCycleIdeal_le_ker_iff K D f).mp hKer
  obtain ⟨hX, hY⟩ := (matrixPoint_cycleForm_eq_origin_iff (pointOfHom f)).mp hCycle
  let hNonempty : Nonempty (OrderedLabel.{u} n) := Fintype.card_pos_iff.mp (by simpa using hn)
  simpa only [Fintype.card_ulift, Fintype.card_fin] using
    ringKrullDim_le_of_nilpotent_chart_domain_quotient f hf hX hY

end

end QtSelection.Geometry.Punctual
