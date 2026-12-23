import QtSelection.Geometry.Column.BlockPolynomial
import QtSelection.Geometry.Column.Marks
import QtSelection.Geometry.Column.ParticleDivisibility
import QtSelection.Geometry.Column.SplitCoordinates

open scoped Polynomial

namespace QtSelection.Geometry.Column

open Polynomial

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Divisibility in a labelled algebra whose horizontal coordinates split over
distinct centres and whose vertical coordinates are nilpotent. The full cycle
specifies the column heights, and the first `h j` rows contain centre `j`. -/
theorem dvd_particleNumerator_of_split_coordinates {σ ι : Type*} [Fintype σ] [Fintype ι]
    (x y : σ → A) (z : ι → A) (h : ι → ℕ)
    (hx : ∀ i, ∏ j, (x i - z j) = 0) (hy : ∀ i, IsNilpotent (y i))
    (hz : ∀ {j k}, j ≠ k → IsUnit (z j - z k))
    (hcycle : (∏ i, (X - C (x i + y i))) = ∏ j, (X - C (z j)) ^ h j)
    {m : ℕ} (label : Fin m ↪ σ) (μ : YoungDiagram) (F : ℕ → Polynomial A)
    (hrow : ∀ j i, 0 < i → i ≤ h j → X - C (z j) ∣ F i) :
    (∏ i : Fin m, (X - C (x (label i)))) ∣
      C (MvPolynomial.aeval (fun i ↦ y (label i)) (TauCeti.diagramSchurPoly m K μ)) *
        ∏ i : Fin m, F (μ.betaNumber m i.val + 1) := by
  classical
  let p : Polynomial A := ∏ i : Fin m, (X - C (x (label i)))
  let v : MvPolynomial (Fin m) K := TauCeti.diagramSchurPoly m K μ
  let num : Polynomial A := C (MvPolynomial.aeval (fun i ↦ y (label i)) v) *
    ∏ i : Fin m, F (μ.betaNumber m i.val + 1)
  change p ∣ num
  apply dvd_of_dvd_assignmentQuotients x z hx hz (monic_prod_X_sub_C (fun i ↦ x (label i)) _)
  intro assign
  let E := assignmentIdeal x z assign
  let B := A ⧸ E
  let ρ : A →ₐ[K] B := Ideal.Quotient.mkₐ K E
  change p.map ρ.toRingHom ∣ num.map ρ.toRingHom
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨0, Subsingleton.elim _ _⟩
  let hB' : Nontrivial B := hB
  let y' (i : σ) := ρ (y i)
  let z' (j : ι) := ρ (z j)
  have hX (i : σ) : ρ (x i) = z' (assign i) := assignmentIdeal_mk_x x z assign i
  have hY (i : σ) : IsNilpotent (y' i) := (hy i).map ρ
  have hZ {j k : ι} (hne : j ≠ k) : IsUnit (z' j - z' k) := by
    change IsUnit (ρ (z j) - ρ (z k))
    rw [← map_sub]
    exact (hz hne).map ρ.toMonoidHom
  have hpCycle : (∏ i, (X - C (z' (assign i) + y' i))) =
      ∏ j, (X - C (z' j)) ^ h j := by
    have hh := congrArg (Polynomial.map ρ.toRingHom) hcycle
    simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_add, hX, y', z'] using hh
  let filt (j : ι) := (Finset.univ : Finset σ).filter (fun i ↦ assign i = j)
  have hCard (j : ι) : (filt j).card = h j :=
    card_filter_eq_of_prod_X_sub_C_eq_pow assign z' y' h hY hZ hpCycle j
  let blocks (j : ι) : Fin (h j) ≃ ↥(filt j) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hCard])
  let block (j : ι) : Fin (h j) ≃ {i : σ // assign i = j} :=
    (blocks j).trans (Equiv.subtypeEquivRight (by intro i; simp [filt]))
  let yy (j : ι) (i : Fin (h j)) := y' (block j i).val
  have hBlock (j : ι) : (∏ i, (X - C (yy j i))) = (X : Polynomial B) ^ h j := by
    have hh := prod_X_sub_C_filter_eq_X_pow_of_prod_eq assign z' y' h hY hZ hpCycle j
    change (∏ i ∈ filt j, (X - C (y' i))) = _ at hh
    calc
      _ = ∏ i : ↥(filt j), (X - C (y' i.val)) :=
        (blocks j).prod_comp (fun i ↦ X - C (y' i.val))
      _ = _ := (Finset.prod_coe_sort (s := filt j) (f := fun i ↦ X - C (y' i))).trans hh
  let f (j : ι) : Coinvariant K (h j) →ₐ[K] B :=
    coinvariantLift K (h j) (yy j)
      (aeval_esymm_eq_zero_of_prod_X_sub_C_eq_pow K (yy j) (by simp) (hBlock j))
  let s (j : ι) := marks assign label block j
  let e (j : ι) : Fin (s j).card ≃ ↥(s j) := Fintype.equivOfCardEq (by simp)
  choose r order horder using fun j ↦ exists_markOrder assign label block j (e j)
  have hfit (j : ι) (i : Fin (s j).card) :
      y' (label (order j (i.castAdd (r j)))) = f j (coordinate K (h j) (e j i).val) := by
    rw [horder j i]
    exact (coinvariantLift_coordinate K (h j) (yy j) _ _).symm
  have hrow' (j : ι) (i : ℕ) (hi : 0 < i) (hij : i ≤ h j) :
      X - C (z' j) ∣ (F i).map ρ.toRingHom := by
    change X - C (ρ.toRingHom (z j)) ∣ (F i).map ρ.toRingHom
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      using map_dvd (Polynomial.mapRingHom ρ.toRingHom) (hrow j i hi hij)
  have hDvd := prod_pow_X_sub_C_dvd_particleNumerator h f s r e order
    (fun i ↦ y' (label i)) hfit μ (fun i ↦ (F i).map ρ.toRingHom) z' hrow' (fun _ _ hne ↦ hZ hne)
  have hp : p.map ρ.toRingHom = ∏ j, (X - C (z' j)) ^ (s j).card := by
    simp only [p, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX]
    exact prod_assign_label_eq assign label block (fun j ↦ X - C (z' j))
  have hSchur : ρ (MvPolynomial.aeval (fun i ↦ y (label i)) v) =
      MvPolynomial.aeval (fun i ↦ y' (label i)) v :=
    MvPolynomial.comp_aeval_apply (f := fun i ↦ y (label i)) ρ v
  rw [hp]
  simpa only [num, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hSchur, v] using hDvd

end QtSelection.Geometry.Column
