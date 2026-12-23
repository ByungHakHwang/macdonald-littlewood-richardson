import QtSelection.LR.Horn.Spectra.SchubertPieriChildCoordinates
import QtSelection.LR.Horn.Spectra.PolynomialMapCoordinateSlice
import QtSelection.LR.Horn.Spectra.SchubertFrameStrictDerivative

/-!
# Generic regularity of the retained relative child equations

The relative child sets distinct free cell coordinates to zero.
On the common regular frame open the ordinary frame equations
together with those row reads have invertible strict derivative.
-/

noncomputable section

open Filter Topology

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The relative degree excess counts the ordinary coordinates to cut. -/
theorem card_schubertFrameVariable_terminal_of_degree_excess {ρ : Type*} [Fintype ρ] {m : ℕ}
    (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = p) (hp : p ≤ n)
    (hDeg : p*(n-p) + ∑ j, (pi (K j)).card = Fintype.card ρ * (p*(n-p)) + m) :
    Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) =
      Fintype.card (ρ × Fin n × Fin n) + m := by
  simp only [card_schubertFrameVariable,card_terminalSchubertReference hp,card_pi_terminalSchubertReference hp,
    Fintype.card_prod,Finset.card_compl,Fintype.card_fin,hK,mul_comm (n-p) p,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change p*(n-p) + ((∑ j, (pi (K j)).card) + Fintype.card ρ * (n*n-p*(n-p))) =
    Fintype.card ρ * (n*n) + m
  have hCap : p*(n-p) ≤ n*n := Nat.mul_le_mul hp (Nat.sub_le _ _)
  rw [← Nat.add_assoc,hDeg,Nat.add_right_comm,← Nat.mul_add,Nat.add_sub_of_le hCap]

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
  (k : Fin p) (O : Finset (Fin n))
  (hNotPivot : ∀ r ∈ O, r.rev ∉ K 1)
  (hPrecedes : ∀ r ∈ O, r.rev < (K 1).orderEmbOfFin (hK 1) k)

private abbrev A := schubertPieriChildZeroVariables S₀ K hK k O hNotPivot hPrecedes
private abbrev v := schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes

private def childOmittedRowEquiv : O ≃ A S₀ K hK k O hNotPivot hPrecedes := by
  classical
  let f (r : O) : A S₀ K hK k O hNotPivot hPrecedes :=
    ⟨v S₀ K hK k O hNotPivot hPrecedes r,Finset.mem_image.mpr ⟨r,Finset.mem_attach _ _,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro r s h
    exact injective_schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes (congrArg Subtype.val h)
  · intro z
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp z.property
    exact ⟨r,Subtype.ext hr⟩

/-- The augmented polynomial map of retained frames and relative row reads. -/
def schubertPieriChildProjection (x : SchubertFrameVariable S₀ K → ℂ) : Frames n × (O → ℂ) :=
  (schubertFrameProjection S₀ K x,fun r ↦
    MvPolynomial.eval x (schubertFrameImageColumnPolynomial S₀ K hK 1 r.val.rev k))

/-- If the relative child has the expected dimension, it is regular at
all its solutions over one principal open in retained frame space. -/
theorem exists_principal_open_invertible_strictFDeriv_schubertPieriChildProjection
    (hNotPivot : ∀ r ∈ O, r.rev ∉ K 1)
    (hPrecedes : ∀ r ∈ O, r.rev < (K 1).orderEmbOfFin (hK 1) k)
    (hCard : Fintype.card (SchubertFrameVariable S₀ K) = Fintype.card (Fin 3 × Fin n × Fin n) + O.card) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ (x : SchubertFrameVariable S₀ K → ℂ) (y : Frames n), MvPolynomial.eval y f ≠ 0 →
        schubertPieriChildProjection S₀ K hK k O x = (y,0) →
        ∃ D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] (Frames n × (O → ℂ)),
          HasStrictFDerivAt (schubertPieriChildProjection S₀ K hK k O)
            (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] (Frames n × (O → ℂ))) x := by
  classical
  let Z := A S₀ K hK k O hNotPivot hPrecedes
  have hZ : Z.card = O.card := card_schubertPieriChildZeroVariables S₀ K hK k O hNotPivot hPrecedes
  have hC : Fintype.card (SchubertFrameVariable S₀ K) = Fintype.card (Fin 3 × Fin n × Fin n) + Z.card := by
    rw [hZ]
    exact hCard
  obtain ⟨f,hf,hOpen⟩ := exists_principal_open_invertible_strictFDeriv_polynomial_coordinateSlice
    Z (schubertFrameParameterPolynomial S₀ K) hC
  refine ⟨f,hf,fun x y hy hxy ↦ ?_⟩
  have hz : ∀ i ∈ Z, x i = 0 := by
    apply (schubertPieriChildColumnEntries_zero_iff S₀ K hK k O hNotPivot hPrecedes x).mp
    intro r hr
    exact congrFun (congrArg Prod.snd hxy) ⟨r,hr⟩
  obtain ⟨J,hJ⟩ := hOpen x y hy (congrArg Prod.fst hxy) hz
  let e := childOmittedRowEquiv S₀ K hK k O hNotPivot hPrecedes
  let E : (Frames n × (Z → ℂ)) ≃L[ℂ] (Frames n × (O → ℂ)) :=
    (ContinuousLinearEquiv.refl ℂ (Frames n)).prodCongr
      (ContinuousLinearEquiv.piCongrLeft (R := ℂ) (fun _ : O ↦ ℂ) e.symm)
  refine ⟨J.trans E,?_⟩
  have hComp := E.toContinuousLinearMap.hasStrictFDerivAt.comp x hJ
  apply hComp.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  apply Prod.ext
  · rfl
  · funext r
    change Equiv.piCongrLeft (fun _ : O ↦ ℂ) e.symm (fun v : Z ↦ z v.val) r = _
    simp only [Equiv.piCongrLeft_apply,eq_rec_constant,Equiv.symm_symm]
    exact (eval_schubertPieriChildRowVariable S₀ K hK k O hNotPivot hPrecedes z r).symm

end QtSelection.LR.Horn
