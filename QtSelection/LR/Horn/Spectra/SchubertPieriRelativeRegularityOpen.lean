import QtSelection.LR.Horn.Spectra.SchubertPieriRelativeGenericExactness
import QtSelection.LR.Horn.Spectra.SchubertPieriChildRelativeEquation

/-!
# Common exactness and regularity for relative Pieri branches

The first changed pivot survives on every nonempty child. The omitted rows
are distinct free coefficients of its column. A finite collection of branches
therefore has a single retained-frame principal open on which each solution
has exact positions and invertible augmented derivative.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Planes (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

variable {n p : ℕ}

/-- The normalized changed entry rules out a zero slice when its
pivot row is omitted. -/
theorem pieriChildProjection_pivot_not_omitted
    (S : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
    (k : Fin p) (r : Fin n) (hr : (K 1).orderEmbOfFin (hK 1) k = r.rev)
    (O : Finset (Fin n)) (x : SchubertFrameVariable S K → ℂ) (y : Frames n)
    (hZero : schubertPieriChildProjection S K hK k O x = (y,0)) : r ∉ O := by
  intro hO
  let B := (schubertFrameImageColumnPolynomial S K hK 1).map (MvPolynomial.eval x)
  let v (u : SchubertFreeEntry (K 1)) : SchubertFrameVariable S K := Sum.inr ⟨1,Sum.inl u⟩
  have hNorm := eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) v x
  have hDiag := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M k k) hNorm
  simp only [Matrix.one_apply_eq] at hDiag
  change B ((K 1).orderEmbOfFin (hK 1) k) k = 1 at hDiag
  rw [hr] at hDiag
  have hz : B r.rev k = 0 := congrFun (congrArg Prod.snd hZero) ⟨r,hO⟩
  exact zero_ne_one (hz.symm.trans hDiag)

/-- Above a surviving changed pivot, every additional omitted row
reads one free entry in its normalized column. -/
theorem pieriChildOmittedRows_free_of_surviving
    (K : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
    (a c : Fin p → Fin n) (hc : StrictAnti c) (k : Fin p)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ c) k)
    (hWord : K 1 = pieriWordHeadPositions c) (O : Finset (Fin n))
    (hDisjoint : Disjoint (Finset.univ.image a) O) (hAbove : ∀ r ∈ O, c k < r) :
    (∀ r ∈ O, r.rev ∉ K 1) ∧ ∀ r ∈ O, r.rev < (K 1).orderEmbOfFin (hK 1) k := by
  have hOrder : (K 1).orderEmbOfFin (hK 1) = fun i ↦ (c i).rev := by
    symm
    apply Finset.orderEmbOfFin_unique (hK 1)
    · intro i
      rw [hWord]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · intro i j hij
      exact Fin.rev_lt_rev.mpr (hc hij)
  refine ⟨fun r hr hPivot ↦ ?_,fun r hr ↦ ?_⟩
  · rw [hWord] at hPivot
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hPivot
    have he : c i = r := Fin.rev_injective hi
    by_cases hik : i < k
    · have hc' : c i = a i := Fin.ext (hFirst.2 i hik).symm
      exact (Finset.disjoint_left.mp hDisjoint) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hc'.symm.trans he⟩) hr
    · exact ((hc.antitone (le_of_not_gt hik)).trans_lt (hAbove r hr)).ne he
  · rw [congrFun hOrder k]
    exact Fin.rev_lt_rev.mpr (hAbove r hr)

/-- At every retained frame in one principal open, each member of a finite
family of relative branches has exact geometric positions and regular
augmented frame equations. -/
theorem exists_principal_open_pieriRelativeFamilyRegularity
    {β : Type*} [Fintype β] (hp : p ≤ n) (a : Fin p → Fin n) (ha : StrictAnti a)
    (K : β → Fin 3 → Finset (Fin n)) (hK : ∀ t j, (K t j).card = p)
    (c : β → Fin p → Fin n) (k : β → Fin p) (O : β → Finset (Fin n))
    (hWord : ∀ t, K t 1 = pieriWordHeadPositions (c t))
    (hInter : ∀ t, PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ c t))
    (hFirst : ∀ t, FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ c t) (k t))
    (hDisjoint : ∀ t, Disjoint (Finset.univ.image a) (O t))
    (hAbove : ∀ (t : β) (i : Fin p) (r : Fin n), c t i ≤ r → r ∉ (Finset.univ.image a) ∪ O t →
      ∀ o ∈ O t, c t i < o)
    (hDim : ∀ t, Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) (K t)) =
      Fintype.card (Fin 3 × Fin n × Fin n) + (O t).card) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 → ∀ t,
        (∀ j, (parameterFrameMatrix y j).det ≠ 0) ∧
        (∀ w : Planes n p, (w,y) ∈ headFlagIncidenceSet (K t) p →
          ((((grassmannianCoordinatePlane w).map (parameterFrameMatrix y 1).mulVecLin).map
              (pieriReverseRead n) ⊓ pieriTail ℂ n (c t (k t)).val) ⊓
            flagCoordinateSubspace ((Finset.univ.image a) ∪ O t)ᶜ ≠ ⊥) →
          flagPosition (grassmannianCoordinatePlane w) (coordinateHead n) = terminalSchubertReference n p ∧
          ∀ j, flagPosition ((grassmannianCoordinatePlane w).map (parameterFrameMatrix y j).mulVecLin)
            (coordinateHead n) = K t j) ∧
        (∀ x : SchubertFrameVariable (terminalSchubertReference n p) (K t) → ℂ,
          schubertPieriChildProjection (terminalSchubertReference n p) (K t) (hK t) (k t) (O t) x = (y,0) →
          ∃ D : (SchubertFrameVariable (terminalSchubertReference n p) (K t) → ℂ) ≃L[ℂ] (Frames n × (O t → ℂ)),
            HasStrictFDerivAt (schubertPieriChildProjection (terminalSchubertReference n p) (K t) (hK t) (k t) (O t))
              (D : (SchubertFrameVariable (terminalSchubertReference n p) (K t) → ℂ) →L[ℂ] (Frames n × (O t → ℂ))) x) := by
  classical
  let S := terminalSchubertReference n p
  have hExact (t : β) := exists_principal_open_exact_pieriRelativeIncidence (K t) (hK t) hp a (c t) ha
    (hWord t) (hInter t) (O t) (hDisjoint t) (hAbove t) (hDim t) (c t (k t)).val
  choose f hf hF using hExact
  have hEach (t : β) : ∃ g : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, g ≠ 0 ∧
      ∀ (x : SchubertFrameVariable S (K t) → ℂ) (y : Frames n), MvPolynomial.eval y g ≠ 0 →
        schubertPieriChildProjection S (K t) (hK t) (k t) (O t) x = (y,0) →
        ∃ D : (SchubertFrameVariable S (K t) → ℂ) ≃L[ℂ] (Frames n × (O t → ℂ)),
          HasStrictFDerivAt (schubertPieriChildProjection S (K t) (hK t) (k t) (O t))
            (D : (SchubertFrameVariable S (K t) → ℂ) →L[ℂ] (Frames n × (O t → ℂ))) x := by
    have hc : StrictAnti (c t) := fun _ _ h ↦ (hInter t).strictAnti h
    by_cases hSurvive : c t (k t) ∉ O t
    · have hOriginal : c t (k t) ∉ Finset.univ.image a :=
        Finset.mem_compl.mp (firstPieriChange_mem_original_complement a (c t) ha (hInter t) (hFirst t))
      have hNo : c t (k t) ∉ (Finset.univ.image a) ∪ O t := fun hm ↦
        (Finset.mem_union.mp hm).elim hOriginal hSurvive
      have hAbove' := hAbove t (k t) (c t (k t)) le_rfl hNo
      obtain ⟨hNotPivot,hPrecedes⟩ := pieriChildOmittedRows_free_of_surviving (K t) (hK t)
        a (c t) hc (k t) (hFirst t) (hWord t) (O t) (hDisjoint t) hAbove'
      exact exists_principal_open_invertible_strictFDeriv_schubertPieriChildProjection S
        (K t) (hK t) (k t) (O t) hNotPivot hPrecedes (hDim t)
    · refine ⟨1,one_ne_zero,fun x y _ hZero ↦ ?_⟩
      have hOrder : (K t 1).orderEmbOfFin (hK t 1) = fun i ↦ (c t i).rev := by
        symm
        apply Finset.orderEmbOfFin_unique (hK t 1)
        · intro i
          rw [hWord t]
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
        · intro i j hij
          exact Fin.rev_lt_rev.mpr (hc hij)
      exact (hSurvive (pieriChildProjection_pivot_not_omitted S (K t) (hK t) (k t) (c t (k t))
        (congrFun hOrder (k t)) (O t) x y hZero)).elim
  choose g hg hG using hEach
  refine ⟨∏ t, f t * g t,Finset.prod_ne_zero_iff.mpr (fun t _ ↦ mul_ne_zero (hf t) (hg t)),fun y hy t ↦ ?_⟩
  rw [map_prod] at hy
  have hBoth := Finset.prod_ne_zero_iff.mp hy t (Finset.mem_univ t)
  rw [map_mul] at hBoth
  obtain ⟨hDet,hPositions⟩ := hF t y (mul_ne_zero_iff.mp hBoth).1
  exact ⟨hDet,hPositions,fun x hx ↦ hG t x y (mul_ne_zero_iff.mp hBoth).2 hx⟩

end QtSelection.LR.Horn
