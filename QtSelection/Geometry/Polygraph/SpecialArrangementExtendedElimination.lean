import QtSelection.Geometry.Polygraph.CommonArrangementUniqueSection

/-!
# Partial elimination for an extended arrangement ideal

Eliminating a special-arrangement relation with an imposed ground
arrangement lands in the ideal of the common coordinate cuts. Whenever
those cuts give the scheme-theoretic intersection and the original
elimination equality holds, this gives the extended elimination identity
used in Haiman's Lemma 4.9.6.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing R ι κ
local notation "B" => OrderedRing R ι

private theorem eraseHorizontal_eval₂_specialArrangement {f : κ → ι} {T : Finset ι} {j : ι}
    (hj : j ∈ T) (p : Polynomial A) :
    eraseHorizontal R ι T (specialArrangementEval R ι κ f j p) =
      p.eval₂ ((eraseHorizontal R ι T).comp (restrict R ι κ f)).toRingHom (MvPolynomial.X (j, true)) := by
  change (eraseHorizontal R ι T).toRingHom (p.eval₂
    ((eraseHorizontal R ι {j}).comp (restrict R ι κ f)).toRingHom (MvPolynomial.X (j, true))) = _
  rw [Polynomial.hom_eval₂]
  change p.eval₂ (((eraseHorizontal R ι T).comp ((eraseHorizontal R ι {j}).comp
    (restrict R ι κ f))).toRingHom) (eraseHorizontal R ι T (MvPolynomial.X (j, true))) = _
  rw [eraseHorizontal_vertical, ← AlgHom.comp_assoc,
    eraseHorizontal_comp_of_subset R ι (Finset.singleton_subset_iff.mpr hj)]

private theorem eraseHorizontal_comp_apply_of_subset {T U : Finset ι} (h : T ⊆ U) (b : B) :
    eraseHorizontal R ι U (eraseHorizontal R ι T b) = eraseHorizontal R ι U b :=
  DFunLike.congr_fun (eraseHorizontal_comp_of_subset R ι h) b

/-- A component of the reduced special arrangement with a ground cut imposed. -/
def ExtendedSpecialArrangementSection (m₀ : ℕ) (original original₀ : Finset ι)
    (added added₀ : Finset κ) :=
  {s : SpecialArrangementSection ι κ original added × ArrangementSection ι κ m₀ original₀ added₀ //
    s.1.val.1 = s.2.val.1}

/-- Impose the ground cut together with the distinguished horizontal coordinate. -/
def extendedSpecialArrangementSectionEval {m₀ : ℕ} {original original₀ : Finset ι}
    {added added₀ : Finset κ}
    (s : ExtendedSpecialArrangementSection ι κ m₀ original original₀ added added₀) : Polynomial A →+* B :=
  Polynomial.eval₂RingHom
    ((eraseHorizontal R ι ({s.val.1.val.2} ∪ s.val.2.val.2)).comp (restrict R ι κ s.val.1.val.1)).toRingHom
    (MvPolynomial.X (s.val.1.val.2, true))

/-- The reduced union with the common cuts imposed. -/
def reducedExtendedSpecialArrangementIdeal (m₀ : ℕ) (original original₀ : Finset ι)
    (added added₀ : Finset κ) : Ideal (Polynomial A) :=
  ⨅ s : ExtendedSpecialArrangementSection ι κ m₀ original original₀ added added₀,
    RingHom.ker (extendedSpecialArrangementSectionEval R ι κ s)

theorem reducedExtendedSpecialArrangementIdeal_isRadical [IsReduced R]
    (m₀ : ℕ) (original original₀ : Finset ι) (added added₀ : Finset κ) :
    Ideal.IsRadical (R := Polynomial A) (reducedExtendedSpecialArrangementIdeal R ι κ m₀ original original₀ added added₀) :=
  Ideal.isRadical_iInf _ fun s ↦ by
    intro p hp
    obtain ⟨d, hd⟩ := Ideal.mem_radical_iff.mp hp
    change extendedSpecialArrangementSectionEval R ι κ s p = 0
    apply IsNilpotent.eq_zero
    exact ⟨d, by rw [← map_pow]; exact hd⟩

theorem extendedSpecialArrangementIdeal_le_reduced (m₀ : ℕ) (original original₀ : Finset ι)
    (added added₀ : Finset κ) :
    specialArrangementIdeal R ι κ original added ⊔ (arrangementIdeal R ι κ m₀ original₀ added₀).map Polynomial.C ≤
      reducedExtendedSpecialArrangementIdeal R ι κ m₀ original original₀ added added₀ := by
  apply le_iInf
  intro s
  apply sup_le
  · intro p hp
    have h := (mem_specialArrangementIdeal_iff R ι κ original added _).mp hp s.val.1
    change (p.eval₂ ((eraseHorizontal R ι ({s.val.1.val.2} ∪ s.val.2.val.2)).comp
      (restrict R ι κ s.val.1.val.1)).toRingHom (MvPolynomial.X (s.val.1.val.2, true))) = 0
    rw [← eraseHorizontal_eval₂_specialArrangement R ι κ (Finset.mem_union_left _ (Finset.mem_singleton_self _)),
      h, map_zero]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    have h := (mem_arrangementIdeal_iff R ι κ m₀ original₀ added₀ a).mp ha s.val.2
    change eraseHorizontal R ι s.val.2.val.2 (restrict R ι κ s.val.2.val.1 a) = 0 at h
    rw [← s.property] at h
    change (Polynomial.C a).eval₂ _ _ = 0
    rw [Polynomial.eval₂_C]
    change eraseHorizontal R ι ({s.val.1.val.2} ∪ s.val.2.val.2) (restrict R ι κ s.val.1.val.1 a) = 0
    rw [← eraseHorizontal_comp_apply_of_subset R ι Finset.subset_union_right, h, map_zero]

/-- Bounded relations of the reduced common cuts vanish coefficientwise on the common arrangement. -/
theorem coeff_mem_commonArrangementIdeal_of_reducedExtendedRelation [IsDomain R]
    {m m₀ : ℕ} {original original₀ : Finset ι} {added added₀ : Finset κ} {p : Polynomial A}
    (hp : p ∈ reducedExtendedSpecialArrangementIdeal R ι κ m₀ original original₀ added added₀)
    (hd : p.natDegree < m) (d : ℕ) :
    p.coeff d ∈ commonArrangementIdeal m m₀ original original₀ added added₀ R := by
  classical
  apply Ideal.mem_iInf.mpr
  intro s
  let f := s.val.1.val.1
  let T := s.val.1.val.2
  let U := T ∪ s.val.2.val.2
  let E := (eraseHorizontal R ι U).comp (restrict R ι κ f)
  let q := p.map E.toRingHom
  let y (j : ι) : B := MvPolynomial.X (j, true)
  have hy : Function.Injective y := fun _ _ he ↦ congrArg Prod.fst (MvPolynomial.X_injective he)
  have hzero (j : ι) (hj : j ∈ T) : q.eval (y j) = 0 := by
    let t : SpecialArrangementSection ι κ original added :=
      ⟨(f, j), s.val.1.property.1 hj, fun hn ↦
        (Finset.disjoint_left.mp s.val.1.property.2.1) hj hn⟩
    let u : ExtendedSpecialArrangementSection ι κ m₀ original original₀ added added₀ :=
      ⟨(t, s.val.2), s.property⟩
    let W := ({j} : Finset ι) ∪ s.val.2.val.2
    have hW : W ⊆ U := Finset.union_subset_union (Finset.singleton_subset_iff.mpr hj) (fun _ h ↦ h)
    have he : p.eval₂ ((eraseHorizontal R ι W).comp (restrict R ι κ f)).toRingHom (y j) = 0 :=
      Ideal.mem_iInf.mp hp u
    have h := congrArg (eraseHorizontal R ι U).toRingHom he
    rw [Polynomial.hom_eval₂, map_zero] at h
    change p.eval₂ (((eraseHorizontal R ι U).comp ((eraseHorizontal R ι W).comp
      (restrict R ι κ f))).toRingHom) (eraseHorizontal R ι U (MvPolynomial.X (j, true))) = 0 at h
    rw [eraseHorizontal_vertical, ← AlgHom.comp_assoc, eraseHorizontal_comp_of_subset R ι hW] at h
    rw [Polynomial.eval_map]
    exact h
  have hq : q = 0 := by
    by_contra hn
    have hroots : (T.image y).val ⊆ q.roots := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      exact (Polynomial.mem_roots hn).mpr (hzero j hj)
    have hc := Polynomial.card_le_degree_of_subset_roots hroots
    rw [Finset.card_image_of_injective _ hy] at hc
    exact (not_lt_of_ge (s.val.1.property.2.2.trans (hc.trans Polynomial.natDegree_map_le))) hd
  have h := congrArg (fun r : Polynomial B ↦ r.coeff d) hq
  change E.toRingHom (p.coeff d) = 0
  simpa only [q, Polynomial.coeff_map, Polynomial.coeff_zero] using h

theorem reducedExtendedSpecialArrangement_partialEliminationIdeal_le_common [IsDomain R]
    (m m₀ : ℕ) (original original₀ : Finset ι) (added added₀ : Finset κ) :
    partialEliminationIdeal (reducedExtendedSpecialArrangementIdeal R ι κ m₀ original original₀ added added₀) m ≤
      commonArrangementIdeal m m₀ original original₀ added added₀ R := by
  cases m with
  | zero => simp
  | succ d =>
    intro a ha
    obtain ⟨p, hp, hd, rfl⟩ := mem_partialEliminationIdeal_succ.mp ha
    exact coeff_mem_commonArrangementIdeal_of_reducedExtendedRelation R ι κ hp (Nat.lt_succ_of_le hd) d

/-- Each coefficient of a bounded relation with an imposed ground arrangement vanishes on the common cuts. -/
theorem coeff_mem_commonArrangementIdeal_of_extendedRelation [IsDomain R]
    {m m₀ : ℕ} {original original₀ : Finset ι} {added added₀ : Finset κ} {p : Polynomial A}
    (hp : p ∈ specialArrangementIdeal R ι κ original added ⊔
      (arrangementIdeal R ι κ m₀ original₀ added₀).map Polynomial.C)
    (hd : p.natDegree < m) (d : ℕ) :
    p.coeff d ∈ commonArrangementIdeal m m₀ original original₀ added added₀ R :=
  coeff_mem_commonArrangementIdeal_of_reducedExtendedRelation R ι κ
    (extendedSpecialArrangementIdeal_le_reduced R ι κ m₀ original original₀ added added₀ hp) hd d

/-- The extended partial elimination ideal is contained in the common arrangement ideal. -/
theorem extendedSpecialArrangement_partialEliminationIdeal_le_common [IsDomain R]
    (m m₀ : ℕ) (original original₀ : Finset ι) (added added₀ : Finset κ) :
    partialEliminationIdeal (specialArrangementIdeal R ι κ original added ⊔
      (arrangementIdeal R ι κ m₀ original₀ added₀).map Polynomial.C) m ≤
      commonArrangementIdeal m m₀ original original₀ added added₀ R := by
  cases m with
  | zero => simp
  | succ d =>
    intro a ha
    obtain ⟨p, hp, hd, rfl⟩ := mem_partialEliminationIdeal_succ.mp ha
    exact coeff_mem_commonArrangementIdeal_of_extendedRelation R ι κ hp (Nat.lt_succ_of_le hd) d

/-- Every positive-index elimination ideal of a relation ideal with an
imposed ground ideal contains that ground ideal. -/
theorem le_partialEliminationIdeal_sup_map_C {P : Type*} [CommRing P]
    (J : Ideal (Polynomial P)) (I : Ideal P) (d : ℕ) :
    I ≤ partialEliminationIdeal (J ⊔ I.map Polynomial.C) (d + 1) := by
  intro a ha
  apply monotone_partialEliminationIdeal _ (Nat.succ_le_succ (Nat.zero_le d))
  apply mem_partialEliminationIdeal_succ.mpr
  have h : I.map Polynomial.C ≤ J ⊔ I.map Polynomial.C := le_sup_right
  exact ⟨Polynomial.C a, h (Ideal.mem_map_of_mem Polynomial.C ha), by simp, Polynomial.coeff_C_zero⟩

end QtSelection.Geometry.Polygraph
