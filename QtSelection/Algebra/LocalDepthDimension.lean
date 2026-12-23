import QtSelection.Algebra.IdealGrade
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Regular.Flat

/-!
# Depth and dimension of Noetherian local rings
-/

open CategoryTheory Ideal Pointwise RingTheory.Sequence

namespace QtSelection.Algebra

universe u

variable {R S M : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A finite module admits a regular list of any length bounded by its local depth. -/
theorem exists_regular_list_of_le_localDepth [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] {d : ℕ}
    (hd : (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M)) :
    ∃ rs : List R, rs.length = d ∧ (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
      IsRegular M rs := by
  apply ((ModuleCat.exists_isRegular_tfae (IsLocalRing.maximalIdeal R) d
    (ModuleCat.of R M) (ideal_smul_top_lt_top_of_ne_top IsPrime.ne_top')).out 2 4).mp
  intro i hi
  exact ModuleCat.subsingleton_ext_of_lt_depth
    ((by exact_mod_cast hi : (i : ℕ∞) < d).trans_le hd)

/-- The length of a regular list in a Noetherian local ring is at most its dimension. -/
theorem length_le_ringKrullDim_of_isRegular (rs : List R) (hrs : IsRegular R rs) :
    (rs.length : WithBot ℕ∞) ≤ ringKrullDim R := by
  have hProper : (ofList rs : Ideal R) ≠ ⊤ := by
    intro h
    exact hrs.2 (by simp [h])
  let : Nontrivial (R ⧸ ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hProper
  calc
    (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ ofList rs) + rs.length := by
      simpa only [zero_add] using
        add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ ofList rs))
          (rs.length : WithBot ℕ∞)
    _ = ringKrullDim R := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hrs

/-- Local depth is at most Krull dimension. -/
theorem localDepth_le_ringKrullDim :
    (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) ≤ ringKrullDim R := by
  rw [IsLocalRing.depth_eq_sSup_length_isRegular, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  refine WithBot.coe_le_coe.mpr (sSup_le ?_)
  rintro _ ⟨rs, hrs, _, rfl⟩
  simpa [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] using
    (WithBot.coe_le_coe.mp (show (rs.length : WithBot ℕ∞) ≤ ↑(IsLocalRing.maximalIdeal R).height by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact length_le_ringKrullDim_of_isRegular rs hrs))

/-- A Noetherian local ring has finite dimension, which is a natural number. -/
theorem exists_nat_eq_ringKrullDim : ∃ d : ℕ, ringKrullDim R = d := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top_of_isPrime (I := IsLocalRing.maximalIdeal R))
  exact ⟨d, by exact_mod_cast hd.symm⟩

/-- Cohen–Macaulayness ascends along flat local maps of equal dimension. -/
theorem localDepth_eq_ringKrullDim_of_flat [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S] [IsLocalHom (algebraMap R S)]
    (hdim : ringKrullDim S = ringKrullDim R)
    (hCM : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R) :
    (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) = ringKrullDim S := by
  obtain ⟨d, hd⟩ := exists_nat_eq_ringKrullDim (R := R)
  have hdepth : (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R R) := by
    apply WithBot.coe_le_coe.mp
    rw [hCM, hd]
    norm_cast
  obtain ⟨rs, hlen, hmem, hrs⟩ := exists_regular_list_of_le_localDepth hdepth
  have hmem' : ∀ s ∈ rs.map (algebraMap R S), s ∈ IsLocalRing.maximalIdeal S := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact IsLocalRing.map_maximalIdeal_le (algebraMap R S) (Ideal.mem_map_of_mem _ (hmem r hr))
  have hrs' := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (M := S) hmem').mpr hrs.1.of_flat
  have hLower := le_idealDepth_of_regular_list
    (ideal_smul_top_lt_top_of_ne_top (R := S) (M := S) IsPrime.ne_top') hrs' hmem'
  apply le_antisymm localDepth_le_ringKrullDim
  rw [hdim, hd]
  exact_mod_cast (show (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of S S) by
    simpa [IsLocalRing.depth, hlen] using hLower)


/-- Local depth of a finite module agrees over a surjective local scalar map. -/
theorem localDepth_eq_of_surjective [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite R M] [Module.Finite S M] [Nontrivial M]
    (hf : Function.Surjective (algebraMap R S)) :
    IsLocalRing.depth (ModuleCat.of R M) = IsLocalRing.depth (ModuleCat.of S M) := by
  rw [IsLocalRing.depth_eq_sSup_length_isRegular, IsLocalRing.depth_eq_sSup_length_isRegular]
  have hmap (rs : List R) : (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ↔
      ∀ s ∈ rs.map (algebraMap R S), s ∈ IsLocalRing.maximalIdeal S := by
    simp only [List.forall_mem_map]
    change (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ↔
      ∀ r ∈ rs, r ∈ (IsLocalRing.maximalIdeal S).comap (algebraMap R S)
    rw [IsLocalRing.maximalIdeal_comap]
  have hreg (rs : List R) (hmem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) :
      IsRegular M rs ↔ IsRegular M (rs.map (algebraMap R S)) := by
    rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem,
      IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal ((hmap rs).mp hmem),
      isWeaklyRegular_map_algebraMap_iff S]
  congr 1
  ext d
  constructor
  · rintro ⟨rs, hrs, hmem, rfl⟩
    exact ⟨rs.map (algebraMap R S), (hreg rs hmem).mp hrs, (hmap rs).mp hmem, by simp⟩
  · rintro ⟨ss, hss, hmem, rfl⟩
    obtain ⟨lift, hlift⟩ := hf.hasRightInverse
    obtain ⟨rs, rfl⟩ : ∃ rs, List.map (algebraMap R S) rs = ss :=
      ⟨ss.map lift, by rw [List.map_map, hlift.id, List.map_id]⟩
    exact ⟨rs, (hreg rs ((hmap rs).mpr hmem)).mpr hss, (hmap rs).mpr hmem, by simp⟩

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Quotienting by a module-regular list lowers a depth bound by at most its length. -/
theorem le_idealDepth_quotient_of_isRegular [AddCommGroup M] [Module R M]
    (I : Ideal R) (rs : List R) (hrs : IsRegular M rs) {d : ℕ}
    (hd : ((d + rs.length : ℕ) : ℕ∞) ≤ I.depth (ModuleCat.of R M)) :
    (d : ℕ∞) ≤ I.depth (ModuleCat.of R (M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M)))) := by
  induction rs generalizing M with
  | nil =>
    rw [Ideal.ofList_nil, Submodule.bot_smul, I.depth_eq_of_iso
      (Submodule.quotEquivOfEqBot (⊥ : Submodule R M) rfl).toModuleIso]
    simpa using hd
  | cons r rs ih =>
    obtain ⟨hr, hrs'⟩ := (isRegular_cons_iff M r rs).mp hrs
    rw [I.depth_eq_of_iso (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).toModuleIso]
    exact ih (M := QuotSMulTop r M) hrs' (le_idealDepth_quotSMulTop hr
      (by simpa only [List.length_cons, Nat.cast_succ, Nat.cast_add, add_assoc] using hd))

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- The ideal generated by a ring-regular list is proper. -/
theorem ofList_ne_top_of_isRegular (rs : List R) (hrs : IsRegular R rs) :
    (Ideal.ofList rs : Ideal R) ≠ ⊤ := by
  intro h
  exact hrs.2 (by simp [h])

/-- A quotient of a Cohen–Macaulay local ring by a regular sequence is Cohen–Macaulay. -/
theorem localDepth_eq_ringKrullDim_quotient_of_isRegular
    (rs : List R) (hrs : IsRegular R rs)
    (hCM : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R) :
    let I : Ideal R := Ideal.ofList rs
    let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ofList_ne_top_of_isRegular rs hrs)
    let _ : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
    (IsLocalRing.depth (ModuleCat.of (R ⧸ I) (R ⧸ I)) : WithBot ℕ∞) =
      ringKrullDim (R ⧸ I) := by
  dsimp only
  let I : Ideal R := Ideal.ofList rs
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ofList_ne_top_of_isRegular rs hrs)
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap R (R ⧸ I)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨d, hd⟩ := exists_nat_eq_ringKrullDim (R := R ⧸ I)
  have hdepth : ((d + rs.length : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R R) := by
    apply WithBot.coe_le_coe.mp
    rw [hCM, ← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hrs]
    change _ ≤ ringKrullDim (R ⧸ I) + rs.length
    rw [hd, Nat.cast_add]
    norm_cast
  have hQ := le_idealDepth_quotient_of_isRegular (IsLocalRing.maximalIdeal R) rs hrs hdepth
  have heq : I • (⊤ : Submodule R R) = I := by simp
  have hLow : (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R (R ⧸ I)) := by
    change (d : ℕ∞) ≤ (IsLocalRing.maximalIdeal R).depth (ModuleCat.of R (R ⧸ I))
    rw [← (IsLocalRing.maximalIdeal R).depth_eq_of_iso
      (Submodule.quotEquivOfEq _ _ heq).toModuleIso]
    exact hQ
  apply le_antisymm localDepth_le_ringKrullDim
  rw [hd, ← localDepth_eq_of_surjective (R := R) (S := R ⧸ I) (M := R ⧸ I)
    Ideal.Quotient.mk_surjective]
  exact_mod_cast hLow

end QtSelection.Algebra
