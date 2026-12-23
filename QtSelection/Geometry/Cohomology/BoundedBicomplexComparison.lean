import QtSelection.Geometry.Cohomology.BoundedBicomplexTotal
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Exactness and comparison of bounded bicomplex totals

The total functor sends bounded termwise short exact sequences to short
exact sequences. The total of a degreewise injection or surjection that
is a columnwise quasi-isomorphism is therefore a quasi-isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R]

local notation "c" => ComplexShape.up ℤ
private abbrev moduleBicomplexTotalFunctor (R : Type u) [CommRing R] :=
  totalFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
local notation "T" => moduleBicomplexTotalFunctor R

section Maps

variable {K L : HomologicalComplex₂ (ModuleCat.{u} R) c c} (φ : K ⟶ L)

@[reassoc]
theorem totalColumnInclusion_map (n i : ℤ) :
    totalColumnInclusion K n i ≫ (total.map φ c).f n =
      (φ.f i).f (n - i) ≫ totalColumnInclusion L n i :=
  K.ιTotal_map L φ c i (n - i) n _

@[reassoc]
theorem total_map_totalColumnProjection (n i : ℤ) :
    (total.map φ c).f n ≫ totalColumnProjection L n i =
      totalColumnProjection K n i ≫ (φ.f i).f (n - i) := by
  apply HomologicalComplex₂.total.hom_ext c
  intro p q hpq
  have hq : q = n - p := by change p + q = n at hpq; omega
  subst q
  change totalColumnInclusion K n p ≫ _ = totalColumnInclusion K n p ≫ _
  rw [totalColumnInclusion_map_assoc]
  by_cases h : p = i
  · subst p
    simp
  · rw [totalColumnInclusion_projection_of_ne L h, comp_zero,
      totalColumnInclusion_projection_of_ne_assoc K h, zero_comp]

private theorem total_map_component_apply (n i : ℤ) (x : (K.total c).X n) :
    totalColumnProjection L n i ((total.map φ c).f n x) =
      (φ.f i).f (n - i) (totalColumnProjection K n i x) :=
  congrArg (fun f : (K.total c).X n ⟶ (L.X i).X (n - i) => f x)
    (total_map_totalColumnProjection φ n i)

private theorem total_map_inclusion_apply (n i : ℤ) (x : (K.X i).X (n - i)) :
    (total.map φ c).f n (totalColumnInclusion K n i x) =
      totalColumnInclusion L n i ((φ.f i).f (n - i) x) :=
  congrArg (fun f : (K.X i).X (n - i) ⟶ (L.total c).X n => f x)
    (totalColumnInclusion_map φ n i)

private theorem total_map_mem_range (a b n : ℤ)
    (hL : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((L.X i).X j))
    (x : (L.total c).X n)
    (hx : ∀ i ∈ Finset.Icc a b, ∃ y : (K.X i).X (n - i),
      (φ.f i).f (n - i) y = totalColumnProjection L n i x) :
    ∃ y : (K.total c).X n, (total.map φ c).f n y = x := by
  classical
  choose y hy using hx
  refine ⟨∑ i ∈ (Finset.Icc a b).attach, totalColumnInclusion K n i.val (y i.val i.property), ?_⟩
  rw [map_sum]
  simp_rw [total_map_inclusion_apply, hy]
  exact (Finset.sum_attach _ (fun i : ℤ =>
    totalColumnInclusion L n i (totalColumnProjection L n i x))).trans
    (totalColumn_decomposition_apply L a b n hL x).symm

private theorem total_map_injective (a b n : ℤ)
    (hK : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((K.X i).X j))
    (hφ : ∀ i ∈ Finset.Icc a b, Function.Injective ((φ.f i).f (n - i))) :
    Function.Injective ((total.map φ c).f n) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply total_eq_zero_of_columnProjection K a b n hK (x - y)
  intro i hi
  rw [map_sub]
  apply sub_eq_zero.mpr
  apply hφ i hi
  rw [← total_map_component_apply, ← total_map_component_apply, hxy]

end Maps

instance totalModuleBicomplexFunctor_additive : (T).Additive where
  map_add {K L} φ ψ := by
    ext n : 1
    apply HomologicalComplex₂.total.hom_ext c
    intro p q hpq
    change K.ιTotal c p q n hpq ≫ (total.map (φ + ψ) c).f n =
      K.ιTotal c p q n hpq ≫ ((total.map φ c).f n + (total.map ψ c).f n)
    rw [Preadditive.comp_add, ιTotal_map K L (φ + ψ), ιTotal_map K L φ, ιTotal_map K L ψ]
    change ((φ.f p).f q + (ψ.f p).f q) ≫ L.ιTotal c p q n hpq = _
    rw [Preadditive.add_comp]

/-- A bounded termwise short exact sequence remains short exact after
totalization. -/
theorem boundedBicomplexTotal_shortExact
    (S : ShortComplex (HomologicalComplex₂ (ModuleCat.{u} R) c c)) (hS : S.ShortExact) (a b : ℤ)
    (h₁ : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((S.X₁.X i).X j))
    (h₂ : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((S.X₂.X i).X j))
    (h₃ : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((S.X₃.X i).X j)) :
    (S.map T).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact (S.map T)).2
  intro n
  let U := (S.map T).map (HomologicalComplex.eval _ c n)
  have hs (i j : ℤ) :
      ((S.map (HomologicalComplex.eval _ c i)).map (HomologicalComplex.eval _ c j)).ShortExact :=
    ((hS.map_of_exact (HomologicalComplex.eval _ c i)).map_of_exact (HomologicalComplex.eval _ c j))
  refine ShortComplex.ShortExact.mk' (S := U) ?_ ?_ ?_
  · apply (ShortComplex.moduleCat_exact_iff U).2
    intro x hx
    change (S.X₂.total c).X n at x
    change (total.map S.g c).f n x = 0 at hx
    change ∃ y, (total.map S.f c).f n y = x
    apply total_map_mem_range S.f a b n h₂ x
    intro i _
    have hz : (S.g.f i).f (n - i) (totalColumnProjection S.X₂ n i x) = 0 := by
      exact (total_map_component_apply S.g n i x).symm.trans (by rw [hx, map_zero])
    exact (ShortComplex.moduleCat_exact_iff _).mp (hs i (n - i)).exact _ hz
  · apply (ModuleCat.mono_iff_injective U.f).2
    change Function.Injective ((total.map S.f c).f n)
    exact total_map_injective S.f a b n h₁ fun i _ => (hs i (n - i)).moduleCat_injective_f
  · apply (ModuleCat.epi_iff_surjective U.g).2
    change Function.Surjective ((total.map S.g c).f n)
    intro x
    exact total_map_mem_range S.g a b n h₃ x fun i _ => (hs i (n - i)).moduleCat_surjective_g _

private theorem boundedBicomplexTotal_shortExact_of_middle
    (S : ShortComplex (HomologicalComplex₂ (ModuleCat.{u} R) c c)) (hS : S.ShortExact) (a b : ℤ)
    (h₂ : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((S.X₂.X i).X j)) :
    (S.map T).ShortExact := by
  have hs (i j : ℤ) :
      ((S.map (HomologicalComplex.eval _ c i)).map (HomologicalComplex.eval _ c j)).ShortExact :=
    ((hS.map_of_exact (HomologicalComplex.eval _ c i)).map_of_exact (HomologicalComplex.eval _ c j))
  apply boundedBicomplexTotal_shortExact S hS a b _ h₂ _
  · intro i hi j
    let U := (S.map (HomologicalComplex.eval _ c i)).map (HomologicalComplex.eval _ c j)
    let _ : Mono U.f := (hs i j).mono_f
    exact IsZero.of_mono U.f (h₂ i hi j)
  · intro i hi j
    let U := (S.map (HomologicalComplex.eval _ c i)).map (HomologicalComplex.eval _ c j)
    let _ : Epi U.g := (hs i j).epi_g
    exact IsZero.of_epi U.g (h₂ i hi j)

private theorem boundedTotal_isZero_homology (K : HomologicalComplex₂ (ModuleCat.{u} R) c c)
    (a b : ℤ) (hK : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((K.X i).X j))
    (hCol : ∀ i j, (K.X i).ExactAt j) (j : ℤ) :
    IsZero ((K.total c).homology j) := by
  apply ((K.total c).exactAt_iff_isZero_homology j).1
  have hj : j - 1 + 1 = j := by omega
  simpa only [hj] using boundedBicomplexTotal_exactAt K a b (j - 1) hK hCol

variable {K L : HomologicalComplex₂ (ModuleCat.{u} R) c c} (φ : K ⟶ L)

/-- Columnwise quasi-isomorphisms that are epimorphisms induce
quasi-isomorphisms of bounded total complexes. -/
theorem boundedBicomplexTotal_quasiIso_of_epi [Epi φ] (a b : ℤ)
    (hK : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((K.X i).X j))
    (hφ : ∀ i, QuasiIso (φ.f i)) : QuasiIso (total.map φ c) := by
  let S := ShortComplex.kernelSequence φ
  let _ : Epi S.g := inferInstanceAs (Epi φ)
  have hS : S.ShortExact := ⟨ShortComplex.kernelSequence_exact φ⟩
  let U := S.map T
  have hU : U.ShortExact := boundedBicomplexTotal_shortExact_of_middle S hS a b hK
  have hcol (i j : ℤ) : (S.X₁.X i).ExactAt j := by
    let V := S.map (HomologicalComplex.eval _ c i)
    have hV : V.ShortExact := hS.map_of_exact (HomologicalComplex.eval _ c i)
    let _ : QuasiIso V.g := hφ i
    exact hV.exactAt_X₁ j inferInstance (fun _ _ => inferInstance)
  have hbound (i : ℤ) (hi : i ∉ Finset.Icc a b) (j : ℤ) : IsZero ((S.X₁.X i).X j) := by
    let V := (S.map (HomologicalComplex.eval _ c i)).map (HomologicalComplex.eval _ c j)
    have hV : V.ShortExact :=
      (hS.map_of_exact (HomologicalComplex.eval _ c i)).map_of_exact (HomologicalComplex.eval _ c j)
    let _ : Mono V.f := hV.mono_f
    exact IsZero.of_mono V.f (hK i hi j)
  have hz (j : ℤ) : IsZero (U.X₁.homology j) :=
    boundedTotal_isZero_homology S.X₁ a b hbound hcol j
  change QuasiIso U.g
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hRel : (c).Rel n (n + 1) := rfl
  let _ : Mono (HomologicalComplex.homologyMap U.g n) :=
    (hU.homology_exact₂ n).mono_g ((hz n).eq_of_src _ _)
  let _ : Epi (HomologicalComplex.homologyMap U.g n) :=
    (hU.homology_exact₃ n (n + 1) hRel).epi_f ((hz (n + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Columnwise quasi-isomorphisms that are monomorphisms induce
quasi-isomorphisms of bounded total complexes. -/
theorem boundedBicomplexTotal_quasiIso_of_mono [Mono φ] (a b : ℤ)
    (hL : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((L.X i).X j))
    (hφ : ∀ i, QuasiIso (φ.f i)) : QuasiIso (total.map φ c) := by
  let S := ShortComplex.cokernelSequence φ
  let _ : Mono S.f := inferInstanceAs (Mono φ)
  have hS : S.ShortExact := ⟨ShortComplex.cokernelSequence_exact φ⟩
  let U := S.map T
  have hU : U.ShortExact := boundedBicomplexTotal_shortExact_of_middle S hS a b hL
  have hcol (i j : ℤ) : (S.X₃.X i).ExactAt j := by
    let V := S.map (HomologicalComplex.eval _ c i)
    have hV : V.ShortExact := hS.map_of_exact (HomologicalComplex.eval _ c i)
    let _ : QuasiIso V.f := hφ i
    exact hV.exactAt_X₃ j inferInstance (fun _ _ => inferInstance)
  have hbound (i : ℤ) (hi : i ∉ Finset.Icc a b) (j : ℤ) : IsZero ((S.X₃.X i).X j) := by
    let V := (S.map (HomologicalComplex.eval _ c i)).map (HomologicalComplex.eval _ c j)
    have hV : V.ShortExact :=
      (hS.map_of_exact (HomologicalComplex.eval _ c i)).map_of_exact (HomologicalComplex.eval _ c j)
    let _ : Epi V.g := hV.epi_g
    exact IsZero.of_epi V.g (hL i hi j)
  have hz (j : ℤ) : IsZero (U.X₃.homology j) :=
    boundedTotal_isZero_homology S.X₃ a b hbound hcol j
  change QuasiIso U.f
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hRel : (c).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  let _ : Mono (HomologicalComplex.homologyMap U.f n) :=
    (hU.homology_exact₁ (n - 1) n hRel).mono_g ((hz (n - 1)).eq_of_src _ _)
  let _ : Epi (HomologicalComplex.homologyMap U.f n) :=
    (hU.homology_exact₂ n).epi_f ((hz n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end QtSelection.Geometry.Cohomology
