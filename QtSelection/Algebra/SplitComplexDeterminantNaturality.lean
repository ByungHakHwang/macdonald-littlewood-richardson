import QtSelection.Algebra.SplitComplexDeterminant

/-!
# Covariance of cancellation on a split determinant line
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

variable {R : Type*} [CommRing R]

section Cancellation

variable {P P' A A' B B' : Type*}
  [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
  [AddCommMonoid A] [Module R A] [AddCommMonoid A'] [Module R A']
  [AddCommMonoid B] [Module R B] [AddCommMonoid B'] [Module R B'] {p : ℕ}

private theorem topExteriorBasis_map (b : Basis (Fin p) R P) (u : P ≃ₗ[R] P') :
    exteriorMapEquiv p u (topExteriorBasis b ()) = topExteriorBasis (b.map u) () := by
  rw [topExteriorBasis_apply, topExteriorBasis_apply]
  change exteriorPower.map p u.toLinearMap (exteriorPower.ιMulti R p b) = _
  rw [exteriorPower.map_apply_ιMulti]
  rfl

private theorem exists_topExteriorBasis_tmul (b : Basis (Fin p) R P)
    (z : (⋀[R]^p P) ⊗[R] B) :
    ∃ c : B, z = (topExteriorBasis b) () ⊗ₜ[R] c := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    let t := topExteriorBasis b
    let a := t.repr x ()
    have hx : x = a • t () := by
      simpa [t, a] using (t.sum_repr x).symm
    exact ⟨a • y, by rw [hx, TensorProduct.smul_tmul, TensorProduct.tmul_smul]⟩
  | add z z' hz hz' =>
    obtain ⟨c, rfl⟩ := hz
    obtain ⟨c', rfl⟩ := hz'
    exact ⟨c + c', (TensorProduct.tmul_add _ _ _).symm⟩

/-- Cancelling a common determinant line commutes with change of basis on
that line and with commuting maps on the other two factors. -/
theorem cancelDeterminantLeft_natural (b : Basis (Fin p) R P) (b' : Basis (Fin p) R P')
    (u : P ≃ₗ[R] P') (a : A →ₗ[R] A') (c : B →ₗ[R] B')
    (e : (⋀[R]^p P) ⊗[R] A ≃ₗ[R] (⋀[R]^p P) ⊗[R] B)
    (e' : (⋀[R]^p P') ⊗[R] A' ≃ₗ[R] (⋀[R]^p P') ⊗[R] B')
    (h : ∀ z, e' (TensorProduct.map (exteriorMapEquiv p u).toLinearMap a z) =
      TensorProduct.map (exteriorMapEquiv p u).toLinearMap c (e z)) (x : A) :
    cancelDeterminantLeft b' e' (a x) = c (cancelDeterminantLeft b e x) := by
  obtain ⟨y, hy⟩ := exists_topExteriorBasis_tmul b (e ((topExteriorBasis b) () ⊗ₜ[R] x))
  have h₁ : cancelDeterminantLeft b e x = y := cancelDeterminantLeft_apply b e x y hy
  have h₂ := h ((topExteriorBasis b) () ⊗ₜ[R] x)
  rw [hy, TensorProduct.map_tmul, TensorProduct.map_tmul] at h₂
  simp only [LinearEquiv.coe_toLinearMap, topExteriorBasis_map] at h₂
  rw [cancelDeterminantLeft_basis_eq b' (b.map u), h₁]
  exact cancelDeterminantLeft_apply (b.map u) e' (a x) (c y) h₂

end Cancellation

section Split

variable {K K' M M' Q Q' : Type*}
  [AddCommGroup K] [Module R K] [AddCommGroup K'] [Module R K']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
  {n m : ℕ}

/-- The determinant isomorphism of a split exact sequence commutes with
an isomorphism that intertwines the splittings. -/
theorem splitDeterminantLineEquiv_natural
    (bK : Basis (Fin n) R K) (bK' : Basis (Fin n) R K')
    (bQ : Basis (Fin m) R Q) (bQ' : Basis (Fin m) R Q')
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[R] K' × Q')
    (u : K ≃ₗ[R] K') (f : M ≃ₗ[R] M') (v : Q ≃ₗ[R] Q')
    (h : ∀ x, f (e.symm x) = e'.symm ((u.prodCongr v) x))
    (x : (⋀[R]^n K) ⊗[R] (⋀[R]^m Q)) :
    splitDeterminantLineEquiv bK' bQ' e'
      (TensorProduct.map (exteriorPower.map n u.toLinearMap) (exteriorPower.map m v.toLinearMap) x) =
    exteriorPower.map (n + m) f.toLinearMap (splitDeterminantLineEquiv bK bQ e x) := by
  have h' : f.toLinearMap.comp e.symm.toLinearMap =
      e'.symm.toLinearMap.comp (u.toLinearMap.prodMap v.toLinearMap) := LinearMap.ext h
  have eq := splitDeterminantLineMap_natural n m e e' u.toLinearMap f.toLinearMap v.toLinearMap h'
  have hx := LinearMap.congr_fun eq.symm x
  change splitDeterminantLineMap n m e' _ = exteriorPower.map (n + m) f.toLinearMap
    (splitDeterminantLineMap n m e _) at hx
  change (splitDeterminantLineEquiv bK' bQ' e').toLinearMap _ =
    exteriorPower.map (n + m) f.toLinearMap ((splitDeterminantLineEquiv bK bQ e).toLinearMap _)
  simpa only [splitDeterminantLineEquiv_toLinearMap] using hx

/-- The inverse determinant isomorphism of a split exact sequence obeys
the same covariance with its arrows reversed. -/
theorem splitDeterminantLineEquiv_symm_natural
    (bK : Basis (Fin n) R K) (bK' : Basis (Fin n) R K')
    (bQ : Basis (Fin m) R Q) (bQ' : Basis (Fin m) R Q')
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[R] K' × Q')
    (u : K ≃ₗ[R] K') (f : M ≃ₗ[R] M') (v : Q ≃ₗ[R] Q')
    (h : ∀ x, f (e.symm x) = e'.symm ((u.prodCongr v) x))
    (x : ⋀[R]^(n + m) M) :
    (splitDeterminantLineEquiv bK' bQ' e').symm (exteriorPower.map (n + m) f.toLinearMap x) =
      TensorProduct.map (exteriorPower.map n u.toLinearMap) (exteriorPower.map m v.toLinearMap)
        ((splitDeterminantLineEquiv bK bQ e).symm x) := by
  apply (splitDeterminantLineEquiv bK' bQ' e').injective
  rw [LinearEquiv.apply_symm_apply,
    splitDeterminantLineEquiv_natural bK bK' bQ bQ' e e' u f v h, LinearEquiv.apply_symm_apply]

end Split

section Complex

variable {P P' DK DK' DI DI' DV DV' DW DW' DH DH' : Type*}
  [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
  [AddCommMonoid DK] [Module R DK] [AddCommMonoid DK'] [Module R DK']
  [AddCommMonoid DI] [Module R DI] [AddCommMonoid DI'] [Module R DI']
  [AddCommMonoid DV] [Module R DV] [AddCommMonoid DV'] [Module R DV']
  [AddCommMonoid DW] [Module R DW] [AddCommMonoid DW'] [Module R DW']
  [AddCommMonoid DH] [Module R DH] [AddCommMonoid DH'] [Module R DH'] {p : ℕ}

local notation "DetP" => (⋀[R]^p P)
local notation "DetP'" => (⋀[R]^p P')

/-- The ordered tensor operations in the determinant of the three split
sequences commute with isomorphisms of their determinant lines. -/
theorem splitComplexDeterminantFromLines_natural
    (b : Basis (Fin p) R P) (b' : Basis (Fin p) R P')
    (u : P ≃ₗ[R] P')
    (k : DK →ₗ[R] DK') (i : DI →ₗ[R] DI') (v : DV →ₗ[R] DV')
    (w : DW →ₗ[R] DW') (t : DH →ₗ[R] DH')
    (m : DK ⊗[R] DI ≃ₗ[R] DetP ⊗[R] DetP)
    (m' : DK' ⊗[R] DI' ≃ₗ[R] DetP' ⊗[R] DetP')
    (s : DI ⊗[R] DW ≃ₗ[R] DetP) (s' : DI' ⊗[R] DW' ≃ₗ[R] DetP')
    (g : DetP ⊗[R] DH ≃ₗ[R] DK ⊗[R] DV)
    (g' : DetP' ⊗[R] DH' ≃ₗ[R] DK' ⊗[R] DV')
    (hm : ∀ z, m' (TensorProduct.map k i z) =
      TensorProduct.map (exteriorMapEquiv p u).toLinearMap (exteriorMapEquiv p u).toLinearMap (m z))
    (hs : ∀ z, s' (TensorProduct.map i w z) = exteriorMapEquiv p u (s z))
    (hg : ∀ z, g' (TensorProduct.map (exteriorMapEquiv p u).toLinearMap t z) =
      TensorProduct.map k v (g z))
    (x : DH) :
    splitComplexDeterminantFromLines b' m' s' g' (t x) =
      TensorProduct.map v w (splitComplexDeterminantFromLines b m s g x) := by
  let a := (exteriorMapEquiv p u).toLinearMap
  let ms : DetP ⊗[R] DK ≃ₗ[R] DetP ⊗[R] (DetP ⊗[R] DW) :=
    TensorProduct.comm R _ _ ≪≫ₗ s.symm.lTensor DK ≪≫ₗ
      (TensorProduct.assoc R _ _ _).symm ≪≫ₗ m.rTensor DW ≪≫ₗ TensorProduct.assoc R _ _ _
  let ms' : DetP' ⊗[R] DK' ≃ₗ[R] DetP' ⊗[R] (DetP' ⊗[R] DW') :=
    TensorProduct.comm R _ _ ≪≫ₗ s'.symm.lTensor DK' ≪≫ₗ
      (TensorProduct.assoc R _ _ _).symm ≪≫ₗ m'.rTensor DW' ≪≫ₗ TensorProduct.assoc R _ _ _
  have hs_inv : s'.symm.toLinearMap.comp a = (TensorProduct.map i w).comp s.symm.toLinearMap := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    apply s'.injective
    rw [s'.apply_symm_apply, hs, s.apply_symm_apply]
    rfl
  have hm_comp : m'.toLinearMap.comp (TensorProduct.map k i) =
      (TensorProduct.map a a).comp m.toLinearMap := LinearMap.ext hm
  have hms (z : DetP ⊗[R] DK) : ms' (TensorProduct.map a k z) =
      TensorProduct.map a (TensorProduct.map a w) (ms z) := by
    change TensorProduct.assoc R DetP' DetP' DW'
      (m'.toLinearMap.rTensor DW' ((TensorProduct.assoc R DK' DI' DW').symm
        (s'.symm.toLinearMap.lTensor DK' (TensorProduct.comm R DetP' DK' (TensorProduct.map a k z))))) =
      TensorProduct.map a (TensorProduct.map a w) (TensorProduct.assoc R DetP DetP DW
        (m.toLinearMap.rTensor DW ((TensorProduct.assoc R DK DI DW).symm
          (s.symm.toLinearMap.lTensor DK (TensorProduct.comm R DetP DK z)))))
    rw [← TensorProduct.map_comm, LinearMap.lTensor_map, hs_inv, ← LinearMap.map_lTensor,
      ← TensorProduct.map_map_assoc_symm, LinearMap.rTensor_map, hm_comp, ← LinearMap.map_rTensor,
      ← TensorProduct.map_map_assoc]
  let c := cancelDeterminantLeft b ms
  let c' := cancelDeterminantLeft b' ms'
  have hc : c'.toLinearMap.comp k = (TensorProduct.map a w).comp c.toLinearMap :=
    LinearMap.ext (cancelDeterminantLeft_natural b b' u k (TensorProduct.map a w) ms ms' hms)
  have hswap : (TensorProduct.comm R DW' DV').toLinearMap.comp (TensorProduct.map w v) =
      (TensorProduct.map v w).comp (TensorProduct.comm R DW DV).toLinearMap :=
    (TensorProduct.map_comp_comm_eq v w).symm
  unfold splitComplexDeterminantFromLines
  change cancelDeterminantLeft b'
      (g' ≪≫ₗ c'.rTensor DV' ≪≫ₗ TensorProduct.assoc R _ _ _ ≪≫ₗ
        (TensorProduct.comm R DW' DV').lTensor DetP') (t x) =
    TensorProduct.map v w
      (cancelDeterminantLeft b
        (g ≪≫ₗ c.rTensor DV ≪≫ₗ TensorProduct.assoc R _ _ _ ≪≫ₗ
          (TensorProduct.comm R DW DV).lTensor DetP) x)
  apply cancelDeterminantLeft_natural b b' u t (TensorProduct.map v w)
  intro z
  change (TensorProduct.comm R DW' DV').toLinearMap.lTensor DetP'
      (TensorProduct.assoc R DetP' DW' DV' (c'.toLinearMap.rTensor DV'
        (g' (TensorProduct.map a t z)))) =
    TensorProduct.map a (TensorProduct.map v w)
      ((TensorProduct.comm R DW DV).toLinearMap.lTensor DetP
        (TensorProduct.assoc R DetP DW DV (c.toLinearMap.rTensor DV (g z))))
  rw [hg, LinearMap.rTensor_map, hc, ← LinearMap.map_rTensor, ← TensorProduct.map_map_assoc,
    LinearMap.lTensor_map, hswap, ← LinearMap.map_lTensor]

end Complex

end QtSelection.Algebra
