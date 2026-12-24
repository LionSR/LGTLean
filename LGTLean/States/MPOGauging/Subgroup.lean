/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.MPOGauging.GaugingMap
import TNLean.MPS.FundamentalTheorem.OperatorGroup.AssociatorComap

/-!
# Gauging a subgroup of a matrix product operator symmetry

Garre-Rubio and Kull gauge a normal subgroup `N` of `G` of a non-anomalous symmetry by matrix
product operators `U_g = O_{T_g}`, with the local operators `û_n`, `n ∈ N`, and the gauge field
`⊕_{n ∈ N} ℂ^{χ_n}` on every edge (arXiv:2209.07355v2, lines 1015–1035): the partial gauging map
is `𝒢_N ψ = 𝒫_N (ψ ⊗ |v⟩^{⊗L})`. Here `𝒢_N` is the gauging map
`LGT.MPOGauging.gaugingMap` of the restriction of the symmetry to `N`: the family
`n ↦ T_n` and its fusion tensors restricted along the inclusion `N → G`
(TNLean's `MPOTensor.GroupFamily.comap` and `MPOTensor.GroupFamily.FusionData.comap`).

This file shows that the hypotheses of the source restrict along any group homomorphism
`f : H →* G`, in particular along the inclusion of `N`: exact fusion tensors
(`eq:fusiontensors`), the trivial associator (`3cocytriv`), the vector `|v⟩` (`eq:vectore`, the
unit block of `H` is that of `G`) and the matrices `Z_g` (`eq:Zmatrix`, `Z'_a = Z_{f a}` with the
block of `f a⁻¹` identified with that of `(f a)⁻¹`). Hence every result on the gauging map applies
to `𝒢_N`; in particular `𝒢_N U_n = 𝒢_N` for `n ∈ N`
(`LGT.MPOGauging.gaugingMap_subtype_mul_mpo`) and `û^{[i]}_n 𝒢_N = 𝒢_N`
(`LGT.MPOGauging.placeOp_localOp_mul_gaugingMap_subtype`), the two facts from which the source
reads off the residual `G/N` symmetry (lines 1079–1083). Normality of `N` is not used here; it
enters the operators `Û_g` of `eq:defUhat`, in `LGTLean.States.MPOGauging.ResidualSymmetry`.

Source: Garre-Rubio and Kull, arXiv:2209.07355v2, lines 1015–1083.

## Main results

* `LGT.MPOGauging.isExactFusion_comap`, `LGT.MPOGauging.isTrivialAssociator_comap`,
  `LGT.MPOGauging.isUnitVector_comap`, `LGT.MPOGauging.isZMatrix_comap` — the hypotheses of the
  source restricted along a homomorphism.
* `LGT.MPOGauging.gaugingMap_comap_mul_mpo`, `LGT.MPOGauging.gaugingMap_subtype_mul_mpo` —
  `𝒢_N U_n = 𝒢_N` for `n ∈ N`.
* `LGT.MPOGauging.placeOp_localOp_mul_gaugingMap_subtype` — `û^{[i]}_n 𝒢_N = 𝒢_N`.
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

variable {G H : Type} [Group G] [Group H] {α : Type*} [Fintype α] {F : GroupFamily G α}
  {fd : F.FusionData}

/-- **Exact fusion restricts along a homomorphism** (arXiv:2209.07355, `eq:fusiontensors`). -/
theorem isExactFusion_comap (f : H →* G) (hfus : IsExactFusion fd) :
    IsExactFusion (fd.comap f) := by
  intro a b p
  have key : ∀ {x y : G} (e : x = y),
      F.castMat e * F.tensor x p * F.castMat e.symm = F.tensor y p :=
    fun e ↦ by subst e; simp
  change mulTensor (F.tensor (f a)) (F.tensor (f b)) p =
    fd.W (f a) (f b) * F.castMat (map_mul f a b) * F.tensor (f (a * b)) p *
      (F.castMat (map_mul f a b).symm * fd.V (f a) (f b))
  rw [hfus (f a) (f b) p, ← key (map_mul f a b)]
  simp only [Matrix.mul_assoc]

/-- **The trivial associator restricts along a homomorphism** (arXiv:2209.07355, `3cocytriv`). -/
theorem isTrivialAssociator_comap (f : H →* G) (htriv : IsTrivialAssociator fd) :
    IsTrivialAssociator (fd.comap f) := by
  intro a b c
  rw [FusionData.comap_leftV, FusionData.comap_rightV, htriv]

omit [Group G] [Fintype α] in
/-- A bond identification on the right, entrywise. -/
theorem mul_castMat_apply {r : Type*} {x y : G} (e : x = y) (X : Matrix r (Fin (F.bondDim y)) ℂ)
    (i : r) (j : Fin (F.bondDim x)) :
    (X * F.castMat e) i j = X i (Fin.cast (congrArg F.bondDim e) j) := by
  subst e
  simp

omit [Group G] [Fintype α] in
/-- A bond identification on the left, entrywise. -/
theorem castMat_mul_apply {r : Type*} {x y : G} (e : x = y) (X : Matrix (Fin (F.bondDim x)) r ℂ)
    (i : Fin (F.bondDim y)) (j : r) :
    (F.castMat e * X) i j = X (Fin.cast (congrArg F.bondDim e.symm) i) j := by
  subst e
  simp

/-- The restricted fusion tensor `W` entrywise. -/
theorem comap_W_apply (f : H →* G) (a b : H)
    (i : Fin ((F.comap f).bondDim a * (F.comap f).bondDim b))
    (j : Fin ((F.comap f).bondDim (a * b))) :
    (fd.comap f).W a b i j = fd.W (f a) (f b) i (Fin.cast (congrArg F.bondDim (map_mul f a b)) j) :=
  mul_castMat_apply (map_mul f a b) (fd.W (f a) (f b)) i j

/-- The restricted fusion tensor `V` entrywise. -/
theorem comap_V_apply (f : H →* G) (a b : H) (i : Fin ((F.comap f).bondDim (a * b)))
    (j : Fin ((F.comap f).bondDim a * (F.comap f).bondDim b)) :
    (fd.comap f).V a b i j = fd.V (f a) (f b) (Fin.cast (congrArg F.bondDim (map_mul f a b)) i) j :=
  castMat_mul_apply (map_mul f a b).symm (fd.V (f a) (f b)) i j

/-- `eq:vectore` with the unit element replaced by an element equal to it. -/
theorem isUnitVector_of_eq {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) {u : G}
    (hu : u = 1) (g : G) (b : Fin (F.bondDim g)) (d : Fin (F.bondDim (g * u)))
    (d' : Fin (F.bondDim (u * g))) :
    (∑ l, v (Fin.cast (congrArg F.bondDim hu) l) * fd.W g u (finProdFinEquiv (b, l)) d =
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)
        (Fin.cast (congrArg F.bondDim (by rw [hu, mul_one])) d) b) ∧
    (∑ l, fd.V g u d (finProdFinEquiv (b, l)) * v (Fin.cast (congrArg F.bondDim hu) l) =
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)
        (Fin.cast (congrArg F.bondDim (by rw [hu, mul_one])) d) b) ∧
    (∑ l, v (Fin.cast (congrArg F.bondDim hu) l) * fd.W u g (finProdFinEquiv (l, b)) d' =
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)
        (Fin.cast (congrArg F.bondDim (by rw [hu, one_mul])) d') b) ∧
    (∑ l, fd.V u g d' (finProdFinEquiv (l, b)) * v (Fin.cast (congrArg F.bondDim hu) l) =
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)
        (Fin.cast (congrArg F.bondDim (by rw [hu, one_mul])) d') b) := by
  subst hu
  simpa using hv g b d d'

/-- **The vector `|v⟩` restricts along a homomorphism** (arXiv:2209.07355, `eq:vectore`): the
unit block of `H` is that of `G`. -/
theorem isUnitVector_comap (f : H →* G) {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) :
    IsUnitVector (fd.comap f) fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one f)) l) := by
  intro g b d d'
  have h := isUnitVector_of_eq hv (map_one f) (f g) b
    (Fin.cast (congrArg F.bondDim (map_mul f g 1)) d)
    (Fin.cast (congrArg F.bondDim (map_mul f 1 g)) d')
  simp only [comap_W_apply, comap_V_apply]
  exact h

/-- `eq:Zmatrix` with variables, the inverse of `g` replaced by an element equal to it. -/
theorem W_apply_eq_sum_Z_mul_V_of_eq
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {g u x y : G} (hu : g⁻¹ = u) (e : g * x = y) (e' : u * y = x) (b : Fin (F.bondDim g))
    (c : Fin (F.bondDim x)) (d : Fin (F.bondDim (g * x))) :
    fd.W g x (finProdFinEquiv (b, c)) d =
      ∑ f, Z g (Fin.cast (congrArg F.bondDim hu.symm) f) b *
        fd.V u y (Fin.cast (congrArg F.bondDim e'.symm) c)
          (finProdFinEquiv (f, Fin.cast (congrArg F.bondDim e) d)) := by
  subst hu
  exact W_apply_eq_sum_Z_mul_V hZ e e' b c d

/-- **The matrices `Z_g` restrict along a homomorphism** (arXiv:2209.07355, `eq:Zmatrix`). -/
theorem isZMatrix_comap (f : H →* G)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z) :
    IsZMatrix (fd.comap f) fun a ↦ F.castMat (map_inv f a).symm * Z (f a) := by
  intro a h b c d
  rw [comap_W_apply]
  refine (W_apply_eq_sum_Z_mul_V_of_eq hZ (map_inv f a).symm
    (by rw [← map_mul, mul_inv_cancel_left]) (map_mul f a⁻¹ h).symm b c _).trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [comap_V_apply]
  exact congrArg₂ (· * ·) (castMat_mul_apply (map_inv f a).symm (Z (f a)) x b).symm rfl

/-! ### The gauged states of a subgroup -/

variable [Fintype H] [DecidableEq H] [DecidableEq α] {L : ℕ} [NeZero L]

/-- **Gauging the image of a homomorphism leaves its operators invisible**: for the gauging map
`𝒢_H` of the family `a ↦ T_{f a}` restricted along `f : H →* G`, `𝒢_H U_{f a} = 𝒢_H`, from the
hypotheses of the source on the unrestricted symmetry (arXiv:2209.07355, `MPOgaugedinv`,
lines 883–988, applied to the restricted symmetry). -/
theorem gaugingMap_comap_mul_mpo (hL : 1 < L) (f : H →* G) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) (a : H) :
    gaugingMap (fd.comap f) (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one f)) l)) L *
        mpo (F.tensor (f a)) L =
      gaugingMap (fd.comap f) (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one f)) l)) L :=
  gaugingMap_mul_mpo hL (isExactFusion_comap f hfus) (isTrivialAssociator_comap f htriv)
    (isZMatrix_comap f hZ) (isUnitVector_comap f hv) a

/-- **The gauged states of a subgroup are invariant under its operators** (arXiv:2209.07355,
lines 1079–1080): `𝒢_N U_n = 𝒢_N` for `n ∈ N`, with `𝒢_N` the gauging map of the symmetry
restricted to `N`. -/
theorem gaugingMap_subtype_mul_mpo [DecidableEq G] (hL : 1 < L) (N : Subgroup G) [Fintype N]
    (hfus : IsExactFusion fd) (htriv : IsTrivialAssociator fd)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) {n : G} (hn : n ∈ N) :
    gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L *
        mpo (F.tensor n) L =
      gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L :=
  gaugingMap_comap_mul_mpo hL N.subtype hfus htriv hZ hv ⟨n, hn⟩

/-- **The gauged states of a subgroup are invariant under its local operators**
(arXiv:2209.07355, line 1080): `û^{[i]}_n 𝒢_N = 𝒢_N` for `n ∈ N`, with `û_n` the local operator
of the symmetry restricted to `N`. -/
theorem placeOp_localOp_mul_gaugingMap_subtype [DecidableEq G] (hL : 1 < L) (N : Subgroup G)
    [Fintype N] (hfus : IsExactFusion fd) (htriv : IsTrivialAssociator fd)
    (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (v : Fin ((F.comap N.subtype).bondDim 1) → ℂ) (i : Fin L) (n : N) :
    placeOp L i (localOp (fd.comap N.subtype) n) * gaugingMap (fd.comap N.subtype) v L =
      gaugingMap (fd.comap N.subtype) v L :=
  placeOp_localOp_mul_gaugingMap hL (isExactFusion_comap N.subtype hfus)
    (isTrivialAssociator_comap N.subtype htriv) (fun n ↦ hinj n) (isZMatrix_comap N.subtype hZ)
    v i n

end MPOGauging

end LGT
