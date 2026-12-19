/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Plaquette

/-!
# Elimination of fermionic matter: the transformed meson operator

The horizontal meson operator `𝓜 = ψ_x† U_1 U_2 ⋯ U_L ψ_y` (`mes0`), with `y` the vertex `L`
links to the right of `x`, transforms under the elimination of Zohar and Cirac into
`𝓜̃ = -i^L ξ_𝓜 η_x† U_1 ⋯ U_L η_y` (`mestr`), with `η = c ψ` the hard-core bosons and `ξ_𝓜` a
product of operators `P = e^{iπE}` on links around the string.

The vertices of the string are `z_0 = x, z_1, …, z_L = y`; the link `j` (`1 ≤ j ≤ L`) runs from
`z_{j-1}` to `z_j`. We write `hor j` for the link `j`, `hor 0` for the link to the left of `x`,
and `up j`, `down j` for the upper and lower link at `z_j`. With the order `h, v, h', v'` of the
links at every vertex, `Urtrans` gives link `j` the sign factor
`ξ_j = P_{up(j-1)} P_{hor(j-1)} P_{down(j-1)} P_{down j}` (`sgnfactors`). Moving the sign factors
to the left, `ξ_j` passes `U_{j-1}`, with which `P_{hor(j-1)}` anticommutes, and the operators of
the lower links of the inner vertices occur twice; the result is
`ξ_𝓜 = ∏_{0 ≤ j < L} P_{up j} P_{hor j} · P_{down 0} P_{down L}`: the left, upper and lower link at
`x`, the upper links at `z_1, …, z_{L-1}`, the links `U_1, …, U_{L-1}` of the string, and the lower
link at `y`. The signs `(-1)^{L-1}` from moving the sign factors, `(-i)^L` from the factors
`i(1 - 2 f f†)` on the vacuum, and the cancellation of the inner Majorana modes `c_{z_j}` give
`-i^L`.

These are exactly the links circled in Fig. 2e of the source, which defines
`ξ_𝓜 = (-1)^{Σ_i E_i}` by that figure.

Source: Zohar and Cirac, arXiv:1805.05347, `mes0` and `mestr`, lines 303–316, Fig. 2e, `Urtrans`
and `sgnfactors`, lines 244–255, and `etadef`, line 267.

## Main definitions

* `LGT.FermionElimination.xiMeson` — the sign factor `ξ_𝓜`.

## Main results

* `LGT.FermionElimination.prod_range_sign` — collecting the sign factors along the string.
* `LGT.FermionElimination.meson_fermion_factor` — the auxiliary modes along the string.
* `LGT.FermionElimination.meson_transform` — `mestr`.
-/

noncomputable section

namespace LGT

namespace FermionElimination

section Sign

variable {ι M : Type*} [Monoid M]

/-- The sign factor `ξ_𝓜` of the horizontal meson operator of length `L`:
`∏_{0 ≤ j < L} P_{up j} P_{hor j} · P_{down 0} P_{down L}`. Source: arXiv:1805.05347, `mestr`,
lines 312–316, and Fig. 2e (see the module docstring for the links). -/
def xiMeson (P : ι → M) (hor up down : ℕ → ι) (L : ℕ) : M :=
  ((List.range L).map fun j ↦ P (up j) * P (hor j)).prod * (P (down 0) * P (down L))

theorem map_xiMeson {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N] (φ : F)
    (P : ι → M) (hor up down : ℕ → ι) (L : ℕ) :
    φ (xiMeson P hor up down L) = xiMeson (fun ℓ ↦ φ (P ℓ)) hor up down L := by
  simp [xiMeson, map_list_prod, List.map_map, Function.comp_def]

variable {S : Type*} [Ring S] [Algebra ℂ S]

/-- **Collecting the sign factors along the string**: for operators `W_j` on the links
`hor (j + 1)` of the string,
`∏_{0 ≤ j ≤ L} ξ_{j+1} W_j = (-1)^L ξ_𝓜 ∏_{0 ≤ j ≤ L} W_j`, for a string of `L + 1` links. -/
theorem prod_range_sign {P : ι → S} (hP : IsParityFamily P) (hor up down : ℕ → ι) (W : ℕ → S)
    (L : ℕ) (hW : ∀ j ≤ L, IsLinkOp P (hor (j + 1)) (W j))
    (hdist : ∀ i ≤ L + 1, ∀ j ≤ L + 1,
      (hor i = hor j → i = j) ∧ up i ≠ hor j ∧ down i ≠ hor j) :
    ((List.range (L + 1)).map fun j ↦ xiHor P (up j) (hor j) (down j) (down (j + 1)) * W j).prod =
      (-1 : ℂ) ^ L • (xiMeson P hor up down (L + 1) * ((List.range (L + 1)).map W).prod) := by
  induction L with
  | zero => simp [xiMeson, xiHor_eq, mul_assoc]
  | succ L ih =>
    rw [List.prod_range_succ, ih (fun j hj ↦ hW j (by omega))
      (fun i hi j hj ↦ hdist i (by omega) j (by omega))]
    -- the product of the earlier operators anticommutes with the new sign factor
    have hl : ((List.range (L + 1)).map W).prod *
        xiHor P (up (L + 1)) (hor (L + 1)) (down (L + 1)) (down (L + 1 + 1)) =
        (-1 : ℂ) • (xiHor P (up (L + 1)) (hor (L + 1)) (down (L + 1)) (down (L + 1 + 1)) *
          ((List.range (L + 1)).map W).prod) := by
      have hneg := (hW L (by omega)).mul_prod_eq_neg (l₁ := [up (L + 1)])
        (l₂ := [down (L + 1), down (L + 1 + 1)])
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact (hdist (L + 1) (by omega) (L + 1) (by omega)).2.1.symm)
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨(hdist (L + 1) (by omega) (L + 1) (by omega)).2.2.symm,
            (hdist (L + 1 + 1) le_rfl (L + 1) (by omega)).2.2.symm⟩)
      have hcomm : Commute ((List.range L).map W).prod
          (xiHor P (up (L + 1)) (hor (L + 1)) (down (L + 1)) (down (L + 1 + 1))) :=
        Commute.list_prod_left _ _ fun y hy ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          have hj := List.mem_range.mp hj
          refine (hW j (by omega)).commute_prod ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨(hdist (L + 1) (by omega) (j + 1) (by omega)).2.1.symm, fun e ↦ ?_,
            (hdist (L + 1) (by omega) (j + 1) (by omega)).2.2.symm,
            (hdist (L + 1 + 1) le_rfl (j + 1) (by omega)).2.2.symm⟩
          have := (hdist (j + 1) (by omega) (L + 1) (by omega)).1 e
          omega
      rw [List.prod_range_succ, mul_assoc, show W L * xiHor P (up (L + 1)) (hor (L + 1))
          (down (L + 1)) (down (L + 1 + 1)) = -(xiHor P (up (L + 1)) (hor (L + 1))
          (down (L + 1)) (down (L + 1 + 1)) * W L) from hneg, mul_neg, ← mul_assoc, hcomm.eq,
        neg_one_smul, mul_assoc]
    rw [smul_mul_mul_step hl, List.prod_range_succ W (L + 1), pow_succ]
    congr 2
    -- the sign factors multiply to `ξ_𝓜`
    set B := P (up (L + 1)) * P (hor (L + 1))
    have hxB : Commute (P (down (L + 1))) B :=
      (hP.commute _ _).mul_right (hP.commute _ _)
    have h0B : Commute (P (down 0)) B := (hP.commute _ _).mul_right (hP.commute _ _)
    rw [xiMeson, xiMeson, List.prod_range_succ (fun j ↦ P (up j) * P (hor j)) (L + 1), xiHor_eq]
    calc ((List.range (L + 1)).map fun j ↦ P (up j) * P (hor j)).prod *
          (P (down 0) * P (down (L + 1))) *
          (P (up (L + 1)) * P (hor (L + 1)) * P (down (L + 1)) * P (down (L + 1 + 1)))
        = ((List.range (L + 1)).map fun j ↦ P (up j) * P (hor j)).prod *
          (P (down 0) * (P (down (L + 1)) * B * P (down (L + 1)))) * P (down (L + 1 + 1)) := by
          simp only [B]; noncomm_ring
      _ = ((List.range (L + 1)).map fun j ↦ P (up j) * P (hor j)).prod * B *
          (P (down 0) * P (down (L + 1 + 1))) := by
          rw [hxB.eq, mul_assoc B, hP.mul_self, mul_one, h0B.eq]; noncomm_ring

end Sign

section Fermion

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The auxiliary modes along the string**: with Majorana modes `c_j` at the vertices,
`∏_{0 ≤ j < N} i F_j c_j c_{j+1} = i^N (∏_j F_j) c_0 c_N`, when the inner `c_j` square to one and
the `F_j` commute with the `c_j`. Source: arXiv:1805.05347, lines 310–316. -/
theorem meson_fermion_factor (F c : ℕ → R) (N : ℕ) (hc : ∀ j ≤ N, c j * c j = 1)
    (hFc : ∀ i < N, ∀ j ≤ N, Commute (F i) (c j)) :
    ((List.range N).map fun j ↦ Complex.I • (F j * c j * c (j + 1))).prod =
      Complex.I ^ N • (((List.range N).map F).prod * (c 0 * c N)) := by
  induction N with
  | zero => simp [hc 0 le_rfl]
  | succ N ih =>
    rw [List.prod_range_succ, ih (fun j hj ↦ hc j (by omega))
      (fun i hi j hj ↦ hFc i (by omega) j (by omega)), List.prod_range_succ, pow_succ,
      smul_mul_smul_comm]
    congr 1
    have h := (hFc N (by omega) 0 (by omega)).mul_right (hFc N (by omega) N (by omega))
    calc ((List.range N).map F).prod * (c 0 * c N) * (F N * c N * c (N + 1))
        = ((List.range N).map F).prod * (c 0 * c N * F N) * c N * c (N + 1) := by noncomm_ring
      _ = ((List.range N).map F).prod * F N * (c 0 * (c N * c N) * c (N + 1)) := by
          rw [← h.eq]; noncomm_ring
      _ = ((List.range N).map F).prod * F N * (c 0 * c (N + 1)) := by
          rw [hc N (by omega), mul_one]

/-- The factors `F_j = 1 - 2 f_j f_j†` give `(-1)^N` on the vacuum. -/
theorem prod_range_mul_vacuum (F : ℕ → R) (N : ℕ) {Ω : R} (hF : ∀ j < N, F j * Ω = -Ω) :
    ((List.range N).map F).prod * Ω = (-1 : ℂ) ^ N • Ω := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.prod_range_succ, mul_assoc, hF N (by omega), mul_neg,
      ih fun j hj ↦ hF j (by omega), pow_succ, mul_neg_one, neg_smul]

/-- The rearrangement of one term of the transformed meson operator. -/
theorem meson_term {ψd ψ ξ X c₀ cL Fp Ω : R} {t : ℂ} (hψξ : Commute ψd ξ) (hcX : Commute c₀ X)
    (hFc₀ : Commute Fp c₀) (hFcL : Commute Fp cL) (hFψ : Commute Fp ψ) (hΩ : Fp * Ω = t • Ω) :
    ψd * (ξ * X * (Fp * (c₀ * cL))) * ψ * Ω = t • (ξ * (ψd * c₀) * (X * (cL * ψ)) * Ω) := by
  calc ψd * (ξ * X * (Fp * (c₀ * cL))) * ψ * Ω
      = ψd * ξ * X * (Fp * c₀) * cL * ψ * Ω := by noncomm_ring
    _ = ψd * ξ * X * c₀ * (Fp * cL) * ψ * Ω := by rw [hFc₀.eq]; noncomm_ring
    _ = ψd * ξ * X * c₀ * cL * (Fp * ψ) * Ω := by rw [hFcL.eq]; noncomm_ring
    _ = ψd * ξ * X * c₀ * cL * ψ * (Fp * Ω) := by rw [hFψ.eq]; noncomm_ring
    _ = t • (ξ * (ψd * c₀) * (X * (cL * ψ)) * Ω) := by
      rw [hΩ, mul_smul_comm, hψξ.eq, mul_assoc (ξ * ψd) X c₀, ← hcX.eq]
      noncomm_ring

end Fermion

section Meson

open Matrix

variable {ι n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [Algebra ℂ R]

/-- **The transformed meson operator**, `mestr`: if the conjugation `Φ` by `𝒰` fixes the
fermions and acts on the link variables of the string by `Urtrans`, then the horizontal meson
operator `𝓜 = ψ_x† U_1 ⋯ U_L ψ_y` of `L ≥ 1` links satisfies
`Φ(𝓜) Ω = -i^L ξ_𝓜 η_x† U_1 ⋯ U_L η_y Ω`, with `η_x† = ψ_x† c_x`, `η_y = c_y ψ_y` (`etadef`) and
`Ω` the vacuum of the modes of type II. The links are named as in the module docstring, `c j` is
the Majorana mode of type I at `z_j`, and `F_ℓ` stands for `1 - 2 f_ℓ f_ℓ†`. Source:
arXiv:1805.05347, `mes0` and `mestr`, lines 303–316. -/
theorem meson_transform (Φ : R →+* R) {P : ι → R} (hP : IsParityFamily P)
    {hor up down : ℕ → ι} {L : ℕ} (hL : L ≠ 0)
    (hdist : ∀ i ≤ L, ∀ j ≤ L, (hor i = hor j → i = j) ∧ up i ≠ hor j ∧ down i ≠ hor j)
    {U : ι → Matrix n n R} (hU : ∀ ℓ i j, IsLinkOp P ℓ (U ℓ i j)) {F : ι → R} {c : ℕ → R}
    {ψd ψ : n → R} {Ω : R} (hc : ∀ j ≤ L, c j * c j = 1 ∧ CommutesWithLinks P U (c j))
    (hF : ∀ ℓ, CommutesWithLinks P U (F ℓ) ∧ (∀ j ≤ L, Commute (F ℓ) (c j)) ∧
      (∀ m, Commute (F ℓ) (ψ m)) ∧ F ℓ * Ω = -Ω)
    (hψ : ∀ m, Φ (ψd m) = ψd m ∧ Φ (ψ m) = ψ m ∧ ∀ ℓ, Commute (ψd m) (P ℓ))
    (hΦ : ∀ j < L, Urtrans Φ (xiHor P (up j) (hor j) (down j) (down (j + 1)))
      (F (hor (j + 1))) (c j) (c (j + 1)) (U (hor (j + 1)))) :
    Φ (ψd ⬝ᵥ (((List.range L).map fun j ↦ U (hor (j + 1))).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ L)) • (xiMeson P hor up down L *
        ((fun m ↦ ψd m * c 0) ⬝ᵥ (((List.range L).map fun j ↦ U (hor (j + 1))).prod *ᵥ
          fun m ↦ c L * ψ m))) * Ω := by
  classical
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  have hK : ∀ j ≤ L, CommutesWithLinks P U
      (Complex.I • (F (hor (j + 1)) * c j * c (j + 1))) := fun j hj ↦
    (hF _).1.fermionFactor (hc j (by omega)).2 (hc (j + 1) (by omega)).2
  have hKξ : ∀ j ≤ L, ∀ l : List ι,
      Commute (Complex.I • (F (hor (j + 1)) * c j * c (j + 1))) (l.map P).prod :=
    fun j hj _ ↦ Commute.list_prod_right _ _ fun x hx ↦ by
      obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx
      exact (hK j hj ℓ).1
  -- `Φ` on the string of link variables
  have hmap : Φ.mapMatrix ((List.range (L + 1)).map fun j ↦ U (hor (j + 1))).prod =
      (((List.range (L + 1)).map fun j ↦
        xiHor (fun ℓ ↦ scalar n (P ℓ)) (up j) (hor j) (down j) (down (j + 1)) *
          U (hor (j + 1))).prod) *
      ((List.range (L + 1)).map fun j ↦
        scalar n (Complex.I • (F (hor (j + 1)) * c j * c (j + 1)))).prod := by
    rw [map_list_prod, List.map_map, ← prod_range_mul]
    · congr 1
      refine List.map_congr_left fun j hj ↦ ?_
      have hj := List.mem_range.mp hj
      rw [Function.comp_apply, (hΦ j hj).mapMatrix fun a b ↦ ((hc (j + 1) (by omega)).2 _).2 a b,
        mul_assoc, ((hK j (by omega)).commute_scalar.2 _).eq, ← mul_assoc, map_xiHor]
    · intro i j hij hj
      exact ((hK i (by omega)).commute_scalar.1 [up j, hor j, down j, down (j + 1)]).mul_right
        ((hK i (by omega)).commute_scalar.2 _)
  have hferm : ((List.range (L + 1)).map fun j ↦
      scalar n (Complex.I • (F (hor (j + 1)) * c j * c (j + 1)))).prod =
      scalar n (Complex.I ^ (L + 1) • (((List.range (L + 1)).map fun j ↦ F (hor (j + 1))).prod *
        (c 0 * c (L + 1)))) := by
    rw [← meson_fermion_factor (fun j ↦ F (hor (j + 1))) c (L + 1) (fun j hj ↦ (hc j hj).1)
      (fun i _ j hj ↦ (hF _).2.1 j hj), map_list_prod, List.map_map]
    rfl
  rw [prod_range_sign hP.map_scalar hor up down (fun j ↦ U (hor (j + 1))) L
    (fun j _ ↦ isLinkOp_scalar (hU _)) hdist, ← map_xiMeson, hferm] at hmap
  rw [RingHom.map_dotProduct]
  have h1 : (Φ ∘ ψd) = ψd := funext fun m ↦ (hψ m).1
  have h2 : Φ ∘ (((List.range (L + 1)).map fun j ↦ U (hor (j + 1))).prod *ᵥ ψ) =
      Φ.mapMatrix ((List.range (L + 1)).map fun j ↦ U (hor (j + 1))).prod *ᵥ ψ :=
    funext fun i ↦ by
      rw [Function.comp_apply, RingHom.map_mulVec, RingHom.mapMatrix_apply]
      congr
      exact funext fun m ↦ (hψ m).2.1
  rw [h1, h2, hmap]
  simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    mul_scalar_apply, Matrix.smul_apply, scalar_mul_apply, Nat.succ_eq_add_one]
  -- the commutation relations used in one term
  set X := ((List.range (L + 1)).map fun j ↦ U (hor (j + 1))).prod
  set Fp := ((List.range (L + 1)).map fun j ↦ F (hor (j + 1))).prod
  have hFc : ∀ j ≤ L + 1, Commute Fp (c j) := fun j hj ↦
    Commute.list_prod_left _ _ fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact (hF _).2.1 j hj
  have hFψ : ∀ m, Commute Fp (ψ m) := fun m ↦
    Commute.list_prod_left _ _ fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact (hF _).2.2.1 m
  have hFΩ : Fp * Ω = (-1 : ℂ) ^ (L + 1) • Ω :=
    prod_range_mul_vacuum _ _ fun j _ ↦ (hF _).2.2.2
  have hcX : ∀ a b, Commute (c 0) (X a b) := Commute.of_scalar <|
    Commute.list_prod_right _ _ fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact commute_scalar_of_forall ((hc 0 (by omega)).2 _).2
  have hψξ : ∀ m, Commute (ψd m) (xiMeson P hor up down (L + 1)) := fun m ↦
    (Commute.list_prod_right _ _ fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact ((hψ m).2.2 _).mul_right ((hψ m).2.2 _)).mul_right
      (((hψ m).2.2 _).mul_right ((hψ m).2.2 _))
  have hcoef : (-1 : ℂ) ^ L * Complex.I ^ (L + 1) * (-1) ^ (L + 1) = -(Complex.I ^ (L + 1)) := by
    rw [mul_comm ((-1 : ℂ) ^ L), mul_assoc, ← pow_add, show L + (L + 1) = 2 * L + 1 by ring,
      pow_succ (-1 : ℂ) (2 * L), pow_mul (-1 : ℂ) 2 L, neg_one_sq, one_pow, one_mul, mul_neg_one]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have key : ψd m * (xiMeson P hor up down (L + 1) * X m i * (Fp * (c 0 * c (L + 1))) * ψ i) * Ω =
      (-1 : ℂ) ^ (L + 1) •
        (xiMeson P hor up down (L + 1) * (ψd m * c 0 * (X m i * (c (L + 1) * ψ i))) * Ω) := by
    have := meson_term (hψξ m) (hcX m i) (hFc 0 (by omega)) (hFc (L + 1) le_rfl) (hFψ i) hFΩ
    simpa only [mul_assoc] using this
  calc ψd m * ((-1 : ℂ) ^ L • (xiMeson P hor up down (L + 1) * X m i) *
        Complex.I ^ (L + 1) • (Fp * (c 0 * c (L + 1))) * ψ i) * Ω
      = ((-1 : ℂ) ^ L * Complex.I ^ (L + 1)) • (ψd m * (xiMeson P hor up down (L + 1) * X m i *
          (Fp * (c 0 * c (L + 1))) * ψ i) * Ω) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (Complex.I ^ (L + 1))]
    _ = _ := by rw [key, smul_smul, hcoef, smul_mul_assoc]

end Meson

end FermionElimination

end LGT

end
