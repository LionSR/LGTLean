/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StringEnergy

/-!
# The pseudospin of fermions with two colours

For fermions with two colours in the defining representation of `SU(2)` the pair operator of a
vertex

`B_v = ψ†_{v,0} ψ†_{v,1}`

is gauge invariant. If the vertices carry signs `ε_v` that alternate along the links and the hopping
amplitudes are real, the sum `Σ_v ε_v B_v` commutes with the hopping terms of the gauge theory

`Σ_e t_e (ψ†_x U_e ψ_y + h.c.)`

(`LGT.GaugeSystem.commute_pairSum_fermionHopping`). Together with its adjoint and the number of
fermions it generates an `SU(2)`, which commutes with the gauge group; for a gauge field equal to
one this is the pseudospin of the Hubbard model. The reason is that the matrices of `SU(2)` satisfy
`(g⁻¹)₀₀ = g₁₁`, `(g⁻¹)₀₁ = -g₀₁`, and so on, which is the hypothesis on the link variables here
(`LGT.GaugeSystem.IsUnimodular`).
-/

open Finset

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {V E : Type*} {Λ : Lattice V E}
  {D : G →* Matrix (Fin 2) (Fin 2) 𝕜} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜]
  [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) {τ : ∀ v, AM v}

/-- **Link variables of determinant one**: the matrix of the inverse is the adjugate matrix. -/
structure IsUnimodular : Prop where
  zero_zero : ∀ e, S.Urev e 0 0 = S.U e 1 1
  zero_one : ∀ e, S.Urev e 0 1 = -S.U e 0 1
  one_zero : ∀ e, S.Urev e 1 0 = -S.U e 1 0
  one_one : ∀ e, S.Urev e 1 1 = S.U e 0 0

/-- **The pair operator** `ψ†_{v,0} ψ†_{v,1}` of the vertex `v`. -/
def pairCreation (v : V) : 𝒜 :=
  S.matterEmb v ((S.matter v).ψdag 0 * (S.matter v).ψdag 1)

/-- **The adjoint pair operator** `ψ_{v,1} ψ_{v,0}` of the vertex `v`. -/
def pairAnnihilation (v : V) : 𝒜 :=
  S.matterEmb v ((S.matter v).ψ 1 * (S.matter v).ψ 0)

/-- **The density from half filling** `ψ†_{v,0} ψ_{v,0} + ψ†_{v,1} ψ_{v,1} - 1` of the vertex `v`,
  twice
the third component of the pseudospin. -/
def pairDensity (v : V) : 𝒜 :=
  S.matterEmb v ((S.matter v).ψdag 0 * (S.matter v).ψ 0 + (S.matter v).ψdag 1 * (S.matter v).ψ 1 -
    1)

section Site

variable (hc : ∀ v, (S.matter v).IsCAR)

include hc

/-- `[B_v, B_v†] = n_v - 1`. -/
theorem pairCreation_mul_pairAnnihilation (v : V) :
    S.pairCreation v * S.pairAnnihilation v =
      S.pairAnnihilation v * S.pairCreation v + S.pairDensity v := by
  rw [pairCreation, pairAnnihilation, pairDensity, ← map_mul, ← map_mul, ← map_add]
  congr 1
  set d := (S.matter v).ψdag
  set c := (S.matter v).ψ
  have h00 : c 0 * d 0 = 1 - d 0 * c 0 := eq_sub_of_add_eq (by simpa using (hc v).ψ_ψdag 0 0)
  have h11 : c 1 * d 1 = 1 - d 1 * c 1 := eq_sub_of_add_eq (by simpa using (hc v).ψ_ψdag 1 1)
  have h01 : c 0 * d 1 = -(d 1 * c 0) :=
    eq_neg_of_add_eq_zero_left (by simpa using (hc v).ψ_ψdag 0 1)
  have h10 : c 1 * d 0 = -(d 0 * c 1) :=
    eq_neg_of_add_eq_zero_left (by simpa using (hc v).ψ_ψdag 1 0)
  have h1 : c 1 * c 0 * (d 0 * d 1) =
      1 - d 1 * c 1 - d 0 * c 0 + d 0 * d 1 * (c 1 * c 0) := by
    calc _ = c 1 * (c 0 * d 0) * d 1 := by noncomm_ring
      _ = c 1 * d 1 - c 1 * d 0 * (c 0 * d 1) := by rw [h00]; noncomm_ring
      _ = c 1 * d 1 - d 0 * (c 1 * d 1) * c 0 := by rw [h10, h01]; noncomm_ring
      _ = _ := by rw [h11]; noncomm_ring
  rw [h1]
  abel

/-- `[B_v, n_v - 1] = -2 B_v`. -/
theorem pairCreation_mul_pairDensity (v : V) :
    S.pairCreation v * S.pairDensity v =
      S.pairDensity v * S.pairCreation v - 2 • S.pairCreation v := by
  rw [pairCreation, pairDensity, ← map_mul, ← map_mul, ← map_nsmul, ← map_sub]
  congr 1
  set d := (S.matter v).ψdag
  set c := (S.matter v).ψ
  have h00 : c 0 * d 0 = 1 - d 0 * c 0 := eq_sub_of_add_eq (by simpa using (hc v).ψ_ψdag 0 0)
  have h11 : c 1 * d 1 = 1 - d 1 * c 1 := eq_sub_of_add_eq (by simpa using (hc v).ψ_ψdag 1 1)
  have h01 : c 0 * d 1 = -(d 1 * c 0) :=
    eq_neg_of_add_eq_zero_left (by simpa using (hc v).ψ_ψdag 0 1)
  have h10 : c 1 * d 0 = -(d 0 * c 1) :=
    eq_neg_of_add_eq_zero_left (by simpa using (hc v).ψ_ψdag 1 0)
  have hd : d 1 * d 0 = -(d 0 * d 1) := eq_neg_of_add_eq_zero_left ((hc v).ψdag_ψdag 1 0)
  have hd0 : d 0 * d 0 = -(d 0 * d 0) := eq_neg_of_add_eq_zero_left ((hc v).ψdag_ψdag 0 0)
  have hd1 : d 1 * d 1 = -(d 1 * d 1) := eq_neg_of_add_eq_zero_left ((hc v).ψdag_ψdag 1 1)
  have h0 : d 0 * c 0 * (d 0 * d 1) = d 0 * d 1 + d 0 * d 1 * (d 0 * c 0) := by
    calc _ = d 0 * (c 0 * d 0) * d 1 := by noncomm_ring
      _ = d 0 * d 1 - d 0 * d 0 * (c 0 * d 1) := by rw [h00]; noncomm_ring
      _ = d 0 * d 1 + d 0 * d 0 * d 1 * c 0 := by rw [h01]; noncomm_ring
      _ = d 0 * d 1 + d 0 * -(d 0 * d 1) * c 0 := by nth_rw 1 [hd0]; noncomm_ring
      _ = _ := by rw [← hd]; noncomm_ring
  have h1 : d 1 * c 1 * (d 0 * d 1) = d 0 * d 1 + d 0 * d 1 * (d 1 * c 1) := by
    calc _ = d 1 * (c 1 * d 0) * d 1 := by noncomm_ring
      _ = -(d 1 * d 0) * (c 1 * d 1) := by rw [h10]; noncomm_ring
      _ = d 0 * d 1 - d 0 * (d 1 * d 1) * c 1 := by rw [h11, hd]; noncomm_ring
      _ = _ := by nth_rw 1 [hd1]; noncomm_ring
  rw [sub_mul, add_mul, h0, h1, one_mul, mul_sub, mul_add, mul_one]
  abel

/-- **The commutators of the pseudospin**: with `P = Σ_v ε_v B_v` and `n_v` the number of fermions

`[P, B_v† (n_w - 1)] = ε_v (n_v - 1) (n_w - 1) - 2 ε_w B_v† B_w`. -/
theorem pairSum_commutator [Fintype V] (ε : V → 𝕜) (v w : V) :
    (∑ x, ε x • S.pairCreation x) * (S.pairAnnihilation v * S.pairDensity w) -
        (S.pairAnnihilation v * S.pairDensity w) * ∑ x, ε x • S.pairCreation x =
      ε v • (S.pairDensity v * S.pairDensity w) -
        (2 * ε w) • (S.pairAnnihilation v * S.pairCreation w) := by
  classical
  have h1 : (∑ x, ε x • S.pairCreation x) * S.pairAnnihilation v =
      S.pairAnnihilation v * (∑ x, ε x • S.pairCreation x) + ε v • S.pairDensity v := by
    have h2 : ∀ x, S.pairCreation x * S.pairAnnihilation v =
        S.pairAnnihilation v * S.pairCreation x + if v = x then S.pairDensity v else 0 := fun x ↦ by
      split_ifs with h
      · subst h
        exact S.pairCreation_mul_pairAnnihilation hc v
      · rw [add_zero]
        exact S.matter_commute (Ne.symm h) _ _
    simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, h2, smul_add, sum_add_distrib,
      smul_ite, smul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have h3 : (∑ x, ε x • S.pairCreation x) * S.pairDensity w =
      S.pairDensity w * (∑ x, ε x • S.pairCreation x) - (2 * ε w) • S.pairCreation w := by
    have h2 : ∀ x, S.pairCreation x * S.pairDensity w =
        S.pairDensity w * S.pairCreation x - if w = x then 2 • S.pairCreation w else 0 := fun x ↦ by
      split_ifs with h
      · subst h
        exact S.pairCreation_mul_pairDensity hc w
      · rw [sub_zero]
        exact S.matter_commute (Ne.symm h) _ _
    simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, h2, smul_sub, sum_sub_distrib,
      smul_ite, smul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_univ _), mul_comm (2 : 𝕜), mul_smul,
      two_smul 𝕜, two_nsmul]
  rw [← mul_assoc, h1, add_mul, mul_assoc, h3, mul_sub, mul_assoc, smul_mul_assoc, mul_smul_comm]
  abel

end Site

section Order

variable [LinearOrder V] [Fintype V] (hτ : ∀ v, (S.matter v).IsJWString (τ v))
  (hc : ∀ v, (S.matter v).IsCAR)

include hτ

theorem pairCreation_eq (v : V) :
    S.pairCreation v = S.jwCreation τ v 0 * S.jwCreation τ v 1 :=
  (S.jw_same τ (fun v ↦ (hτ v).mul_self) v _ _).symm

include hc

theorem commute_jwCreation_pairCreation (x v : V) (a : Fin 2) :
    Commute (S.jwCreation τ x a) (S.pairCreation v) := by
  have h0 := eq_neg_of_add_eq_zero_left (S.jwCreation_anticomm hτ hc x v a 0)
  have h1 := eq_neg_of_add_eq_zero_left (S.jwCreation_anticomm hτ hc x v a 1)
  rw [Commute, SemiconjBy, S.pairCreation_eq hτ, ← mul_assoc, h0, neg_mul, mul_assoc, h1, mul_neg,
    neg_neg, mul_assoc]

/-- The commutator of an annihilation operator with a pair operator. -/
theorem jwAnnihilation_mul_pairCreation (x v : V) (b : Fin 2) :
    S.jwAnnihilation τ x b * S.pairCreation v = S.pairCreation v * S.jwAnnihilation τ x b +
      if x = v then ![S.jwCreation τ v 1, -S.jwCreation τ v 0] b else 0 := by
  have h0 := eq_sub_of_add_eq (S.jwAnnihilation_jwCreation hτ hc x v b 0)
  have h1 := eq_sub_of_add_eq (S.jwAnnihilation_jwCreation hτ hc x v b 1)
  rw [S.pairCreation_eq hτ, ← mul_assoc, h0, sub_mul, mul_assoc, h1, mul_sub, mul_assoc]
  by_cases hxv : x = v
  · fin_cases b <;> simp [hxv] <;> abel
  · simp [hxv]

/-- The commutator of an annihilation operator with a sum of pair operators. -/
theorem jwAnnihilation_mul_pairSum (ε : V → 𝕜) (x : V) (b : Fin 2) :
    S.jwAnnihilation τ x b * (∑ v, ε v • S.pairCreation v) =
      (∑ v, ε v • S.pairCreation v) * S.jwAnnihilation τ x b +
        ε x • ![S.jwCreation τ x 1, -S.jwCreation τ x 0] b := by
  rw [mul_sum, sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, S.jwAnnihilation_mul_pairCreation hτ hc, smul_add,
    sum_add_distrib, smul_ite, smul_zero]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

/-- A product `ψ†_{x,a} u ψ_{y,b}` with a link operator `u`, and a sum of pair operators. -/
theorem hoppingEntry_mul_pairSum (ε : V → 𝕜) (x y : V) (a b : Fin 2) {u : 𝒜}
    (hu : ∀ v, Commute u (S.pairCreation v)) :
    S.jwCreation τ x a * (u * S.jwAnnihilation τ y b) * (∑ v, ε v • S.pairCreation v) =
      (∑ v, ε v • S.pairCreation v) * (S.jwCreation τ x a * (u * S.jwAnnihilation τ y b)) +
        ε y • (S.jwCreation τ x a * (u * ![S.jwCreation τ y 1, -S.jwCreation τ y 0] b)) := by
  set W := ∑ v, ε v • S.pairCreation v with hW
  have h1 : Commute (S.jwCreation τ x a) W := Commute.sum_right _ _ _ fun v _ ↦
    (S.commute_jwCreation_pairCreation hτ hc x v a).smul_right _
  have h2 : Commute u W := Commute.sum_right _ _ _ fun v _ ↦ (hu v).smul_right _
  rw [mul_assoc, mul_assoc u, S.jwAnnihilation_mul_pairSum hτ hc, mul_add, mul_add, ← mul_assoc u,
    h2.eq, mul_assoc W, ← mul_assoc _ W, h1.eq, mul_assoc W]
  simp only [mul_smul_comm]

/-- **The pseudospin of fermions with two colours** commutes with the hopping term of a link, for
signs that alternate along the link. -/
theorem commute_pairSum_fermionHopping (hU : S.IsUnimodular) {ε : V → 𝕜} (e : E)
    (hε : ε (Λ.dst e) = -ε (Λ.src e)) :
    Commute (∑ v, ε v • S.pairCreation v)
      (S.fermionHopping τ (.forward e (.nil _)) + S.fermionHopping τ (.backward e (.nil _))) := by
  have hu : ∀ (v : V) (A : AL e), Commute (S.linkEmb e A) (S.pairCreation v) := fun v A ↦
    S.link_matter_commute e v A _
  have h1 : ∀ i j v, Commute (S.U e i j) (S.pairCreation v) := fun i j v ↦ hu v _
  have h2 : ∀ i j v, Commute (S.Urev e i j) (S.pairCreation v) := fun i j v ↦ hu v _
  have h3 : ∀ i j x a, S.U e i j * S.jwCreation τ x a = S.jwCreation τ x a * S.U e i j :=
    fun i j x a ↦ (S.commute_linkEmb_jwCreation (τ := τ) e _ x a).eq
  have h4 : ∀ x y a b, S.jwCreation τ x a * S.jwCreation τ y b =
      -(S.jwCreation τ y b * S.jwCreation τ x a) := fun x y a b ↦
    eq_neg_of_add_eq_zero_left (S.jwCreation_anticomm hτ hc x y a b)
  have hs := fun a b ↦ S.hoppingEntry_mul_pairSum hτ hc ε (Λ.src e) (Λ.dst e) a b (h1 a b)
  have hd := fun a b ↦ S.hoppingEntry_mul_pairSum hτ hc ε (Λ.dst e) (Λ.src e) a b (h2 a b)
  generalize (∑ v, ε v • S.pairCreation v) = W at hs hd ⊢
  have hf : S.fermionHopping τ (.forward e (.nil _)) = ∑ a, ∑ b,
      S.jwCreation τ (Λ.src e) a * (S.U e a b * S.jwAnnihilation τ (Λ.dst e) b) := by
    simp only [fermionHopping, wilsonLine, mul_one, dotProduct, Matrix.mulVec, mul_sum]
  have hb : S.fermionHopping τ (.backward e (.nil _)) = ∑ a, ∑ b,
      S.jwCreation τ (Λ.dst e) a * (S.Urev e a b * S.jwAnnihilation τ (Λ.src e) b) := by
    simp only [fermionHopping, wilsonLine, mul_one, dotProduct, Matrix.mulVec, mul_sum]
  -- the two commutators agree, entry by entry
  have h5 : ∀ i j a b, S.jwCreation τ (Λ.src e) a * (S.U e i j * S.jwCreation τ (Λ.dst e) b) =
      -(S.jwCreation τ (Λ.dst e) b * (S.U e i j * S.jwCreation τ (Λ.src e) a)) := fun i j a b ↦ by
    rw [h3, h3, ← mul_assoc, ← mul_assoc, h4, neg_mul]
  refine (?_ : _ * _ = _ * _).symm
  rw [hf, hb]
  simp only [add_mul, mul_add, sum_mul, mul_sum, hs, hd, sum_add_distrib, hε]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hU.zero_zero, hU.zero_one,
    hU.one_zero, hU.one_one, mul_neg, neg_mul, h5, neg_neg, smul_neg, neg_smul]
  abel

end Order

end GaugeSystem

end LGT
