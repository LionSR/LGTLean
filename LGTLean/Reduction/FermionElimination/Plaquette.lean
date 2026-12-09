/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.SignFactor

/-!
# Elimination of fermionic matter: the transformed plaquette term

The magnetic term of the Kogut–Susskind Hamiltonian is a sum over plaquettes of
`Tr(U_a U_b U_c† U_d†) + h.c.`, with `a` the lower, `b` the right, `c` the upper and `d` the left
link of the plaquette (Fig. 1b). Zohar and Cirac compute its transformation (`HBtr`): after
projecting the auxiliary modes of type II onto their vacuum `Ω_II`,
`⟨Ω_II| 𝒰 Tr(U_a U_b U_c† U_d†) 𝒰† |Ω_II⟩ = ξ_p Tr(U_a U_b U_c† U_d†)` with
`ξ_p = e^{iπ(E_a + E_b + E_e + E_f)}`, where `e` and `f` are the upper and the left link at the
upper left corner of the plaquette (Fig. 2d).

The derivation of the source (appendix B, lines 591–615) applies `Urtrans` to the four link
variables, observes that the Majorana modes of type I cancel in pairs and that the factors
`i(1 - 2 f f†)` give one on the vacuum, and collects the sign factors. The statements below carry
out these steps in any complex algebra, from `Urtrans` for the four links, the relations `PU` of
the operators `P = e^{iπE}`, and the relations of the Majorana modes. The vacuum enters through
an element `Ω` with `(1 - 2 f_r f_r†) Ω = -Ω`, that is `f_r f_r† Ω = Ω`; for `Ω` the projector onto
`Ω_II`, `Φ(X) Ω = X̃ Ω` with `X̃` free of the modes of type II gives `⟨Ω_II|Φ(X)|Ω_II⟩ = X̃`.

The adjoint link variables `U_c†` and `U_d†` enter as a second family `V` of link variables;
their entries are operators on the same links, and `Urtrans` holds for them as for `U` (it is
proved in `LGT.FermionElimination.conj_link` for every operator on the link).

Geometry, with the corners `x₀` (lower left), `x₁` (lower right), `x₂` (upper right), `x₃`
(upper left) and the order `h, v, h', v'` of the links at every vertex: `a` runs from `x₀` to
`x₁`, `b` from `x₁` to `x₂`, `c` from `x₃` to `x₂` and `d` from `x₀` to `x₃`; `e` is the upper
and `f` the left link at `x₃`, `g` the left and `k` the lower link at `x₀`, and `m` the lower link
at `x₁`. By `sgnfactors`, `ξ_a = P_d P_g P_k P_m`, `ξ_b = P_a P_m`, `ξ_c = P_e P_f P_d P_b` and
`ξ_d = P_g P_k`. At a boundary a missing link carries `P = 1`.

Source: Zohar and Cirac, arXiv:1805.05347, `HB` (line 107), `HBtr` (lines 294–301), Fig. 1b and
Fig. 2d, and appendix B, lines 591–615.

## Main results

* `LGT.FermionElimination.prod_four_transformed` — collecting signs and fermionic factors in a
  product of four transformed operators.
* `LGT.FermionElimination.plaquette_fermion_factor` — the auxiliary modes of a plaquette give one
  on the vacuum.
* `LGT.FermionElimination.plaquette_transform` — `HBtr` for the plaquette operator.
* `LGT.FermionElimination.plaquette_adjoint_transform` — `HBtr` for its Hermitian conjugate.
-/

noncomputable section

namespace LGT

namespace FermionElimination

section Reorder

variable {S : Type*} [Ring S] [Algebra ℂ S]

/-- **A product of four transformed operators** `ξ_i K_i W_i`, with fermionic factors `K_i` that
commute with the gauge operators: the sign factors collect on the left with the signs that they
pick up from the earlier operators `W`, and the fermionic factors on the right. -/
theorem prod_four_transformed {ξ₁ ξ₂ ξ₃ ξ₄ K₁ K₂ K₃ K₄ W₁ W₂ W₃ W₄ : S} {s₂ s₃ s₄ : ℂ}
    (hK : ∀ K ∈ [K₁, K₂, K₃, K₄], ∀ x ∈ [ξ₂, ξ₃, ξ₄, W₁, W₂, W₃, W₄], Commute K x)
    (h₂ : W₁ * ξ₂ = s₂ • (ξ₂ * W₁)) (h₃ : W₁ * W₂ * ξ₃ = s₃ • (ξ₃ * (W₁ * W₂)))
    (h₄ : W₁ * W₂ * W₃ * ξ₄ = s₄ • (ξ₄ * (W₁ * W₂ * W₃))) :
    ξ₁ * K₁ * W₁ * (ξ₂ * K₂ * W₂) * (ξ₃ * K₃ * W₃) * (ξ₄ * K₄ * W₄) =
      (s₂ * s₃ * s₄) • (ξ₁ * ξ₂ * ξ₃ * ξ₄ * (W₁ * W₂ * W₃ * W₄) * (K₁ * K₂ * K₃ * K₄)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨⟨k12, k13, k14, k1W1, k1W2, k1W3, k1W4⟩, ⟨-, k23, k24, -, k2W2, k2W3, k2W4⟩,
    ⟨-, -, k34, -, -, k3W3, k3W4⟩, ⟨-, -, -, -, -, -, k4W4⟩⟩ := hK
  have e : ∀ ξ K W : S, Commute K W → ξ * K * W = ξ * W * K := fun ξ K W h ↦ by
    rw [mul_assoc, h.eq, mul_assoc]
  rw [e ξ₁ K₁ W₁ k1W1, e ξ₂ K₂ W₂ k2W2, e ξ₃ K₃ W₃ k3W3, e ξ₄ K₄ W₄ k4W4]
  have L := list_prod_map_mul [(ξ₁ * W₁, K₁), (ξ₂ * W₂, K₂), (ξ₃ * W₃, K₃), (ξ₄ * W₄, K₄)] (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨k12.mul_right k1W2, k13.mul_right k1W3, k14.mul_right k1W4⟩,
      ⟨k23.mul_right k2W3, k24.mul_right k2W4⟩, k34.mul_right k3W4⟩)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at L
  have hs : ξ₁ * W₁ * (ξ₂ * W₂) * (ξ₃ * W₃) * (ξ₄ * W₄) =
      (s₂ * s₃ * s₄) • (ξ₁ * ξ₂ * ξ₃ * ξ₄ * (W₁ * W₂ * W₃ * W₄)) := by
    rw [← one_smul ℂ (ξ₁ * W₁), smul_mul_mul_step h₂, smul_mul_mul_step h₃,
      smul_mul_mul_step h₄, one_mul, mul_assoc s₂]
  calc ξ₁ * W₁ * K₁ * (ξ₂ * W₂ * K₂) * (ξ₃ * W₃ * K₃) * (ξ₄ * W₄ * K₄)
      = ξ₁ * W₁ * (ξ₂ * W₂) * (ξ₃ * W₃) * (ξ₄ * W₄) * (K₁ * K₂ * K₃ * K₄) := by
        simpa only [mul_assoc] using L
    _ = _ := by rw [hs, smul_mul_assoc]

omit [Algebra ℂ S] in
/-- The product of the sign factors of the four links of a plaquette is
`ξ_p = P_a P_b P_e P_f`: the operators `P` of `d, g, k, m` occur twice. -/
theorem xi_plaquette {ι : Type*} {P : ι → S} (hP : IsParityFamily P) (a b d e f g k m : ι) :
    xiHor P d g k m * xiVert P a m * xiHor P e f d b * xiVert P g k = P a * P b * P e * P f := by
  have hperm : List.Perm ([d, g, k, m] ++ [a, m] ++ [e, f, d, b] ++ [g, k])
      ([a, b, e, f] ++ [d, d, g, g, k, k, m, m]) := by
    rw [← Multiset.coe_eq_coe]
    simp only [List.cons_append, List.nil_append, ← Multiset.cons_coe,
      Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
    abel
  have hc : (([d, g, k, m] ++ [a, m] ++ [e, f, d, b] ++ [g, k]).map P).Pairwise Commute :=
    List.pairwise_map.2 (List.pairwise_of_forall fun x y ↦ hP.commute x y)
  have := (hperm.map P).prod_eq' hc
  simp only [List.map_append, List.prod_append] at this
  rw [xiHor, xiVert, xiHor, xiVert, this]
  simp [← mul_assoc, hP.mul_self]

omit [Algebra ℂ S] in
/-- The product of the sign factors in the order `d, c, b, a` of the Hermitian conjugate
plaquette operator is again `ξ_p = P_a P_b P_e P_f`. -/
theorem xi_plaquette_adjoint {ι : Type*} {P : ι → S} (hP : IsParityFamily P)
    (a b d e f g k m : ι) :
    xiVert P g k * xiHor P e f d b * xiVert P a m * xiHor P d g k m = P a * P b * P e * P f := by
  have hperm : List.Perm ([g, k] ++ [e, f, d, b] ++ [a, m] ++ [d, g, k, m])
      ([a, b, e, f] ++ [d, d, g, g, k, k, m, m]) := by
    rw [← Multiset.coe_eq_coe]
    simp only [List.cons_append, List.nil_append, ← Multiset.cons_coe,
      Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
    abel
  have hc : (([g, k] ++ [e, f, d, b] ++ [a, m] ++ [d, g, k, m]).map P).Pairwise Commute :=
    List.pairwise_map.2 (List.pairwise_of_forall fun x y ↦ hP.commute x y)
  have := (hperm.map P).prod_eq' hc
  simp only [List.map_append, List.prod_append] at this
  rw [xiHor, xiVert, xiHor, xiVert, this]
  simp [← mul_assoc, hP.mul_self]

end Reorder

section Fermion

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The auxiliary modes of a plaquette give one on the vacuum**: with Majorana modes `c_i` at
the corners and `F_r = 1 - 2 f_r f_r†`,
`i F_a c₀ c₁ · i F_b c₁ c₂ · i F_c c₃ c₂ · i F_d c₀ c₃ · Ω = Ω`
when the `F_r` commute with the `c_i` and `F_r Ω = -Ω`. Source: arXiv:1805.05347, lines 609–615
(the modes of type I are squared, and the factors of type II give `i⁴ = 1`). -/
theorem plaquette_fermion_factor {c₀ c₁ c₂ c₃ Fa Fb Fc Fd Ω : R}
    (hc : ∀ x ∈ [c₀, c₁, c₂, c₃], x * x = 1) (h₂₃ : c₂ * c₃ = -(c₃ * c₂))
    (h₀₃ : c₀ * c₃ = -(c₃ * c₀))
    (hF : ∀ F ∈ [Fa, Fb, Fc, Fd], (∀ x ∈ [c₀, c₁, c₂, c₃], Commute F x) ∧ F * Ω = -Ω) :
    Complex.I • (Fa * c₀ * c₁) * Complex.I • (Fb * c₁ * c₂) * Complex.I • (Fc * c₃ * c₂) *
      Complex.I • (Fd * c₀ * c₃) * Ω = Ω := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF
  obtain ⟨h0, h1, h2, h3⟩ := hc
  obtain ⟨⟨⟨_, _, _, _⟩, hFa⟩, ⟨⟨hb0, hb1, _, _⟩, hFb⟩, ⟨⟨hc0, hc1, hc2, hc3⟩, hFc⟩,
    ⟨⟨hd0, hd1, hd2, hd3⟩, hFd⟩⟩ := hF
  have hcc : c₀ * c₁ * (c₁ * c₂) * (c₃ * c₂) * (c₀ * c₃) = 1 := by
    have h232 : c₂ * c₃ * c₂ = -c₃ := by rw [h₂₃, neg_mul, mul_assoc, h2, mul_one]
    calc c₀ * c₁ * (c₁ * c₂) * (c₃ * c₂) * (c₀ * c₃)
        = c₀ * (c₁ * c₁) * (c₂ * c₃ * c₂) * c₀ * c₃ := by noncomm_ring
      _ = -(c₀ * (c₃ * c₀) * c₃) := by rw [h1, h232]; noncomm_ring
      _ = 1 := by
        rw [show c₃ * c₀ = -(c₀ * c₃) by rw [h₀₃, neg_neg]]
        rw [show c₀ * -(c₀ * c₃) * c₃ = -(c₀ * c₀ * (c₃ * c₃)) by noncomm_ring, h0, h3, one_mul,
          neg_neg]
  have L := list_prod_map_mul [(Fa, c₀ * c₁), (Fb, c₁ * c₂), (Fc, c₃ * c₂), (Fd, c₀ * c₃)] (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨(hb0.mul_right hb1).symm, (hc0.mul_right hc1).symm, (hd0.mul_right hd1).symm⟩,
      ⟨(hc1.mul_right hc2).symm, (hd1.mul_right hd2).symm⟩, (hd3.mul_right hd2).symm⟩)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at L
  have hFΩ : Fa * Fb * Fc * Fd * Ω = Ω := by
    rw [mul_assoc, hFd, mul_neg, mul_assoc, hFc, mul_neg, neg_neg, mul_assoc, hFb, mul_neg, hFa,
      neg_neg]
  have hI : Complex.I * Complex.I * Complex.I * Complex.I = 1 := by
    rw [Complex.I_mul_I, neg_one_mul, neg_mul, Complex.I_mul_I, neg_neg]
  calc Complex.I • (Fa * c₀ * c₁) * Complex.I • (Fb * c₁ * c₂) * Complex.I • (Fc * c₃ * c₂) *
        Complex.I • (Fd * c₀ * c₃) * Ω
      = (Complex.I * Complex.I * Complex.I * Complex.I) •
          (Fa * c₀ * c₁ * (Fb * c₁ * c₂) * (Fc * c₃ * c₂) * (Fd * c₀ * c₃) * Ω) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = Fa * Fb * Fc * Fd * (c₀ * c₁ * (c₁ * c₂) * (c₃ * c₂) * (c₀ * c₃)) * Ω := by
        rw [hI, one_smul]
        simpa only [mul_assoc] using congrArg (· * Ω) L
    _ = Ω := by rw [hcc, mul_one, hFΩ]

end Fermion

section Plaquette

open Matrix

variable {ι n R : Type*} [Ring R]

/-- `x` commutes with the operators `P` and with the entries of the link variables `U`, as the
Majorana modes and the fermionic factors `1 - 2 f f†` do. Source: arXiv:1805.05347, lines 66–69
(the gauge field and the fermions act on different factors). -/
def CommutesWithLinks (P : ι → R) (U : ι → Matrix n n R) (x : R) : Prop :=
  ∀ ℓ, Commute x (P ℓ) ∧ ∀ i j, Commute x (U ℓ i j)

theorem CommutesWithLinks.fermionFactor [Algebra ℂ R] {P : ι → R} {U : ι → Matrix n n R}
    {F cx cy : R} (hF : CommutesWithLinks P U F) (hx : CommutesWithLinks P U cx)
    (hy : CommutesWithLinks P U cy) : CommutesWithLinks P U (Complex.I • (F * cx * cy)) :=
  fun ℓ ↦ ⟨(((hF ℓ).1.mul_left (hx ℓ).1).mul_left (hy ℓ).1).smul_left _,
    fun i j ↦ (((hF ℓ).2 i j).mul_left ((hx ℓ).2 i j)).mul_left ((hy ℓ).2 i j) |>.smul_left _⟩

/-- The scalar matrix of an element that commutes with the links commutes with the products of
the scalar matrices of the operators `P`, such as the sign factors, and with the link
variables. -/
theorem CommutesWithLinks.commute_scalar [Fintype n] [DecidableEq n] {P : ι → R}
    {U : ι → Matrix n n R} {K : R} (h : CommutesWithLinks P U K) :
    (∀ l : List ι, Commute (scalar n K) (l.map fun ℓ ↦ scalar n (P ℓ)).prod) ∧
      ∀ ℓ, Commute (scalar n K) (U ℓ) :=
  ⟨fun _ ↦ Commute.list_prod_right _ _ fun x hx ↦ by
      obtain ⟨ℓ', -, rfl⟩ := List.mem_map.mp hx
      exact (h ℓ').1.map (Matrix.scalar n),
    fun ℓ ↦ commute_scalar_of_forall (h ℓ).2⟩

variable [Fintype n] [Algebra ℂ R]

omit [Algebra ℂ R] in
theorem scalar_list_prod [DecidableEq n] (P : ι → R) (l : List ι) :
    scalar n (l.map P).prod = (l.map fun ℓ ↦ scalar n (P ℓ)).prod := by
  simp [map_list_prod, List.map_map, Function.comp_def]

/-- **The transformation of the trace of four link variables**: if `Φ` acts on the matrices `W_i`
as `Φ(W_i) = ξ_i K_i W_i` with sign factors `ξ_i` (products of operators `P` along lists of
links) and fermionic factors `K_i` that commute with the gauge field, the signs that the sign
factors pick up from the earlier link variables multiply to one, the sign factors multiply to
`ξ_p` and the fermionic factors give one on `Ω`, then `Φ(Tr(W₁W₂W₃W₄)) Ω = ξ_p Tr(W₁W₂W₃W₄) Ω`. -/
theorem trace_transform_four [DecidableEq n] (Φ : R →+* R) {P : ι → R} {l₁ l₂ l₃ l₄ : List ι}
    {ξp K₁ K₂ K₃ K₄ Ω : R} {W₁ W₂ W₃ W₄ : Matrix n n R} {s₂ s₃ s₄ : ℂ}
    (hW₁ : Φ.mapMatrix W₁ = scalar n (l₁.map P).prod * scalar n K₁ * W₁)
    (hW₂ : Φ.mapMatrix W₂ = scalar n (l₂.map P).prod * scalar n K₂ * W₂)
    (hW₃ : Φ.mapMatrix W₃ = scalar n (l₃.map P).prod * scalar n K₃ * W₃)
    (hW₄ : Φ.mapMatrix W₄ = scalar n (l₄.map P).prod * scalar n K₄ * W₄)
    (hK : ∀ K ∈ [K₁, K₂, K₃, K₄],
      (∀ ℓ, Commute K (P ℓ)) ∧ ∀ W ∈ [W₁, W₂, W₃, W₄], Commute (scalar n K) W)
    (h₂ : W₁ * (l₂.map fun ℓ ↦ scalar n (P ℓ)).prod =
      s₂ • ((l₂.map fun ℓ ↦ scalar n (P ℓ)).prod * W₁))
    (h₃ : W₁ * W₂ * (l₃.map fun ℓ ↦ scalar n (P ℓ)).prod =
      s₃ • ((l₃.map fun ℓ ↦ scalar n (P ℓ)).prod * (W₁ * W₂)))
    (h₄ : W₁ * W₂ * W₃ * (l₄.map fun ℓ ↦ scalar n (P ℓ)).prod =
      s₄ • ((l₄.map fun ℓ ↦ scalar n (P ℓ)).prod * (W₁ * W₂ * W₃)))
    (hs : s₂ * s₃ * s₄ = 1)
    (hξ : (l₁.map P).prod * (l₂.map P).prod * (l₃.map P).prod * (l₄.map P).prod = ξp)
    (hΩ : K₁ * K₂ * K₃ * K₄ * Ω = Ω) :
    Φ (trace (W₁ * W₂ * W₃ * W₄)) * Ω = ξp * trace (W₁ * W₂ * W₃ * W₄) * Ω := by
  have hc : ∀ K ∈ [scalar n K₁, scalar n K₂, scalar n K₃, scalar n K₄],
      ∀ x ∈ [scalar n (l₂.map P).prod, scalar n (l₃.map P).prod, scalar n (l₄.map P).prod, W₁,
        W₂, W₃, W₄], Commute K x := by
    intro K hK' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK'
    obtain ⟨K, hmem, rfl⟩ : ∃ K' ∈ [K₁, K₂, K₃, K₄], K = scalar n K' := by
      rcases hK' with h | h | h | h <;> exact ⟨_, by simp, h⟩
    obtain ⟨hP, hW⟩ := hK K hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hW
    have hl : ∀ l : List ι, Commute (scalar n K) (scalar n (l.map P).prod) := fun l ↦
      (Commute.list_prod_right _ _ fun y hy ↦ by
        obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hy
        exact hP ℓ).map (Matrix.scalar n)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hl _, hl _, hl _, hW _ (by simp), hW _ (by simp), hW _ (by simp), hW _ (by simp)]
  rw [← scalar_list_prod] at h₂ h₃ h₄
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul, hW₁, hW₂,
    hW₃, hW₄, prod_four_transformed hc h₂ h₃ h₄, hs, one_smul]
  simp only [← map_mul, hξ]
  rw [trace_scalar_mul_mul_scalar, mul_assoc _ _ Ω, hΩ]

/-- **The transformed plaquette operator**, `HBtr`: if the conjugation `Φ` by `𝒰` acts on the
link variables of the plaquette by `Urtrans`, then
`Φ(Tr(U_a U_b V_c V_d)) Ω = ξ_p Tr(U_a U_b V_c V_d) Ω` with `ξ_p = P_a P_b P_e P_f`, for `V` the
adjoint link variables (`V_ℓ = U_ℓ†` in the source) and `Ω` the vacuum of the modes of type II.
The links are named as in the module docstring (Fig. 1b and 2d of the source), and `F_r` stands
for `1 - 2 f_r f_r†`. Source: arXiv:1805.05347, `HBtr`, lines 294–301, and lines 591–615. -/
theorem plaquette_transform (Φ : R →+* R) {P : ι → R} (hP : IsParityFamily P)
    {a b c d e f g k m : ι} (hnd : [a, b, c, d, e, f, g, k, m].Nodup)
    {U V : ι → Matrix n n R} (hU : ∀ ℓ i j, IsLinkOp P ℓ (U ℓ i j))
    (hV : ∀ ℓ i j, IsLinkOp P ℓ (V ℓ i j)) {F : ι → R} {c₀ c₁ c₂ c₃ Ω : R}
    (hc : ∀ x ∈ [c₀, c₁, c₂, c₃],
      x * x = 1 ∧ CommutesWithLinks P U x ∧ CommutesWithLinks P V x)
    (h₂₃ : c₂ * c₃ = -(c₃ * c₂)) (h₀₃ : c₀ * c₃ = -(c₃ * c₀))
    (hF : ∀ r, CommutesWithLinks P U (F r) ∧ CommutesWithLinks P V (F r) ∧
      (∀ x ∈ [c₀, c₁, c₂, c₃], Commute (F r) x) ∧ F r * Ω = -Ω)
    (ha : Urtrans Φ (xiHor P d g k m) (F a) c₀ c₁ (U a))
    (hb : Urtrans Φ (xiVert P a m) (F b) c₁ c₂ (U b))
    (hc' : Urtrans Φ (xiHor P e f d b) (F c) c₃ c₂ (V c))
    (hd : Urtrans Φ (xiVert P g k) (F d) c₀ c₃ (V d)) :
    Φ (trace (U a * U b * V c * V d)) * Ω =
      P a * P b * P e * P f * trace (U a * U b * V c * V d) * Ω := by
  classical
  obtain ⟨-, h0U, h0V⟩ := hc c₀ (by simp)
  obtain ⟨-, h1U, h1V⟩ := hc c₁ (by simp)
  obtain ⟨-, h2U, h2V⟩ := hc c₂ (by simp)
  obtain ⟨-, h3U, h3V⟩ := hc c₃ (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, -, had, hae, haf, hag, hak, ham⟩, ⟨-, hbd, hbe, hbf, hbg, hbk, -⟩,
    ⟨-, -, -, hcg, hck, -⟩, -⟩ := hnd
  have hK : ∀ r {x y : R}, CommutesWithLinks P U x → CommutesWithLinks P V x →
      CommutesWithLinks P U y → CommutesWithLinks P V y →
      (∀ ℓ, Commute (Complex.I • (F r * x * y)) (P ℓ)) ∧ ∀ W ∈ [U a, U b, V c, V d],
        Commute (scalar n (Complex.I • (F r * x * y))) W := fun r x y hxU hxV hyU hyV ↦ by
    have hU' := (hF r).1.fermionFactor hxU hyU
    have hV' := (hF r).2.1.fermionFactor hxV hyV
    refine ⟨fun ℓ ↦ (hU' ℓ).1, fun W hW ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl
    exacts [hU'.commute_scalar.2 a, hU'.commute_scalar.2 b, hV'.commute_scalar.2 c,
      hV'.commute_scalar.2 d]
  have hUa := isLinkOp_scalar (n := n) (hU a)
  have hUb := isLinkOp_scalar (n := n) (hU b)
  have hVc := isLinkOp_scalar (n := n) (hV c)
  refine trace_transform_four Φ (ha.mapMatrix fun i j ↦ (h1U a).2 i j)
    (hb.mapMatrix fun i j ↦ (h2U b).2 i j) (hc'.mapMatrix fun i j ↦ (h2V c).2 i j)
    (hd.mapMatrix fun i j ↦ (h3V d).2 i j) ?_ (hUa.mul_prod [a, m])
    (mul_mul_eq_smul (hUa.mul_prod [e, f, d, b]) (hUb.mul_prod [e, f, d, b]))
    (mul_mul_eq_smul (mul_mul_eq_smul (hUa.mul_prod [g, k]) (hUb.mul_prod [g, k]))
      (hVc.mul_prod [g, k])) ?_ (xi_plaquette hP a b d e f g k m)
    (plaquette_fermion_factor (fun x hx ↦ (hc x hx).1) h₂₃ h₀₃ fun F' hF' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF'
      rcases hF' with rfl | rfl | rfl | rfl <;> exact ⟨(hF _).2.2.1, (hF _).2.2.2⟩)
  · intro K hK'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK'
    rcases hK' with rfl | rfl | rfl | rfl
    exacts [hK a h0U h0V h1U h1V, hK b h1U h1V h2U h2V, hK c h3U h3V h2U h2V,
      hK d h0U h0V h3U h3V]
  · simp [Ne.symm ham, Ne.symm hae, Ne.symm haf, Ne.symm had, Ne.symm hab,
      Ne.symm hbe, Ne.symm hbf, Ne.symm hbd, Ne.symm hag, Ne.symm hak, Ne.symm hbg,
      Ne.symm hbk, Ne.symm hcg, Ne.symm hck]

/-- **The transformed Hermitian conjugate plaquette operator**, the `h.c.` part of `HBtr`: under
the same hypotheses, now for the link variables of `Tr(U_d U_c V_b V_a)` (with `V = U†` this is
`Tr(U_a U_b U_c† U_d†)†`), `Φ(Tr(U_d U_c V_b V_a)) Ω = ξ_p Tr(U_d U_c V_b V_a) Ω`. Source:
arXiv:1805.05347, `HBtr`, lines 294–301, and lines 591–615. -/
theorem plaquette_adjoint_transform (Φ : R →+* R) {P : ι → R} (hP : IsParityFamily P)
    {a b c d e f g k m : ι} (hnd : [a, b, c, d, e, f, g, k, m].Nodup)
    {U V : ι → Matrix n n R} (hU : ∀ ℓ i j, IsLinkOp P ℓ (U ℓ i j))
    (hV : ∀ ℓ i j, IsLinkOp P ℓ (V ℓ i j)) {F : ι → R} {c₀ c₁ c₂ c₃ Ω : R}
    (hc : ∀ x ∈ [c₀, c₁, c₂, c₃],
      x * x = 1 ∧ CommutesWithLinks P U x ∧ CommutesWithLinks P V x)
    (h₂₁ : c₂ * c₁ = -(c₁ * c₂)) (h₀₁ : c₀ * c₁ = -(c₁ * c₀))
    (hF : ∀ r, CommutesWithLinks P U (F r) ∧ CommutesWithLinks P V (F r) ∧
      (∀ x ∈ [c₀, c₁, c₂, c₃], Commute (F r) x) ∧ F r * Ω = -Ω)
    (hd : Urtrans Φ (xiVert P g k) (F d) c₀ c₃ (U d))
    (hc' : Urtrans Φ (xiHor P e f d b) (F c) c₃ c₂ (U c))
    (hb : Urtrans Φ (xiVert P a m) (F b) c₁ c₂ (V b))
    (ha : Urtrans Φ (xiHor P d g k m) (F a) c₀ c₁ (V a)) :
    Φ (trace (U d * U c * V b * V a)) * Ω =
      P a * P b * P e * P f * trace (U d * U c * V b * V a) * Ω := by
  classical
  obtain ⟨-, h0U, h0V⟩ := hc c₀ (by simp)
  obtain ⟨-, h1U, h1V⟩ := hc c₁ (by simp)
  obtain ⟨-, h2U, h2V⟩ := hc c₂ (by simp)
  obtain ⟨-, h3U, h3V⟩ := hc c₃ (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨-, hac, had, -, -, -, -, ham⟩, ⟨-, hbd, -, -, hbg, hbk, hbm⟩,
    ⟨hcd, -, -, hcg, hck, hcm⟩, ⟨hde, hdf, hdg, hdk, hdm⟩, -⟩ := hnd
  have hK : ∀ r {x y : R}, CommutesWithLinks P U x → CommutesWithLinks P V x →
      CommutesWithLinks P U y → CommutesWithLinks P V y →
      (∀ ℓ, Commute (Complex.I • (F r * x * y)) (P ℓ)) ∧ ∀ W ∈ [U d, U c, V b, V a],
        Commute (scalar n (Complex.I • (F r * x * y))) W := fun r x y hxU hxV hyU hyV ↦ by
    have hU' := (hF r).1.fermionFactor hxU hyU
    have hV' := (hF r).2.1.fermionFactor hxV hyV
    refine ⟨fun ℓ ↦ (hU' ℓ).1, fun W hW ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl
    exacts [hU'.commute_scalar.2 d, hU'.commute_scalar.2 c, hV'.commute_scalar.2 b,
      hV'.commute_scalar.2 a]
  have hmem : ∀ x, x ∈ [c₀, c₃, c₂, c₁] → x ∈ [c₀, c₁, c₂, c₃] := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  have hUd := isLinkOp_scalar (n := n) (hU d)
  have hUc := isLinkOp_scalar (n := n) (hU c)
  have hVb := isLinkOp_scalar (n := n) (hV b)
  refine trace_transform_four Φ (hd.mapMatrix fun i j ↦ (h3U d).2 i j)
    (hc'.mapMatrix fun i j ↦ (h2U c).2 i j) (hb.mapMatrix fun i j ↦ (h2V b).2 i j)
    (ha.mapMatrix fun i j ↦ (h1V a).2 i j) ?_ (hUd.mul_prod [e, f, d, b])
    (mul_mul_eq_smul (hUd.mul_prod [a, m]) (hUc.mul_prod [a, m]))
    (mul_mul_eq_smul (mul_mul_eq_smul (hUd.mul_prod [d, g, k, m]) (hUc.mul_prod [d, g, k, m]))
      (hVb.mul_prod [d, g, k, m])) ?_ (xi_plaquette_adjoint hP a b d e f g k m)
    (plaquette_fermion_factor (c₁ := c₃) (c₃ := c₁) (fun x hx ↦ (hc x (hmem x hx)).1) h₂₁
      h₀₁ fun F' hF' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hF'
        rcases hF' with rfl | rfl | rfl | rfl <;>
          exact ⟨fun x hx ↦ (hF _).2.2.1 x (hmem x hx), (hF _).2.2.2⟩)
  · intro K hK'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK'
    rcases hK' with rfl | rfl | rfl | rfl
    exacts [hK d h0U h0V h3U h3V, hK c h3U h3V h2U h2V, hK b h1U h1V h2U h2V,
      hK a h0U h0V h1U h1V]
  · simp [Ne.symm hde, Ne.symm hdf, Ne.symm hdg, Ne.symm hdk, Ne.symm hdm, had, hac,
      Ne.symm hcm, Ne.symm hcg, Ne.symm hck, Ne.symm hbg, Ne.symm hbk, Ne.symm hbm,
      Ne.symm hcd, Ne.symm hbd]

end Plaquette

end FermionElimination

end LGT

end
