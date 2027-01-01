/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Z2FermionElimination

/-!
# Pauli operators on the links of the `ℤ₂` gauge theory

The links of a `ℤ₂` gauge theory are qubits: on the space of the links, with basis the
configurations `l : E → ZMod 2` of fluxes, `Z_e` is the sign `(-1)^{l_e}` (the operator `P_e` of
the source), `X_e` flips the flux of `e` (the operator `U_e`), and `Y_e = i X_e Z_e`. The Gauss
operator `G(v) = ∏ Z_e` over the links at `v` is `(-1)^{div l (v)}`, and `Π_{±1}(v) = (1 ± G(v))/2`.
Source: Irmejs, Bañuls and Cirac, arXiv:2206.08909, lines 141–166 and 219–222.

In these operators this file writes the terms of `LGT.FluxMatter.z2Hamiltonian` for a staggered
background, on any finite lattice whose links join sites of opposite parity:

* the mass term, up to a constant (`LGT.FluxMatter.z2Mass_eq`);
* the hopping terms, with the projectors `Π_{-1}` and `Π_1` of arXiv:2206.08909, lines 207–212
  (`LGT.FluxMatter.z2Hop_eq_projectors`).

## Main definitions

* `LGT.FluxMatter.linkX`, `LGT.FluxMatter.linkY`, `LGT.FluxMatter.linkZ` — the Pauli operators of
  a link.
* `LGT.FluxMatter.gaussSign`, `LGT.FluxMatter.gaussProj` — `G(v)` and `Π_{±1}(v)`.
* `LGT.FluxMatter.z2Hop` — the hopping term of a link and its adjoint.

## Main results

* `LGT.FluxMatter.z2Hop_single` — the action of a hopping term on the configurations.
* `LGT.FluxMatter.z2Mass_eq`, `LGT.FluxMatter.z2Hop_eq_projectors`.
-/

open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open HardCoreBoson FermionElimination

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ### The Pauli operators -/

/-- **The operator `Z_e`** of a link, the sign `(-1)^{l_e}` of its flux: the operator `P_e` of
arXiv:2206.08909, lines 141–158. -/
def linkZ (e : E) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  diagEnd fun l ↦ LGT.paritySign (l e)

/-- **The operator `X_e`** of a link, the flip of its flux: the link operator `U_e` of
arXiv:2206.08909, lines 141–158. -/
def linkX (e : E) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  shiftEnd ℂ fun l ↦ l + Pi.single e 1

/-- **The operator `Y_e = i X_e Z_e`** of a link. -/
def linkY (e : E) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  Complex.I • (linkX e * linkZ e)

omit [DecidableEq E] in
theorem linkZ_single (e : E) (l : E → ZMod 2) (a : ℂ) :
    linkZ e (Finsupp.single l a) = Finsupp.single l (LGT.paritySign (l e) * a) :=
  diagEnd_single _ _ _

theorem linkX_single (e : E) (l : E → ZMod 2) (a : ℂ) :
    linkX e (Finsupp.single l a) = Finsupp.single (l + Pi.single e 1) a :=
  shiftEnd_single _ _ _

theorem linkY_single (e : E) (l : E → ZMod 2) (a : ℂ) :
    linkY e (Finsupp.single l a) =
      Finsupp.single (l + Pi.single e 1) (Complex.I * (LGT.paritySign (l e) * a)) := by
  rw [linkY, LinearMap.smul_apply, mul_apply_eq_comp, linkZ_single, linkX_single,
    Finsupp.smul_single, smul_eq_mul]

/-- **Two operators `X` with their signs are two operators `Y`**: for links `a, b, c, d` with
`a ≠ b` and `a, b ∉ {c, d}`, and links `p, q ∉ {a, b, c, d}`,
`Z_a Z_b Z_p Z_q X_a X_b X_c X_d = -Y_a Y_b X_c X_d Z_p Z_q`, since `Z X = i Y` on two links. -/
theorem linkZ_mul_linkX_eq_neg_linkY {a b c d p q : E} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hp : p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d)
    (hq : q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d) :
    linkZ a * linkZ b * linkZ p * linkZ q * (linkX a * linkX b * linkX c * linkX d) =
      -(linkY a * linkY b * linkX c * linkX d * linkZ p * linkZ q) := by
  refine Finsupp.lhom_ext fun l z ↦ ?_
  simp only [LinearMap.neg_apply, mul_apply_eq_comp, linkZ_single, linkX_single, linkY_single,
    ← Finsupp.single_neg, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab,
    Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hac, Pi.single_eq_of_ne had,
    Pi.single_eq_of_ne hbc, Pi.single_eq_of_ne hbd, Pi.single_eq_of_ne hp.1,
    Pi.single_eq_of_ne hp.2.1, Pi.single_eq_of_ne hp.2.2.1, Pi.single_eq_of_ne hp.2.2.2,
    Pi.single_eq_of_ne hq.1, Pi.single_eq_of_ne hq.2.1, Pi.single_eq_of_ne hq.2.2.1,
    Pi.single_eq_of_ne hq.2.2.2, add_zero, LGT.paritySign_add, LGT.paritySign_one]
  congr 1
  linear_combination (LGT.paritySign (l a) * LGT.paritySign (l b) * LGT.paritySign (l p) *
      LGT.paritySign (l q) * z) *
    Complex.I_mul_I

/-! ### The Gauss operators and their projectors -/

variable [Fintype E] (Λ : Lattice V E)

/-- **The Gauss operator** `G(v) = P_u P_r P_d† P_l† = (-1)^{div l (v)}` of a vertex, the product
of the operators `Z_e` of the links at `v`. Source: arXiv:2206.08909, lines 148–152. -/
def gaussSign (v : V) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  diagEnd fun l ↦ LGT.paritySign (Λ.divergence l v)

/-- **The projector `Π_ρ(v) = (1 + ρ G(v)) / 2`** on the configurations with `G(v) = ρ`, for
`ρ = ± 1`. Source: arXiv:2206.08909, lines 207 and 219–222. -/
def gaussProj (ρ : ℂ) (v : V) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  (1 / 2 : ℂ) • (1 + ρ • gaussSign Λ v)

omit [DecidableEq E] in
theorem gaussSign_single (v : V) (l : E → ZMod 2) (a : ℂ) :
    gaussSign Λ v (Finsupp.single l a) = Finsupp.single l (LGT.paritySign (Λ.divergence l v) * a) :=
  diagEnd_single _ _ _

omit [DecidableEq E] in
theorem gaussProj_single (ρ : ℂ) (v : V) (l : E → ZMod 2) (a : ℂ) :
    gaussProj Λ ρ v (Finsupp.single l a) =
      Finsupp.single l ((1 + ρ * LGT.paritySign (Λ.divergence l v)) / 2 * a) := by
  rw [gaussProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, gaussSign_single, Finsupp.smul_single, ← Finsupp.single_add,
    Finsupp.smul_single]
  congr 1
  simp only [smul_eq_mul]
  ring

/-! ### The terms of the Hamiltonian -/

variable {Λ} (O : LinkOrder Λ) (s : V → ℤ)

theorem ite_eq_one_eq (x : ZMod 2) : (if x = 1 then 1 else 0 : ℂ) = (1 - LGT.paritySign x) / 2 := by
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl <;> norm_num

omit [DecidableEq E] in
/-- The sign of the Gauss charge is the sign of the divergence times that of the background. -/
theorem paritySign_z2Charge (l : E → ZMod 2) (v : V) :
    LGT.paritySign (z2Charge Λ s l v) =
      LGT.paritySign (s v) * LGT.paritySign (Λ.divergence l v) := by
  rw [z2Charge, LGT.paritySign_add, mul_comm]

omit [DecidableEq E] in
/-- **The mass term of staggered fermions on the links alone** is `(m/2) Σ_v (1 - G(v))`, up to
the constant `(m/2) Σ_v ((-1)^{s(v)} - 1)`, minus the mass of the odd sites. Source:
arXiv:2206.08909, lines 208–210 and 223–226, which drop the constant. -/
theorem z2Mass_eq [Fintype V] (m : ℂ) :
    (diagEnd fun l : E → ZMod 2 ↦
        ∑ v, LGT.paritySign (s v) * m * if z2Charge Λ s l v = 1 then 1 else 0) =
      (m / 2) • ∑ v, (1 - gaussSign Λ v) +
        (m / 2 * ∑ v, (LGT.paritySign (s v) - 1)) • (1 : Module.End ℂ ((E → ZMod 2) →₀ ℂ)) := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    one_apply_eq_self, gaussSign_single, diagEnd_single, ← Finsupp.single_sub,
    ← Finsupp.single_finsetSum, Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ite_eq_one_eq, paritySign_z2Charge]
  linear_combination (-(1 / 2 : ℂ) * m * a * LGT.paritySign (Λ.divergence l v)) *
    LGT.paritySign_mul_self (s v : ZMod 2)

/-- **The hopping term of a link on the links alone**: `ψ†_x U_e ψ_y` for the link `e` from `x` to
`y`, and its adjoint `ψ†_y U_e† ψ_x`. -/
def z2Hop (e : E) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  z2String O s (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
    z2String O s (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))

omit [DecidableEq V] [Fintype E] in
/-- The sign factor of a link does not contain the link. -/
theorem linkSign_xiLinks_add_single (e : E) (l : E → ZMod 2) :
    linkSign (O.xiLinks e) (l + Pi.single e 1) = linkSign (O.xiLinks e) l := by
  rw [linkSign_eq, linkSign_eq, sum_map_add_single, O.count_xiLinks_self, Nat.cast_zero, add_zero]

omit [DecidableEq E] in
theorem hopAmp_sub_hopAmp (Λ : Lattice V E) (l : E → ZMod 2) (x y : V) :
    hopAmp ℂ x y (z2Occ Λ s l) - hopAmp ℂ y x (z2Occ Λ s l) =
      (LGT.paritySign (z2Charge Λ s l x) - LGT.paritySign (z2Charge Λ s l y)) / 2 := by
  rw [hopAmp, hopAmp, z2Occ, z2Occ]
  generalize z2Charge Λ s l x = a
  generalize z2Charge Λ s l y = b
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- **The action of a hopping term on the configurations**, for a link from `x` to `y`:
`|l⟩ ↦ -(i/2) ξ_e(l) ((-1)^{q_x(l)} - (-1)^{q_y(l)}) |l + δ_e⟩`, with the Gauss charges `q`. -/
theorem z2Hop_single (e : E) (l : E → ZMod 2) (a : ℂ) :
    z2Hop O s e (Finsupp.single l a) = Finsupp.single (l + Pi.single e 1)
      (-(Complex.I / 2) * linkSign (O.xiLinks e) l *
        (LGT.paritySign (z2Charge Λ s l (Λ.src e)) - LGT.paritySign (z2Charge Λ s l (Λ.dst e))) *
          a) := by
  have hf : (l + fun f ↦ (Lattice.Path.forward e (.nil (Λ.dst e)) :
      Λ.Path (Λ.src e) (Λ.dst e)).flow f • (1 : ZMod 2)) = l + Pi.single e 1 := by
    rw [flow_forward_smul]
    congr 1
    funext f
    simp [Lattice.Path.flow]
  have hb : (l + fun f ↦ (Lattice.Path.backward e (.nil (Λ.src e)) :
      Λ.Path (Λ.dst e) (Λ.src e)).flow f • (1 : ZMod 2)) = l + Pi.single e 1 := by
    rw [flow_backward_smul]
    congr 1
    funext f
    simp [Lattice.Path.flow]
  rw [z2Hop, LinearMap.add_apply, z2String_single, z2String_single, hf, hb,
    LinkOrder.pathCoeff_forward, LinkOrder.pathCoeff_backward, ← Finsupp.single_add]
  simp only [Lattice.Path.linkList_forward, Lattice.Path.linkList_backward,
    Lattice.Path.linkList_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    linkSign_xiLinks_add_single]
  congr 1
  linear_combination (-Complex.I * linkSign (O.xiLinks e) l * a) *
    hopAmp_sub_hopAmp s Λ l (Λ.src e) (Λ.dst e)

/-- **The hopping terms with the projectors of the Gauss law.** For a staggered background, a link
`e` from `x` to `y` whose ends have opposite parities,
`ψ†_x U_e ψ_y + h.c. = -i (-1)^{s(x)} (ξ_e Π_{-1}(x) U_e Π_1(y) - Π_1(y) U_e Π_{-1}(x) ξ_e)`; the
second term is `h.c.` The sign `(-1)^{s(x)}` comes from the background of the odd sites. Source:
arXiv:2206.08909, lines 207–212. -/
theorem z2Hop_eq_projectors (e : E) (he : LGT.paritySign (s (Λ.dst e))
    = -LGT.paritySign (s (Λ.src e))) :
    z2Hop O s e = (-Complex.I * LGT.paritySign (s (Λ.src e))) •
      (diagEnd (linkSign (O.xiLinks e)) * gaussProj Λ (-1) (Λ.src e) * linkX e *
          gaussProj Λ 1 (Λ.dst e) -
        gaussProj Λ 1 (Λ.dst e) * linkX e * gaussProj Λ (-1) (Λ.src e) *
          diagEnd (linkSign (O.xiLinks e))) := by
  have hne := O.src_ne_dst e
  have hdiv : ∀ (l : E → ZMod 2) (v : V), v = Λ.src e ∨ v = Λ.dst e →
      LGT.paritySign (Λ.divergence (l + Pi.single e 1) v) = -LGT.paritySign (Λ.divergence l v) := by
    intro l v hv
    have h := z2Charge_add_single Λ 0 l e v
    simp only [z2Charge, Pi.zero_apply, Int.cast_zero, add_zero] at h
    rw [h, LGT.paritySign_add, LGT.paritySign_add]
    rcases hv with rfl | rfl
    · simp [hne.symm]
    · simp [hne]
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [z2Hop_single, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    gaussProj_single, linkX_single, diagEnd_single, ← Finsupp.single_sub, Finsupp.smul_single,
    linkSign_xiLinks_add_single, hdiv l _ (Or.inl rfl), hdiv l _ (Or.inr rfl), paritySign_z2Charge,
    he, smul_eq_mul]
  congr 1
  ring

end FluxMatter

end LGT
