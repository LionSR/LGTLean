/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Z2SpinOperators
import LGTLean.Models.FluxMatter.ZNInvariantOperators
import LGTLean.Reduction.FermionElimination.RectangularTorusOrder

/-!
# The `ℤ₂` gauge theory with staggered fermions as a spin system on the torus

The `ℤ₂` lattice gauge theory with staggered fermions on the `M × N` torus, `M` and `N` even, is
equivalent to a system of qubits on the `2 M N` links alone: Irmejs, Bañuls and Cirac,
arXiv:2206.08909, lines 118–256. The Hamiltonian

`H = λ_E Σ_l (2 - 2 P_l) + λ_B Σ_p (2 - 2 U_{p₁} U_{p₂} U_{p₃} U_{p₄}) + m Σ_x (-1)^{s(x)} a†_x a_x
  + ε Σ_l (a†_x U_l a_y + h.c.)`

restricted to the states satisfying the Gauss law is, up to a constant and a unitary,

`-2 λ_E Σ_l Z_l + 2 λ_B Σ_p Y_{p₁} Y_{p₂} X_{p₃} X_{p₄} Z_{p₅} Z_{p₆}
  + (m/2) Σ_x (1 - Z_u Z_r Z_d Z_l)
  - (ε/2) Σ_x (-1)^{s(x)} (Y_r Z_{d'} (1 + …) + Y_u Z_r (1 + …))`.

The fermions become hard-core bosons with the phases `ξ_h, ξ_v, ξ_p`
(`LGT.FermionElimination.rectOrder`), and the Gauss law determines the matter from the links; both
steps are `LGT.FluxMatter.fermionicHamiltonian_comp_z2Embed` for an arbitrary lattice. The result
holds on the whole gauge-invariant subspace: the product of the Gauss operators over all sites is
the identity on the links, so there is no constraint on the qubits, and no choice of boundary
conditions or of a sector is needed.

**Local fix (sign of the magnetic term):** in `LGT.Z2Fermion.spinHamiltonian` and
`LGT.Z2Fermion.exists_spin_equivalence`, the source prints `-2 λ_B` for `Y Y X X Z Z`; since
`ξ_p X_{p₁} X_{p₂} X_{p₃} X_{p₄} = -Y_{p₁} Y_{p₂} X_{p₃} X_{p₄} Z_{p₅} Z_{p₆}`
(`LGT.Z2Fermion.xi_mul_plaquette`, from `Z X = i Y` on two links), the correct coefficient is
`+2 λ_B` (the printed sign gives a different spectrum on the `2 × 2` torus). The source also
drops the additive constant `4 λ_E M N + 2 λ_B M N - m M N / 2`. See
`docs/paper-gaps/ibc22_z2_spin_hamiltonian.tex`.

## Main definitions

* `LGT.Z2Fermion.fermionHamiltonian` — the gauge theory with staggered fermions.
* `LGT.Z2Fermion.spinHamiltonian` — the Hamiltonian of the link qubits, with
  `LGT.Z2Fermion.plaquetteTerm`, `LGT.Z2Fermion.horizontalTerm`, `LGT.Z2Fermion.verticalTerm`.

## Main results

* `LGT.Z2Fermion.exists_spin_equivalence` — **the equivalence**: an inner-product preserving map
  from the qubits onto the gauge-invariant states that intertwines the two Hamiltonians.
* `LGT.Z2Fermion.z2Hop_rect_eq_projectors` — the hopping terms with the projectors `Π_{±1}`.
* `LGT.Z2Fermion.z2Hop_hor`, `LGT.Z2Fermion.z2Hop_vert`, `LGT.Z2Fermion.xi_mul_plaquette` — the
  terms in Pauli operators.
-/

open ManyBody

noncomputable section

namespace LGT

namespace Z2Fermion

open AbelianFlux FermionElimination FluxMatter

variable {M N : ℕ}

/-! ### The staggering and the Gauss operators on the torus -/

/-- **The background of the odd sites**: `s(x, y) = x + y` modulo two, `0` on the even and `1` on
the odd sites. The charge of a site is `n - s`, so that an occupied odd site is neutral and an
empty one carries the antiparticle. Source: arXiv:2206.08909, lines 122 and 179–184. -/
def background (v : ZMod M × ZMod N) : ℤ :=
  ((v.1.val + v.2.val) % 2 : ℕ)

/-- **The staggering sign** `(-1)^{s(x, y)} = (-1)^{x + y}`. Source: arXiv:2206.08909,
line 122. -/
def stagger (v : ZMod M × ZMod N) : ℂ :=
  (-1) ^ (v.1.val + v.2.val)

/-- The background modulo two is `x + y` modulo two. -/
theorem background_cast [NeZero M] [NeZero N] (v : ZMod M × ZMod N) :
    (background v : ZMod 2) = (v.1.cast + v.2.cast : ZMod 2) := by
  rw [background, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_val,
    ZMod.natCast_val]

/-- The sign of the background is the staggering sign. -/
theorem paritySign_background (v : ZMod M × ZMod N) : LGT.paritySign (background v) =
    stagger v := by
  rw [background, Int.cast_natCast, ZMod.natCast_mod, LGT.paritySign_natCast, stagger]

variable [NeZero M] [NeZero N]

/-- Neighbouring sites have opposite parities when `M` and `N` are even. -/
theorem stagger_dst (hM : Even M) (hN : Even N) (e : (ZMod M × ZMod N) × Bool) :
    stagger ((rectangularTorus M N).dst e) = -stagger ((rectangularTorus M N).src e) := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := e
  · rw [← paritySign_background, ← paritySign_background, background_cast, background_cast]
    simp only [ZMod.cast_add hM.two_dvd, ZMod.cast_one hM.two_dvd, LGT.paritySign_add,
        LGT.paritySign_one]
    ring
  · rw [← paritySign_background, ← paritySign_background, background_cast, background_cast]
    simp only [ZMod.cast_add hN.two_dvd, ZMod.cast_one hN.two_dvd, LGT.paritySign_add,
        LGT.paritySign_one]
    ring

/-- There are as many even as odd sites. -/
theorem sum_stagger (hM : Even M) (hN : Even N) : ∑ v : ZMod M × ZMod N, stagger v = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight ((1, 0) : ZMod M × ZMod N)) stagger
  have h' : ∀ v : ZMod M × ZMod N, stagger (Equiv.addRight (1, 0) v) = -stagger v := fun v ↦ by
    have := stagger_dst hM hN (v, false)
    simpa [Prod.add_def] using this
  simp only [h', Finset.sum_neg_distrib] at h
  linear_combination -(1 / 2 : ℂ) * h

/-- The divergence of a flux configuration at a site is the sum modulo two of the fluxes of its
four links. -/
theorem divergence_rect (l : (ZMod M × ZMod N) × Bool → ZMod 2) (v : ZMod M × ZMod N) :
    (rectangularTorus M N).divergence l v =
      l (v, true) + l (v, false) + l (rectLeft v) + l (rectDown v) := by
  have h₁ : ∀ w : ZMod M × ZMod N, ((w.1 + 1, w.2) = v) = (w = (v.1 - 1, v.2)) := fun w ↦ by
    simp [Prod.ext_iff, eq_sub_iff_add_eq]
  have h₂ : ∀ w : ZMod M × ZMod N, ((w.1, w.2 + 1) = v) = (w = (v.1, v.2 - 1)) := fun w ↦ by
    simp [Prod.ext_iff, eq_sub_iff_add_eq]
  simp only [Lattice.divergence, Fintype.sum_prod_type (α₂ := Bool), Fintype.sum_bool,
    Finset.sum_add_distrib, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, CharTwo.sub_eq_add]
  rw [rectLeft, rectDown]
  ring

/-- **The Gauss operator on the torus** is `G(x, y) = Z_u Z_r Z_d Z_l`. Source: arXiv:2206.08909,
lines 148–152 and 163–166. -/
theorem gaussSign_rect (v : ZMod M × ZMod N) :
    gaussSign (rectangularTorus M N) v =
      linkZ (v, true) * linkZ (v, false) * linkZ (rectDown v) * linkZ (rectLeft v) := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [gaussSign_single, mul_apply_eq_comp, linkZ_single, divergence_rect, LGT.paritySign_add]
  congr 1
  ring

/-! ### The spin Hamiltonian -/

/-- **The plaquette term** `Y_{p₁} Y_{p₂} X_{p₃} X_{p₄} Z_{p₅} Z_{p₆}` of the plaquette with lower
left corner `v`: `p₁, p₂, p₃, p₄` are its lower, right, upper and left links, and `p₅, p₆` the
links up and to the left at its upper left corner. Source: arXiv:2206.08909, lines 248–251, with the
labels of its first figure (`LatFig`). -/
def plaquetteTerm (v : ZMod M × ZMod N) :
    Module.End ℂ (((ZMod M × ZMod N) × Bool → ZMod 2) →₀ ℂ) :=
  linkY (v, false) * linkY ((v.1 + 1, v.2), true) * linkX ((v.1, v.2 + 1), false) *
    linkX (v, true) * linkZ ((v.1, v.2 + 1), true) * linkZ (rectLeft (v.1, v.2 + 1))

/-- **The horizontal hopping term**
`Y_r(x, y) Z_d(x+1, y) (1 + Z_u Z_l Z_d(x, y) Z_d Z_r Z_u(x+1, y))`. Source: arXiv:2206.08909,
lines 231–240 (the last line of `H_H`). -/
def horizontalTerm (v : ZMod M × ZMod N) :
    Module.End ℂ (((ZMod M × ZMod N) × Bool → ZMod 2) →₀ ℂ) :=
  linkY (v, false) * linkZ (rectDown (v.1 + 1, v.2)) *
    (1 + linkZ (v, true) * linkZ (rectLeft v) * linkZ (rectDown v) *
      (linkZ (rectDown (v.1 + 1, v.2)) * linkZ ((v.1 + 1, v.2), false) *
        linkZ ((v.1 + 1, v.2), true)))

/-- **The vertical hopping term**
`Y_u(x, y) Z_r(x, y) (1 + Z_r Z_l Z_d(x, y) Z_l Z_r Z_u(x, y+1))`. Source: arXiv:2206.08909,
lines 243–246. -/
def verticalTerm (v : ZMod M × ZMod N) :
    Module.End ℂ (((ZMod M × ZMod N) × Bool → ZMod 2) →₀ ℂ) :=
  linkY (v, true) * linkZ (v, false) *
    (1 + linkZ (v, false) * linkZ (rectLeft v) * linkZ (rectDown v) *
      (linkZ (rectLeft (v.1, v.2 + 1)) * linkZ ((v.1, v.2 + 1), false) *
        linkZ ((v.1, v.2 + 1), true)))

/-- **The `ℤ₂` theory with staggered fermions as a spin system** of the `2 M N` links:
`-2 λ_E Σ_l Z_l + 2 λ_B Σ_p Y_{p₁} Y_{p₂} X_{p₃} X_{p₄} Z_{p₅} Z_{p₆}
+ (m/2) Σ_x (1 - Z_u Z_r Z_d Z_l) - (ε/2) Σ_x (-1)^{s(x)} (H_h(x) + H_v(x))`. Source:
arXiv:2206.08909, lines 223–251. -/
def spinHamiltonian (M N : ℕ) [NeZero M] [NeZero N] (lE lB m ε : ℂ) :
    Module.End ℂ (((ZMod M × ZMod N) × Bool → ZMod 2) →₀ ℂ) :=
  (-2 * lE) • ∑ e, linkZ e + (2 * lB) • ∑ v, plaquetteTerm v +
    (m / 2) • ∑ v : ZMod M × ZMod N,
      (1 - linkZ (v, true) * linkZ (v, false) * linkZ (rectDown v) * linkZ (rectLeft v)) +
    (-(ε / 2)) • ∑ v, stagger v • horizontalTerm v +
    (-(ε / 2)) • ∑ v, stagger v • verticalTerm v

/-! ### The terms after the elimination of the fermions -/

section Terms

variable [Fact (1 < M)] [Fact (1 < N)]

omit [NeZero M] [NeZero N] in
/-- The phase `ξ_e` of the hard-core bosons for the horizontal link at `v`, as a product of signs
of fluxes. -/
theorem linkSign_xiLinks_hor (v : ZMod M × ZMod N) (l : (ZMod M × ZMod N) × Bool → ZMod 2) :
    linkSign ((rectOrder M N).xiLinks (v, false)) l =
      LGT.paritySign (l (v, true)) * LGT.paritySign (l (rectLeft v)) * LGT.paritySign
          (l (rectDown v)) *
        LGT.paritySign (l (rectDown (v.1 + 1, v.2))) := by
  rw [rectOrder_xiLinks_hor]
  simp [linkSign, mul_assoc]

omit [NeZero M] [NeZero N] in
/-- The phase `ξ_e` of the hard-core bosons for the vertical link at `v`, as a product of signs of
fluxes. -/
theorem linkSign_xiLinks_vert (v : ZMod M × ZMod N) (l : (ZMod M × ZMod N) × Bool → ZMod 2) :
    linkSign ((rectOrder M N).xiLinks (v, true)) l =
      LGT.paritySign (l (rectLeft v)) * LGT.paritySign (l (rectDown v)) := by
  rw [rectOrder_xiLinks_vert]
  simp [linkSign]

/-- **The horizontal hopping term after the elimination** is `-(1/2) (-1)^{s(x)}` times
`Y_r Z_d (1 + …)`. Source: arXiv:2206.08909, lines 231–240. -/
theorem z2Hop_hor (hM : Even M) (hN : Even N) (v : ZMod M × ZMod N) :
    z2Hop (rectOrder M N) background (v, false) =
      (-(1 / 2 : ℂ)) • stagger v • horizontalTerm v := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  have hd := stagger_dst hM hN (v, false)
  simp only [z2Hop_single, paritySign_z2Charge, paritySign_background, hd, linkSign_xiLinks_hor,
    horizontalTerm, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply,
    one_apply_eq_self, linkZ_single, linkY_single, ← Finsupp.single_add, Finsupp.smul_single,
    smul_eq_mul, divergence_rect, LGT.paritySign_add, rectLeft_add_one]
  congr 1
  have h₁ := LGT.paritySign_mul_self (l (v, true))
  have h₂ := LGT.paritySign_mul_self (l (rectLeft v))
  have h₃ := LGT.paritySign_mul_self (l (rectDown v))
  generalize LGT.paritySign (l (v, true)) = u at *
  generalize LGT.paritySign (l (rectLeft v)) = b at *
  generalize LGT.paritySign (l (rectDown v)) = d at *
  generalize LGT.paritySign (l (v, false)) = r
  generalize LGT.paritySign (l (rectDown (v.1 + 1, v.2))) = d'
  linear_combination (-(Complex.I / 2) * stagger v * a * r * d') *
    (b * b * d * d * h₁ + d * d * h₂ + h₃)

/-- **The vertical hopping term after the elimination** is `-(1/2) (-1)^{s(x)}` times
`Y_u Z_r (1 + …)`. Source: arXiv:2206.08909, lines 243–246. -/
theorem z2Hop_vert (hM : Even M) (hN : Even N) (v : ZMod M × ZMod N) :
    z2Hop (rectOrder M N) background (v, true) =
      (-(1 / 2 : ℂ)) • stagger v • verticalTerm v := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  have hd := stagger_dst hM hN (v, true)
  simp only [z2Hop_single, paritySign_z2Charge, paritySign_background, hd, linkSign_xiLinks_vert,
    verticalTerm, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply,
    one_apply_eq_self, linkZ_single, linkY_single, ← Finsupp.single_add, Finsupp.smul_single,
    smul_eq_mul, divergence_rect, LGT.paritySign_add, rectDown_add_one]
  congr 1
  have h₀ := LGT.paritySign_mul_self (l (v, false))
  have h₂ := LGT.paritySign_mul_self (l (rectLeft v))
  have h₃ := LGT.paritySign_mul_self (l (rectDown v))
  generalize LGT.paritySign (l (v, false)) = r at *
  generalize LGT.paritySign (l (rectLeft v)) = b at *
  generalize LGT.paritySign (l (rectDown v)) = d at *
  generalize LGT.paritySign (l (v, true)) = u
  generalize LGT.paritySign (l ((v.1, v.2 + 1), false)) = r'
  generalize LGT.paritySign (l ((v.1, v.2 + 1), true)) = u'
  generalize LGT.paritySign (l (rectLeft (v.1, v.2 + 1))) = b'
  linear_combination (-(Complex.I / 2) * stagger v * a * r * u) * (d * d * h₂ + h₃) +
    (Complex.I / 2) * stagger v * a * u * b * d * b' * r' * u' * h₀

omit [NeZero M] [NeZero N] in
/-- **The phase of a plaquette turns two `X` into `Y` and changes the sign**:
`ξ_p X_{p₁} X_{p₂} X_{p₃} X_{p₄} = -Y_{p₁} Y_{p₂} X_{p₃} X_{p₄} Z_{p₅} Z_{p₆}`, with
`ξ_p = Z_{p₁} Z_{p₂} Z_{p₅} Z_{p₆}`. Source: arXiv:2206.08909, lines 200–204 and 248–251, where
the sign is missing. -/
theorem xi_mul_plaquette (v : ZMod M × ZMod N) :
    linkZ (v, false) * linkZ ((v.1 + 1, v.2), true) * linkZ ((v.1, v.2 + 1), true) *
        linkZ (rectLeft (v.1, v.2 + 1)) *
        (linkX (v, false) * linkX ((v.1 + 1, v.2), true) * linkX ((v.1, v.2 + 1), false) *
          linkX (v, true)) = -plaquetteTerm v := by
  obtain ⟨a, b⟩ := v
  refine linkZ_mul_linkX_eq_neg_linkY ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [rectLeft, Prod.ext_iff]

omit [NeZero M] [NeZero N] in
/-- **A plaquette after the elimination** is `-Y_{p₁} Y_{p₂} X_{p₃} X_{p₄} Z_{p₅} Z_{p₆}`. -/
theorem z2Line_plaquette (v : ZMod M × ZMod N) :
    z2Line (rectOrder M N) (rectangularPlaquette v) = -plaquetteTerm v := by
  rw [← xi_mul_plaquette]
  refine Finsupp.lhom_ext fun l a ↦ ?_
  have hflow : (fun e ↦ (rectangularPlaquette v).flow e • (1 : ZMod 2)) =
      Pi.single (v, true) 1 + Pi.single ((v.1, v.2 + 1), false) 1 +
        Pi.single ((v.1 + 1, v.2), true) 1 + Pi.single (v, false) 1 := by
    rw [rectangularPlaquette, flow_forward_smul, flow_forward_smul, flow_backward_smul,
      flow_backward_smul]
    funext e
    simp only [Pi.add_apply, Lattice.Path.flow, Pi.zero_apply, zero_smul]
    ring
  have hP : ∀ k : (ZMod M × ZMod N) × Bool → ZMod 2, IsParityFamily fun e ↦ LGT.paritySign (k e) :=
    fun k ↦ ⟨fun _ _ ↦ Commute.all _ _, fun _ ↦ LGT.paritySign_mul_self _⟩
  rw [z2Line_single, hflow, rectOrder_pathCoeff_plaquette, one_mul, linkSign,
    rectOrder_prod_plaquette (hP _)]
  simp only [mul_apply_eq_comp, linkZ_single, linkX_single, ← add_assoc]
  congr 1
  ring

/-- **The Hamiltonian of the links alone on the torus is the spin Hamiltonian**, up to the
constant `4 λ_E M N - m M N / 2`: the electric energies `2 λ_E` of the `2 M N` links, minus the
mass of the `M N / 2` odd sites. -/
theorem z2Hamiltonian_rect (hM : Even M) (hN : Even N) (lE lB m ε : ℂ) :
    z2Hamiltonian (rectOrder M N) background (fun v ↦ ⟨v, rectangularPlaquette v⟩)
        (fun _ : ZMod M × ZMod N ↦ -2 * lB) (fun _ x ↦ lE * (2 - 2 * LGT.paritySign x))
        (fun v ↦ stagger v * m) (fun _ ↦ ε) (fun _ ↦ ε) =
      spinHamiltonian M N lE lB m ε +
        (4 * lE * (M * N) - m * (M * N) / 2) • (1 : Module.End ℂ _) := by
  have hE : (diagEnd fun l : (ZMod M × ZMod N) × Bool → ZMod 2 ↦
      ∑ e, lE * (2 - 2 * LGT.paritySign (l e))) =
        (-2 * lE) • ∑ e, linkZ e + (4 * lE * (M * N)) • (1 : Module.End ℂ _) := by
    refine Finsupp.lhom_ext fun l a ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      one_apply_eq_self, linkZ_single, diagEnd_single, ← Finsupp.single_finsetSum,
      Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, Fintype.card_bool, ← Finset.mul_sum, ← Finset.sum_mul,
      nsmul_eq_mul]
    push_cast
    ring
  have hMass := z2Mass_eq (Λ := rectangularTorus M N) background m
  simp only [paritySign_background, gaussSign_rect, Finset.sum_sub_distrib (g := fun _ ↦ (1 : ℂ)),
    sum_stagger hM hN, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul, mul_one] at hMass
  have hHop : ∑ e, ε • z2String (rectOrder M N) background
        (.forward e (.nil _) : (rectangularTorus M N).Path _ _) +
      ∑ e, ε • z2String (rectOrder M N) background
        (.backward e (.nil _) : (rectangularTorus M N).Path _ _) =
      (-(ε / 2)) • ∑ v, stagger v • horizontalTerm v +
        (-(ε / 2)) • ∑ v, stagger v • verticalTerm (M := M) (N := N) v := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun e _ ↦
      show _ = ε • z2Hop (rectOrder M N) background e from (smul_add _ _ _).symm,
      ← Finset.smul_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, z2Hop_hor hM hN, z2Hop_vert hM hN, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    module
  rw [z2Hamiltonian, hE, hMass, hHop, spinHamiltonian]
  simp only [z2Line_plaquette, smul_neg, Finset.sum_neg_distrib, ← Finset.smul_sum]
  push_cast
  module

/-- **The hopping terms on the torus with the projectors of the Gauss law**: for the link `e` from
`x` to `y`, right or up, the hopping term and its adjoint are
`-i (-1)^{s(x)} ξ_e Π_{-1}(x) X_e Π_1(y) + h.c.` Source: arXiv:2206.08909, lines 207–212. -/
theorem z2Hop_rect_eq_projectors (hM : Even M) (hN : Even N) (e : (ZMod M × ZMod N) × Bool) :
    z2Hop (rectOrder M N) background e = (-Complex.I * stagger e.1) •
      (diagEnd (linkSign ((rectOrder M N).xiLinks e)) *
            gaussProj (rectangularTorus M N) (-1) ((rectangularTorus M N).src e) * linkX e *
          gaussProj (rectangularTorus M N) 1 ((rectangularTorus M N).dst e) -
        gaussProj (rectangularTorus M N) 1 ((rectangularTorus M N).dst e) * linkX e *
            gaussProj (rectangularTorus M N) (-1) ((rectangularTorus M N).src e) *
          diagEnd (linkSign ((rectOrder M N).xiLinks e))) := by
  rw [z2Hop_eq_projectors _ _ _ (by
    rw [paritySign_background, paritySign_background, stagger_dst hM hN]), paritySign_background]

end Terms

/-! ### The theory with fermions and its equivalence with the spin system -/

section Fermions

variable {G : Type*} [Group G] (c : G →* ℂˣ) (hc : c ^ 2 = 1)
  [LinearOrder (ZMod M × ZMod N)]

/-- **The `ℤ₂` lattice gauge theory with staggered fermions** on the `M × N` torus,
`H = H_E + H_B + H_M + H_int`:

* `H_E = λ_E Σ_l (2 - (P_l + P_l†))`;
* `H_B = λ_B Σ_p (2 - (U_{p₁} U_{p₂} U†_{p₃} U†_{p₄} + h.c.))`, where the product and its adjoint
  are the same operator, since `U_l = U_l†`;
* `H_M = m Σ_x (-1)^{s(x)} a†_x a_x`;
* `H_int = ε Σ_x a†_x U_r(x) a_{x+1} + ε Σ_x a†_x U_u(x) a_{x+ŷ} + h.c.`, with fermions.

The fermions are ordered by an arbitrary order of the sites. The gauge group is `G`, with the
character `c` of order two carried by the flux `1`; for `G = ℤ₂` it is the sign. The couplings are
real in the source. Source: arXiv:2206.08909, lines 134–138 and 170–190. -/
def fermionHamiltonian (M N : ℕ) [NeZero M] [NeZero N] [LinearOrder (ZMod M × ZMod N)]
    (lE lB m ε : ℂ) :
    Module.End ℂ (StateSpace ℂ (ZMod 2) (ZMod M × ZMod N) ((ZMod M × ZMod N) × Bool)) :=
  fermionicHamiltonian (zmodPairing 2 c hc) 1 (zmodPairing_one 2 c hc) (rectangularTorus M N)
      background (fun v ↦ ⟨v, rectangularPlaquette v⟩) (fun _ : ZMod M × ZMod N ↦ -2 * lB)
      (fun _ x ↦ lE * (2 - 2 * LGT.paritySign x)) (fun v ↦ stagger v * m) (fun _ ↦ ε) (fun _ ↦ ε) +
    (2 * lB * (M * N)) • 1

/-- **The gauge transformations of the theory**, with the charge `n - s` of the staggered
fermions. Source: arXiv:2206.08909, lines 148–152. -/
def gauge (M N : ℕ) [NeZero M] [NeZero N]
    (k : ZMod M × ZMod N → G) :
    Module.End ℂ (StateSpace ℂ (ZMod 2) (ZMod M × ZMod N) ((ZMod M × ZMod N) × Bool)) :=
  ((system (zmodPairing 2 c hc) 1 (zmodPairing_one 2 c hc) (rectangularTorus M N)
    background).gauge k : Module.End ℂ _)

/-- **The `ℤ₂` gauge theory with staggered fermions is a spin system of its links.** For even `M`
and `N` there is a linear map `W` from the space of the `2 M N` link qubits to the states of the
gauge theory that

* preserves inner products,
* has as range exactly the states satisfying the Gauss law, and
* intertwines the Hamiltonians, `H W = W (H_spin + κ)` with
  `κ = 4 λ_E M N + 2 λ_B M N - m M N / 2`.

So `H` on the gauge-invariant subspace is unitarily equivalent to `H_spin + κ`, with no further
constraint on the qubits and in all sectors of the torus. Source: arXiv:2206.08909,
lines 193–256; the source drops `κ`, and prints the magnetic term of `H_spin` with the wrong sign
(see `LGT.Z2Fermion.spinHamiltonian`). -/
theorem exists_spin_equivalence [Fact (1 < M)] [Fact (1 < N)] (hM : Even M) (hN : Even N) {z : G}
    (hz : c z = -1) (lE lB m ε : ℂ) :
    ∃ W : (((ZMod M × ZMod N) × Bool → ZMod 2) →₀ ℂ) →ₗ[ℂ]
        StateSpace ℂ (ZMod 2) (ZMod M × ZMod N) ((ZMod M × ZMod N) × Bool),
      (∀ ψ ψ', basisInner (tensorBasisBasis ℂ (fun _ ↦ Bool) (fun _ ↦ ZMod 2)) (W ψ) (W ψ') =
        basisInner Finsupp.basisSingleOne ψ ψ') ∧
      (∀ Ψ, Ψ ∈ LinearMap.range W ↔ ∀ k, gauge c hc M N k Ψ = Ψ) ∧
      fermionHamiltonian c hc M N lE lB m ε ∘ₗ W =
        W ∘ₗ (spinHamiltonian M N lE lB m ε +
          (4 * lE * (M * N) + 2 * lB * (M * N) - m * (M * N) / 2) • 1) := by
  refine ⟨z2Embed (rectangularTorus M N) background (z2Phase background (rectOrder M N)),
    basisInner_z2Embed (star_z2Phase_mul_self _ _), fun Ψ ↦ ?_, ?_⟩
  · refine mem_range_z2Embed_iff _ _ (z2Phase_ne_zero _ _)
      (zmodPairing_injective hc (g₀ := z) ?_) Ψ
    rw [hz]
    simpa using IsPrimitiveRoot.neg_one (R := ℂ) 0 (by norm_num)
  · rw [fermionHamiltonian, LinearMap.add_comp, fermionicHamiltonian_comp_z2Embed,
      z2Hamiltonian_rect hM hN]
    refine LinearMap.ext fun ψ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_smul,
      one_apply_eq_self]
    module

end Fermions

end Z2Fermion

end LGT
