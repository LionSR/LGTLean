/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StringEnergy
import LGTLean.Reduction.Digital.PhaseCancellation

/-!
# The unphysical phases of the gauge–matter steps for fermions on a lattice

Appendix B of arXiv:1607.08121 for fermions with hopping along the links of a lattice with an
even–odd splitting of its links (`LGT.Digital.LinkSplitting`): the hypotheses of
`LGTLean.Reduction.Digital.PhaseCancellation` on the hops `F_k`, `B_k` and the numbers `N_e`, `N_o`
of fermions follow from properties of one site. A site has a number operator `N_x` with `[N, ψ†_m] =
ψ†_m`, `[N, ψ_m] = -ψ_m`, and operators `u^{N_x}` with `u^N ψ†_m = u ψ†_m u^N`, `u^N ψ_m = u⁻¹ ψ_m
u^N` (`LGT.Digital.FermionNumber`).

* **The hops.** The hops of each of the four link sets, `F_k = Σ_e t_e ψ†_x U_e ψ_y` forward and
  `B_k = Σ_e t'_e ψ†_y U_e† ψ_x` back, satisfy the charge relations `N_e F_k = F_k (N_e + 1)`,
  `N_e B_k = B_k (N_e - 1)` for the even sets, the same with `N_o` for the odd ones
  (`LGT.Digital.FermionNumber.isChargedHopping`), and commute with `N_e + N_o`.
* **The gauge transformation.** `V = Π_x u_x^{N_x}` satisfies `V F_k V⁻¹ = (u_x / u_y) F_k` when
  `u_x / u_y` is the same on every link from `x` to `y` of the set `k`
  (`LGT.Digital.FermionNumber.isPhaseGauge`).
* **Appendix B.** When the numbers `u_x` remove the twists of the links
  (`LGT.Digital.LinkSplitting.IsPhasePotential`), the four gauge–matter steps with their phases,
  `W'_k = e^{-iθ' N_k} W_k e^{-iθ N_k}`, act on states of `N` fermions as
  `e^{-i(2θ+2θ')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with the fixed gauge transformation
  `V = Π_x u_x^{N_x}` (`LGT.Digital.FermionNumber.phasedGaugeMatterProduct_mul_eq_conj`,
  `LGT.Digital.FermionNumber.phasedGaugeMatterProduct_mulVec_eq`). Such numbers exist on the open
  lattice for all angles (`LGT.Digital.isPhasePotential_rectangle`), and on the `L × L` torus when
  `e^{iLθ} = e^{iLθ'} = 1` (`LGT.Digital.isPhasePotential_torus`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the phases
`V_{W'}(θ)` (lines 1290–1353), the steps `W'_k` of the complete sequence (lines 1379–1451), and
appendix B, `App:B` (lines 1758–1819).

**Local fix (twisted phases):** as in `LGTLean.Reduction.Digital.PhaseCancellation`, the twists
are the corrected ones (`LGT.Digital.phaseFactor`). Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.phasedGaugeMatterProduct`, `LGT.Digital.gaugeMatterProduct` — the four
  gauge–matter steps with and without their phases.
* `LGT.Digital.FermionNumber` — the number operators of the sites and their powers.
* `LGT.Digital.FermionNumber.parityNumber` — the numbers `N_e`, `N_o` of fermions.
* `LGT.Digital.FermionNumber.phaseGaugeUnit` — `V = Π_x u_x^{N_x}`.

## Main results

* `LGT.Digital.FermionNumber.isChargedHopping`, `LGT.Digital.FermionNumber.isPhaseGauge`.
* `LGT.Digital.FermionNumber.phasedGaugeMatterProduct_mul_eq_conj` — **appendix B**.
* `LGT.Digital.FermionNumber.phasedGaugeMatterProduct_mulVec_eq` — the same on a state of `N`
  fermions.
-/

open Matrix NormedSpace

noncomputable section

namespace LGT

namespace Digital

open GaugeSystem DigitalPart

section Step

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- **The four gauge–matter steps** `W_{oh} W_{ov} W_{eh} W_{ev}`, `W_k = e^{z A_k}` with
`z = -iτ`. Source: arXiv:1607.08121, lines 1379–1451. -/
def gaugeMatterProduct (A : DigitalPart → 𝔸) (z : ℂ) : 𝔸 :=
  exp (z • A oddHorizontal) * exp (z • A oddVertical) * exp (z • A evenHorizontal) *
    exp (z • A evenVertical)

/-- **The four gauge–matter steps with their phases** `W'_{oh} W'_{ov} W'_{eh} W'_{ev}`,
`W'_k = e^{w' N_k} e^{z A_k} e^{w N_k}`, with `N_k` the number `Ne` or `No` of fermions at the
vertices of the parity of `k` and `w = -iθ`, `w' = -iθ'`. Source: arXiv:1607.08121,
lines 1381–1397. -/
def phasedGaugeMatterProduct (A : DigitalPart → 𝔸) (Ne No : 𝔸) (z w w' : ℂ) : 𝔸 :=
  exp (w' • No) * exp (z • A oddHorizontal) * exp (w • No) *
      (exp (w' • No) * exp (z • A oddVertical) * exp (w • No)) *
      (exp (w' • Ne) * exp (z • A evenHorizontal) * exp (w • Ne)) *
    (exp (w' • Ne) * exp (z • A evenVertical) * exp (w • Ne))

end Step

variable {V E P : Type*} [Fintype V] {Λ : Lattice V E} (Γ : LinkSplitting Λ) {G : Type*} [Group G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]
  {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v}

/-- **The number operators of the sites and their powers**: `N_x` with `[N, ψ†_m] = ψ†_m` and
`[N, ψ_m] = -ψ_m`, and `u^{N_x}` with `u^N ψ†_m = u ψ†_m u^N` and `u^N ψ_m = u⁻¹ ψ_m u^N`, all
commuting with the string elements of the fermions. Source: arXiv:1607.08121, lines 1764–1819. -/
structure FermionNumber (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v) where
  /-- The number `N_x` of fermions of a site. -/
  num : ∀ v, AM v
  /-- The operator `u^{N_x}`. -/
  pow : ∀ v, ℂ → AM v
  /-- The number commutes with the string. -/
  commute_num : ∀ v, Commute (num v) (τ v)
  /-- `[N, ψ†_m] = ψ†_m`. -/
  isLadder_ψdag : ∀ v a, IsLadder (num v) (1 : ℂ) ((S.matter v).ψdag a)
  /-- `[N, ψ_m] = -ψ_m`. -/
  isLadder_ψ : ∀ v a, IsLadder (num v) (-1 : ℂ) ((S.matter v).ψ a)
  /-- `u^N u'^N = (u u')^N`. -/
  pow_mul_pow : ∀ v u u', pow v u * pow v u' = pow v (u * u')
  /-- `1^N = 1`. -/
  pow_one : ∀ v, pow v 1 = 1
  /-- `u^N` commutes with the string. -/
  commute_pow : ∀ v u, Commute (pow v u) (τ v)
  /-- `u^N ψ†_m = u ψ†_m u^N`. -/
  isPhased_ψdag : ∀ v u a, IsPhased (pow v u) u ((S.matter v).ψdag a)
  /-- `u^N ψ_m = u⁻¹ ψ_m u^N`. -/
  isPhased_ψ : ∀ v u a, u ≠ 0 → IsPhased (pow v u) u⁻¹ ((S.matter v).ψ a)

namespace FermionNumber

variable (X : FermionNumber S τ)

/-- **The number of fermions at the vertices of a parity**: `N_e = Σ_{x even} N_x` for `p = 0` and
`N_o = Σ_{x odd} N_x` for `p = 1`. Source: arXiv:1607.08121, lines 1768–1797. -/
def parityNumber (p : ZMod 2) : 𝒜 :=
  ∑ v with Γ.parity v = p, S.matterEmb v (X.num v)

/-- `N_e + N_o` is the total number of fermions. Source: arXiv:1607.08121, lines 1799–1803. -/
theorem parityNumber_add_parityNumber :
    X.parityNumber Γ 0 + X.parityNumber Γ 1 = ∑ v, S.matterEmb v (X.num v) := by
  have h1 : (Finset.univ.filter fun v ↦ Γ.parity v = 1) =
      Finset.univ.filter fun v ↦ ¬Γ.parity v = 0 :=
    Finset.filter_congr fun v _ ↦ by
      rcases Γ.parity_eq_zero_or_eq_one v with h | h <;> simp [h]
  rw [parityNumber, parityNumber, h1, Finset.sum_filter_add_sum_filter_not]

/-- `N_e` and `N_o` commute. -/
theorem commute_parityNumber (p p' : ZMod 2) :
    Commute (X.parityNumber Γ p) (X.parityNumber Γ p') :=
  Commute.sum_left _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun v' _ ↦ by
    classical
    by_cases h : v = v'
    · subst h
      exact Commute.refl _
    · exact S.matter_commute h _ _

/-- **The gauge transformation `V = Π_x u_x^{N_x}`** of the fermions, for nonzero numbers `u_x`.
Source: arXiv:1607.08121, lines 1812–1819. -/
def phaseGaugeUnit (u : V → ℂ) (hu : ∀ x, u x ≠ 0) : 𝒜ˣ where
  val := S.jwStringOn (fun v ↦ X.pow v (u v)) Finset.univ
  inv := S.jwStringOn (fun v ↦ X.pow v (u v)⁻¹) Finset.univ
  val_inv := by
    rw [jwStringOn_mul_jwStringOn]
    simp only [X.pow_mul_pow, mul_inv_cancel₀ (hu _), X.pow_one, jwStringOn_one]
  inv_val := by
    rw [jwStringOn_mul_jwStringOn]
    simp only [X.pow_mul_pow, inv_mul_cancel₀ (hu _), X.pow_one, jwStringOn_one]

variable [LinearOrder V]

/-- **A hop shifts the numbers of fermions of a parity**: the hop from `x` to `y` shifts the
number of fermions at the vertices of parity `p` by `[x has parity p] - [y has parity p]`.
Source: arXiv:1607.08121, lines 1768–1797. -/
theorem isLadder_parityNumber_fermionHopping (p : ZMod 2) {x y : V}
    (path : Λ.Path x y) :
    IsLadder (X.parityNumber Γ p)
      ((if Γ.parity x = p then 1 else 0) +
        (if Γ.parity y = p then -1 else 0) : ℂ) (S.fermionHopping τ path) := by
  simpa [parityNumber] using S.isLadder_sum_matterEmb_fermionHopping τ X.num X.commute_num
    X.isLadder_ψdag X.isLadder_ψ (Finset.univ.filter fun v ↦ Γ.parity v = p) path

/-- **The total number of fermions commutes with every hop.** Source: arXiv:1607.08121,
line 1803. -/
theorem commute_totalNumber_fermionHopping {x y : V}
    (path : Λ.Path x y) :
    Commute (X.parityNumber Γ 0 + X.parityNumber Γ 1) (S.fermionHopping τ path) := by
  refine IsLadder.commute (𝕜 := ℂ) ?_
  have h := (X.isLadder_parityNumber_fermionHopping Γ 0 path).add_left
    (X.isLadder_parityNumber_fermionHopping Γ 1 path)
  convert h using 1
  rcases Γ.parity_eq_zero_or_eq_one x with hx | hx <;>
  rcases Γ.parity_eq_zero_or_eq_one y with hy | hy <;>
  simp [hx, hy]

/-- `V` multiplies the hop from `x` to `y` by `u_x / u_y`. -/
theorem isPhased_phaseGaugeUnit (u : V → ℂ) (hu : ∀ x, u x ≠ 0)
    {x y : V} (path : Λ.Path x y) :
    IsPhased (X.phaseGaugeUnit u hu : 𝒜) (u x / u y) (S.fermionHopping τ path) := by
  rw [div_eq_mul_inv]
  exact S.isPhased_jwStringOn_fermionHopping _ _ u (fun v ↦ (u v)⁻¹) (fun v ↦ X.commute_pow v _)
    (fun v a ↦ X.isPhased_ψdag v _ a) (fun v a ↦ X.isPhased_ψ v _ a (hu v)) path

end FermionNumber

/-! ### The hops of the four link sets -/

variable [LinearOrder V] [Fintype E] (S τ) (t : E → ℂ)

/-- **The hops forward of a link set**, `F_k = Σ_e t_e ψ†_x U_e ψ_y` over the links `e` of the
set `k` from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def forwardHop (k : DigitalPart) : 𝒜 :=
  ∑ e with Γ.linkPart e = k, t e • S.fermionHopping τ (.forward e (.nil _))

/-- **The hops back of a link set**, `B_k = Σ_e t_e ψ†_y U_e† ψ_x` over the links `e` of the
set `k` from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def backwardHop (k : DigitalPart) : 𝒜 :=
  ∑ e with Γ.linkPart e = k, t e • S.fermionHopping τ (.backward e (.nil _))

namespace FermionNumber

variable {S τ} (X : FermionNumber S τ) (t' : E → ℂ)

/-- The hops forward of a set of links starting at vertices of parity `p` raise the number of
fermions of parity `p` by one. -/
theorem isLadder_forwardHop {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, Γ.linkPart e = k → Γ.parity (Λ.src e) = p) :
    IsLadder (X.parityNumber Γ p) (1 : ℂ) (forwardHop Γ S τ t k) :=
  IsLadder.sum _ fun e he ↦ by
    have hs : Γ.parity (Λ.src e) = p := hk e (Finset.mem_filter.mp he).2
    have hd : Γ.parity (Λ.dst e) ≠ p :=
      hs ▸ Γ.parity_dst_ne e
    simpa [hs, hd] using (X.isLadder_parityNumber_fermionHopping Γ p
      (.forward e (.nil (Λ.dst e)))).smul (t e)

/-- The hops back of a set of links starting at vertices of parity `p` lower the number of
fermions of parity `p` by one. -/
theorem isLadder_backwardHop {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, Γ.linkPart e = k → Γ.parity (Λ.src e) = p) :
    IsLadder (X.parityNumber Γ p) (-1 : ℂ) (backwardHop Γ S τ t k) :=
  IsLadder.sum _ fun e he ↦ by
    have hs : Γ.parity (Λ.src e) = p := hk e (Finset.mem_filter.mp he).2
    have hd : Γ.parity (Λ.dst e) ≠ p :=
      hs ▸ Γ.parity_dst_ne e
    simpa [hs, hd] using (X.isLadder_parityNumber_fermionHopping Γ p
      (.backward e (.nil (Λ.src e)))).smul (t e)

/-- **The charge relations of appendix B**: with `N_e`, `N_o` the numbers of fermions at the even
and odd vertices, `N_e F_k = F_k (N_e + 1)` and `N_e B_k = B_k (N_e - 1)` for the even link sets,
the same with `N_o` for the odd ones, and `N_e`, `N_o` commute. Source: arXiv:1607.08121,
lines 1764–1797. -/
theorem isChargedHopping :
    IsChargedHopping (X.parityNumber Γ 0) (X.parityNumber Γ 1) (forwardHop Γ S τ t)
      (backwardHop Γ S τ t') where
  even_F _ hk := X.isLadder_forwardHop Γ t fun _ ↦ Γ.parity_eq_zero_of_linkPart hk
  even_B _ hk := X.isLadder_backwardHop Γ t' fun _ ↦ Γ.parity_eq_zero_of_linkPart hk
  odd_F _ hk := X.isLadder_forwardHop Γ t fun _ ↦ Γ.parity_eq_one_of_linkPart hk
  odd_B _ hk := X.isLadder_backwardHop Γ t' fun _ ↦ Γ.parity_eq_one_of_linkPart hk
  commute := X.commute_parityNumber Γ 0 1

variable {Γ} in
/-- **`V = Π_x u_x^{N_x}` removes the twists `ζ_k = u_x / u_y`**: if the twist of the set of
every link from `x` to `y` is `u_x / u_y`, then `V F_k V⁻¹ = ζ_k F_k` and
`V B_k V⁻¹ = ζ_k⁻¹ B_k`. Source: arXiv:1607.08121, lines 1812–1819. -/
theorem isPhaseGauge {ζ ζ' : ℂ} {u : V → ℂ} (hu : Γ.IsPhasePotential ζ ζ' u) :
    IsPhaseGauge (X.phaseGaugeUnit u hu.ne_zero) (forwardHop Γ S τ t) (backwardHop Γ S τ t')
      (phaseFactor ζ ζ') :=
  fun k _ ↦ by
    refine ⟨IsPhased.sum _ fun e hek ↦ ?_, IsPhased.sum _ fun e hek ↦ ?_⟩
    · rw [← (Finset.mem_filter.mp hek).2, hu.phaseFactor_eq]
      exact (X.isPhased_phaseGaugeUnit u hu.ne_zero _).smul _
    · rw [← (Finset.mem_filter.mp hek).2, hu.phaseFactor_eq, inv_div]
      exact (X.isPhased_phaseGaugeUnit u hu.ne_zero _).smul _

/-! ### Appendix B -/

variable [Fintype P] (electric : ∀ e, AL e) (electric_mem : ∀ e, electric e ∈ (S.link e).invariants)
  (mass : ∀ v, AM v) (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants)
  (π : P → ZMod 2) (plaquette : P × Bool → Σ x, Λ.Path x x)
  (β : P × Bool → ℂ)

/-- The parts of the Hamiltonian with hopping along every link and back. -/
local notation "ℍ" => KogutSusskind.partHamiltonian τ
  (KogutSusskind.linkHopping S electric electric_mem mass mass_mem plaquette β t t') (Γ.termPart π)

omit X in
/-- **The gauge–matter part of a link set is the sum of its hops**: `H_k = F_k + B_k`. Source:
arXiv:1607.08121, lines 435–447 and 1764–1797. -/
theorem partHamiltonian_eq_twist {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    (ℍ) k = twist (forwardHop Γ S τ t k) (backwardHop Γ S τ t' k) 1 := by
  refine (Γ.partHamiltonian_termPart_linkHopping _ _ _ _ _ _ _ _ _ _ _ hk).trans ?_
  rw [LinkSplitting.partLinks, Finset.sum_map_toList, twist, one_smul, inv_one, one_smul,
    forwardHop, backwardHop, ← Finset.sum_add_distrib]
  rfl

variable {Γ} in
/-- **Appendix B on every lattice**: when `V = Π_x u_x^{N_x}` removes the twists, that is, when
`u_x / u_y` is the twist of every link from `x` to `y`, the four gauge–matter steps with their
phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` with `W'_k = e^{w' N_k} e^{z H_k} e^{w N_k}` (`N_k` the
number of fermions at the vertices of the parity of `k`), act on every `Y` with
`(N_e + N_o) Y = N Y` as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`. For `w = -iθ`,
`w' = -iθ'` and `z = -iτ` the phase is `e^{-i(2θ+2θ')N}`: the phases have no physical effect. Such
`u` exist exactly when the twists have trivial holonomy around the closed paths
(`LGT.Digital.LinkSplitting.exists_isPhasePotential_iff`), as on the open lattice for all angles
(`LGT.Digital.isPhasePotential_rectangle`) and on the torus for `e^{iLθ} = e^{iLθ'} = 1`
(`LGT.Digital.isPhasePotential_torus`). Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phasedGaugeMatterProduct_mul_eq_conj [CompleteSpace 𝒜] (z w w' : ℂ) {u : V → ℂ}
    (hu : Γ.IsPhasePotential (Complex.exp (-w)) (Complex.exp (-w')) u) {Y : 𝒜} {N : ℂ}
    (hY : (X.parityNumber Γ 0 + X.parityNumber Γ 1) * Y = N • Y) :
    phasedGaugeMatterProduct (ℍ) (X.parityNumber Γ 0) (X.parityNumber Γ 1) z w w' * Y =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((X.phaseGaugeUnit u hu.ne_zero).val * gaugeMatterProduct (ℍ) z *
          (X.phaseGaugeUnit u hu.ne_zero)⁻¹.val * Y) := by
  have h := phase_product_mul_eq_conj (X.isChargedHopping Γ t t') (fun k _ ↦
    ⟨Commute.sum_right _ _ _ fun _ _ ↦ (X.commute_totalNumber_fermionHopping Γ _).smul_right _,
      Commute.sum_right _ _ _ fun _ _ ↦ (X.commute_totalNumber_fermionHopping Γ _).smul_right _⟩)
    hY z w w' _ (X.isPhaseGauge t t' hu)
  have hk := fun k ↦ partHamiltonian_eq_twist Γ (S := S) (τ := τ) t t' electric electric_mem mass
    mass_mem π plaquette β (k := k)
  rw [phasedGaugeMatterProduct, gaugeMatterProduct, hk _ (by simp), hk _ (by simp), hk _ (by simp),
    hk _ (by simp)]
  exact h

variable {Γ} in
/-- **Appendix B from the closed paths**: when the twists have trivial holonomy around every closed
path of the lattice, there is an invertible `V` such that the four gauge–matter steps with their
phases act on every `Y` with `(N_e + N_o) Y = N Y` as
`e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem exists_phasedGaugeMatterProduct_mul_eq_conj [CompleteSpace 𝒜] (z w w' : ℂ)
    (h : ∀ (x : V) (p : Λ.Path x x), p.holonomy (fun e ↦
      Units.mk0 (phaseFactor (Complex.exp (-w)) (Complex.exp (-w')) (Γ.linkPart e))
        (phaseFactor_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) _)) = 1) :
    ∃ W : 𝒜ˣ, ∀ (Y : 𝒜) (N : ℂ),
      (X.parityNumber Γ 0 + X.parityNumber Γ 1) * Y = N • Y →
        phasedGaugeMatterProduct (ℍ) (X.parityNumber Γ 0) (X.parityNumber Γ 1) z w w' * Y =
          Complex.exp ((2 * w + 2 * w') * N) •
            (W.val * gaugeMatterProduct (ℍ) z * W⁻¹.val * Y) := by
  obtain ⟨u, hu⟩ := (Γ.exists_isPhasePotential_iff (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)).mpr h
  exact ⟨_, fun Y N hY ↦ X.phasedGaugeMatterProduct_mul_eq_conj t t' electric electric_mem mass
    mass_mem π plaquette β z w w' hu hY⟩

end FermionNumber

/-! ### States of `N` fermions -/

section Matrix

open scoped Matrix.Norms.L2Operator

variable [Fintype P] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : GaugeSystem Λ D AL AM (Matrix ι ι ℂ)} {τ : ∀ v, AM v} (X : FermionNumber S τ)
  (t t' : E → ℂ) (electric : ∀ e, AL e)
  (electric_mem : ∀ e, electric e ∈ (S.link e).invariants)
  (mass : ∀ v, AM v) (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants)
  (π : P → ZMod 2) (plaquette : P × Bool → Σ x, Λ.Path x x)
  (β : P × Bool → ℂ)

/-- The parts of the Hamiltonian with hopping along every link and back. -/
local notation "ℍ" => KogutSusskind.partHamiltonian τ
  (KogutSusskind.linkHopping S electric electric_mem mass mass_mem plaquette β t t') (Γ.termPart π)

variable {Γ} in
/-- **Appendix B on a state of `N` fermions**: let the total number of fermions be the diagonal
matrix of `ν` and `Π_x u_x^{N_x}` that of `W u`. When `u_x / u_y` is the twist of every link from
`x` to `y`, the four gauge–matter steps with their phases act on every state `ψ` supported on the
configurations `q` with `ν(q) = N` as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, where `V`
is the diagonal matrix of `W u`. "Within our Hilbert space (since the total number of fermions is
conserved)" the middle phase is global, and the twists are gauged away. Source:
arXiv:1607.08121, lines 1758–1819. -/
theorem FermionNumber.phasedGaugeMatterProduct_mulVec_eq {ν : ι → ℕ}
    (hν : ∑ v, S.matterEmb v (X.num v) = diagonal fun q ↦ (ν q : ℂ)) {W : (V → ℂ) → ι → ℂ}
    (hW : ∀ u, S.jwStringOn (fun v ↦ X.pow v (u v)) Finset.univ = diagonal (W u)) (z w w' : ℂ)
    {u : V → ℂ} (hu : Γ.IsPhasePotential (Complex.exp (-w)) (Complex.exp (-w')) u) {N : ℕ}
    {ψ : ι → ℂ} (hψ : ∀ q, ψ q ≠ 0 → ν q = N) :
    phasedGaugeMatterProduct (ℍ) (X.parityNumber Γ 0) (X.parityNumber Γ 1) z w w' *ᵥ ψ =
      Complex.exp ((2 * w + 2 * w') * N) •
        (diagonal (W u) * gaugeMatterProduct (ℍ) z * diagonal (W fun v ↦ (u v)⁻¹)) *ᵥ ψ := by
  set Y : Matrix ι ι ℂ := Matrix.of fun i _ ↦ ψ i
  have hcol : ∀ (A : Matrix ι ι ℂ) (q : ι), (A * Y) q q = (A *ᵥ ψ) q := fun A q ↦ by
    simp [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hY : (X.parityNumber Γ 0 + X.parityNumber Γ 1) * Y = (N : ℂ) • Y := by
    ext i j
    rw [X.parityNumber_add_parityNumber, hν, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [Y, Matrix.of_apply]
    by_cases h : ψ i = 0
    · simp [h]
    · rw [hψ i h]
  have h := X.phasedGaugeMatterProduct_mul_eq_conj t t' electric electric_mem mass mass_mem
    π plaquette β z w w' hu hY
  rw [show (X.phaseGaugeUnit u hu.ne_zero).val = diagonal _ from hW _,
    show (X.phaseGaugeUnit u hu.ne_zero)⁻¹.val = diagonal _ from hW _] at h
  funext q
  have hq := congrFun (congrFun h q) q
  rwa [Matrix.smul_apply, hcol, hcol] at hq

end Matrix

end Digital

end LGT
