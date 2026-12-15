/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Colour
import LGTLean.Models.FiniteGroupFermion.PhaseCancellation

/-!
# The unphysical phases of the gauge–matter steps with fermions of `N` colours

Appendix B of arXiv:1607.08121 on the model `LGT.FiniteGroupFermion.Colour.model`, the staggered
spinors in a representation `D : G →* Matrix n n ℂ` of any dimension. The argument is that of
`LGTLean.Models.FiniteGroupFermion.PhaseCancellation`, with the number of fermions of a vertex
the number `|s|` of occupied colours, `Σ_m ψ†_m ψ_m`.

* **The site.** In the occupation basis the number `|s|` and `u^{|s|}` are diagonal, and moving
  them past `ψ†_m` or `ψ_m` shifts `|s|` by `±1`: `[N, ψ†_m] = ψ†_m`, `[N, ψ_m] = -ψ_m`
  (`LGT.FermionFock.isLadder_number_ψdag`, `LGT.FermionFock.isLadder_number_ψ`) and
  `u^N ψ†_m = u ψ†_m u^N`, `u^N ψ_m = u⁻¹ ψ_m u^N` (`LGT.FermionFock.isPhased_powNumber_ψdag`,
  `LGT.FermionFock.isPhased_powNumber_ψ`), for every colour `m`.
* **The model.** The hops `F_k`, `B_k` of the four link sets, summed over the colours, satisfy
  the charge relations of appendix B with the numbers `N_e`, `N_o` of fermions at the even and
  odd vertices (`LGT.FiniteGroupFermion.Colour.isChargedHopping`), the total number commutes with
  them, and `V = Π_x u_x^{N_x}` removes the twists `u_x / u_y`
  (`LGT.FiniteGroupFermion.Colour.isPhaseGauge`). In the basis of the configurations `N_e + N_o`
  is the diagonal matrix of the total number of occupied colours and `V` that of
  `Π_x u_x^{|s_x|}`.
* **Appendix B on the model.** When `e^{iLθ} = e^{iLθ'} = 1`, the phased steps
  `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` act on every state of `N` fermions as
  `e^{-i(2θ+2θ')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`
  (`LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_mulVec_eq`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the phases
`V_{W'}(θ)` (lines 1290–1353), the steps `W'_k` of the complete sequence (lines 1379–1451), and
appendix B, `App:B` (lines 1758–1819).

**Local fix (twisted phases)**, **Scope restriction (torus)** and **Scope restriction (finite
groups, even torus):** as in `LGTLean.Models.FiniteGroupFermion.PhaseCancellation` and
`LGTLean.Models.FiniteGroupFermion.Colour`: the twists are the corrected ones
(`LGT.Digital.phaseFactor`), the potential is removed when its holonomies `e^{iLθ}`, `e^{iLθ'}`
are trivial, and the group is finite. Documented in `docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.FermionFock.powNumber` — the operator `u^N` of a site of `N` colours.
* `LGT.FiniteGroupFermion.Colour.parityNumber` — the numbers `N_e`, `N_o` of fermions.
* `LGT.FiniteGroupFermion.Colour.forwardHop`, `LGT.FiniteGroupFermion.Colour.backwardHop`.
* `LGT.FiniteGroupFermion.Colour.phaseGaugeUnit` — `V = Π_x u_x^{N_x}`.

## Main results

* `LGT.FiniteGroupFermion.Colour.isChargedHopping` — the charge relations.
* `LGT.FiniteGroupFermion.Colour.isPhaseGauge` — `V` removes the twists `u_x / u_y`.
* `LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_mul_eq_conj` — **appendix B on the model**.
* `LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_mulVec_eq` — the same on a state of `N`
  fermions.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### The number of fermions of a site of `N` colours -/

namespace FermionFock

section Diagonal

variable {n : Type*}

/-- `f + 1` as a diagonal operator. -/
theorem diagEnd_add_one (f : Finset n → ℂ) : diagEnd (fun s ↦ f s + 1) = diagEnd f + 1 :=
  Finsupp.lhom_ext fun s r ↦ by
    simp [add_mul, Finsupp.single_add]

variable (n) in
/-- **The operator `u^N` of a site of `N` colours**, `|s⟩ ↦ u^{|s|} |s⟩`. For `u = e^{iα}` it is
`e^{iα Σ_m ψ†_m ψ_m}`, the phase `V_{W'}` of the source. Source: arXiv:1607.08121, lines 1328
and 1812–1819. -/
def powNumber (u : ℂ) : Module.End ℂ (Finset n →₀ ℂ) :=
  diagEnd fun s ↦ u ^ s.card

/-- `u^N u'^N = (u u')^N`. -/
theorem powNumber_mul_powNumber (u u' : ℂ) :
    powNumber n u * powNumber n u' = powNumber n (u * u') := by
  rw [powNumber, powNumber, powNumber, diagEnd_mul]
  congr 1
  funext s
  rw [Pi.mul_apply, mul_pow]

/-- `1^N = 1`. -/
theorem powNumber_one : powNumber n 1 = 1 := by
  rw [powNumber, ← diagEnd_one]
  congr 1
  funext s
  rw [one_pow, Pi.one_apply]

/-- `u^N` commutes with the parity: both are diagonal. -/
theorem commute_powNumber_parity (u : ℂ) :
    Commute (powNumber n u) (diagEnd fun s : Finset n ↦ (-1 : ℂ) ^ s.card) := by
  change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- The number of fermions commutes with the parity: both are diagonal. -/
theorem commute_number_parity :
    Commute (diagEnd fun s : Finset n ↦ (s.card : ℂ))
      (diagEnd fun s : Finset n ↦ (-1 : ℂ) ^ s.card) := by
  change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- A scalar multiple of a diagonal operator. -/
theorem diagEnd_const_mul (u : ℂ) (f : Finset n → ℂ) :
    diagEnd (fun s ↦ u * f s) = u • diagEnd f :=
  Finsupp.lhom_ext fun s r ↦ by
    rw [LinearMap.smul_apply, diagEnd_single, diagEnd_single, Finsupp.smul_single, smul_eq_mul,
      mul_assoc]

end Diagonal

variable {n : Type*} [Fintype n] [LinearOrder n] {G : Type*} [Group G] (D : G →* Matrix n n ℂ)
  (χ : G →* ℂˣ)

/-- **The number of fermions rises by one under creation**: `[N, ψ†_m] = ψ†_m`, `N = Σ_m ψ†_m ψ_m`.
Source: arXiv:1607.08121, lines 1768–1774. -/
theorem isLadder_number_ψdag (a : n) :
    IsLadder (diagEnd fun s : Finset n ↦ (s.card : ℂ)) (1 : ℂ) ((basisMatter D χ).ψdag a) := by
  rw [IsLadder, basisMatter_ψdag, diagEnd_mul_basisConj_cdag a
    (g := fun t ↦ (t.card : ℂ) + 1) fun t ht ↦ by
      rw [Finset.card_insert_of_notMem ht]; push_cast; rfl,
    diagEnd_add_one, mul_add, mul_one, add_sub_cancel_left, one_smul]

/-- The number of fermions falls by one under annihilation: `[N, ψ_m] = -ψ_m`. -/
theorem isLadder_number_ψ (a : n) :
    IsLadder (diagEnd fun s : Finset n ↦ (s.card : ℂ)) (-1 : ℂ) ((basisMatter D χ).ψ a) := by
  have h : diagEnd (fun s : Finset n ↦ (s.card : ℂ) - 1) - diagEnd (fun s ↦ (s.card : ℂ)) =
      (-1 : ℂ) • 1 := Finsupp.lhom_ext fun s r ↦ by simp [sub_mul]
  rw [IsLadder, basisMatter_ψ, diagEnd_mul_basisConj_c a (g := fun s ↦ (s.card : ℂ) - 1)
    fun s hs ↦ by rw [← Finset.card_erase_add_one hs]; push_cast; ring, ← mul_sub, h,
    mul_smul_comm, mul_one]

/-- `u^N ψ†_m = u ψ†_m u^N`. -/
theorem isPhased_powNumber_ψdag (u : ℂ) (a : n) :
    IsPhased (powNumber n u) u ((basisMatter D χ).ψdag a) := by
  rw [IsPhased, basisMatter_ψdag, powNumber, diagEnd_mul_basisConj_cdag a
    (g := fun t ↦ u * u ^ t.card) fun t ht ↦ by rw [Finset.card_insert_of_notMem ht, pow_succ,
      mul_comm], diagEnd_const_mul, mul_smul_comm]

/-- `u^N ψ_m = u' ψ_m u^N` when `u' u = 1`. -/
theorem isPhased_powNumber_ψ {u u' : ℂ} (huu : u' * u = 1) (a : n) :
    IsPhased (powNumber n u) u' ((basisMatter D χ).ψ a) := by
  rw [IsPhased, basisMatter_ψ, powNumber, diagEnd_mul_basisConj_c a
    (g := fun s ↦ u' * u ^ s.card) fun s hs ↦ by
      rw [← Finset.card_erase_add_one hs, pow_succ, mul_left_comm, huu, mul_one],
    diagEnd_const_mul, mul_smul_comm]

end FermionFock

/-! ### Appendix B on the model -/

namespace FiniteGroupFermion

namespace Colour

open GaugeSystem Digital DigitalPart FermionFock

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [LinearOrder n] (D : G →* Matrix n n ℂ) {L : ℕ} [NeZero L] (hL : 2 ∣ L)

private theorem zmod_two_eq_zero_or_eq_one (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p
  decide

private theorem zmod_two_add_one_ne (p : ZMod 2) : p + 1 ≠ p := by
  revert p
  decide

/-- **The number of fermions at the vertices of a parity**: `N_e = Σ_{x even} ψ†_m(x) ψ_m(x)` for
`p = 0` and `N_o = Σ_{x odd} ψ†_m(x) ψ_m(x)` for `p = 1`, summed over the colours. Source:
arXiv:1607.08121, lines 1768–1797. -/
def parityNumber (p : ZMod 2) :
    Matrix (TorusConfig L G (MatterConfig L n)) (TorusConfig L G (MatterConfig L n)) ℂ :=
  ∑ v with plaquetteParity hL v = p, (torusSystem D hL).matterEmb v (numberOp n)

/-- **The total number of fermions is diagonal**: `N_e + N_o` is the diagonal matrix of the
total number of occupied colours of a configuration. Source: arXiv:1607.08121,
lines 1799–1803. -/
theorem parityNumber_add_parityNumber :
    parityNumber D hL 0 + parityNumber D hL 1 =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L n) ↦
        ((∑ v, ((q.2 : ZMod L × ZMod L → Finset n) v).card : ℕ) : ℂ) := by
  have h1 : (Finset.univ.filter fun v ↦ plaquetteParity hL v = 1) =
      Finset.univ.filter fun v ↦ ¬plaquetteParity hL v = 0 :=
    Finset.filter_congr fun v _ ↦ by
      rcases zmod_two_eq_zero_or_eq_one (plaquetteParity hL v) with h | h <;> simp [h]
  rw [parityNumber, parityNumber, h1, Finset.sum_filter_add_sum_filter_not]
  have hv : ∀ v, (torusSystem D hL).matterEmb v (numberOp n) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L n) ↦
        (((q.2 : ZMod L × ZMod L → Finset n) v).card : ℂ) :=
    fun v ↦ GroupElement.matrixSystem_matterEmb_diagEnd _ _ v _
  rw [Finset.sum_congr rfl fun v _ ↦ hv v, ← diagonal_finsetSum]
  congr 1
  funext q
  push_cast
  rfl

/-- `N_e` and `N_o` commute. -/
theorem commute_parityNumber (p p' : ZMod 2) :
    Commute (parityNumber D hL p) (parityNumber D hL p') :=
  Commute.sum_left _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun v' _ ↦ by
    by_cases h : v = v'
    · subst h
      exact Commute.refl _
    · exact (torusSystem D hL).matter_commute h _ _

variable [LinearOrder (ZMod L × ZMod L)]

/-- **A hop shifts the numbers of fermions of a parity**: the hop `ψ†_m(x) W(p)_{mn} ψ_n(y)`,
summed over the colours, shifts the number of fermions at the vertices of parity `p` by
`[x has parity p] - [y has parity p]`. Source: arXiv:1607.08121, lines 1768–1797. -/
theorem isLadder_parityNumber_fermionHopping (p : ZMod 2) {x y : ZMod L × ZMod L}
    (path : (squareTorus L).Path x y) :
    IsLadder (parityNumber D hL p)
      ((if plaquetteParity hL x = p then 1 else 0) +
        (if plaquetteParity hL y = p then -1 else 0) : ℂ)
      ((torusSystem D hL).fermionHopping (fun _ ↦ parityOp n) path) := by
  simpa [parityNumber] using
    (torusSystem D hL).isLadder_sum_matterEmb_fermionHopping (fun _ ↦ parityOp n)
    (fun _ ↦ numberOp n) (fun _ ↦ commute_number_parity)
    (fun v a ↦ isLadder_number_ψdag D (staggeredChar D hL v) a)
    (fun v a ↦ isLadder_number_ψ D (staggeredChar D hL v) a)
    (Finset.univ.filter fun v ↦ plaquetteParity hL v = p) path

/-- **The total number of fermions commutes with every hop.** Source: arXiv:1607.08121,
line 1803. -/
theorem commute_totalNumber_fermionHopping {x y : ZMod L × ZMod L}
    (path : (squareTorus L).Path x y) :
    Commute (parityNumber D hL 0 + parityNumber D hL 1)
      ((torusSystem D hL).fermionHopping (fun _ ↦ parityOp n) path) := by
  refine IsLadder.commute (𝕜 := ℂ) ?_
  have h := (isLadder_parityNumber_fermionHopping D hL 0 path).add_left
    (isLadder_parityNumber_fermionHopping D hL 1 path)
  convert h using 1
  rcases zmod_two_eq_zero_or_eq_one (plaquetteParity hL x) with hx | hx <;>
  rcases zmod_two_eq_zero_or_eq_one (plaquetteParity hL y) with hy | hy <;>
  simp [hx, hy]

variable (lamGM : ℂ)

/-- **The hops forward of a link set**, `F_k = λ_GM Σ_e ψ†_m(x) U_{mn}(e) ψ_n(y)` over the links
`e` of the set `k` from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def forwardHop (k : DigitalPart) :
    Matrix (TorusConfig L G (MatterConfig L n)) (TorusConfig L G (MatterConfig L n)) ℂ :=
  ∑ e with linkPart hL e = k,
    lamGM • (torusSystem D hL).fermionHopping (fun _ ↦ parityOp n) (.forward e (.nil _))

/-- **The hops back of a link set**, `B_k = λ̄_GM Σ_e ψ†_m(y) (U†)_{mn}(e) ψ_n(x)` over the links
`e` of the set `k` from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def backwardHop (k : DigitalPart) :
    Matrix (TorusConfig L G (MatterConfig L n)) (TorusConfig L G (MatterConfig L n)) ℂ :=
  ∑ e with linkPart hL e = k,
    star lamGM • (torusSystem D hL).fermionHopping (fun _ ↦ parityOp n) (.backward e (.nil _))

variable (elec : Module.End ℂ (G →₀ ℂ)) (helec : elec ∈ (GroupElement.gaugeLink D).invariants)
  (lamE lamB m : ℂ)

/-- **The gauge–matter part of a link set is the sum of its hops**: `H_k = F_k + B_k`. Source:
arXiv:1607.08121, lines 433–446 and 1764–1797. -/
theorem parts_eq_twist {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    parts D hL elec helec lamE lamB lamGM m k =
      twist (forwardHop D hL lamGM k) (backwardHop D hL lamGM k) 1 := by
  refine (partHamiltonian_torusPart_linkHopping hL _ _ _ _ _ _ _ _ _ _ hk).trans ?_
  rw [partLinks, Finset.sum_map_toList, twist, one_smul, inv_one, one_smul, forwardHop,
    backwardHop, ← Finset.sum_add_distrib]
  rfl

/-- The hops forward of a set of links starting at vertices of parity `p` raise the number of
fermions of parity `p` by one. -/
theorem isLadder_forwardHop {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, linkPart hL e = k → plaquetteParity hL e.1 = p) :
    IsLadder (parityNumber D hL p) (1 : ℂ) (forwardHop D hL lamGM k) :=
  IsLadder.sum _ fun e he ↦ by
    have hp := hk e (Finset.mem_filter.mp he).2
    have hd : plaquetteParity hL ((squareTorus L).dst e) ≠ p := by
      rw [plaquetteParity_dst, hp]
      exact zmod_two_add_one_ne p
    have hs : plaquetteParity hL ((squareTorus L).src e) = p := hp
    simpa [hs, hd] using (isLadder_parityNumber_fermionHopping D hL p
      (.forward e (.nil ((squareTorus L).dst e)))).smul lamGM

/-- The hops back of a set of links starting at vertices of parity `p` lower the number of
fermions of parity `p` by one. -/
theorem isLadder_backwardHop {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, linkPart hL e = k → plaquetteParity hL e.1 = p) :
    IsLadder (parityNumber D hL p) (-1 : ℂ) (backwardHop D hL lamGM k) :=
  IsLadder.sum _ fun e he ↦ by
    have hp := hk e (Finset.mem_filter.mp he).2
    have hd : plaquetteParity hL ((squareTorus L).dst e) ≠ p := by
      rw [plaquetteParity_dst, hp]
      exact zmod_two_add_one_ne p
    have hs : plaquetteParity hL ((squareTorus L).src e) = p := hp
    simpa [hs, hd] using (isLadder_parityNumber_fermionHopping D hL p
      (.backward e (.nil ((squareTorus L).src e)))).smul (star lamGM)

/-- **The charge relations of appendix B hold on the model**: with `N_e`, `N_o` the numbers of
fermions at the even and odd vertices, `N_e F_k = F_k (N_e + 1)` and `N_e B_k = B_k (N_e - 1)`
for the even link sets, the same with `N_o` for the odd ones, and `N_e`, `N_o` commute. Source:
arXiv:1607.08121, lines 1764–1797. -/
theorem isChargedHopping :
    IsChargedHopping (parityNumber D hL 0) (parityNumber D hL 1) (forwardHop D hL lamGM)
      (backwardHop D hL lamGM) where
  even_F k hk := by
    simpa using (isLadder_forwardHop D hL lamGM fun _ ↦
      plaquetteParity_eq_zero_of_linkPart hL hk).mul_eq
  even_B k hk := by
    simpa [sub_eq_add_neg] using (isLadder_backwardHop D hL lamGM fun _ ↦
      plaquetteParity_eq_zero_of_linkPart hL hk).mul_eq
  odd_F k hk := by
    simpa using (isLadder_forwardHop D hL lamGM fun _ ↦
      plaquetteParity_eq_one_of_linkPart hL hk).mul_eq
  odd_B k hk := by
    simpa [sub_eq_add_neg] using (isLadder_backwardHop D hL lamGM fun _ ↦
      plaquetteParity_eq_one_of_linkPart hL hk).mul_eq
  commute := commute_parityNumber D hL 0 1

/-- **The total number of fermions commutes with the hopping** of every link set. Source:
arXiv:1607.08121, line 1803. -/
theorem commute_totalNumber_hops (k : DigitalPart) :
    Commute (parityNumber D hL 0 + parityNumber D hL 1) (forwardHop D hL lamGM k) ∧
      Commute (parityNumber D hL 0 + parityNumber D hL 1) (backwardHop D hL lamGM k) :=
  ⟨Commute.sum_right _ _ _ fun _ _ ↦
      (commute_totalNumber_fermionHopping D hL _).smul_right _,
    Commute.sum_right _ _ _ fun _ _ ↦ (commute_totalNumber_fermionHopping D hL _).smul_right _⟩

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **The gauge transformation `V = Π_x u_x^{N_x}`** of the fermions, for nonzero numbers `u_x`
and `N_x` the number of fermions of all colours at `x`: it multiplies every configuration by
`Π_x u_x^{|s_x|}` (`LGT.FiniteGroupFermion.Colour.coe_phaseGaugeUnit`). Source:
arXiv:1607.08121, lines 1812–1819. -/
def phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (Matrix (TorusConfig L G (MatterConfig L n)) (TorusConfig L G (MatterConfig L n)) ℂ)ˣ where
  val := (torusSystem D hL).jwStringOn (fun v ↦ powNumber n (u v)) Finset.univ
  inv := (torusSystem D hL).jwStringOn (fun v ↦ powNumber n (u v)⁻¹) Finset.univ
  val_inv := by
    rw [jwStringOn_mul_jwStringOn]
    simp only [powNumber_mul_powNumber, mul_inv_cancel₀ (hu _), powNumber_one, jwStringOn_one]
  inv_val := by
    rw [jwStringOn_mul_jwStringOn]
    simp only [powNumber_mul_powNumber, inv_mul_cancel₀ (hu _), powNumber_one, jwStringOn_one]

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **`V = Π_x u_x^{N_x}` is diagonal**: it is the diagonal matrix of `Π_x u_x^{|s_x|}`, with
`s_x` the occupied colours at `x`. -/
theorem coe_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (phaseGaugeUnit D hL u hu : Matrix (TorusConfig L G (MatterConfig L n))
        (TorusConfig L G (MatterConfig L n)) ℂ) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L n) ↦
        ∏ v, u v ^ ((q.2 : ZMod L × ZMod L → Finset n) v).card :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

omit [LinearOrder (ZMod L × ZMod L)] in
/-- `V⁻¹` is the diagonal matrix of `Π_x u_x^{-|s_x|}`. -/
theorem coe_phaseGaugeUnit_inv (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (↑(phaseGaugeUnit D hL u hu)⁻¹ : Matrix (TorusConfig L G (MatterConfig L n))
        (TorusConfig L G (MatterConfig L n)) ℂ) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L n) ↦
        ∏ v, (u v)⁻¹ ^ ((q.2 : ZMod L × ZMod L → Finset n) v).card :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

/-- `V` multiplies the hop from `x` to `y`, summed over the colours, by `u_x / u_y`. -/
theorem isPhased_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0)
    {x y : ZMod L × ZMod L} (path : (squareTorus L).Path x y) :
    IsPhased (phaseGaugeUnit D hL u hu : Matrix (TorusConfig L G (MatterConfig L n))
        (TorusConfig L G (MatterConfig L n)) ℂ) (u x / u y)
      ((torusSystem D hL).fermionHopping (fun _ ↦ parityOp n) path) := by
  rw [div_eq_mul_inv]
  exact (torusSystem D hL).isPhased_jwStringOn_fermionHopping _ _ u (fun v ↦ (u v)⁻¹)
    (fun _ ↦ commute_powNumber_parity _)
    (fun v a ↦ isPhased_powNumber_ψdag D (staggeredChar D hL v) _ a)
    (fun v a ↦ isPhased_powNumber_ψ D (staggeredChar D hL v) (inv_mul_cancel₀ (hu v)) a) path

/-- **`V = Π_x u_x^{N_x}` removes the twists `ζ_k = u_x / u_y`**: if the twist of the set of
every link from `x` to `y` is `u_x / u_y`, then `V F_k V⁻¹ = ζ_k F_k` and
`V B_k V⁻¹ = ζ_k⁻¹ B_k`. Source: arXiv:1607.08121, lines 1812–1819. -/
theorem isPhaseGauge (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) {ζ : DigitalPart → ℂ}
    (he : ∀ e, ζ (linkPart hL e) = u e.1 / u ((squareTorus L).dst e)) :
    IsPhaseGauge (phaseGaugeUnit D hL u hu) (forwardHop D hL lamGM) (backwardHop D hL lamGM)
      ζ := fun k _ ↦ by
  refine ⟨IsPhased.conj_eq _ (IsPhased.sum _ fun e hek ↦ ?_),
    IsPhased.conj_eq _ (IsPhased.sum _ fun e hek ↦ ?_)⟩
  · rw [← (Finset.mem_filter.mp hek).2, he]
    exact (isPhased_phaseGaugeUnit D hL u hu _).smul _
  · rw [← (Finset.mem_filter.mp hek).2, he, inv_div]
    exact (isPhased_phaseGaugeUnit D hL u hu _).smul _

/-- **The gauge transformation of the corrected twists**: when `ζ^L = ζ'^L = 1`,
`V = Π_x u_x^{N_x}` with `u = LGT.Digital.phaseGauge` removes the twists
`LGT.Digital.phaseFactor ζ ζ'` of appendix B. Source: arXiv:1607.08121, lines 1805–1819. -/
theorem isPhaseGauge_phaseGauge {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) (h : ζ ^ L = 1)
    (h' : ζ' ^ L = 1) :
    IsPhaseGauge (phaseGaugeUnit D hL (phaseGauge hL ζ ζ') (phaseGauge_ne_zero hL hζ hζ'))
      (forwardHop D hL lamGM) (backwardHop D hL lamGM) (phaseFactor ζ ζ') :=
  isPhaseGauge D hL lamGM _ _ (phaseFactor_linkPart_eq_div hL hζ hζ' h h')

/-- The phased gauge–matter step of a link set, written with the part `H_k` of the model:
`W'_k = e^{w' N} e^{z H_k} e^{w N}`. Source: arXiv:1607.08121, lines 1381–1397. -/
theorem phasedStep_eq (N : Matrix (TorusConfig L G (MatterConfig L n))
      (TorusConfig L G (MatterConfig L n)) ℂ) (z w w' : ℂ) {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    phasedStep N (forwardHop D hL lamGM) (backwardHop D hL lamGM) z w w' k =
      exp (w' • N) * exp (z • parts D hL elec helec lamE lamB lamGM m k) * exp (w • N) := by
  rw [phasedStep, parts_eq_twist D hL lamGM elec helec lamE lamB m hk]

/-- The untwisted step of a link set is the step `W_k = e^{z H_k}` of the model. -/
theorem twistedStep_one_eq (z : ℂ) {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    twistedStep (forwardHop D hL lamGM) (backwardHop D hL lamGM) z (fun _ ↦ 1) k =
      exp (z • parts D hL elec helec lamE lamB lamGM m k) := by
  rw [twistedStep, parts_eq_twist D hL lamGM elec helec lamE lamB m hk]

/-- **Appendix B on the model**: when `e^{-wL} = e^{-w'L} = 1`, the four gauge–matter steps with
their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` with `W'_k = e^{w' N_k} e^{z H_k} e^{w N_k}`
(`N_k` the number of fermions of all colours at the vertices of the parity of `k`), act on every
`Y` with `(N_e + N_o) Y = N Y` as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with
`V = Π_x u_x^{N_x}` the gauge transformation of `LGT.Digital.phaseGauge`. For `w = -iθ`,
`w' = -iθ'` and `z = -iτ` the phase is `e^{-i(2θ+2θ')N}` and the condition is
`e^{iLθ} = e^{iLθ'} = 1`. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mul_eq_conj (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1)
    {Y : Matrix (TorusConfig L G (MatterConfig L n)) (TorusConfig L G (MatterConfig L n)) ℂ}
    {N : ℂ} (hY : (parityNumber D hL 0 + parityNumber D hL 1) * Y = N • Y) :
    exp (w' • parityNumber D hL 1) *
          exp (z • parts D hL elec helec lamE lamB lamGM m oddHorizontal) *
          exp (w • parityNumber D hL 1) *
        (exp (w' • parityNumber D hL 1) *
          exp (z • parts D hL elec helec lamE lamB lamGM m oddVertical) *
          exp (w • parityNumber D hL 1)) *
        (exp (w' • parityNumber D hL 0) *
          exp (z • parts D hL elec helec lamE lamB lamGM m evenHorizontal) *
          exp (w • parityNumber D hL 0)) *
        (exp (w' • parityNumber D hL 0) *
          exp (z • parts D hL elec helec lamE lamB lamGM m evenVertical) *
          exp (w • parityNumber D hL 0)) * Y =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((phaseGaugeUnit D hL (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))).val *
          (exp (z • parts D hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts D hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts D hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts D hL elec helec lamE lamB lamGM m evenVertical)) *
          (phaseGaugeUnit D hL (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _)
              (Complex.exp_ne_zero _)))⁻¹.val * Y) := by
  have h := phase_product_mul_eq_conj (isChargedHopping D hL lamGM)
    (fun k _ ↦ commute_totalNumber_hops D hL lamGM k) hY z w w' _
    (isPhaseGauge_phaseGauge D hL lamGM (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hw hw')
  simpa only [phasedStep_eq D hL lamGM elec helec lamE lamB m _ z w w'
      (k := oddHorizontal) (by simp),
    phasedStep_eq D hL lamGM elec helec lamE lamB m _ z w w' (k := oddVertical) (by simp),
    phasedStep_eq D hL lamGM elec helec lamE lamB m _ z w w' (k := evenHorizontal) (by simp),
    phasedStep_eq D hL lamGM elec helec lamE lamB m _ z w w' (k := evenVertical) (by simp),
    twistedStep_one_eq D hL lamGM elec helec lamE lamB m z (k := oddHorizontal) (by simp),
    twistedStep_one_eq D hL lamGM elec helec lamE lamB m z (k := oddVertical) (by simp),
    twistedStep_one_eq D hL lamGM elec helec lamE lamB m z (k := evenHorizontal) (by simp),
    twistedStep_one_eq D hL lamGM elec helec lamE lamB m z (k := evenVertical) (by simp)] using h

/-- **Appendix B on a state of `N` fermions**: when `e^{-wL} = e^{-w'L} = 1`, the four
gauge–matter steps with their phases act on every state `ψ` supported on the configurations
with `N` occupied colours in all as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, where `V`
is the diagonal matrix of `Π_x u_x^{|s_x|}` with `u = LGT.Digital.phaseGauge (e^{-w}) (e^{-w'})`.
"Within our Hilbert space (since the total number of fermions is conserved)" the middle phase is
global, and the twists are gauged away. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mulVec_eq (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1) {N : ℕ} {ψ : TorusConfig L G (MatterConfig L n) → ℂ}
    (hψ : ∀ q : TorusConfig L G (MatterConfig L n), ψ q ≠ 0 →
      ∑ v, ((q.2 : ZMod L × ZMod L → Finset n) v).card = N) :
    (exp (w' • parityNumber D hL 1) *
          exp (z • parts D hL elec helec lamE lamB lamGM m oddHorizontal) *
          exp (w • parityNumber D hL 1) *
        (exp (w' • parityNumber D hL 1) *
          exp (z • parts D hL elec helec lamE lamB lamGM m oddVertical) *
          exp (w • parityNumber D hL 1)) *
        (exp (w' • parityNumber D hL 0) *
          exp (z • parts D hL elec helec lamE lamB lamGM m evenHorizontal) *
          exp (w • parityNumber D hL 0)) *
        (exp (w' • parityNumber D hL 0) *
          exp (z • parts D hL elec helec lamE lamB lamGM m evenVertical) *
          exp (w • parityNumber D hL 0))) *ᵥ ψ =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((Matrix.diagonal fun q : TorusConfig L G (MatterConfig L n) ↦
              ∏ v, phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v ^
                ((q.2 : ZMod L × ZMod L → Finset n) v).card) *
          (exp (z • parts D hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts D hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts D hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts D hL elec helec lamE lamB lamGM m evenVertical)) *
          Matrix.diagonal fun q : TorusConfig L G (MatterConfig L n) ↦
            ∏ v, (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v)⁻¹ ^
              ((q.2 : ZMod L × ZMod L → Finset n) v).card) *ᵥ ψ := by
  set Y : Matrix (TorusConfig L G (MatterConfig L n)) (TorusConfig L G (MatterConfig L n)) ℂ :=
    Matrix.of fun i _ ↦ ψ i
  have hcol : ∀ (A : Matrix (TorusConfig L G (MatterConfig L n))
      (TorusConfig L G (MatterConfig L n)) ℂ) (q : TorusConfig L G (MatterConfig L n)),
      (A * Y) q q = (A *ᵥ ψ) q := fun A q ↦ by
    simp [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hY : (parityNumber D hL 0 + parityNumber D hL 1) * Y = (N : ℂ) • Y := by
    ext i j
    rw [parityNumber_add_parityNumber, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [Y, Matrix.of_apply]
    by_cases h : ψ i = 0
    · simp [h]
    · rw [hψ i h]
  have h := phased_gaugeMatter_mul_eq_conj D hL lamGM elec helec lamE lamB m z w w' hw hw' hY
  funext q
  have hq := congrFun (congrFun h q) q
  rw [Matrix.smul_apply, hcol, hcol, coe_phaseGaugeUnit, coe_phaseGaugeUnit_inv] at hq
  rw [hq, Pi.smul_apply]

end Colour

end FiniteGroupFermion

end LGT
