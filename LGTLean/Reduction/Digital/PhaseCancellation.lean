/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.OpenRectanglePlaquettes
import LGTLean.Reduction.Digital.SquareSplittings

/-!
# The unphysical phases of the gauge–matter steps

In the `ℤ₃` implementation of arXiv:1607.08121 the gauge–matter step of a link set `k` comes with
the phases `V_{W'}(θ) = e^{-iθ N_k}`, `N_k` the number of fermions at the vertices the links of
`k` start from: the circuit realizes `W'_k = e^{-iθ' N_k} W_k e^{-iθ N_k}` in place of `W_k`
(lines 1381–1397). Appendix B (lines 1758–1819) shows that these phases have no physical effect.

* **The phases move through the hopping.** If `N F = F (N + 1)` and `N B = B (N - 1)`, as for
  the number `N` of fermions at the starting vertices and the hops `F = ψ†_x U ψ_y` forward and
  `B` back, then `e^{wN}` multiplies `F` by `e^w` and `B` by `e^{-w}`
  (`LGT.Digital.exp_smul_mul_twist`). With the twisted hopping `ζ F + ζ⁻¹ B`,
  `W'_k = e^{-i(θ+θ') N_k} W_k(e^{iθ})` (`LGT.Digital.exp_mul_exp_twist_mul_exp`).
* **The product of the four steps.** `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` is the product of the four
  steps with twisted hopping and the phase `e^{-i(2θ+2θ') N}` of the total number `N` in the middle
  (`LGT.Digital.phase_product`).
* **The middle phase is global.** On a state of `N` fermions, when the hopping conserves `N`, the
  phase in the middle is the global phase `e^{-i(2θ+2θ') N}` (`LGT.Digital.phase_product_mul`).
* **The twists are a flat `U(1)` potential.** The twists of the links have trivial lattice curl
  around every square plaquette (`LGT.Digital.LinkSplitting.phaseFactor_curl`). When a gauge
  transformation `V` of the fermions removes them (`LGT.Digital.IsPhaseGauge`), the four steps are
  the four untwisted steps conjugated by `V` (`LGT.Digital.phase_product_mul_eq_conj`), so the
  circuit is equivalent to `W_{oh} W_{ov} W_{eh} W_{ev}` up to a global phase and a fixed change of
  basis. For `V = Π_x u_x^{n_x}` the condition is `ζ_k = u_x / u_y` on every link from `x` to `y`
  of the set `k` (`LGT.Digital.LinkSplitting.IsPhasePotential`).
* **When they can be gauged away.** On any lattice such numbers `u_x` exist exactly when the twists
  multiply to `1` around every closed path
  (`LGT.Digital.LinkSplitting.exists_isPhasePotential_iff`). On the open lattice this holds for
  all angles (`LGT.Digital.isPhasePotential_rectangle`), which is the statement of the source; on
  the `L × L` torus it holds exactly when the holonomies `e^{iLθ}` and `e^{iLθ'}` around the two
  cycles are trivial (`LGT.Digital.exists_isPhasePotential_torus_iff`).

The abstract statements are about elements of a complete normed algebra; the hops `F_k`, `B_k` and
the numbers `N_e`, `N_o` of fermions at the even and odd vertices enter only through the ladder
relations `N F = F (N + 1)`, `N B = B (N - 1)` (`LGT.IsLadder`), and the gauge transformation `V`
through the phase relations `V F = ζ F V`, `V B = ζ⁻¹ B V` (`LGT.IsPhased`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the phases
`V_{W'}(θ)` (lines 1290–1353), the steps `W'_k` of the complete sequence (lines 1379–1451), and
appendix B, `App:B` (lines 1758–1819).

**Local fix (twisted phases):** the source gives the twists `e^{i(2θ+2θ')}` on `eh`, `e^{-iθ}` on
`oh` and `e^{-i(2θ+2θ')}` on `ov`; moving the phases through the steps gives `e^{i(2θ+θ')}`,
`e^{-iθ'}` and `e^{-i(θ+2θ')}`. The two agree only for `θ = θ' = 0`, and both have trivial lattice
curl. The source does not name the boundary at this place; the lattice it counts (line 1490) is
open, and there its conclusion holds without a condition. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.twist` — the twisted hopping `ζ F + ζ⁻¹ B`.
* `LGT.Digital.phaseFactor` — the twists of the four link sets.
* `LGT.Digital.IsChargedHopping` — the relations `N F = F (N + 1)`, `N B = B (N - 1)`.
* `LGT.Digital.IsPhaseGauge` — a gauge transformation removing the twists.
* `LGT.Digital.LinkSplitting.IsPhasePotential` — numbers `u_x` removing the twists of the links.
* `LGT.Digital.LinkSplitting.phaseGauge` — `u_x = ζ^{-x₁} ζ'^{x₂} c_x`, `c_x` depending on the
  parity.

## Main results

* `LGT.Digital.phase_product` — `W'_{oh} W'_{ov} W'_{eh} W'_{ev}`, appendix B.
* `LGT.Digital.phase_product_mul` — the phase in the middle is global.
* `LGT.Digital.phase_product_mul_eq_conj` — the phases have no physical effect.
* `LGT.Digital.LinkSplitting.phaseFactor_curl` — the lattice curl `β` of the twists vanishes.
* `LGT.Digital.LinkSplitting.exists_isPhasePotential_iff` — the twists are a gauge transformation
  exactly when they multiply to `1` around every closed path.
* `LGT.Digital.isPhasePotential_rectangle` — on the open lattice they always are.
* `LGT.Digital.isPhasePotential_torus`, `LGT.Digital.exists_isPhasePotential_torus_iff` — on the
  torus they are exactly when `ζ^L = ζ'^L = 1`.
-/

open NormedSpace

noncomputable section

namespace LGT

namespace Digital

/-! ### Phases moving through the hopping -/

section Abstract

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- **The twisted hopping** `ζ F + ζ⁻¹ B`: the hop forward `F` multiplied by `ζ` and the hop back
`B` by `ζ⁻¹`. For `ζ = e^{iα}` it is the hopping in the static `U(1)` potential `α`. Source:
arXiv:1607.08121, lines 1764–1819. -/
def twist (F B : 𝔸) (ζ : ℂ) : 𝔸 :=
  ζ • F + ζ⁻¹ • B

omit [CompleteSpace 𝔸] in
theorem exp_smul_one (a : ℂ) : exp (a • (1 : 𝔸)) = Complex.exp a • 1 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm,
    Complex.exp_eq_exp_ℂ]

theorem exp_smul_mul_exp_smul (N : 𝔸) (a b : ℂ) :
    exp (a • N) * exp (b • N) = exp ((a + b) • N) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [← exp_add_of_commute (((Commute.refl N).smul_left a).smul_right b), add_smul]

/-- **A charge moves through the exponential of the number operator**: if `N X = X (N + c)`,
then `e^{wN} X = e^{wc} X e^{wN}`. -/
theorem exp_smul_mul_of_mul_eq {N X : 𝔸} {c : ℂ} (h : N * X = X * (N + c • 1)) (w : ℂ) :
    exp (w • N) * X = Complex.exp (w * c) • (X * exp (w • N)) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hs : SemiconjBy X (w • (N + c • 1)) (w • N) := by
    simp only [SemiconjBy, mul_smul_comm, smul_mul_assoc, h]
  have h2 : X * exp (w • (N + c • 1)) = exp (w • N) * X := hs.exp_right
  rw [smul_add, smul_smul, exp_add_of_commute ((Commute.one_right (w • N)).smul_right (w * c)),
    exp_smul_one, mul_smul_comm, mul_one] at h2
  rw [← h2, mul_smul_comm]

/-- **A state of `n` fermions takes a global phase**: if `N Y = n Y`, then `e^{wN} Y = e^{wn} Y`.
-/
theorem exp_smul_mul_of_mul_eq_smul {N Y : 𝔸} {c : ℂ} (h : N * Y = c • Y) (w : ℂ) :
    exp (w • N) * Y = Complex.exp (w * c) • Y := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hs : SemiconjBy Y ((w * c) • (1 : 𝔸)) (w • N) := by
    rw [SemiconjBy, mul_smul_comm, mul_one, smul_mul_assoc, h, smul_smul]
  have h2 : Y * exp ((w * c) • (1 : 𝔸)) = exp (w • N) * Y := hs.exp_right
  rw [exp_smul_one, mul_smul_comm, mul_one] at h2
  exact h2.symm

variable {N F B : 𝔸}

/-- **A phase moves through the twisted hopping**: if `N F = F (N + 1)` and `N B = B (N - 1)`,
then `e^{wN} (ζ F + ζ⁻¹ B) = (ζ' F + ζ'⁻¹ B) e^{wN}` with `ζ' = ζ e^w`. Source:
arXiv:1607.08121, lines 1768–1774. -/
theorem exp_smul_mul_twist (hF : IsLadder N (1 : ℂ) F) (hB : IsLadder N (-1 : ℂ) B) (w ζ : ℂ) :
    exp (w • N) * twist F B ζ = twist F B (ζ * Complex.exp w) * exp (w • N) := by
  rw [twist, twist, mul_add, mul_smul_comm, mul_smul_comm, exp_smul_mul_of_mul_eq hF.mul_eq,
    exp_smul_mul_of_mul_eq hB.mul_eq, smul_smul, smul_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
    mul_one, mul_neg_one, Complex.exp_neg, mul_inv]

/-- The phase moves through the exponential of the twisted hopping. -/
theorem exp_smul_mul_exp_twist (hF : IsLadder N (1 : ℂ) F) (hB : IsLadder N (-1 : ℂ) B)
    (w ζ z : ℂ) :
    exp (w • N) * exp (z • twist F B ζ) =
      exp (z • twist F B (ζ * Complex.exp w)) * exp (w • N) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hs : SemiconjBy (exp (w • N)) (z • twist F B ζ) (z • twist F B (ζ * Complex.exp w)) := by
    rw [SemiconjBy, mul_smul_comm, smul_mul_assoc, exp_smul_mul_twist hF hB]
  exact hs.exp_right

/-- **One gauge–matter step with its phases**:
`e^{w'N} e^{z(ζF + ζ⁻¹B)} e^{wN} = e^{(w+w')N} e^{z(ζ''F + ζ''⁻¹B)}` with `ζ'' = ζ e^{-w}`. For
`w = -iθ`, `w' = -iθ'` and `ζ = 1` this is `W'_{ev} = e^{-i(θ+θ')N} W_{ev}(e^{iθ})`. Source:
arXiv:1607.08121, lines 1768–1774. -/
theorem exp_mul_exp_twist_mul_exp (hF : IsLadder N (1 : ℂ) F)
    (hB : IsLadder N (-1 : ℂ) B) (w w' ζ z : ℂ) :
    exp (w' • N) * exp (z • twist F B ζ) * exp (w • N) =
      exp ((w + w') • N) * exp (z • twist F B (ζ * Complex.exp (-w))) := by
  have h := exp_smul_mul_exp_twist hF hB w (ζ * Complex.exp (-w)) z
  have hζ : ζ * Complex.exp (-w) * Complex.exp w = ζ := by
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hζ] at h
  rw [mul_assoc, ← h, ← mul_assoc, exp_smul_mul_exp_smul, add_comm w']

/-- **The gauge–matter step of a link set with its phases** `V_{W'}`,
`W'_k = e^{w' N} e^{z(F_k + B_k)} e^{w N}`, with `N` the number of fermions at the vertices the
links of `k` start from. Source: arXiv:1607.08121, lines 1381–1397 and 1290–1353. -/
def phasedStep (N : 𝔸) (F B : DigitalPart → 𝔸) (z w w' : ℂ) (k : DigitalPart) : 𝔸 :=
  exp (w' • N) * exp (z • twist (F k) (B k) 1) * exp (w • N)

/-- **The gauge–matter step of a link set with twisted hopping**, `e^{z(ζ_k F_k + ζ_k⁻¹ B_k)}`. -/
def twistedStep (F B : DigitalPart → 𝔸) (z : ℂ) (ζ : DigitalPart → ℂ) (k : DigitalPart) : 𝔸 :=
  exp (z • twist (F k) (B k) (ζ k))

open DigitalPart in
/-- **The twists of the four link sets**: `ζ` on `ev`, `ζ² ζ'` on `eh`, `ζ'⁻¹` on `oh` and
`(ζ ζ'²)⁻¹` on `ov`, and `1` on the other parts. For `ζ = e^{iθ}`, `ζ' = e^{iθ'}` these are the
phases `e^{iθ}`, `e^{i(2θ+θ')}`, `e^{-iθ'}` and `e^{-i(θ+2θ')}` acquired by the hopping in
appendix B. Source: arXiv:1607.08121, lines 1805–1811 (corrected; see the module docstring). -/
def phaseFactor (ζ ζ' : ℂ) : DigitalPart → ℂ
  | evenVertical => ζ
  | evenHorizontal => ζ ^ 2 * ζ'
  | oddHorizontal => ζ'⁻¹
  | oddVertical => (ζ * ζ' ^ 2)⁻¹
  | _ => 1

open DigitalPart

variable {Ne No : 𝔸} {F B : DigitalPart → 𝔸}

/-- The relations of the hopping of the even link sets with the number `N_e` of fermions at the
even vertices, and of the odd link sets with the number `N_o` at the odd vertices. -/
structure IsChargedHopping (Ne No : 𝔸) (F B : DigitalPart → 𝔸) : Prop where
  /-- `N_e F_k = F_k (N_e + 1)` on the even link sets. -/
  even_F : ∀ k ∈ [evenHorizontal, evenVertical], IsLadder Ne (1 : ℂ) (F k)
  /-- `N_e B_k = B_k (N_e - 1)` on the even link sets. -/
  even_B : ∀ k ∈ [evenHorizontal, evenVertical], IsLadder Ne (-1 : ℂ) (B k)
  /-- `N_o F_k = F_k (N_o + 1)` on the odd link sets. -/
  odd_F : ∀ k ∈ [oddHorizontal, oddVertical], IsLadder No (1 : ℂ) (F k)
  /-- `N_o B_k = B_k (N_o - 1)` on the odd link sets. -/
  odd_B : ∀ k ∈ [oddHorizontal, oddVertical], IsLadder No (-1 : ℂ) (B k)
  /-- `N_e` and `N_o` commute. -/
  commute : Commute Ne No

/-- **The product of the four gauge–matter steps with their phases** (appendix B):
`W'_{oh} W'_{ov} W'_{eh} W'_{ev}` is the product of the four steps with twisted hopping and the
phase `e^{(2w+2w')(N_e+N_o)}` of the total number of fermions in the middle, the twists being
`phaseFactor (e^{-w}) (e^{-w'})`. For `w = -iθ`, `w' = -iθ'` the twists are `e^{iθ}` on `ev`,
`e^{i(2θ+θ')}` on `eh`, `e^{-iθ'}` on `oh` and `e^{-i(θ+2θ')}` on `ov`, and the middle phase is
`e^{-i(2θ+2θ')N}`. Source: arXiv:1607.08121, lines 1764–1811. -/
theorem phase_product (h : IsChargedHopping Ne No F B) (z w w' : ℂ) :
    phasedStep No F B z w w' oddHorizontal * phasedStep No F B z w w' oddVertical *
        phasedStep Ne F B z w w' evenHorizontal * phasedStep Ne F B z w w' evenVertical =
      twistedStep F B z (phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))) oddHorizontal *
        twistedStep F B z (phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))) oddVertical *
        exp ((2 * w + 2 * w') • (Ne + No)) *
        twistedStep F B z (phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))) evenHorizontal *
        twistedStep F B z (phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))) evenVertical := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hFeh := h.even_F evenHorizontal (by simp)
  have hBeh := h.even_B evenHorizontal (by simp)
  have hFev := h.even_F evenVertical (by simp)
  have hBev := h.even_B evenVertical (by simp)
  have hFoh := h.odd_F oddHorizontal (by simp)
  have hBoh := h.odd_B oddHorizontal (by simp)
  have hFov := h.odd_F oddVertical (by simp)
  have hBov := h.odd_B oddVertical (by simp)
  -- the even steps
  have hev : phasedStep Ne F B z w w' evenVertical =
      exp ((w + w') • Ne) *
        exp (z • twist (F evenVertical) (B evenVertical) (Complex.exp (-w))) := by
    rw [phasedStep, exp_mul_exp_twist_mul_exp hFev hBev, one_mul]
  have heh : exp (w' • Ne) * exp (z • twist (F evenHorizontal) (B evenHorizontal) 1) *
      exp ((2 * w + w') • Ne) = exp ((2 * w + 2 * w') • Ne) *
        exp (z • twist (F evenHorizontal) (B evenHorizontal) (Complex.exp (-(2 * w + w')))) := by
    rw [exp_mul_exp_twist_mul_exp hFeh hBeh, one_mul]
    ring_nf
  have heven : phasedStep Ne F B z w w' evenHorizontal * phasedStep Ne F B z w w' evenVertical =
      exp ((2 * w + 2 * w') • Ne) *
        exp (z • twist (F evenHorizontal) (B evenHorizontal) (Complex.exp (-(2 * w + w')))) *
        exp (z • twist (F evenVertical) (B evenVertical) (Complex.exp (-w))) := by
    rw [hev, phasedStep]
    simp only [← mul_assoc]
    rw [mul_assoc _ (exp (w • Ne)) (exp ((w + w') • Ne)), exp_smul_mul_exp_smul,
      show w + (w + w') = 2 * w + w' by ring, heh]
  -- the odd steps
  have hoh : phasedStep No F B z w w' oddHorizontal =
      exp (z • twist (F oddHorizontal) (B oddHorizontal) (Complex.exp w')) *
        exp ((w' + w) • No) := by
    rw [phasedStep, exp_smul_mul_exp_twist hFoh hBoh, one_mul, mul_assoc, exp_smul_mul_exp_smul]
  have hov : exp ((w' + w) • No) * phasedStep No F B z w w' oddVertical =
      exp (z • twist (F oddVertical) (B oddVertical) (Complex.exp (w + 2 * w'))) *
        exp ((2 * w + 2 * w') • No) := by
    rw [phasedStep]
    simp only [← mul_assoc]
    rw [exp_smul_mul_exp_smul, exp_smul_mul_exp_twist hFov hBov, one_mul, mul_assoc,
      exp_smul_mul_exp_smul]
    ring_nf
  have hmid : exp ((2 * w + 2 * w') • No) * exp ((2 * w + 2 * w') • Ne) =
      exp ((2 * w + 2 * w') • (Ne + No)) := by
    rw [smul_add, add_comm ((2 * w + 2 * w') • Ne), exp_add_of_commute
      ((h.commute.symm.smul_left (2 * w + 2 * w')).smul_right (2 * w + 2 * w'))]
  -- the twists
  have e1 : Complex.exp (-(2 * w + w')) = Complex.exp (-w) ^ 2 * Complex.exp (-w') := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  have e2 : Complex.exp w' = (Complex.exp (-w'))⁻¹ := by
    rw [Complex.exp_neg, inv_inv]
  have e3 : Complex.exp (w + 2 * w') = (Complex.exp (-w) * Complex.exp (-w') ^ 2)⁻¹ := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_neg]
    ring_nf
  simp only [twistedStep, phaseFactor, ← e1, ← e2, ← e3]
  calc phasedStep No F B z w w' oddHorizontal * phasedStep No F B z w w' oddVertical *
        phasedStep Ne F B z w w' evenHorizontal * phasedStep Ne F B z w w' evenVertical
      = exp (z • twist (F oddHorizontal) (B oddHorizontal) (Complex.exp w')) *
          (exp ((w' + w) • No) * phasedStep No F B z w w' oddVertical) *
          (phasedStep Ne F B z w w' evenHorizontal * phasedStep Ne F B z w w' evenVertical) := by
        rw [hoh]
        noncomm_ring
    _ = _ := by
        rw [hov, heven, ← hmid]
        noncomm_ring

/-- **The phase in the middle is global**: when the total number `N = N_e + N_o` of fermions
commutes with the hopping of the even link sets, the four steps with their phases act on a state
`Y` of `n` fermions as `e^{(2w+2w')n}` times the four steps with twisted hopping. For
`w = -iθ`, `w' = -iθ'` the phase is `e^{-i(2θ+2θ')n}`, which "gives rise to a global phase and thus
may be ignored". Source: arXiv:1607.08121, lines 1799–1803. -/
theorem phase_product_mul (h : IsChargedHopping Ne No F B)
    (hN : ∀ k ∈ [evenHorizontal, evenVertical], Commute (Ne + No) (F k) ∧ Commute (Ne + No) (B k))
    {Y : 𝔸} {n : ℂ} (hY : (Ne + No) * Y = n • Y) (z w w' : ℂ) :
    phasedStep No F B z w w' oddHorizontal * phasedStep No F B z w w' oddVertical *
        phasedStep Ne F B z w w' evenHorizontal * phasedStep Ne F B z w w' evenVertical * Y =
      Complex.exp ((2 * w + 2 * w') * n) •
        (twistedStep F B z (phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))) oddHorizontal *
          twistedStep F B z (phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))) oddVertical *
          twistedStep F B z (phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))) evenHorizontal *
          twistedStep F B z (phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))) evenVertical *
          Y) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hc : ∀ k ∈ [evenHorizontal, evenVertical], ∀ ζ : DigitalPart → ℂ,
      Commute (Ne + No) (twistedStep F B z ζ k) := fun k hk ζ ↦
    ((((hN k hk).1.smul_right _).add_right ((hN k hk).2.smul_right _)).smul_right z).exp_right
  set ζ := phaseFactor (Complex.exp (-w)) (Complex.exp (-w'))
  have hY' : (Ne + No) * (twistedStep F B z ζ evenHorizontal *
      (twistedStep F B z ζ evenVertical * Y)) = n • (twistedStep F B z ζ evenHorizontal *
        (twistedStep F B z ζ evenVertical * Y)) := by
    rw [← mul_assoc, (hc _ (by simp) ζ).eq, mul_assoc, ← mul_assoc _ _ Y,
      (hc _ (by simp) ζ).eq, mul_assoc, hY, mul_smul_comm, mul_smul_comm]
  rw [phase_product h]
  simp only [mul_assoc]
  rw [exp_smul_mul_of_mul_eq_smul hY', mul_smul_comm, mul_smul_comm]

/-- A gauge transformation `V` of the fermions **removes the twists** `ζ` of the four link sets:
`V F_k V⁻¹ = ζ_k F_k` and `V B_k V⁻¹ = ζ_k⁻¹ B_k`. For `V = Π_x u_x^{n_x}` this holds when
`ζ_k = u_x / u_y` for every link of `k` from `x` to `y`. Source: arXiv:1607.08121,
lines 1812–1819. -/
def IsPhaseGauge (V : 𝔸ˣ) (F B : DigitalPart → 𝔸) (ζ : DigitalPart → ℂ) : Prop :=
  ∀ k ∈ [oddHorizontal, oddVertical, evenHorizontal, evenVertical],
    IsPhased (V : 𝔸) (ζ k) (F k) ∧ IsPhased (V : 𝔸) (ζ k)⁻¹ (B k)

/-- The twisted step is the untwisted step conjugated by a gauge transformation removing the
twist. -/
theorem twistedStep_eq_conj (V : 𝔸ˣ) {ζ : DigitalPart → ℂ} {k : DigitalPart}
    (hF : IsPhased (V : 𝔸) (ζ k) (F k)) (hB : IsPhased (V : 𝔸) (ζ k)⁻¹ (B k)) (z : ℂ) :
    twistedStep F B z ζ k = V * twistedStep F B z (fun _ ↦ 1) k * ↑V⁻¹ := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [twistedStep, twistedStep, ← exp_units_conj]
  congr 1
  simp only [twist, inv_one, one_smul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    IsPhased.conj_eq V hF, IsPhased.conj_eq V hB]

/-- **The phases have no physical effect** (appendix B): if the total number of fermions
commutes with the hopping of the even link sets and a gauge transformation `V` removes the twists,
then on every state `Y` of `n` fermions the four steps with their phases act as the four steps
`W_{oh} W_{ov} W_{eh} W_{ev}` of the source conjugated by `V`, up to the global phase
`e^{(2w+2w')n}`. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phase_product_mul_eq_conj (h : IsChargedHopping Ne No F B)
    (hN : ∀ k ∈ [evenHorizontal, evenVertical], Commute (Ne + No) (F k) ∧ Commute (Ne + No) (B k))
    {Y : 𝔸} {n : ℂ} (hY : (Ne + No) * Y = n • Y) (z w w' : ℂ) (V : 𝔸ˣ)
    (hV : IsPhaseGauge V F B (phaseFactor (Complex.exp (-w)) (Complex.exp (-w')))) :
    phasedStep No F B z w w' oddHorizontal * phasedStep No F B z w w' oddVertical *
        phasedStep Ne F B z w w' evenHorizontal * phasedStep Ne F B z w w' evenVertical * Y =
      Complex.exp ((2 * w + 2 * w') * n) •
        (V * (twistedStep F B z (fun _ ↦ 1) oddHorizontal *
          twistedStep F B z (fun _ ↦ 1) oddVertical *
          twistedStep F B z (fun _ ↦ 1) evenHorizontal *
          twistedStep F B z (fun _ ↦ 1) evenVertical) * ↑V⁻¹ * Y) := by
  rw [phase_product_mul h hN hY,
    twistedStep_eq_conj V (hV _ (by simp)).1 (hV _ (by simp)).2 z (k := oddHorizontal),
    twistedStep_eq_conj V (hV _ (by simp)).1 (hV _ (by simp)).2 z (k := oddVertical),
    twistedStep_eq_conj V (hV _ (by simp)).1 (hV _ (by simp)).2 z (k := evenHorizontal),
    twistedStep_eq_conj V (hV _ (by simp)).1 (hV _ (by simp)).2 z (k := evenVertical)]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

end Abstract

/-! ### The twists on a lattice -/

section Lattice

open DigitalPart

variable {ζ ζ' : ℂ}

/-- The twists are nonzero. -/
theorem phaseFactor_ne_zero (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) (k : DigitalPart) :
    phaseFactor ζ ζ' k ≠ 0 := by
  cases k <;> simp [phaseFactor, hζ, hζ']

namespace LinkSplitting

variable {V E : Type*} {Λ : Lattice V E} (Γ : LinkSplitting Λ)

theorem phaseFactor_linkPart_horizontal {e : E} (he : Γ.vertical e = false) :
    phaseFactor ζ ζ' (Γ.linkPart e) =
      if Γ.parity (Λ.src e) = 0 then ζ ^ 2 * ζ' else ζ'⁻¹ := by
  simp only [linkPart, he, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

theorem phaseFactor_linkPart_vertical {e : E} (he : Γ.vertical e = true) :
    phaseFactor ζ ζ' (Γ.linkPart e) =
      if Γ.parity (Λ.src e) = 0 then ζ else (ζ * ζ' ^ 2)⁻¹ := by
  simp only [linkPart, he, ↓reduceIte]
  split_ifs <;> rfl

/-- **The twists have no curl**: around every square plaquette, with the lower and upper links
`e₁`, `e₃` horizontal and the right and left links `e₂`, `e₄` vertical, the product of the twists
of the links traversed forward equals that of the links traversed backward, so that the twists
are a flat `U(1)` potential: the lattice curl `β` of the source vanishes. Source:
arXiv:1607.08121, lines 1812–1819, and the caption of `figphase`, line 1756. -/
theorem phaseFactor_curl (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) {e₁ e₂ e₃ e₄ : E}
    (h₁ : Γ.vertical e₁ = false) (h₂ : Γ.vertical e₂ = true) (h₃ : Γ.vertical e₃ = false)
    (h₄ : Γ.vertical e₄ = true) (h12 : Λ.src e₂ = Λ.dst e₁) (h14 : Λ.src e₄ = Λ.src e₁)
    (h43 : Λ.src e₃ = Λ.dst e₄) :
    phaseFactor ζ ζ' (Γ.linkPart e₁) * phaseFactor ζ ζ' (Γ.linkPart e₂) =
      phaseFactor ζ ζ' (Γ.linkPart e₃) * phaseFactor ζ ζ' (Γ.linkPart e₄) := by
  rw [Γ.phaseFactor_linkPart_horizontal h₁, Γ.phaseFactor_linkPart_vertical h₂,
    Γ.phaseFactor_linkPart_horizontal h₃, Γ.phaseFactor_linkPart_vertical h₄, h12, h43,
    Γ.parity_dst, Γ.parity_dst, h14]
  rcases Γ.parity_eq_zero_or_eq_one (Λ.src e₁) with h | h <;>
  · simp only [h, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide,
      zero_add, ite_true, ite_false]
    field_simp

/-- **Numbers `u_x` that remove the twists**: they are nonzero, and the twist of every link from
`x` to `y` is `u_x / u_y`, so that the gauge transformation `Π_x u_x^{n_x}` of the fermions gauges
the twists away. Source: arXiv:1607.08121, lines 1812–1819. -/
structure IsPhasePotential (ζ ζ' : ℂ) (u : V → ℂ) : Prop where
  /-- The numbers are nonzero. -/
  ne_zero : ∀ x, u x ≠ 0
  /-- The twist of a link is the quotient of the numbers at its ends. -/
  phaseFactor_eq : ∀ e, phaseFactor ζ ζ' (Γ.linkPart e) = u (Λ.src e) / u (Λ.dst e)

/-- **The twists can be gauged away exactly when their holonomy around every closed path is
trivial**, on every lattice. A plaquette imposes no condition
(`LGT.Digital.LinkSplitting.phaseFactor_curl`): on a lattice whose closed paths are generated by the
plaquettes the phases of the source "can be gauged away" as stated. Source: arXiv:1607.08121,
lines 1812–1819. -/
theorem exists_isPhasePotential_iff (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) :
    (∃ u, Γ.IsPhasePotential ζ ζ' u) ↔ ∀ (x : V) (p : Λ.Path x x), p.holonomy
      (fun e ↦ Units.mk0 (phaseFactor ζ ζ' (Γ.linkPart e)) (phaseFactor_ne_zero hζ hζ' _)) = 1 := by
  rw [← Lattice.Path.exists_potential_iff_forall_holonomy_eq_one]
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨fun x ↦ (Units.mk0 (u x) (hu x))⁻¹, fun e ↦ ?_⟩
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, he e]
    field_simp [hu (Λ.src e), hu (Λ.dst e)]
  · rintro ⟨K, hK⟩
    refine ⟨fun x ↦ ((K x)⁻¹ : ℂˣ), fun x ↦ Units.ne_zero _, fun e ↦ ?_⟩
    have h := congrArg Units.val (hK e)
    simp only [Units.val_mul, Units.val_mk0] at h
    simp only [Units.val_inv_eq_inv_val, ← h]
    field_simp

/-- **The numbers `u_x = ζ^{-x₁} ζ'^{x₂} c_x`** for coordinates `x₁`, `x₂` of the vertices, with
`c_x = 1` on even and `(ζ ζ')⁻¹` on odd vertices. -/
def phaseGauge (x₁ x₂ : V → ℕ) (ζ ζ' : ℂ) (x : V) : ℂ :=
  (ζ ^ x₁ x)⁻¹ * ζ' ^ x₂ x * if Γ.parity x = 0 then 1 else (ζ * ζ')⁻¹

/-- **`u_x` removes the twists** when `ζ^{x₁}` is multiplied by `ζ` along every horizontal link and
is constant along the vertical ones, and `ζ'^{x₂}` is multiplied by `ζ'` along every vertical link
and is constant along the horizontal ones. Source: arXiv:1607.08121, lines 1812–1819. -/
theorem isPhasePotential_phaseGauge {x₁ x₂ : V → ℕ} (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0)
    (h₁ : ∀ e, ζ ^ x₁ (Λ.dst e) = ζ ^ x₁ (Λ.src e) * if Γ.vertical e then 1 else ζ)
    (h₂ : ∀ e, ζ' ^ x₂ (Λ.dst e) = ζ' ^ x₂ (Λ.src e) * if Γ.vertical e then ζ' else 1) :
    Γ.IsPhasePotential ζ ζ' (Γ.phaseGauge x₁ x₂ ζ ζ') where
  ne_zero x := by
    unfold phaseGauge
    split_ifs <;> simp [hζ, hζ']
  phaseFactor_eq e := by
    simp only [phaseGauge, h₁, h₂, Γ.parity_dst]
    cases he : Γ.vertical e
    · rw [Γ.phaseFactor_linkPart_horizontal he]
      rcases Γ.parity_eq_zero_or_eq_one (Λ.src e) with hp | hp <;>
      · simp only [hp, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide,
          zero_add, ite_true, ite_false, Bool.false_eq_true, mul_one]
        field_simp
    · rw [Γ.phaseFactor_linkPart_vertical he]
      rcases Γ.parity_eq_zero_or_eq_one (Λ.src e) with hp | hp <;>
      · simp only [hp, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide,
          zero_add, ite_true, ite_false, mul_one]
        field_simp

end LinkSplitting

/-- **On the open lattice the phases can always be gauged away**, for all angles, as the source
states: `u_x = ζ^{-x₁} ζ'^{x₂} c_x` removes the twists. Source: arXiv:1607.08121, lines 1812–1819,
with the open lattice of line 1490. -/
theorem isPhasePotential_rectangle (m n : ℕ) (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) :
    (rectangleLinks m n).IsPhasePotential ζ ζ'
      ((rectangleLinks m n).phaseGauge (fun x ↦ x.1) (fun x ↦ x.2) ζ ζ') :=
  (rectangleLinks m n).isPhasePotential_phaseGauge hζ hζ'
    (fun e ↦ by rcases e with e | e <;> simp [rectangleLinks, pow_succ])
    (fun e ↦ by rcases e with e | e <;> simp [rectangleLinks, pow_succ])

end Lattice

/-! ### The twists on the torus -/

section Torus

variable {L : ℕ} (hL : 2 ∣ L) {ζ ζ' : ℂ}

include hL in
private theorem pow_half_eq_one {f : ZMod L → ℂ} (hf : ∀ a, f a ≠ 0) {c : ℂ}
    (h : ∀ a, f a = c * f (a + 2)) : c ^ (L / 2) = 1 := by
  have key : ∀ k : ℕ, f 0 = c ^ k * f (2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, h, pow_succ, mul_assoc]
      push_cast
      ring_nf
  have hL0 : ((2 * (L / 2) : ℕ) : ZMod L) = 0 := by
    rw [Nat.mul_div_cancel' hL, ZMod.natCast_self]
  have := key (L / 2)
  push_cast at hL0
  rw [hL0] at this
  exact (mul_eq_right₀ (hf 0)).mp this.symm

variable [NeZero L]

private theorem pow_val_add_one (hζ : ζ ^ L = 1) (a : ZMod L) :
    ζ ^ (a + 1).val = ζ ^ a.val * ζ := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ hζ, pow_one]

/-- **On the torus `u_x` removes the twists when `ζ^L = ζ'^L = 1`**, the coordinates being the
representatives in `0, …, L - 1`. Source: arXiv:1607.08121, lines 1812–1819. -/
theorem isPhasePotential_torus (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) (h : ζ ^ L = 1) (h' : ζ' ^ L = 1) :
    (torusLinks hL).IsPhasePotential ζ ζ'
      ((torusLinks hL).phaseGauge (fun x ↦ x.1.val) (fun x ↦ x.2.val) ζ ζ') :=
  (torusLinks hL).isPhasePotential_phaseGauge hζ hζ'
    (fun e ↦ by rcases e with ⟨e, _ | _⟩ <;> simp [torusLinks, pow_val_add_one h])
    (fun e ↦ by rcases e with ⟨e, _ | _⟩ <;> simp [torusLinks, pow_val_add_one h'])

/-- **On the torus the twists are a gauge transformation exactly when their holonomies are
trivial**: there are nonzero numbers `u_x` with `ζ_k = u_x / u_y` for every link from `x` to `y`
of the set `k` exactly when `ζ^L = ζ'^L = 1`. For `ζ = e^{iθ}`, `ζ' = e^{iθ'}` this is
`e^{iLθ} = e^{iLθ'} = 1`. The source states that the potential "can be gauged away"
(arXiv:1607.08121, lines 1812–1819); on the torus this holds only under this condition. -/
theorem exists_isPhasePotential_torus_iff (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) :
    (∃ u, (torusLinks hL).IsPhasePotential ζ ζ' u) ↔ ζ ^ L = 1 ∧ ζ' ^ L = 1 := by
  have h2 : ∀ c : ℂ, c ^ L = (c ^ 2) ^ (L / 2) := fun c ↦ by
    rw [← pow_mul, Nat.mul_div_cancel' hL]
  constructor
  · rintro ⟨u, hu, he⟩
    have hh : ∀ x : ZMod L × ZMod L, u x = ζ ^ 2 * u (x.1 + 2, x.2) := fun x ↦ by
      have h1 := he (x, false)
      have h3 := he ((x.1 + 1, x.2), false)
      rw [(torusLinks hL).phaseFactor_linkPart_horizontal rfl] at h1 h3
      simp only [torusLinks, plaquetteParity_add_one_fst] at h1 h3
      rw [show x.1 + 2 = x.1 + 1 + 1 by ring]
      have hx := hu (x.1 + 1, x.2)
      have hy := hu (x.1 + 1 + 1, x.2)
      rcases plaquetteParity_eq_zero_or_eq_one hL x with h | h <;>
      · simp only [h, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide,
          zero_add, ite_true, ite_false] at h1 h3
        rw [eq_div_iff hx] at h1
        rw [eq_div_iff hy] at h3
        rw [← h1, ← h3]
        field_simp
    have hv : ∀ x : ZMod L × ZMod L, u x = (ζ' ^ 2)⁻¹ * u (x.1, x.2 + 2) := fun x ↦ by
      have h1 := he (x, true)
      have h3 := he ((x.1, x.2 + 1), true)
      rw [(torusLinks hL).phaseFactor_linkPart_vertical rfl] at h1 h3
      simp only [torusLinks, plaquetteParity_add_one_snd] at h1 h3
      rw [show x.2 + 2 = x.2 + 1 + 1 by ring]
      have hx := hu (x.1, x.2 + 1)
      have hy := hu (x.1, x.2 + 1 + 1)
      rcases plaquetteParity_eq_zero_or_eq_one hL x with h | h <;>
      · simp only [h, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide,
          zero_add, ite_true, ite_false] at h1 h3
        rw [eq_div_iff hx] at h1
        rw [eq_div_iff hy] at h3
        rw [← h1, ← h3]
        field_simp
    refine ⟨?_, ?_⟩
    · rw [h2]
      exact pow_half_eq_one hL (f := fun a ↦ u (a, 0)) (fun a ↦ hu _) fun a ↦ hh (a, 0)
    · have := pow_half_eq_one hL (f := fun b ↦ u (0, b)) (fun b ↦ hu _) fun b ↦ hv (0, b)
      rw [inv_pow, inv_eq_one, ← h2] at this
      exact this
  · rintro ⟨h, h'⟩
    exact ⟨_, isPhasePotential_torus hL hζ hζ' h h'⟩

end Torus

end Digital

end LGT
