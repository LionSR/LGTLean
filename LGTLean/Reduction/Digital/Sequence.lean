/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Reduction.Digital.GaugeMatter
import LGTLean.Reduction.Digital.Magnetic
import QICLean.Analysis.Exponential.ProductFormula

/-!
# The complete digital time step

The source splits the Hamiltonian `H = H_E + H_B + H_M + H_GM` into eight parts, each of which
is realized exactly by a digital step: the electric and mass terms `H_E`, `H_M` (local), the
magnetic terms of the even and odd plaquettes `H_{Be}`, `H_{Bo}`, and the gauge–matter terms
of the links of four sets, named after the parity of the vertex a link starts at and its
direction: even horizontal (`eh`), even vertical (`ev`), odd horizontal (`oh`) and odd vertical
(`ov`). The time step is the product
`W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}` (`EqSeq`), with `W_k = e^{-i H_k τ}`;
by the Trotter formula `W(t/n)^n → e^{-iHt}`.

Here:

* the eight parts are `LGT.Digital.DigitalPart`, and `W(τ)` is the first-order step
  `ProductFormula.step A digitalOrder (-iτ)` of QICLean, whose factors are those of `EqSeq` in
  the order of the source (`LGT.Digital.step_digitalOrder`); the sum of the parts is the
  Hamiltonian, and the Lie product formula bounds `‖W(t/n)^n - e^{-iHt}‖` by a constant times
  `t²/n` (`LGT.Digital.norm_lie_digitalOrder_sub_exp_le`);
* for a Kogut–Susskind Hamiltonian with fermionic matter on any lattice, a classification of
  its terms into the eight parts gives the parts as sums of terms, which add up to the
  Hamiltonian (`LGT.GaugeSystem.KogutSusskind.sum_partHamiltonian`);
* on the `L × L` torus with `L` even, the classification of the source: each link set consists
  of links starting at distinct vertices, none of which ends a link of the same set
  (`LGT.Digital.src_ne_dst_of_linkPart_eq`, `LGT.Digital.eq_of_linkPart_eq_of_src_eq`), the
  condition under which the gauge–matter step of a set is one parallel step
  (`LGT.GaugeSystem.conj_parallelGaugeMatterUnit`). With hopping along every link in both
  directions, the gauge–matter part of each set is realized exactly by that parallel step
  (`LGT.Digital.torus_gaugeMatter_evolution`). The magnetic parts are realized exactly by
  `LGT.Digital.evenOdd_magnetic_evolution`, and the electric and mass parts are sums of
  commuting local terms.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the eight
parts and the Trotter formula (lines 430–452), the four link sets (lines 660–665), the local
terms (lines 699–701) and `EqSeq` (lines 703–709).

**Scope restriction (even torus):** as in `LGTLean.Reduction.Digital.Magnetic`, the parities of
the vertices are defined on the `L × L` torus with `L` even; the source takes the
vertices in `ℤ²` (lines 149–152) and counts the plaquettes and links of an open `L × L` lattice
(line 1490). Documented in `docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.DigitalPart` — the eight parts of the Hamiltonian.
* `LGT.Digital.digitalOrder` — the order in which `EqSeq` applies them.
* `LGT.GaugeSystem.KogutSusskind.partHamiltonian` — the part of a Hamiltonian in a class.
* `LGT.GaugeSystem.KogutSusskind.linkHopping` — the Kogut–Susskind model with hopping along
  every link and back.
* `LGT.Digital.linkPart`, `LGT.Digital.torusPart`, `LGT.Digital.partLinks` — the classification
  of the source on the torus.

## Main results

* `LGT.Digital.step_digitalOrder` — `EqSeq`.
* `LGT.Digital.norm_lie_digitalOrder_sub_exp_le` — the Trotter error of `W(t/n)^n`.
* `LGT.GaugeSystem.KogutSusskind.sum_partHamiltonian` — the parts add up to the Hamiltonian.
* `LGT.Digital.src_ne_dst_of_linkPart_eq`, `LGT.Digital.eq_of_linkPart_eq_of_src_eq` — the link
  sets can be evolved in parallel.
* `LGT.Digital.partHamiltonian_torusPart_linkHopping` — the gauge–matter part of a link set is
  the sum of the gauge–matter terms of its links.
* `LGT.Digital.torus_gaugeMatter_evolution` — each gauge–matter part is realized exactly.
-/

open Matrix NormedSpace ProductFormula

noncomputable section

namespace LGT

namespace Digital

/-- **The eight parts of the Hamiltonian** in the digital scheme: the magnetic terms of the odd
and the even plaquettes, the gauge–matter terms of the even horizontal, even vertical, odd
horizontal and odd vertical links, and the electric and mass terms. Source: arXiv:1607.08121,
lines 435–447. -/
inductive DigitalPart
  | magneticOdd
  | magneticEven
  | evenHorizontal
  | evenVertical
  | oddHorizontal
  | oddVertical
  | electric
  | mass
  deriving DecidableEq

open DigitalPart

/-- **The order of the parts in a time step**, the part applied first at the head:
`W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}`. Source: arXiv:1607.08121, `EqSeq`,
lines 703–709. -/
def digitalOrder : List DigitalPart :=
  [magneticOdd, magneticEven, evenHorizontal, evenVertical, oddHorizontal, oddVertical, electric,
    mass]

theorem nodup_digitalOrder : digitalOrder.Nodup := by
  decide

theorem mem_digitalOrder (k : DigitalPart) : k ∈ digitalOrder := by
  cases k <;> decide

instance : Fintype DigitalPart :=
  ⟨⟨digitalOrder, nodup_digitalOrder⟩, mem_digitalOrder⟩

theorem toFinset_digitalOrder : digitalOrder.toFinset = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun k ↦ List.mem_toFinset.mpr (mem_digitalOrder k)

section Step

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (A : DigitalPart → 𝔸)

/-- **The complete time step** (`EqSeq`): the first-order step over `digitalOrder` is
`W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_B` with `W_B = W_{Be} W_{Bo}` and `W_k = e^{z A_k}`;
`z = -iτ` gives the step of time `τ`. Source: arXiv:1607.08121, `EqSeq`, lines 703–709. -/
theorem step_digitalOrder (z : ℂ) :
    step A digitalOrder z =
      exp (z • A mass) * exp (z • A electric) * exp (z • A oddVertical) *
        exp (z • A oddHorizontal) * exp (z • A evenVertical) * exp (z • A evenHorizontal) *
        (exp (z • A magneticEven) * exp (z • A magneticOdd)) := by
  simp [step, digitalOrder, mul_assoc]

omit [NormedAlgebra ℂ 𝔸] in
/-- The parts add up to the Hamiltonian: `Σ_{k ∈ digitalOrder} A_k = Σ_k A_k`. -/
theorem gen_digitalOrder : gen A digitalOrder = ∑ k, A k := by
  rw [gen, ← toFinset_digitalOrder, List.sum_toFinset _ nodup_digitalOrder]

/-- **The Trotter error of the digital time step**: `W(z/n)^n` approximates `e^{z Σ_k A_k}` up to
`M^(8n+3)/(2n) |z|² Σ_{i<j} ‖[A_i, A_j]‖`, for a bound `M ≥ 1` on the exponentials of the partial
sums (`M = 1` for anti-Hermitian `z A_k` in a C*-algebra). Source: arXiv:1607.08121,
lines 449–452 and 703–709. -/
theorem norm_lie_digitalOrder_sub_exp_le [CompleteSpace 𝔸] {z : ℂ} {n : ℕ} (hn : 0 < n)
    {M : ℝ} (hM : ExpBound A digitalOrder (z / n) M) (hM1 : 1 ≤ M) :
    ‖lie A digitalOrder z n - exp (z • ∑ k, A k)‖ ≤
      M ^ (8 * n + 3) / (2 * n) * ‖z‖ ^ 2 * commSum A digitalOrder := by
  rw [← gen_digitalOrder]
  exact norm_lie_sub_exp_le A hn hM hM1

end Step

end Digital

/-! ### The parts of a Kogut–Susskind Hamiltonian -/

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)

variable {P : Type*}

/-- **The Kogut–Susskind model with hopping along every link**: given electric and mass
operators and plaquettes, the hopping terms are `t_e ψ†_x U_e ψ_y` along each link `e` from `x`
to `y` (index `(e, false)`) and `t'_e ψ†_y U_e† ψ_x` back (index `(e, true)`); for `t' = t̄` they
are the gauge–matter terms `H_GM(e)` of arXiv:1607.08121, lines 410–418. -/
def KogutSusskind.linkHopping (electric : ∀ e, AL e)
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (plaquette : P → Σ x : V, Λ.Path x x)
    (β : P → 𝕜) (t t' : E → 𝕜) : S.KogutSusskind P (E × Bool) where
  electric := electric
  electric_mem := electric_mem
  mass := mass
  mass_mem := mass_mem
  plaquette := plaquette
  plaquetteCoupling := β
  hop
    | (e, false) => ⟨Λ.src e, Λ.dst e, .forward e (.nil _)⟩
    | (e, true) => ⟨Λ.dst e, Λ.src e, .backward e (.nil _)⟩
  hopCoupling
    | (e, false) => t e
    | (e, true) => t' e

namespace KogutSusskind

variable {S} {H : Type*} (K : S.KogutSusskind P H) [Fintype E] [Fintype P] [Fintype H]

/-- **The part of the Hamiltonian in a class**: the sum of the terms that a classification
`cls` puts in the class `k`. -/
def partHamiltonian {κ : Type*} [DecidableEq κ] (cls : E ⊕ V ⊕ P ⊕ H → κ) (k : κ) : 𝒜 :=
  ∑ i with cls i = k, K.fermionicTerm τ i

/-- **The parts add up to the Hamiltonian.** Source: arXiv:1607.08121, lines 435–447. -/
theorem sum_partHamiltonian {κ : Type*} [Fintype κ] [DecidableEq κ] (cls : E ⊕ V ⊕ P ⊕ H → κ) :
    ∑ k, K.partHamiltonian τ cls k = K.fermionicHamiltonian τ :=
  Finset.sum_fiberwise _ cls _

omit [Fintype E] [Fintype P] [Fintype H] in
/-- The two hopping terms of a link are its gauge–matter term. -/
theorem fermionicTerm_linkHopping_add (electric : ∀ e, AL e)
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (plaquette : P → Σ x : V, Λ.Path x x)
    (β : P → 𝕜) (t t' : E → 𝕜) (e : E) :
    (linkHopping S electric electric_mem mass mass_mem plaquette β t t').fermionicTerm τ
        (.inr (.inr (.inr (e, false)))) +
      (linkHopping S electric electric_mem mass mass_mem plaquette β t t').fermionicTerm τ
        (.inr (.inr (.inr (e, true)))) =
      S.gaugeMatterTerm τ (t e) (t' e) e :=
  rfl

end KogutSusskind

end GaugeSystem

/-! ### The classification of the source on the torus -/

namespace Digital

open DigitalPart

variable {L : ℕ} (hL : 2 ∣ L)

/-- **The link set of a link of the torus**: `eh`, `ev`, `oh` or `ov`, after the parity of the
vertex the link starts at and its direction. Source: arXiv:1607.08121, lines 660–665. -/
def linkPart (e : (ZMod L × ZMod L) × Bool) : DigitalPart :=
  if plaquetteParity hL e.1 = 0 then (if e.2 then evenVertical else evenHorizontal)
  else (if e.2 then oddVertical else oddHorizontal)

/-- **The classification of the terms on the torus**: electric and mass terms, the magnetic
terms by the parity of the plaquette, and the hopping terms by the set of their link. A
magnetic term is indexed by its plaquette `v` and an orientation `b`, so that the Hermitian
plaquette term `λ (Tr U_□ + Tr U_□†)` of the source is the sum of the terms of the two
orientations. Source: arXiv:1607.08121, lines 435–447 and 662–664. -/
def torusPart :
    ((ZMod L × ZMod L) × Bool) ⊕ (ZMod L × ZMod L) ⊕ ((ZMod L × ZMod L) × Bool) ⊕
        (((ZMod L × ZMod L) × Bool) × Bool) → DigitalPart
  | .inl _ => electric
  | .inr (.inl _) => mass
  | .inr (.inr (.inl p)) => if plaquetteParity hL p.1 = 0 then magneticEven else magneticOdd
  | .inr (.inr (.inr h)) => linkPart hL h.1

theorem torusPart_inr_inr_inr (h : ((ZMod L × ZMod L) × Bool) × Bool) :
    torusPart hL (.inr (.inr (.inr h))) = linkPart hL h.1 :=
  rfl

/-- The links of a set. -/
def partLinks [NeZero L] (k : DigitalPart) : List ((ZMod L × ZMod L) × Bool) :=
  (Finset.univ.filter (linkPart hL · = k)).toList

theorem parity_eq_and_eq_of_linkPart_eq {e e' : (ZMod L × ZMod L) × Bool}
    (h : linkPart hL e = linkPart hL e') :
    plaquetteParity hL e.1 = plaquetteParity hL e'.1 ∧ e.2 = e'.2 := by
  unfold linkPart at h
  generalize plaquetteParity hL e.1 = p at h ⊢
  generalize plaquetteParity hL e'.1 = p' at h ⊢
  generalize e.2 = b at h ⊢
  generalize e'.2 = b' at h ⊢
  revert p p' b b'
  decide

/-- The target of a link has the opposite parity to its source. -/
theorem plaquetteParity_dst (e : (ZMod L × ZMod L) × Bool) :
    plaquetteParity hL ((squareTorus L).dst e) = plaquetteParity hL e.1 + 1 := by
  rcases e with ⟨⟨a, b⟩, _ | _⟩ <;>
  · simp only [plaquetteParity, map_add, map_one]
    ring

/-- The target of a link and its source have different parities. -/
theorem plaquetteParity_dst_ne (e : (ZMod L × ZMod L) × Bool) :
    plaquetteParity hL ((squareTorus L).dst e) ≠ plaquetteParity hL e.1 := by
  rw [plaquetteParity_dst]
  generalize plaquetteParity hL e.1 = p
  revert p
  decide

/-- **No link of a set ends where a link of the same set starts**, so that the interaction of a
link with the matter at its source does not touch the other end of any link of the set.
Source: arXiv:1607.08121, lines 660–665. -/
theorem src_ne_dst_of_linkPart_eq {e e' : (ZMod L × ZMod L) × Bool}
    (h : linkPart hL e = linkPart hL e') : (squareTorus L).src e ≠ (squareTorus L).dst e' := by
  intro hs
  have hp := (parity_eq_and_eq_of_linkPart_eq hL h).1
  have hd := plaquetteParity_dst hL e'
  rw [← hs, hp] at hd
  generalize plaquetteParity hL e'.1 = x at hd
  revert x
  decide

/-- **The links of a set start at distinct vertices.** Source: arXiv:1607.08121,
lines 660–665. -/
theorem eq_of_linkPart_eq_of_src_eq {e e' : (ZMod L × ZMod L) × Bool}
    (h : linkPart hL e = linkPart hL e') (hs : (squareTorus L).src e = (squareTorus L).src e') :
    e = e' :=
  Prod.ext hs (parity_eq_and_eq_of_linkPart_eq hL h).2

variable [NeZero L]

theorem mem_partLinks {k : DigitalPart} {e : (ZMod L × ZMod L) × Bool} :
    e ∈ partLinks hL k ↔ linkPart hL e = k := by
  simp [partLinks]

theorem nodup_map_src_partLinks (k : DigitalPart) :
    ((partLinks hL k).map (squareTorus L).src).Nodup :=
  (Finset.nodup_toList _).map_on fun _ he _ he' hs ↦
    eq_of_linkPart_eq_of_src_eq hL (((mem_partLinks hL).mp he).trans
      ((mem_partLinks hL).mp he').symm) hs

theorem src_ne_dst_of_mem_partLinks {k : DigitalPart} :
    ∀ e ∈ partLinks hL k, ∀ e' ∈ partLinks hL k, (squareTorus L).src e ≠ (squareTorus L).dst e' :=
  fun _ he _ he' ↦ src_ne_dst_of_linkPart_eq hL
    (((mem_partLinks hL).mp he).trans ((mem_partLinks hL).mp he').symm)

/-! ### The gauge–matter parts on the torus -/

section TorusHamiltonian

open GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {AL : (ZMod L × ZMod L) × Bool → Type*} {AM : ZMod L × ZMod L → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem (squareTorus L) D AL AM 𝒜)
  [LinearOrder (ZMod L × ZMod L)] (τ : ∀ v, AM v) (electric : ∀ e, AL e)
  (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
  (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants)
  (plaquette : (ZMod L × ZMod L) × Bool → Σ x : ZMod L × ZMod L, (squareTorus L).Path x x)
  (β : (ZMod L × ZMod L) × Bool → 𝕜) (t t' : (ZMod L × ZMod L) × Bool → 𝕜)

/-- **The gauge–matter part of a link set** is the sum of the gauge–matter terms of its links.
Source: arXiv:1607.08121, lines 660–665. -/
theorem partHamiltonian_torusPart_linkHopping {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    KogutSusskind.partHamiltonian τ
        (KogutSusskind.linkHopping S electric electric_mem mass mass_mem plaquette β t t')
        (torusPart hL) k =
      ((partLinks hL k).map fun e ↦ S.gaugeMatterTerm τ (t e) (t' e) e).sum := by
  have hmag : ∀ v, torusPart hL (.inr (.inr (.inl v))) ≠ k := fun v ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [torusPart]
    split_ifs <;> rcases hk with rfl | rfl | rfl | rfl <;> simp
  have hel : ∀ e, torusPart hL (.inl e) ≠ k := fun e ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [torusPart]
  have hma : ∀ v, torusPart hL (.inr (.inl v)) ≠ k := fun v ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [torusPart]
  rw [KogutSusskind.partHamiltonian, Finset.sum_filter, partLinks, Finset.sum_map_toList,
    Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hmag, hel, hma, ite_false, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool, torusPart_inr_inr_inr, torusPart_inr_inr_inr]
  by_cases h : linkPart hL e = k
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, add_comm]
    exact KogutSusskind.fermionicTerm_linkHopping_add τ electric electric_mem mass mass_mem
      plaquette β t t' e
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

end TorusHamiltonian

/-- **The gauge–matter part of a link set is realized exactly**: on the torus, with hopping
along every link and back, `𝒰^k_W e^{c Σ_e H_t(e)} 𝒰^{k†}_W = e^{c H_k}` for each of the four link
sets `k = eh, ev, oh, ov`, where `𝒰^k_W` is the product of the gauge–matter interactions of the
links of `k` and `H_k` the gauge–matter part of the Hamiltonian. Source: arXiv:1607.08121,
lines 660–686. -/
theorem torus_gaugeMatter_evolution {G : Type*} [Group G] [Fintype G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {AL : (ZMod L × ZMod L) × Bool → Type*}
    {AM : ZMod L × ZMod L → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
    [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]
    [CompleteSpace 𝒜] (S : GaugeSystem (squareTorus L) D AL AM 𝒜) [LinearOrder (ZMod L × ZMod L)]
    (τ : ∀ v, AM v) (hτ : ∀ v, τ v ∈ (S.matter v).invariants) {Q : ∀ e, G → AL e}
    (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) (electric : ∀ e, AL e)
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants)
    (plaquette : (ZMod L × ZMod L) × Bool → Σ x : ZMod L × ZMod L, (squareTorus L).Path x x)
    (β : (ZMod L × ZMod L) × Bool → ℂ) (t t' : (ZMod L × ZMod L) × Bool → ℂ) (c : ℂ)
    {k : DigitalPart} (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    (S.parallelGaugeMatterUnit hQ (partLinks hL k) : 𝒜) *
        exp (c • ((partLinks hL k).map fun e ↦ S.hoppingTerm τ (t e) (t' e) e).sum) *
        ↑(S.parallelGaugeMatterUnit hQ (partLinks hL k))⁻¹ =
      exp (c • GaugeSystem.KogutSusskind.partHamiltonian τ
        (GaugeSystem.KogutSusskind.linkHopping S electric electric_mem mass mass_mem plaquette β
          t t') (torusPart hL) k) := by
  rw [partHamiltonian_torusPart_linkHopping hL S τ electric electric_mem mass mass_mem plaquette
    β t t' hk]
  exact S.parallelGaugeMatter_evolution τ hτ hQ t t' c _ (nodup_map_src_partLinks hL k)
    (src_ne_dst_of_mem_partLinks hL)

end Digital

end LGT
