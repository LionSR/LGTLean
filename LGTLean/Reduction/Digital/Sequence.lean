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
* the classification of the source for a lattice whose vertices have a parity, changing along every
  link, and whose links have one of two directions, at most one link of each direction starting at a
  vertex (`LGT.Digital.LinkSplitting`): each link set consists of links starting at distinct
  vertices, none of which ends a link of the same set
  (`LGT.Digital.LinkSplitting.src_ne_dst_of_linkPart_eq`,
  `LGT.Digital.LinkSplitting.eq_of_linkPart_eq_of_src_eq`), the condition under which the
  gauge–matter step of a set is one parallel step
  (`LGT.GaugeSystem.conj_list_prod_gaugeMatterUnit`). With hopping along every link in both
  directions, the gauge–matter part of each set is realized exactly by that parallel step
  (`LGT.Digital.LinkSplitting.gaugeMatter_evolution`). The magnetic parts are realized exactly by
  `LGT.Digital.EvenOddSplitting.evenOdd_magnetic_evolution`, and the electric and mass parts are
  sums of commuting local terms. The open `L × L` lattice for every `L` and the `L × L` torus for
  even `L` are the instances of `LGTLean.Reduction.Digital.SquareSplittings`.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the eight
parts and the Trotter formula (lines 430–452), the four link sets (lines 660–665), the local
terms (lines 699–701) and `EqSeq` (lines 703–709).

## Main definitions

* `LGT.Digital.DigitalPart` — the eight parts of the Hamiltonian.
* `LGT.Digital.digitalOrder` — the order in which `EqSeq` applies them.
* `LGT.GaugeSystem.KogutSusskind.partHamiltonian` — the part of a Hamiltonian in a class.
* `LGT.GaugeSystem.KogutSusskind.linkHopping` — the Kogut–Susskind model with hopping along
  every link and back.
* `LGT.Digital.LinkSplitting` — a parity of the vertices and the two directions of the links.
* `LGT.Digital.LinkSplitting.linkPart`, `LGT.Digital.LinkSplitting.termPart`,
  `LGT.Digital.LinkSplitting.partLinks` — the classification of the source.

## Main results

* `LGT.Digital.step_digitalOrder` — `EqSeq`.
* `LGT.Digital.norm_lie_digitalOrder_sub_exp_le` — the Trotter error of `W(t/n)^n`.
* `LGT.GaugeSystem.KogutSusskind.sum_partHamiltonian` — the parts add up to the Hamiltonian.
* `LGT.Digital.LinkSplitting.src_ne_dst_of_linkPart_eq`,
  `LGT.Digital.LinkSplitting.eq_of_linkPart_eq_of_src_eq` — the link sets can be evolved in
  parallel.
* `LGT.Digital.LinkSplitting.partHamiltonian_termPart_linkHopping` — the gauge–matter part of a
  link set is the sum of the gauge–matter terms of its links.
* `LGT.Digital.LinkSplitting.gaugeMatter_evolution` — each gauge–matter part is realized exactly.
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

/-! ### The four link sets -/

namespace Digital

open DigitalPart

/-- **A splitting of the links into the four sets of the source** on a lattice: a parity of the
vertices that changes along every link, and a direction of every link, such that at most one link
of each direction starts at a vertex. Source: arXiv:1607.08121, lines 660–665. -/
structure LinkSplitting {V E : Type*} (Λ : Lattice V E) where
  /-- The parity of a vertex. -/
  parity : V → ZMod 2
  /-- Whether a link is vertical. -/
  vertical : E → Bool
  /-- The target of a link has the opposite parity to its source. -/
  parity_dst : ∀ e, parity (Λ.dst e) = parity (Λ.src e) + 1
  /-- At most one link of each direction starts at a vertex. -/
  eq_of_src_eq : ∀ {e e'}, vertical e = vertical e' → Λ.src e = Λ.src e' → e = e'

namespace LinkSplitting

variable {V E P : Type*} {Λ : Lattice V E} (Γ : LinkSplitting Λ)

theorem parity_eq_zero_or_eq_one (v : V) : Γ.parity v = 0 ∨ Γ.parity v = 1 := by
  generalize Γ.parity v = p
  revert p
  decide

/-- The target of a link and its source have different parities. -/
theorem parity_dst_ne (e : E) : Γ.parity (Λ.dst e) ≠ Γ.parity (Λ.src e) := by
  rw [Γ.parity_dst]
  generalize Γ.parity (Λ.src e) = p
  revert p
  decide

/-- **The link set of a link**: `eh`, `ev`, `oh` or `ov`, after the parity of the vertex the link
starts at and its direction. Source: arXiv:1607.08121, lines 660–665. -/
def linkPart (e : E) : DigitalPart :=
  if Γ.parity (Λ.src e) = 0 then (if Γ.vertical e then evenVertical else evenHorizontal)
  else (if Γ.vertical e then oddVertical else oddHorizontal)

/-- **The classification of the terms of the Hamiltonian**: electric and mass terms, the magnetic
terms by the parity `π` of the plaquette, and the hopping terms by the set of their link. A
magnetic term is indexed by its plaquette `i` and an orientation `b`, so that the Hermitian
plaquette term `λ (Tr U_□ + Tr U_□†)` of the source is the sum of the terms of the two
orientations. Source: arXiv:1607.08121, lines 435–447 and 662–664. -/
def termPart (π : P → ZMod 2) : E ⊕ V ⊕ (P × Bool) ⊕ (E × Bool) → DigitalPart
  | .inl _ => electric
  | .inr (.inl _) => mass
  | .inr (.inr (.inl p)) => if π p.1 = 0 then magneticEven else magneticOdd
  | .inr (.inr (.inr h)) => Γ.linkPart h.1

theorem termPart_inr_inr_inr (π : P → ZMod 2) (h : E × Bool) :
    Γ.termPart π (.inr (.inr (.inr h))) = Γ.linkPart h.1 :=
  rfl

/-- Two links lie in the same set exactly when they start at vertices of the same parity and have
the same direction. -/
theorem linkPart_eq_linkPart_iff (e e' : E) :
    Γ.linkPart e = Γ.linkPart e' ↔
      Γ.parity (Λ.src e) = Γ.parity (Λ.src e') ∧ Γ.vertical e = Γ.vertical e' := by
  unfold linkPart
  generalize Γ.parity (Λ.src e) = p
  generalize Γ.parity (Λ.src e') = p'
  generalize Γ.vertical e = b
  generalize Γ.vertical e' = b'
  revert p p' b b'
  decide

/-- **No link of a set ends where a link of the same set starts**, so that the interaction of a
link with the matter at its source does not touch the other end of any link of the set.
Source: arXiv:1607.08121, lines 660–665. -/
theorem src_ne_dst_of_linkPart_eq {e e' : E} (h : Γ.linkPart e = Γ.linkPart e') :
    Λ.src e ≠ Λ.dst e' := fun hs ↦
  Γ.parity_dst_ne e' (hs ▸ ((Γ.linkPart_eq_linkPart_iff e e').mp h).1)

/-- **The links of a set start at distinct vertices.** Source: arXiv:1607.08121,
lines 660–665. -/
theorem eq_of_linkPart_eq_of_src_eq {e e' : E} (h : Γ.linkPart e = Γ.linkPart e')
    (hs : Λ.src e = Λ.src e') : e = e' :=
  Γ.eq_of_src_eq ((Γ.linkPart_eq_linkPart_iff e e').mp h).2 hs

/-- The links of an even set start at even vertices. -/
theorem parity_eq_zero_of_linkPart {k : DigitalPart} (hk : k ∈ [evenHorizontal, evenVertical])
    {e : E} (he : Γ.linkPart e = k) : Γ.parity (Λ.src e) = 0 := by
  unfold linkPart at he
  by_contra h
  rw [ite_eq_right h] at he
  subst he
  revert hk
  split_ifs <;> simp

/-- The links of an odd set start at odd vertices. -/
theorem parity_eq_one_of_linkPart {k : DigitalPart} (hk : k ∈ [oddHorizontal, oddVertical])
    {e : E} (he : Γ.linkPart e = k) : Γ.parity (Λ.src e) = 1 := by
  refine (Γ.parity_eq_zero_or_eq_one _).resolve_left fun h ↦ ?_
  unfold linkPart at he
  rw [ite_eq_left h] at he
  subst he
  revert hk
  split_ifs <;> simp

theorem linkPart_ne_magnetic (e : E) {k : DigitalPart} (hk : k = magneticEven ∨ k = magneticOdd) :
    Γ.linkPart e ≠ k := by
  unfold linkPart
  rcases hk with rfl | rfl <;> split_ifs <;> simp

variable [Fintype E]

/-- The links of a set. -/
def partLinks (k : DigitalPart) : List E :=
  (Finset.univ.filter (Γ.linkPart · = k)).toList

theorem mem_partLinks {k : DigitalPart} {e : E} : e ∈ Γ.partLinks k ↔ Γ.linkPart e = k := by
  simp [partLinks]

theorem nodup_map_src_partLinks (k : DigitalPart) : ((Γ.partLinks k).map Λ.src).Nodup :=
  (Finset.nodup_toList _).map_on fun _ he _ he' hs ↦
    Γ.eq_of_linkPart_eq_of_src_eq ((Γ.mem_partLinks.mp he).trans (Γ.mem_partLinks.mp he').symm) hs

theorem src_ne_dst_of_mem_partLinks {k : DigitalPart} :
    ∀ e ∈ Γ.partLinks k, ∀ e' ∈ Γ.partLinks k, Λ.src e ≠ Λ.dst e' :=
  fun _ he _ he' ↦ Γ.src_ne_dst_of_linkPart_eq
    ((Γ.mem_partLinks.mp he).trans (Γ.mem_partLinks.mp he').symm)

/-! ### The gauge–matter parts -/

section Hamiltonian

open GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  [LinearOrder V] [Fintype V] [Fintype P] (τ : ∀ v, AM v) (electric : ∀ e, AL e)
  (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
  (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (π : P → ZMod 2)
  (plaquette : P × Bool → Σ x : V, Λ.Path x x) (β : P × Bool → 𝕜) (t t' : E → 𝕜)

/-- **The gauge–matter part of a link set** is the sum of the gauge–matter terms of its links.
Source: arXiv:1607.08121, lines 660–665. -/
theorem partHamiltonian_termPart_linkHopping {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    KogutSusskind.partHamiltonian τ
        (KogutSusskind.linkHopping S electric electric_mem mass mass_mem plaquette β t t')
        (Γ.termPart π) k =
      ((Γ.partLinks k).map fun e ↦ S.gaugeMatterTerm τ (t e) (t' e) e).sum := by
  have hmag : ∀ i, Γ.termPart π (.inr (.inr (.inl i))) ≠ k := fun i ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [termPart]
    split_ifs <;> rcases hk with rfl | rfl | rfl | rfl <;> simp
  have hel : ∀ e, Γ.termPart π (.inl e) ≠ k := fun e ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [termPart]
  have hma : ∀ v, Γ.termPart π (.inr (.inl v)) ≠ k := fun v ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [termPart]
  rw [KogutSusskind.partHamiltonian, Finset.sum_filter, partLinks, Finset.sum_map_toList,
    Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hmag, hel, hma, ite_false, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool, termPart_inr_inr_inr, termPart_inr_inr_inr]
  by_cases h : Γ.linkPart e = k
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, add_comm]
    exact KogutSusskind.fermionicTerm_linkHopping_add τ electric electric_mem mass mass_mem
      plaquette β t t' e
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

end Hamiltonian

/-- **The gauge–matter part of a link set is realized exactly** on every lattice with a splitting
of the links, with hopping along every link and back:
`𝒰^k_W e^{c Σ_e H_t(e)} 𝒰^{k†}_W = e^{c H_k}` for each of the four link sets `k = eh, ev, oh, ov`,
where `𝒰^k_W` is the product of the gauge–matter interactions of the links of `k` and `H_k` the
gauge–matter part of the Hamiltonian. Source: arXiv:1607.08121, lines 660–686. -/
theorem gaugeMatter_evolution [Fintype V] [LinearOrder V] [Fintype P] {G : Type*} [Group G]
    [Fintype G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {AL : E → Type*}
    {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
    [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]
    [CompleteSpace 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)
    (hτ : ∀ v, τ v ∈ (S.matter v).invariants) {Q : ∀ e, G → AL e}
    (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) (electric : ∀ e, AL e)
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (π : P → ZMod 2)
    (plaquette : P × Bool → Σ x : V, Λ.Path x x) (β : P × Bool → ℂ) (t t' : E → ℂ) (c : ℂ)
    {k : DigitalPart} (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    (S.parallelGaugeMatterUnit hQ (Γ.partLinks k) : 𝒜) *
        exp (c • ((Γ.partLinks k).map fun e ↦ S.hoppingTerm τ (t e) (t' e) e).sum) *
        ↑(S.parallelGaugeMatterUnit hQ (Γ.partLinks k))⁻¹ =
      exp (c • GaugeSystem.KogutSusskind.partHamiltonian τ
        (GaugeSystem.KogutSusskind.linkHopping S electric electric_mem mass mass_mem plaquette β
          t t') (Γ.termPart π) k) := by
  rw [Γ.partHamiltonian_termPart_linkHopping S τ electric electric_mem mass mass_mem π plaquette
    β t t' hk]
  exact S.parallelGaugeMatter_evolution τ hτ
    (fun e ↦ S.isGaugeMatterUnit_gaugeMatterUnit (hQ e) _) t t' c _
    (Γ.nodup_map_src_partLinks k) Γ.src_ne_dst_of_mem_partLinks

end LinkSplitting

end Digital

end LGT
