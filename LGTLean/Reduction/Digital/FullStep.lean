/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.Sequence

/-!
# The complete digital time step on a lattice

The time step `W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}` of `EqSeq` is the
first-order product of the exponentials of the eight parts of the Hamiltonian
(`LGT.Digital.step_digitalOrder`). Here every factor is produced exactly by its digital circuit,
for one model: a finite gauge group `G`, a lattice with an even–odd splitting of its links and its
plaquettes (`LGT.Digital.LinkSplitting`, `LGT.Digital.EvenOddSplitting`; the open `L × L` lattice
for every `L` and the torus for even `L`), hopping along every link and back, and the observables
realized as matrices on `Cfg × M`, where `Cfg` is the set of configurations of group elements on the
links and `M` the configurations of the matter. The links are in the group-element basis: the
projection onto `g` of the link `e` is the diagonal matrix of the configurations with `g` on `e`
(`LGT.Digital.IsLinkDiagonal`).

* **Wilson loops are diagonal**: in the group-element basis a Wilson line is the diagonal matrix
  of the representation matrices of the holonomy (`LGT.Digital.wilsonLine_eq_diagonal`), so the
  magnetic parts are diagonal (`LGT.Digital.partHamiltonian_magneticEven`,
  `LGT.Digital.partHamiltonian_magneticOdd`).
* **The magnetic steps**: one control `G` in each even plaquette; the parallel plaquette
  sequence translates every control by the holonomy of its plaquette, the controls evolve by
  `e^{-i τ Σ_j H̃_B(h_j)}` with `H̃_B(h) = β_+ Tr D(h) + β_- Tr D(h⁻¹)`
  (`LGT.Digital.plaquetteControl`), and the sequence is undone. On the controls in `|e⟩` this is
  `W_{Be}`, and with the controls moved to the odd plaquettes, `W_{Bo}`
  (`LGT.Digital.placedMagneticStep_mul_attachKet`).
* **The gauge–matter steps**: `𝒰^k_W e^{-i τ Σ_e H_t(e)} 𝒰^{k†}_W` on the system for each link set
  `k` (`LGT.Digital.LinkSplitting.gaugeMatter_evolution`); the controls are idle.
* **The electric and mass steps**: `e^{-i τ H_E}` and `e^{-i τ H_M}`, sums of commuting local
  terms, on the system.

The product of the eight circuits acts on `|ψ⟩ ⊗ |e, …, e⟩` as `W(τ)` on the system and returns
the controls to `|e, …, e⟩` (`LGT.Digital.digitalStep_mul_attachKet`), so `n` steps of time
`t/n` act as the Lie product `W(t/n)^n` (`LGT.Digital.digitalStep_pow_mul_attachKet`), which
approximates `e^{-iHt}` with the error bound of `LGT.Digital.norm_lie_digitalOrder_sub_exp_le`
(`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le`).

The magnetic terms are indexed by a plaquette and an orientation
(`LGT.Digital.LinkSplitting.termPart`). When the plaquette data list both orientations, the closed
path of `(x, true)` having the inverse holonomy of that of `(x, false)`
(`LGT.Digital.HasReversedPlaquettes`), the two terms of the plaquette `x` are `β_{x,+} Tr U_□(x) +
β_{x,-} Tr U_□(x)†`, the Hermitian form `λ (Tr U_□ + Tr U_□†)` of the source for `β_{x,±} = λ`, and
one control realizes both. The gauge system and the couplings are arbitrary here: the hypotheses are
the properties `LGT.Digital.HasDigitalStep`. The models of
`LGTLean.Models.FiniteGroupFermion.Digital` and `LGTLean.Models.FiniteGroupFermion.Colour`, the
gauge systems of the source on the configuration matrices, have them.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the
Hamiltonian and its parts (lines 381–452), the parallel magnetic sequence (lines 554–611), the
gauge–matter steps (lines 613–686), the local terms (lines 699–701) and `EqSeq` (lines 703–709).

**Scope restriction (finite groups):** as in `LGTLean.Reduction.Digital.Magnetic`. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.IsLinkDiagonal` — the links are in the group-element basis of the matrices.
* `LGT.Digital.plaquetteStep` — the parallel magnetic step with general control Hamiltonians.
* `LGT.Digital.placedMagneticStep` — that of the controls placed in plaquettes.
* `LGT.Digital.plaquetteControl` — the control Hamiltonian of a plaquette in both orientations.
* `LGT.Digital.HasReversedPlaquettes` — the plaquette data list both orientations.
* `LGT.Digital.digitalStep` — the product of the eight digital circuits.
* `LGT.Digital.HasDigitalStep` — the hypotheses under which it simulates a Hamiltonian.

## Main results

* `LGT.Digital.wilsonLine_eq_diagonal`, `LGT.Digital.wilsonLoop_eq_diagonal`.
* `LGT.Digital.partHamiltonian_magneticEven`, `LGT.Digital.partHamiltonian_magneticOdd`.
* `LGT.Digital.plaquetteStep_mul_attachKet` — a parallel magnetic step is exact.
* `LGT.Digital.digitalStep_mul_attachKet` — the eight circuits realize `W(τ)` exactly.
* `LGT.Digital.digitalStep_pow_mul_attachKet` — `n` steps realize `W(t/n)^n` exactly.
* `LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le` — the Trotter error of the realized
  evolution.
* `LGT.Digital.tendsto_digitalStep_pow_mul_attachKet` — **the digital simulation converges to
  `e^{-iHt}`**.
-/

open Matrix NormedSpace ProductFormula Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Digital

open GaugeSystem

/-! ### Wilson lines in the group-element basis -/

section WilsonLine

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M]

/-- **The links are in the group-element basis**: the observables are the matrices on the
configurations `(E → G) × M` of the links and the matter, and the projection of the link `e`
onto `g` is the diagonal matrix of the configurations with `g` on `e`. -/
def IsLinkDiagonal (S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ))
    (Q : ∀ e, G → AL e) : Prop :=
  ∀ e g, S.linkEmb e (Q e g) = diagonal fun q ↦ if q.1 e = g then 1 else 0

variable {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {Q : ∀ e, G → AL e} (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
  (hdiag : IsLinkDiagonal S Q)

omit [Group G] [DecidableEq E] [Fintype M] in
theorem sum_smul_diagonal_ite (f : G → ℂ) (e : E) :
    ∑ g, f g • (diagonal fun q : (E → G) × M ↦ if q.1 e = g then (1 : ℂ) else 0) =
      diagonal fun q ↦ f (q.1 e) := by
  ext q q'
  by_cases h : q = q'
  · subst h
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, h]

include hQ hdiag in
/-- In the group-element basis the link variable is diagonal: `U_e(a, b)` is the matrix entry
`D(g_e)_{ab}` of the group element on `e`. -/
theorem U_apply_eq_diagonal (e : E) (a b : n) :
    S.U e a b = diagonal fun q ↦ D (q.1 e) a b := by
  rw [GaugeSystem.U, AlgHom.mapMatrix_apply, Matrix.map_apply, (hQ e).U_eq, map_sum]
  simp only [map_smul, hdiag e]
  exact sum_smul_diagonal_ite (fun g ↦ D g a b) e

include hQ hdiag in
theorem Urev_apply_eq_diagonal (e : E) (a b : n) :
    S.Urev e a b = diagonal fun q ↦ D (q.1 e)⁻¹ a b := by
  rw [GaugeSystem.Urev, AlgHom.mapMatrix_apply, Matrix.map_apply, (hQ e).Urev_eq, map_sum]
  simp only [map_smul, hdiag e]
  exact sum_smul_diagonal_ite (fun g ↦ D g⁻¹ a b) e

omit [Group G] [DecidableEq n] in
theorem sum_diagonal_mul_diagonal (F F' : (E → G) × M → Matrix n n ℂ) (a b : n) :
    ∑ c, (diagonal fun q ↦ F q a c) * (diagonal fun q ↦ F' q c b) =
      diagonal fun q ↦ (F q * F' q) a b := by
  ext q q'
  by_cases h : q = q'
  · subst h
    simp [Matrix.sum_apply, Matrix.mul_apply]
  · simp [Matrix.sum_apply, h]

include hQ hdiag in
/-- **A Wilson line in the group-element basis** is the diagonal matrix of the representation
matrices of the holonomy of the path. -/
theorem wilsonLine_eq_diagonal :
    ∀ {x y : V} (p : Λ.Path x y) (a b : n),
      S.wilsonLine p a b = diagonal fun q ↦ D (p.holonomy q.1) a b
  | _, _, .nil _, a, b => by
    by_cases h : a = b
    · subst h
      simp [Lattice.Path.holonomy, diagonal_one]
    · simp [h, Lattice.Path.holonomy]
  | _, _, .forward e p, a, b => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    simp only [U_apply_eq_diagonal hQ hdiag, wilsonLine_eq_diagonal p]
    rw [sum_diagonal_mul_diagonal (fun q ↦ D (q.1 e)) (fun q ↦ D (p.holonomy q.1))]
    simp [Lattice.Path.holonomy]
  | _, _, .backward e p, a, b => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    simp only [Urev_apply_eq_diagonal hQ hdiag, wilsonLine_eq_diagonal p]
    rw [sum_diagonal_mul_diagonal (fun q ↦ D (q.1 e)⁻¹) (fun q ↦ D (p.holonomy q.1))]
    simp [Lattice.Path.holonomy]

include hQ hdiag in
/-- **A Wilson loop in the group-element basis** is the diagonal matrix of the characters of the
holonomy: `Tr U_□ = Σ_g Tr D(hol_□ g) |g⟩⟨g|`. -/
theorem wilsonLoop_eq_diagonal {x : V} (p : Λ.Path x x) :
    S.wilsonLoop p = diagonal fun q ↦ (D (p.holonomy q.1)).trace := by
  rw [wilsonLoop, Matrix.trace]
  simp only [diag_apply, wilsonLine_eq_diagonal hQ hdiag p]
  rw [← diagonal_finsetSum]
  rfl

end WilsonLine

/-! ### The parallel magnetic step with general couplings -/

section PlaquetteStep

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {X C : Type*} [Fintype X]
  [DecidableEq X] [Fintype C] [DecidableEq C]

/-- **The parallel magnetic step**: every control `j` is translated by the holonomy `hol j` of its
plaquette, the controls evolve by `e^{s Σ_j f_j(h_j)}`, and the translation is undone. For the
plaquette term of the source, `f_j(h) = λ (Tr D(h) + Tr D(h)†)` is the control Hamiltonian
`H̃_B` of lines 540–542. Source: arXiv:1607.08121, lines 536–604. -/
def plaquetteStep (hol : C → X → G) (f : C → G → ℂ) (s : ℂ) :
    Matrix (X × (C → G)) (X × (C → G)) ℂ :=
  (ctrlMul ℂ fun x j ↦ hol j x)ᴴ *
    ((1 : Matrix X X ℂ) ⊗ₖ exp (s • diagonal fun h : C → G ↦ ∑ j, f j (h j))) *
    ctrlMul ℂ fun x j ↦ hol j x

/-- **The parallel magnetic step is exact**: on the controls in `|e⟩` it acts on the system as
`e^{s Σ_j f_j(hol_j)}` and returns the controls to `|e⟩`. Source: arXiv:1607.08121,
`WBedef`, lines 597–609. -/
theorem plaquetteStep_mul_attachKet (hol : C → X → G) (f : C → G → ℂ) (s : ℂ) :
    plaquetteStep hol f s * attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) *
        exp (s • diagonal fun x ↦ ∑ j, f j (hol j x)) :=
  ctrlMul_digital_evolution (fun x j ↦ hol j x) (fun h ↦ ∑ j, f j (h j)) s

end PlaquetteStep

/-! ### The parts of the Hamiltonian on a lattice -/

section Lattice

open DigitalPart

/-- The configurations of the links of a lattice and of the matter. -/
abbrev SystemConfig (E G M : Type*) : Type _ :=
  (E → G) × M

variable {V E P : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} (Γ : LinkSplitting Λ) (Ω : EvenOddSplitting P) {G : Type*} [Group G]
  [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M]
  {S : GaugeSystem Λ D AL AM (Matrix (SystemConfig E G M) (SystemConfig E G M) ℂ)}
  (sgn : ∀ v, AM v) (K : S.KogutSusskind (P × Bool) (E × Bool))

/-- **A magnetic part of the Hamiltonian** is the sum of the magnetic terms of the plaquettes of its
parity, in both orientations. Source: arXiv:1607.08121, lines 435–447. -/
theorem partHamiltonian_termPart_magnetic {k : DigitalPart}
    (hk : k = magneticEven ∨ k = magneticOdd) :
    K.partHamiltonian sgn (Γ.termPart Ω.parity) k =
      ∑ p with (if Ω.parity p.1 = 0 then magneticEven else magneticOdd) = k,
        K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2 := by
  have hel : ∀ e, Γ.termPart Ω.parity (.inl e) ≠ k := fun e ↦ by
    rcases hk with rfl | rfl <;> simp [LinkSplitting.termPart]
  have hma : ∀ v, Γ.termPart Ω.parity (.inr (.inl v)) ≠ k := fun v ↦ by
    rcases hk with rfl | rfl <;> simp [LinkSplitting.termPart]
  have hho : ∀ h, Γ.termPart Ω.parity (.inr (.inr (.inr h))) ≠ k := fun h ↦
    Γ.linkPart_ne_magnetic h.1 hk
  rw [KogutSusskind.partHamiltonian, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hel, hma, hho, ite_false, Finset.sum_const_zero, zero_add, add_zero]
  rfl

/-- **The magnetic part of the even plaquettes**,
`H_{Be} = Σ_{x even} (β_{x,+} Tr U_□(x) + β_{x,-} Tr U_□̄(x))`, the plaquettes in both
orientations. Source: arXiv:1607.08121, lines 437–442. -/
theorem partHamiltonian_magneticEven :
    K.partHamiltonian sgn (Γ.termPart Ω.parity) magneticEven =
      ∑ i : Ω.Even, ∑ b : Bool,
        K.plaquetteCoupling (i.val, b) • S.wilsonLoop (K.plaquette (i.val, b)).2 := by
  rw [partHamiltonian_termPart_magnetic Γ Ω sgn K (Or.inl rfl), Finset.sum_filter,
    Fintype.sum_prod_type]
  calc _ = ∑ v, if Ω.parity v = 0 then
        ∑ b : Bool, K.plaquetteCoupling (v, b) • S.wilsonLoop (K.plaquette (v, b)).2 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by by_cases h : Ω.parity v = 0 <;> simp [h]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun v ↦ Ω.parity v = 0) (by simp)]

/-- **The magnetic part of the odd plaquettes**, `H_{Bo}`, in both orientations. Source:
arXiv:1607.08121, lines 437–442 and 611. -/
theorem partHamiltonian_magneticOdd :
    K.partHamiltonian sgn (Γ.termPart Ω.parity) magneticOdd =
      ∑ i : {i // ¬Ω.parity i = 0}, ∑ b : Bool,
        K.plaquetteCoupling (i.val, b) • S.wilsonLoop (K.plaquette (i.val, b)).2 := by
  rw [partHamiltonian_termPart_magnetic Γ Ω sgn K (Or.inr rfl), Finset.sum_filter,
    Fintype.sum_prod_type]
  calc _ = ∑ v, if ¬Ω.parity v = 0 then
        ∑ b : Bool, K.plaquetteCoupling (v, b) • S.wilsonLoop (K.plaquette (v, b)).2 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by by_cases h : Ω.parity v = 0 <;> simp [h]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun v ↦ ¬Ω.parity v = 0) (by simp)]

variable (D) in
/-- **The control Hamiltonian of a plaquette** `v`, as a function of the group element `h` of the
control: `β_{v,+} Tr D(h) + β_{v,-} Tr D(h⁻¹)`, with `β_{v,+}`, `β_{v,-}` the couplings of the
plaquette in its two orientations. For `β_{v,±} = λ_B` and a unitary `D` it is
`H̃_B = λ_B Tr(Ũ + Ũ†)`. Source: arXiv:1607.08121, lines 540–542. -/
def plaquetteControl (v : P) (h : G) : ℂ :=
  K.plaquetteCoupling (v, false) * (D h).trace + K.plaquetteCoupling (v, true) * (D h⁻¹).trace

/-- **The plaquettes are listed in both orientations**: the closed path of `(v, true)` has the
inverse holonomy of that of `(v, false)`, as for the plaquette followed backwards
(`LGT.Lattice.Path.holonomy_reverse`). Then the two magnetic terms of `v` are
`β_{v,+} Tr U_□ + β_{v,-} Tr U_□†`. Source: arXiv:1607.08121, lines 389–398. -/
def HasReversedPlaquettes : Prop :=
  ∀ v (g : E → G),
    (K.plaquette (v, true)).2.holonomy g = ((K.plaquette (v, false)).2.holonomy g)⁻¹

variable {Q : ∀ e, G → AL e} (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
  (hdiag : IsLinkDiagonal S Q) (hrev : HasReversedPlaquettes K)

omit [Fintype V] [LinearOrder V] [Fintype P] in
include hQ hdiag hrev in
/-- In the group-element basis the two magnetic terms of a plaquette are diagonal: on the
configuration `q` they are the control Hamiltonian of the plaquette at its holonomy. -/
theorem sum_plaquetteCoupling_smul_wilsonLoop_eq_diagonal (i : P) :
    ∑ b : Bool, K.plaquetteCoupling (i, b) • S.wilsonLoop (K.plaquette (i, b)).2 =
      diagonal fun q ↦ plaquetteControl D K i ((K.plaquette (i, false)).2.holonomy q.1) := by
  simp only [Fintype.sum_bool, wilsonLoop_eq_diagonal hQ hdiag, ← diagonal_smul, diagonal_add]
  congr 1
  funext q
  simp only [Pi.smul_apply, smul_eq_mul, plaquetteControl, hrev i q.1]
  ring

variable (D) in
/-- **The energy of the plaquettes in which controls are placed**, on a configuration of the links
and the matter: the sum over the placed controls of the control Hamiltonian of the plaquette at
its holonomy. -/
def placedEnergy {C : Type*} [Fintype C] (pos : C → Option P) (q : SystemConfig E G M) : ℂ :=
  ∑ j, (pos j).elim 0 fun i ↦ plaquetteControl D K i ((K.plaquette (i, false)).2.holonomy q.1)

omit [Fintype V] [LinearOrder V] [Fintype P] in
theorem diagonal_placedEnergy {C : Type*} [Fintype C] (pos : C → Option P) :
    diagonal (placedEnergy D K pos) = ∑ j, (pos j).elim 0 fun i ↦
      (diagonal fun q ↦ plaquetteControl D K i ((K.plaquette (i, false)).2.holonomy q.1) :
        Matrix (SystemConfig E G M) (SystemConfig E G M) ℂ) := by
  change diagonal (fun q ↦ ∑ j, _) = _
  rw [diagonal_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases pos j with
  | none => exact diagonal_zero
  | some i => rfl

include hQ hdiag hrev in
/-- In the group-element basis the even magnetic part is diagonal. -/
theorem partHamiltonian_magneticEven_eq_diagonal :
    K.partHamiltonian sgn (Γ.termPart Ω.parity) magneticEven =
      diagonal (placedEnergy D K Ω.evenPos) := by
  rw [partHamiltonian_magneticEven, diagonal_placedEnergy]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_plaquetteCoupling_smul_wilsonLoop_eq_diagonal K hQ hdiag hrev i.val

include hQ hdiag hrev in
/-- In the group-element basis the odd magnetic part is diagonal; it is a sum over the controls
moved to the odd plaquettes. -/
theorem partHamiltonian_magneticOdd_eq_diagonal :
    K.partHamiltonian sgn (Γ.termPart Ω.parity) magneticOdd =
      diagonal (placedEnergy D K Ω.oddPos) := by
  rw [partHamiltonian_magneticOdd, diagonal_placedEnergy, Ω.sum_elim_oddPos]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_plaquetteCoupling_smul_wilsonLoop_eq_diagonal K hQ hdiag hrev i.val

/-! ### The digital circuits and the time step -/

variable (D) in
/-- **The parallel magnetic step of controls placed in plaquettes**: the control `j` is translated
by the holonomy of the plaquette `pos j` and evolves by its control Hamiltonian; a control with
`pos j = none` rests. With one control in each even plaquette it is `W_{Be}`
(`Ω.evenPos`), and with the same controls moved to the odd plaquettes `W_{Bo}` (`Ω.oddPos`).
Source: arXiv:1607.08121, lines 536–611. -/
def placedMagneticStep {C : Type*} [Fintype C] [DecidableEq C] (pos : C → Option P) (s : ℂ) :
    Matrix (SystemConfig E G M × (C → G)) (SystemConfig E G M × (C → G)) ℂ :=
  plaquetteStep (fun j q ↦ (pos j).elim 1 fun i ↦ (K.plaquette (i, false)).2.holonomy q.1)
    (fun j h ↦ (pos j).elim 0 fun i ↦ plaquetteControl D K i h) s

omit [LinearOrder V] [Fintype V] [Fintype P] in
/-- **The parallel magnetic step is exact**: on the controls in `|e⟩` it acts on the system as
`e^{s Σ_j H_B(pos j)}`. Source: arXiv:1607.08121, `WBedef`, lines 597–609. -/
theorem placedMagneticStep_mul_attachKet {C : Type*} [Fintype C] [DecidableEq C]
    (pos : C → Option P) (s : ℂ) :
    placedMagneticStep D K pos s * attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) * exp (s • diagonal (placedEnergy D K pos)) := by
  rw [placedMagneticStep, plaquetteStep_mul_attachKet]
  congr 4
  funext q
  exact Finset.sum_congr rfl fun j _ ↦ by cases pos j <;> rfl

variable [DecidableEq P]

/-- **The gauge–matter step of a link set** `k`: `𝒰^k_W e^{s Σ_{e ∈ k} H_t(e)} 𝒰^{k†}_W`, the
free tunnelling conjugated by the gauge–matter interactions of the links of `k`.
Source: arXiv:1607.08121, lines 667–686. -/
def gaugeMatterStep (t t' : E → ℂ) (s : ℂ) (k : DigitalPart) :
    Matrix (SystemConfig E G M) (SystemConfig E G M) ℂ :=
  (S.parallelGaugeMatterUnit hQ (Γ.partLinks k) : Matrix _ _ ℂ) *
    exp (s • ((Γ.partLinks k).map fun e ↦ S.hoppingTerm sgn (t e) (t' e) e).sum) *
    (↑(S.parallelGaugeMatterUnit hQ (Γ.partLinks k))⁻¹ :
      Matrix (SystemConfig E G M) (SystemConfig E G M) ℂ)

/-- **The product of the eight digital circuits**, in the order of `EqSeq`: the two magnetic
steps with the controls, the four gauge–matter steps, and the electric and mass evolutions, the
last six on the system alone. Source: arXiv:1607.08121, `EqSeq`, lines 703–709. -/
def digitalStep (t t' : E → ℂ) (s : ℂ) :
    Matrix (SystemConfig E G M × (Ω.Even → G))
      (SystemConfig E G M × (Ω.Even → G)) ℂ :=
  (exp (s • K.partHamiltonian sgn (Γ.termPart Ω.parity) mass) ⊗ₖ 1) *
    (exp (s • K.partHamiltonian sgn (Γ.termPart Ω.parity) electric) ⊗ₖ 1) *
    (gaugeMatterStep Γ sgn hQ t t' s oddVertical ⊗ₖ 1) *
    (gaugeMatterStep Γ sgn hQ t t' s oddHorizontal ⊗ₖ 1) *
    (gaugeMatterStep Γ sgn hQ t t' s evenVertical ⊗ₖ 1) *
    (gaugeMatterStep Γ sgn hQ t t' s evenHorizontal ⊗ₖ 1) *
    (placedMagneticStep D K Ω.evenPos s * placedMagneticStep D K Ω.oddPos s)

theorem kronecker_one_mul_attachKet_mul {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (R Y : Matrix a a ℂ) (v : b → ℂ) :
    (R ⊗ₖ (1 : Matrix b b ℂ)) * ((attachKet v : Matrix (a × b) a ℂ) * Y) =
      attachKet v * (R * Y) := by
  rw [← Matrix.mul_assoc, kronecker_one_mul_attachKet, Matrix.mul_assoc]

variable (S Q) in
/-- **The digital time step applies to the Hamiltonian `K`**: the links are in the group-element
basis, `Q e g` projecting the link `e` onto `g`; the plaquettes are listed in both orientations;
the Jordan–Wigner string elements are gauge invariant; and the hopping is along every link and
back, with couplings `t`, `t'`. Everything about the digital simulation is proved from these
properties, for every gauge system; a model is an instance once they are checked. -/
structure HasDigitalStep (K : S.KogutSusskind (P × Bool) (E × Bool)) (t t' : E → ℂ) : Prop where
  /-- The links are in the group-element basis. -/
  isGroupElementBasis : ∀ e, (S.link e).IsGroupElementBasis (Q e)
  /-- The projections onto group elements are diagonal. -/
  isLinkDiagonal : IsLinkDiagonal S Q
  /-- The plaquettes are listed in both orientations. -/
  hasReversedPlaquettes : HasReversedPlaquettes K
  /-- The string elements are gauge invariant. -/
  string_mem : ∀ v, sgn v ∈ (S.matter v).invariants
  /-- The hopping is along every link and back. -/
  eq_linkHopping : K = KogutSusskind.linkHopping S K.electric K.electric_mem K.mass K.mass_mem
    K.plaquette K.plaquetteCoupling t t'

variable {sgn K} {t t' : E → ℂ} (h : HasDigitalStep S sgn Q K t t')

variable (G) in
/-- The controls of the even plaquettes in `|e, …, e⟩`, attached to a state of the system. -/
abbrev controlsKet (X : Type*) [DecidableEq X] : Matrix (X × (Ω.Even → G)) X ℂ :=
  attachKet (Pi.single (1 : Ω.Even → G) (1 : ℂ))

include h in
/-- **The digital time step is exact**: the eight digital circuits, applied to `|ψ⟩ ⊗ |e, …, e⟩`,
act on the system as `W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}`, the first-order
product of the exponentials of the eight parts of the Hamiltonian (`EqSeq`, with `s = -iτ`), and
return the controls to `|e, …, e⟩`. The hopping is along every link and back with couplings `t`,
`t'`. Source: arXiv:1607.08121, lines 554–709. -/
theorem digitalStep_mul_attachKet (s : ℂ) :
    digitalStep Γ Ω sgn K h.isGroupElementBasis t t' s * controlsKet Ω G (SystemConfig E G M) =
      controlsKet Ω G (SystemConfig E G M) *
        step (K.partHamiltonian sgn (Γ.termPart Ω.parity)) digitalOrder s := by
  obtain ⟨hQ, hdiag, hrev, hτ, hK⟩ := h
  have hGM : ∀ k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical],
      gaugeMatterStep Γ sgn hQ t t' s k = exp (s • K.partHamiltonian sgn (Γ.termPart Ω.parity) k) :=
    fun k hk ↦ by
      have h := Γ.gaugeMatter_evolution S sgn hτ hQ K.electric K.electric_mem K.mass
        K.mass_mem Ω.parity K.plaquette K.plaquetteCoupling t t' s hk
      rw [← hK] at h
      rw [gaugeMatterStep]
      exact h
  have hBe : placedMagneticStep D K Ω.evenPos s * controlsKet Ω G (SystemConfig E G M) =
      controlsKet Ω G (SystemConfig E G M) *
        exp (s • K.partHamiltonian sgn (Γ.termPart Ω.parity) magneticEven) := by
    rw [placedMagneticStep_mul_attachKet,
      partHamiltonian_magneticEven_eq_diagonal Γ Ω sgn K hQ hdiag hrev]
  have hBo : placedMagneticStep D K Ω.oddPos s * controlsKet Ω G (SystemConfig E G M) =
      controlsKet Ω G (SystemConfig E G M) *
        exp (s • K.partHamiltonian sgn (Γ.termPart Ω.parity) magneticOdd) := by
    rw [placedMagneticStep_mul_attachKet,
      partHamiltonian_magneticOdd_eq_diagonal Γ Ω sgn K hQ hdiag hrev]
  rw [step_digitalOrder, digitalStep]
  simp only [Matrix.mul_assoc]
  rw [hBo, ← Matrix.mul_assoc (placedMagneticStep D K Ω.evenPos s), hBe, Matrix.mul_assoc]
  simp only [kronecker_one_mul_attachKet_mul]
  rw [hGM _ (by simp), hGM _ (by simp), hGM _ (by simp), hGM _ (by simp)]

include h in
/-- **`n` digital steps realize the Lie product exactly**: `n` steps of time `t/n`
(`z = -it`) act on `|ψ⟩ ⊗ |e, …, e⟩` as `W(t/n)^n` on the system and return the controls to
`|e, …, e⟩`. Source: arXiv:1607.08121, lines 449–452 and 703–709. -/
theorem digitalStep_pow_mul_attachKet (z : ℂ) (m : ℕ) :
    digitalStep Γ Ω sgn K h.isGroupElementBasis t t' (z / m) ^ m *
        controlsKet Ω G (SystemConfig E G M) =
      controlsKet Ω G (SystemConfig E G M) *
        lie (K.partHamiltonian sgn (Γ.termPart Ω.parity)) digitalOrder z m := by
  rw [lie]
  generalize z / m = s
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, digitalStep_mul_attachKet Γ Ω h,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

omit [LinearOrder V] in
theorem norm_attachKet_single_le :
    ‖(attachKet (Pi.single (1 : Ω.Even → G) (1 : ℂ)) :
      Matrix (SystemConfig E G M × (Ω.Even → G)) (SystemConfig E G M) ℂ)‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (SystemConfig E G M) (SystemConfig E G M) ℂ)‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self (1 : Matrix (SystemConfig E G M)
      (SystemConfig E G M) ℂ)
    rw [conjTranspose_one, Matrix.one_mul] at h
    nlinarith [norm_nonneg (1 : Matrix (SystemConfig E G M) (SystemConfig E G M) ℂ)]
  have h := l2_opNorm_conjTranspose_mul_self (attachKet (Pi.single (1 : Ω.Even → G)
    (1 : ℂ)) : Matrix (SystemConfig E G M × (Ω.Even → G)) (SystemConfig E G M) ℂ)
  rw [conjTranspose_attachKet_mul_attachKet] at h
  have hv : star (Pi.single (1 : Ω.Even → G) (1 : ℂ)) ⬝ᵥ
      Pi.single (1 : Ω.Even → G) (1 : ℂ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [hv, one_smul] at h
  nlinarith [norm_nonneg (attachKet (Pi.single (1 : Ω.Even → G) (1 : ℂ)) :
    Matrix (SystemConfig E G M × (Ω.Even → G)) (SystemConfig E G M) ℂ)]

include h in
/-- **The digital simulation approximates the evolution of the Kogut–Susskind Hamiltonian**: on
`|ψ⟩ ⊗ |e, …, e⟩`, `n` digital steps of time `t/n` (`z = -it`) differ from `e^{-iHt} ⊗ |e, …, e⟩`
by at most the Trotter error `M^(8n+3)/(2n) |z|² Σ_{i<j} ‖[H_i, H_j]‖` of
`LGT.Digital.norm_lie_digitalOrder_sub_exp_le`, where `H` is the Hamiltonian with fermionic
matter and `H_k` its eight parts. Source: arXiv:1607.08121, lines 449–452 and 703–709. -/
theorem norm_digitalStep_pow_mul_attachKet_sub_le {z : ℂ} {m : ℕ} (hm : 0 < m) {Mb : ℝ}
    (hM : ExpBound (K.partHamiltonian sgn (Γ.termPart Ω.parity)) digitalOrder (z / m) Mb)
    (hM1 : 1 ≤ Mb) :
    ‖digitalStep Γ Ω sgn K h.isGroupElementBasis t t' (z / m) ^ m *
          controlsKet Ω G (SystemConfig E G M) -
        controlsKet Ω G (SystemConfig E G M) *
          exp (z • K.fermionicHamiltonian sgn)‖ ≤
      Mb ^ (8 * m + 3) / (2 * m) * ‖z‖ ^ 2 *
        commSum (K.partHamiltonian sgn (Γ.termPart Ω.parity)) digitalOrder := by
  rw [digitalStep_pow_mul_attachKet Γ Ω h, ← Matrix.mul_sub,
    ← KogutSusskind.sum_partHamiltonian sgn K (Γ.termPart Ω.parity)]
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_attachKet_single_le Ω)).trans ?_
  exact norm_lie_digitalOrder_sub_exp_le _ hm hM hM1

include h in
/-- **The digital simulation converges to the evolution**: as the number `n` of digital time steps
of time `t/n` grows, their action on `|ψ⟩ ⊗ |e, …, e⟩` tends to `e^{-iHt} ⊗ |e, …, e⟩` (`z = -it`),
the error being of order `1/n`. Source: arXiv:1607.08121, lines 449–452. -/
theorem tendsto_digitalStep_pow_mul_attachKet (z : ℂ) :
    Tendsto (fun m : ℕ ↦ ‖digitalStep Γ Ω sgn K h.isGroupElementBasis t t' (z / m) ^ m *
          controlsKet Ω G (SystemConfig E G M) -
        controlsKet Ω G (SystemConfig E G M) * exp (z • K.fermionicHamiltonian sgn)‖)
      atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty (SystemConfig E G M) with hX | hX
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    rw [Subsingleton.elim (_ - _ : Matrix _ (SystemConfig E G M) ℂ) 0, norm_zero]
  set A := K.partHamiltonian sgn (Γ.termPart Ω.parity)
  have hN := normSum_nonneg A digitalOrder
  have hC := commSum_nonneg A digitalOrder
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat
      (Real.exp (11 * (‖z‖ * normSum A digitalOrder)) * ‖z‖ ^ 2 * commSum A digitalOrder / 2))
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  refine (norm_digitalStep_pow_mul_attachKet_sub_le Γ Ω h hk (expBound_exp_normSum _ _ _)
    (Real.one_le_exp (mul_nonneg (norm_nonneg _) (normSum_nonneg _ _)))).trans ?_
  have hexp : Real.exp (‖z / k‖ * normSum A digitalOrder) ^ (8 * k + 3) ≤
      Real.exp (11 * (‖z‖ * normSum A digitalOrder)) := by
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, norm_div, Complex.norm_natCast]
    have h83 : ((8 * k + 3 : ℕ) : ℝ) * (‖z‖ / k * normSum A digitalOrder) =
        (8 + 3 / k) * (‖z‖ * normSum A digitalOrder) := by
      field_simp
      push_cast
      ring
    rw [h83]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) hN)
    have : 3 / (k : ℝ) ≤ 3 := div_le_self (by norm_num) hk1
    linarith
  calc Real.exp (‖z / k‖ * normSum A digitalOrder) ^ (8 * k + 3) / (2 * k) * ‖z‖ ^ 2 *
        commSum A digitalOrder
      ≤ Real.exp (11 * (‖z‖ * normSum A digitalOrder)) / (2 * k) * ‖z‖ ^ 2 *
        commSum A digitalOrder := by gcongr
    _ = Real.exp (11 * (‖z‖ * normSum A digitalOrder)) * ‖z‖ ^ 2 * commSum A digitalOrder / 2 /
        k := by
      field_simp

end Lattice

end Digital

end LGT
