/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.Sequence

/-!
# The complete digital time step on the torus

The time step `W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}` of `EqSeq` is the
first-order product of the exponentials of the eight parts of the Hamiltonian
(`LGT.Digital.step_digitalOrder`). Here every factor is produced exactly by its digital circuit,
for one model: a finite gauge group `G`, the `L × L` torus with `L` even, hopping along every link
and back, and the observables realized as matrices on `Cfg × M`, where `Cfg` is the set of
configurations of group elements on the links and `M` the configurations of the matter. The
links are in the group-element basis: the projection onto `g` of the link `e` is the diagonal
matrix of the configurations with `g` on `e` (`LGT.Digital.IsLinkDiagonal`).

* **Wilson loops are diagonal**: in the group-element basis a Wilson line is the diagonal matrix
  of the representation matrices of the holonomy (`LGT.Digital.wilsonLine_eq_diagonal`), so the
  magnetic parts are diagonal (`LGT.Digital.partHamiltonian_magneticEven`,
  `LGT.Digital.partHamiltonian_magneticOdd`).
* **The magnetic steps**: one control `G` in each even plaquette; the parallel plaquette
  sequence translates every control by the holonomy of its plaquette, the controls evolve by
  `e^{-i τ Σ_j β_j Tr D(h_j)}`, and the sequence is undone. On the controls in `|e⟩` this is
  `W_{Be}`, and with the controls moved one plaquette to the right, `W_{Bo}`
  (`LGT.Digital.plaquetteStep_mul_attachKet`).
* **The gauge–matter steps**: `𝒰^k_W e^{-i τ Σ_e H_t(e)} 𝒰^{k†}_W` on the system for each link set
  `k` (`LGT.Digital.torus_gaugeMatter_evolution`); the controls are idle.
* **The electric and mass steps**: `e^{-i τ H_E}` and `e^{-i τ H_M}`, sums of commuting local
  terms, on the system.

The product of the eight circuits acts on `|ψ⟩ ⊗ |e, …, e⟩` as `W(τ)` on the system and returns
the controls to `|e, …, e⟩` (`LGT.Digital.digitalStep_mul_attachKet`), so `n` steps of time
`t/n` act as the Lie product `W(t/n)^n` (`LGT.Digital.digitalStep_pow_mul_attachKet`), which
approximates `e^{-iHt}` with the error bound of `LGT.Digital.norm_lie_digitalOrder_sub_exp_le`
(`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le`).

The magnetic term of a plaquette is that of the Kogut–Susskind data of this library,
`β_x Tr U_□(x)`; the Hermitian form `λ (Tr U_□ + Tr U_□†)` of the source is the case where the
plaquette data list both orientations, which the classification `LGT.Digital.torusPart` of the
source on the torus does not provide. The gauge system on the matrices is a hypothesis: the
algebra of observables of hard-core fermions with the Jordan–Wigner signs, realized on
`Cfg × M`, is not constructed here.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the
Hamiltonian and its parts (lines 389–452), the parallel magnetic sequence (lines 554–611), the
gauge–matter steps (lines 613–686), the local terms (lines 699–701) and `EqSeq` (lines 703–709).

**Scope restriction (finite groups, even torus):** as in `LGTLean.Reduction.Digital.Magnetic`
and `LGTLean.Reduction.Digital.Sequence`. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.IsLinkDiagonal` — the links are in the group-element basis of the matrices.
* `LGT.Digital.plaquetteStep` — the parallel magnetic step with general couplings.
* `LGT.Digital.digitalStep` — the product of the eight digital circuits.

## Main results

* `LGT.Digital.wilsonLine_eq_diagonal`, `LGT.Digital.wilsonLoop_eq_diagonal`.
* `LGT.Digital.partHamiltonian_magneticEven`, `LGT.Digital.partHamiltonian_magneticOdd`.
* `LGT.Digital.plaquetteStep_mul_attachKet` — a parallel magnetic step is exact.
* `LGT.Digital.digitalStep_mul_attachKet` — the eight circuits realize `W(τ)` exactly.
* `LGT.Digital.digitalStep_pow_mul_attachKet` — `n` steps realize `W(t/n)^n` exactly.
* `LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le` — the Trotter error of the realized
  evolution.
-/

open Matrix NormedSpace ProductFormula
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
    simp [Matrix.sum_apply, mul_apply]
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
    · simp [one_apply, h, Lattice.Path.holonomy]
  | _, _, .forward e p, a, b => by
    rw [wilsonLine_forward, mul_apply]
    simp only [U_apply_eq_diagonal hQ hdiag, wilsonLine_eq_diagonal p]
    rw [sum_diagonal_mul_diagonal (fun q ↦ D (q.1 e)) (fun q ↦ D (p.holonomy q.1))]
    simp [Lattice.Path.holonomy]
  | _, _, .backward e p, a, b => by
    rw [wilsonLine_backward, mul_apply]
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

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

/-- **The parallel magnetic step**: every control `j` is translated by the holonomy `hol j` of its
plaquette, the controls evolve by `e^{s Σ_j β_j Tr D(h_j)}`, and the translation is undone.
Source: arXiv:1607.08121, lines 559–599. -/
def plaquetteStep (D : G →* Matrix n n ℂ) (hol : C → X → G) (β : C → ℂ) (s : ℂ) :
    Matrix (X × (C → G)) (X × (C → G)) ℂ :=
  (ctrlMul ℂ fun x j ↦ hol j x)ᴴ *
    ((1 : Matrix X X ℂ) ⊗ₖ exp (s • diagonal fun h : C → G ↦ ∑ j, β j * (D (h j)).trace)) *
    ctrlMul ℂ fun x j ↦ hol j x

/-- **The parallel magnetic step is exact**: on the controls in `|e⟩` it acts on the system as
`e^{s Σ_j β_j Tr D(hol_j)}` and returns the controls to `|e⟩`. Source: arXiv:1607.08121,
`WBedef`, lines 593–608. -/
theorem plaquetteStep_mul_attachKet (D : G →* Matrix n n ℂ) (hol : C → X → G) (β : C → ℂ)
    (s : ℂ) :
    plaquetteStep D hol β s * attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) *
        exp (s • diagonal fun x ↦ ∑ j, β j * (D (hol j x)).trace) :=
  ctrlMul_digital_evolution (fun x j ↦ hol j x) (fun h ↦ ∑ j, β j * (D (h j)).trace) s

end PlaquetteStep

/-! ### The parts of the Hamiltonian on the torus -/

section Torus

open DigitalPart

/-- The configurations of the links of the `L × L` torus and of the matter. -/
abbrev TorusConfig (L : ℕ) (G M : Type*) : Type _ :=
  ((ZMod L × ZMod L) × Bool → G) × M

variable {L : ℕ} [NeZero L] (hL : 2 ∣ L) {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {AL : (ZMod L × ZMod L) × Bool → Type*} {AM : ZMod L × ZMod L → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] [LinearOrder (ZMod L × ZMod L)]
  {S : GaugeSystem (squareTorus L) D AL AM (Matrix (TorusConfig L G M) (TorusConfig L G M) ℂ)}
  (sgn : ∀ v, AM v)
  (K : S.KogutSusskind (ZMod L × ZMod L) (((ZMod L × ZMod L) × Bool) × Bool))

omit [NeZero L] [LinearOrder (ZMod L × ZMod L)] in
theorem linkPart_ne_magnetic (e : (ZMod L × ZMod L) × Bool) {k : DigitalPart}
    (hk : k = magneticEven ∨ k = magneticOdd) : linkPart hL e ≠ k := by
  unfold linkPart
  rcases hk with rfl | rfl <;> split_ifs <;> simp

/-- **A magnetic part on the torus** is the sum of the magnetic terms of the plaquettes of its
parity. Source: arXiv:1607.08121, lines 433–446. -/
theorem partHamiltonian_torusPart_magnetic {k : DigitalPart}
    (hk : k = magneticEven ∨ k = magneticOdd) :
    K.partHamiltonian sgn (torusPart hL) k =
      ∑ v with (if plaquetteParity hL v = 0 then magneticEven else magneticOdd) = k,
        K.plaquetteCoupling v • S.wilsonLoop (K.plaquette v).2 := by
  have hel : ∀ e, torusPart hL (.inl e) ≠ k := fun e ↦ by
    rcases hk with rfl | rfl <;> simp [torusPart]
  have hma : ∀ v, torusPart hL (.inr (.inl v)) ≠ k := fun v ↦ by
    rcases hk with rfl | rfl <;> simp [torusPart]
  have hho : ∀ h, torusPart hL (.inr (.inr (.inr h))) ≠ k := fun h ↦
    linkPart_ne_magnetic hL h.1 hk
  rw [KogutSusskind.partHamiltonian, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hel, hma, hho, ite_false, Finset.sum_const_zero, zero_add, add_zero]
  rfl

/-- **The magnetic part of the even plaquettes**, `H_{Be} = Σ_{x even} β_x Tr U_□(x)`.
Source: arXiv:1607.08121, lines 437–446. -/
theorem partHamiltonian_magneticEven :
    K.partHamiltonian sgn (torusPart hL) magneticEven =
      ∑ j : EvenPlaquette hL, K.plaquetteCoupling j.1 • S.wilsonLoop (K.plaquette j.1).2 := by
  rw [partHamiltonian_torusPart_magnetic hL sgn K (Or.inl rfl)]
  refine Finset.sum_subtype _ (fun v ↦ ?_) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> simp [h]

/-- **The magnetic part of the odd plaquettes**, `H_{Bo}`, indexed by the even plaquettes moved
one plaquette to the right. Source: arXiv:1607.08121, lines 437–446 and 611. -/
theorem partHamiltonian_magneticOdd :
    K.partHamiltonian sgn (torusPart hL) magneticOdd =
      ∑ j : EvenPlaquette hL, K.plaquetteCoupling (j.1 + (1, 0)) •
        S.wilsonLoop (K.plaquette (j.1 + (1, 0))).2 := by
  rw [partHamiltonian_torusPart_magnetic hL sgn K (Or.inr rfl),
    Finset.sum_subtype _ (p := fun v ↦ ¬plaquetteParity hL v = 0) (fun v ↦ ?_)]
  · exact (Fintype.sum_equiv (evenToOdd hL) _ _ fun j ↦ rfl).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]

variable {Q : ∀ e, G → AL e} (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
  (hdiag : IsLinkDiagonal S Q)

include hQ hdiag in
/-- In the group-element basis the even magnetic part is diagonal. -/
theorem partHamiltonian_magneticEven_eq_diagonal :
    K.partHamiltonian sgn (torusPart hL) magneticEven =
      diagonal fun q ↦ ∑ j : EvenPlaquette hL,
        K.plaquetteCoupling j.1 * (D ((K.plaquette j.1).2.holonomy q.1)).trace := by
  rw [partHamiltonian_magneticEven]
  simp only [wilsonLoop_eq_diagonal hQ hdiag, ← diagonal_smul]
  rw [← diagonal_finsetSum]
  rfl

include hQ hdiag in
/-- In the group-element basis the odd magnetic part is diagonal. -/
theorem partHamiltonian_magneticOdd_eq_diagonal :
    K.partHamiltonian sgn (torusPart hL) magneticOdd =
      diagonal fun q ↦ ∑ j : EvenPlaquette hL, K.plaquetteCoupling (j.1 + (1, 0)) *
        (D ((K.plaquette (j.1 + (1, 0))).2.holonomy q.1)).trace := by
  rw [partHamiltonian_magneticOdd]
  simp only [wilsonLoop_eq_diagonal hQ hdiag, ← diagonal_smul]
  rw [← diagonal_finsetSum]
  rfl

/-! ### The digital circuits and the time step -/

variable (D) in
/-- **The magnetic step of the even plaquettes**, `W_{Be}`: one control in each even plaquette.
Source: arXiv:1607.08121, lines 559–608. -/
def magneticEvenStep (s : ℂ) :
    Matrix (TorusConfig L G M × (EvenPlaquette hL → G))
      (TorusConfig L G M × (EvenPlaquette hL → G)) ℂ :=
  plaquetteStep D (fun j q ↦ (K.plaquette j.1).2.holonomy q.1)
    (fun j ↦ K.plaquetteCoupling j.1) s

variable (D) in
/-- **The magnetic step of the odd plaquettes**, `W_{Bo}`: the controls moved one plaquette to
the right. Source: arXiv:1607.08121, lines 554–611. -/
def magneticOddStep (s : ℂ) :
    Matrix (TorusConfig L G M × (EvenPlaquette hL → G))
      (TorusConfig L G M × (EvenPlaquette hL → G)) ℂ :=
  plaquetteStep D (fun j q ↦ (K.plaquette (j.1 + (1, 0))).2.holonomy q.1)
    (fun j ↦ K.plaquetteCoupling (j.1 + (1, 0))) s

/-- **The gauge–matter step of a link set** `k`: `𝒰^k_W e^{s Σ_{e ∈ k} H_t(e)} 𝒰^{k†}_W`, the
free tunnelling conjugated by the gauge–matter interactions of the links of `k`.
Source: arXiv:1607.08121, lines 667–686. -/
def gaugeMatterStep (t t' : (ZMod L × ZMod L) × Bool → ℂ) (s : ℂ) (k : DigitalPart) :
    Matrix (TorusConfig L G M) (TorusConfig L G M) ℂ :=
  (S.parallelGaugeMatterUnit hQ (partLinks hL k) : Matrix _ _ ℂ) *
    exp (s • ((partLinks hL k).map fun e ↦ S.hoppingTerm sgn (t e) (t' e) e).sum) *
    (↑(S.parallelGaugeMatterUnit hQ (partLinks hL k))⁻¹ :
      Matrix (TorusConfig L G M) (TorusConfig L G M) ℂ)

/-- **The product of the eight digital circuits**, in the order of `EqSeq`: the two magnetic
steps with the controls, the four gauge–matter steps, and the electric and mass evolutions, the
last six on the system alone. Source: arXiv:1607.08121, `EqSeq`, lines 703–709. -/
def digitalStep (t t' : (ZMod L × ZMod L) × Bool → ℂ) (s : ℂ) :
    Matrix (TorusConfig L G M × (EvenPlaquette hL → G))
      (TorusConfig L G M × (EvenPlaquette hL → G)) ℂ :=
  (exp (s • K.partHamiltonian sgn (torusPart hL) mass) ⊗ₖ 1) *
    (exp (s • K.partHamiltonian sgn (torusPart hL) electric) ⊗ₖ 1) *
    (gaugeMatterStep hL sgn hQ t t' s oddVertical ⊗ₖ 1) *
    (gaugeMatterStep hL sgn hQ t t' s oddHorizontal ⊗ₖ 1) *
    (gaugeMatterStep hL sgn hQ t t' s evenVertical ⊗ₖ 1) *
    (gaugeMatterStep hL sgn hQ t t' s evenHorizontal ⊗ₖ 1) *
    (magneticEvenStep hL D K s * magneticOddStep hL D K s)

theorem kronecker_one_mul_attachKet_mul {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (R Y : Matrix a a ℂ) (v : b → ℂ) :
    (R ⊗ₖ (1 : Matrix b b ℂ)) * ((attachKet v : Matrix (a × b) a ℂ) * Y) =
      attachKet v * (R * Y) := by
  rw [← Matrix.mul_assoc, kronecker_one_mul_attachKet, Matrix.mul_assoc]

include hdiag in
/-- **The digital time step is exact**: the eight digital circuits, applied to `|ψ⟩ ⊗ |e, …, e⟩`,
act on the system as `W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}`, the first-order
product of the exponentials of the eight parts of the Hamiltonian (`EqSeq`, with `s = -iτ`), and
return the controls to `|e, …, e⟩`. The hopping is along every link and back with couplings `t`,
`t'`. Source: arXiv:1607.08121, lines 554–709. -/
theorem digitalStep_mul_attachKet (hτ : ∀ v, sgn v ∈ (S.matter v).invariants)
    (t t' : (ZMod L × ZMod L) × Bool → ℂ)
    (hK : K = KogutSusskind.linkHopping S K.electric K.electric_mem K.mass K.mass_mem
      K.plaquette K.plaquetteCoupling t t') (s : ℂ) :
    digitalStep hL sgn K hQ t t' s * attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) *
        step (K.partHamiltonian sgn (torusPart hL)) digitalOrder s := by
  have hGM : ∀ k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical],
      gaugeMatterStep hL sgn hQ t t' s k = exp (s • K.partHamiltonian sgn (torusPart hL) k) :=
    fun k hk ↦ by
      have h := torus_gaugeMatter_evolution hL S sgn hτ hQ K.electric K.electric_mem K.mass
        K.mass_mem K.plaquette K.plaquetteCoupling t t' s hk
      rw [← hK] at h
      rw [gaugeMatterStep]
      exact h
  have hBe : magneticEvenStep hL D K s * attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) *
        exp (s • K.partHamiltonian sgn (torusPart hL) magneticEven) := by
    rw [magneticEvenStep, plaquetteStep_mul_attachKet,
      partHamiltonian_magneticEven_eq_diagonal hL sgn K hQ hdiag]
  have hBo : magneticOddStep hL D K s * attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) *
        exp (s • K.partHamiltonian sgn (torusPart hL) magneticOdd) := by
    rw [magneticOddStep, plaquetteStep_mul_attachKet,
      partHamiltonian_magneticOdd_eq_diagonal hL sgn K hQ hdiag]
  rw [step_digitalOrder, digitalStep]
  simp only [Matrix.mul_assoc]
  rw [hBo, ← Matrix.mul_assoc (magneticEvenStep hL D K s), hBe, Matrix.mul_assoc]
  simp only [kronecker_one_mul_attachKet_mul]
  rw [hGM _ (by simp), hGM _ (by simp), hGM _ (by simp), hGM _ (by simp)]

include hdiag in
/-- **`n` digital steps realize the Lie product exactly**: `n` steps of time `t/n`
(`z = -it`) act on `|ψ⟩ ⊗ |e, …, e⟩` as `W(t/n)^n` on the system and return the controls to
`|e, …, e⟩`. Source: arXiv:1607.08121, lines 449–452 and 703–709. -/
theorem digitalStep_pow_mul_attachKet (hτ : ∀ v, sgn v ∈ (S.matter v).invariants)
    (t t' : (ZMod L × ZMod L) × Bool → ℂ)
    (hK : K = KogutSusskind.linkHopping S K.electric K.electric_mem K.mass K.mass_mem
      K.plaquette K.plaquetteCoupling t t') (z : ℂ) (m : ℕ) :
    digitalStep hL sgn K hQ t t' (z / m) ^ m *
        attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) *
        lie (K.partHamiltonian sgn (torusPart hL)) digitalOrder z m := by
  rw [lie]
  generalize z / m = s
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, digitalStep_mul_attachKet hL sgn K hQ hdiag hτ t t' hK,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

omit [LinearOrder (ZMod L × ZMod L)] in
theorem norm_attachKet_single_le :
    ‖(attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) :
      Matrix (TorusConfig L G M × (EvenPlaquette hL → G)) (TorusConfig L G M) ℂ)‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (TorusConfig L G M) (TorusConfig L G M) ℂ)‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self (1 : Matrix (TorusConfig L G M)
      (TorusConfig L G M) ℂ)
    rw [conjTranspose_one, Matrix.one_mul] at h
    nlinarith [norm_nonneg (1 : Matrix (TorusConfig L G M) (TorusConfig L G M) ℂ)]
  have h := l2_opNorm_conjTranspose_mul_self (attachKet (Pi.single (1 : EvenPlaquette hL → G)
    (1 : ℂ)) : Matrix (TorusConfig L G M × (EvenPlaquette hL → G)) (TorusConfig L G M) ℂ)
  rw [conjTranspose_attachKet_mul_attachKet] at h
  have hv : star (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) ⬝ᵥ
      Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [hv, one_smul] at h
  nlinarith [norm_nonneg (attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) :
    Matrix (TorusConfig L G M × (EvenPlaquette hL → G)) (TorusConfig L G M) ℂ)]

include hdiag in
/-- **The digital simulation approximates the evolution of the Kogut–Susskind Hamiltonian**: on
`|ψ⟩ ⊗ |e, …, e⟩`, `n` digital steps of time `t/n` (`z = -it`) differ from `e^{-iHt} ⊗ |e, …, e⟩`
by at most the Trotter error `M^(8n+3)/(2n) |z|² Σ_{i<j} ‖[H_i, H_j]‖` of
`LGT.Digital.norm_lie_digitalOrder_sub_exp_le`, where `H` is the Hamiltonian with fermionic
matter and `H_k` its eight parts. Source: arXiv:1607.08121, lines 449–452 and 703–709. -/
theorem norm_digitalStep_pow_mul_attachKet_sub_le (hτ : ∀ v, sgn v ∈ (S.matter v).invariants)
    (t t' : (ZMod L × ZMod L) × Bool → ℂ)
    (hK : K = KogutSusskind.linkHopping S K.electric K.electric_mem K.mass K.mass_mem
      K.plaquette K.plaquetteCoupling t t') {z : ℂ} {m : ℕ} (hm : 0 < m) {Mb : ℝ}
    (hM : ExpBound (K.partHamiltonian sgn (torusPart hL)) digitalOrder (z / m) Mb)
    (hM1 : 1 ≤ Mb) :
    ‖digitalStep hL sgn K hQ t t' (z / m) ^ m *
          attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) -
        attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) *
          exp (z • K.fermionicHamiltonian sgn)‖ ≤
      Mb ^ (8 * m + 3) / (2 * m) * ‖z‖ ^ 2 *
        commSum (K.partHamiltonian sgn (torusPart hL)) digitalOrder := by
  rw [digitalStep_pow_mul_attachKet hL sgn K hQ hdiag hτ t t' hK, ← Matrix.mul_sub,
    ← KogutSusskind.sum_partHamiltonian sgn K (torusPart hL)]
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_attachKet_single_le hL)).trans ?_
  exact norm_lie_digitalOrder_sub_exp_le _ hm hM hM1

end Torus

end Digital

end LGT
