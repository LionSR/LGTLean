/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StringLifetime
import LGTLean.Examples.TorusTermBalls
import LGTLean.Models.YangMills.StaticCharges
import LGTLean.Models.YangMills.StringGappedReference
import LGTLean.Models.YangMills.StringState
import LGTLean.Models.YangMills.TorusString
import LGTLean.Reduction.GappedReferenceDynamics
import LGTLean.Reduction.PropagatorScale

/-!
# The lifetime of a string of flux in every space dimension

`SU(N)`, `N ≥ 2`, on the torus `(ℤ/L)^D`, `D ≥ 1`, with one species of heavy staggered quarks and
with plaquettes, without a cutoff of the electric field. Two static charges in the fundamental
representation and its conjugate lie on a line parallel to an axis, at a distance `ℓ < L/2`.
`LGT.YangMills.exists_metastable_string_specialUnitary`: **for `θ ≤ x₀ a C_F` there is a state with
these static charges, close to the bare straight string for local observables, in which the density
of quarks, the deviation of the flux from the straight string and all gauge-invariant even local
observables stay nearly constant up to times that are exponentially long in
`min (M / (a C_F), a C_F / θ)`.** The constants do not depend on `ℓ` and `L`. For `D = 1` see also
`LGTLean.Examples.StringLifetime`, where the exponent does not contain `a C_F / θ`.

The string breaks if it creates quarks, which costs the energy `M` for each, and it can move
sideways, which costs the energy of two more links. Neither happens fast, although the string is not
the state of least energy if it is long. The charges have to lie on a line parallel to an axis:
otherwise there are many shortest paths with the same bare energy, and the plaquettes move the
string from one to the other at the first order.

The bound is a lower bound of the lifetime. A quench from the bare string is not covered, and the
mean of the electric energy, which is not bounded, is not treated.
-/

open Filter ManyBody Matrix MeasureTheory Module Topology LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.UniformTrotter
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-! ### The quarks -/

section Quarks

variable {V n : Type*} [Fintype n]

/-- **The number of quarks at a vertex** for the filling `f`: the deviation from the full state at
the vertices with `f v`, and from the empty state at the others. On the chain it is
`LGT.YangMills.MatterSites.quarkDefect`, by which it is defined. -/
def quarkCount (f : V → Bool) (v : V) (ν : Finset n) : ℝ :=
  quarkDefect (L := 0) (fun _ ↦ f v) 0 ν

variable (n) in
/-- The filling without quarks. -/
def quarkFilling (f : V → Bool) (v : V) : Finset n := quarkVacuum n (L := 0) (fun _ ↦ f v) 0

theorem quarkCount_le (f : V → Bool) (v : V) (ν : Finset n) :
    quarkCount f v ν ≤ Fintype.card n := by
  have h3 : (ν.card : ℝ) ≤ Fintype.card n := by exact_mod_cast Finset.card_le_univ _
  rw [quarkCount, quarkDefect]
  split_ifs
  · linarith [Nat.cast_nonneg (α := ℝ) ν.card]
  · exact h3

theorem card_eq_of_quarkCount_eq (f : V → Bool) (v : V) {ν ν' : Finset n}
    (h : quarkCount f v ν = quarkCount f v ν') : ν.card = ν'.card := by
  rw [quarkCount, quarkCount, quarkDefect, quarkDefect] at h
  split_ifs at h
  · exact_mod_cast sub_right_injective h
  · exact_mod_cast h

end Quarks

section Compact

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}
  {h : (Σ J, d J × d J) → ℕ} {o : Σ J, d J × d J} {C : ι → ℝ} {A : ι} {z₀ : G} {χ : ι → ℂˣ}
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : V → Bool} {rk : V ↪ ℕ} {a M : ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [DecidableEq V]
  [Fintype V] in
/-- The conditions on the energies for quarks with matrices of determinant one. -/
theorem isStringEnergy_quarks (hdet : ∀ g, (D g).det = 1) (hO : IsTrivialIrrep R o.1)
    (hC₀ : C o.1 = 0) (hA : 0 < C A) (hC : ∀ J, J ≠ o.1 → C A ≤ C J)
    (hz : ∀ J, R.rep J z₀ = (χ J : ℂ) • 1) (hχ : χ A ≠ 1) (f : V → Bool) :
    IsStringEnergy R (FermionFock.basis n) (fun _ : V ↦ FermionFock.matter D) o (quarkFilling n f)
      A z₀ χ C (quarkCount f) (fockSign V n) where
  trivial := hO
  vacuum := hC₀
  pos := hA
  le := hC
  centre := hz
  ne_one := hχ
  matter_nonneg v ν := quarkDefect_nonneg _ _
  matter_ref v := quarkDefect_quarkVacuum _
  one_le v ν hν := one_le_quarkDefect _ _ fun h0 ↦ hν (eq_quarkVacuum _ _ h0)
  charge v g := charge_quarkVacuum hdet (L := 0) (fun _ ↦ f v) 0 g
  invariant v g ν ν' hν := quarkDefect_eq_of_charge (L := 0) (fun _ ↦ f v) 0 g ν ν' hν
  parity v ν ν' hν := by
    have h1 := card_eq_of_quarkCount_eq f v hν
    simp only [fockSign, h1]

variable (b Λ o) in
/-- **The gauge-invariant even observables** of the theory with quarks. -/
abbrev quarkNet (rk : V ↪ ℕ) : LocalNet ℂ (E ⊕ V)
    (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n)) :=
  gaugeEvenNet b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) o (fockSign V n) ∅ rk

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hUl : IsUnitaryLink b h (linkU D) (linkUrev D))

include hU hl hr hUl in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The terms of the Hamiltonian are gauge-invariant even operators on their sites. -/
theorem quarkTerm_mem_quarkNet (i : P ⊕ E) :
    quarkTerm b Λ plaq β t rk i ∈ (quarkNet b o Λ rk).region (fermionSites plaq i) := by
  classical
  have : Nonempty (Σ J, d J × d J) := ⟨o⟩
  obtain ⟨h1, h2⟩ := commute_quarkTerm (Λ := Λ) (plaq := plaq) (β := β) (t := t) hU hUl hl hr rk i
  refine mem_gaugeEvenNet.2 ⟨quarkTerm_mem_fermionRegion hU hUl rk i, fun g ↦ (h1 g).symm,
    fun x y hxy u ↦ ?_⟩
  have h3 := congrArg (fun φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n) ↦ φ x)
    (DFunLike.congr_fun (h2 o u).eq (ketL2 y))
  change idleOp b o u (quarkTerm b Λ plaq β t rk i (ketL2 y)) x =
    quarkTerm b Λ plaq β t rk i (idleOp b o u (ketL2 y)) x at h3
  rw [idleOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, idleOp,
    extendL2_idleSign_apply] at h3
  have h4 := mul_right_cancel₀ hxy h3
  have h5 : (1 : ℂ) ≠ -1 := by norm_num
  rcases u with e | v
  · simp only [idleValue, Sum.elim_inl] at h4
    change (x (.inl e)).2 = ∅ ↔ (y (.inl e)).2 = ∅
    split_ifs at h4 with h6 h7 h7
    · exact iff_of_true h6 h7
    · exact (h5 h4).elim
    · exact (h5 h4.symm).elim
    · exact iff_of_false h6 h7
  · simp only [idleValue, Sum.elim_inr] at h4
    change (x (.inr v)).1 = o ↔ (y (.inr v)).1 = o
    split_ifs at h4 with h6 h7 h7
    · exact iff_of_true h6 h7
    · exact (h5 h4).elim
    · exact (h5 h4.symm).elim
    · exact iff_of_false h6 h7

include hU hl hr in
/-- The energy without the interaction is on-site for these observables. -/
theorem isOnSite_quarkNet (hb : IsIrrepBasis R b) :
    IsOnSite (quarkNet (n := n) b o Λ rk) (MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
      fun v ν ↦ M * quarkCount f v ν) := by
  classical
  refine (isOnSite_latticeEnergy _ ∅ rk _ _ _).commutant ?_
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩) s
  · refine commute_phase_of_apply_ne_zero (fun z w hzw ↦ ?_) s
    have h1 := sameSector_of_gaugeL2_ne_zero (δ := quarkCount f) hl hr hM hb
      (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge (L := 0) (fun _ ↦ f v) 0 g ν ν' hν) g hzw
    simp only [MatterLattice.latticeEnergy, h1.link, h1.matter]
  · refine commute_phase_of_apply_ne_zero (fun z w hzw ↦ ?_) s
    by_cases hw : w ∈ idleSet o (∅ : Finset n) u
    · rw [LocalCutoff.cut_ketL2_of_mem hw, ketL2_apply] at hzw
      rw [show z = w from by_contra fun h0 ↦ hzw (ite_eq_right h0)]
    · rw [LocalCutoff.cut_ketL2_of_notMem hw] at hzw
      exact (hzw rfl).elim

include hU hl hr in
/-- The gauge-invariant functions of the sites in `Y` are observables. -/
theorem mulOp_mem_quarkNet (hb : IsIrrepBasis R b) {Y : Finset (E ⊕ V)}
    {g : (E ⊕ V → (Σ J, d J × d J) × Finset n) → ℝ} {c : ℝ} (hg : ∀ z, |g z| ≤ c)
    (hgS : ∀ z w, SameSector (quarkCount f) z w → g z = g w)
    (hgY : ∀ z w : E ⊕ V → (Σ J, d J × d J) × Finset n, (∀ s ∈ Y, z s = w s) → g z = g w) :
    mulOp g c hg ∈ (quarkNet b o Λ rk).region Y := by
  classical
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have h2 : ∀ w, mulOp g c hg (ketL2 w) = (g w : ℂ) • ketL2 w := fun w ↦
    lp.ext (funext fun z' ↦ by
      rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      by_cases h0 : z' = w
      · rw [h0]
      · rw [ite_eq_right h0, mul_zero, mul_zero])
  refine mem_gaugeEvenNet.2 ⟨?_, fun k ↦ ext_ketL2_apply fun z w ↦ ?_, fun x y hxy u ↦ ?_⟩
  · let _ := rankOrder rk
    exact mulOp_mem_fermionRegion _ hgY
  · change mulOp g c hg (MatterSites.gaugeL2 b (FermionFock.basis n) Λ
        (fun _ ↦ FermionFock.matter D) k (ketL2 w)) z =
      MatterSites.gaugeL2 b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) k
        (mulOp g c hg (ketL2 w)) z
    rw [h2, map_smul, mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : MatterSites.gaugeL2 b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) k
        (ketL2 w) z = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hgS z w (sameSector_of_gaugeL2_ne_zero hl hr hM hb
        (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge (L := 0) (fun _ ↦ f v) 0 g ν ν' hν) k h0)]
  · rw [mulOp_apply, ketL2_apply] at hxy
    rw [show x = y from by_contra fun h0 ↦ hxy (by rw [ite_eq_right h0, mul_zero])]

end Compact

/-! ### The string on the torus -/

section Torus

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}
  {h : (Σ J, d J × d J) → ℕ} {o : Σ J, d J × d J} {C : ι → ℝ} {A : ι} {z₀ : G} {χ : ι → ℂˣ}
  {dim L : ℕ} [NeZero L]

/-- The links and vertices of the torus. -/
abbrev TorusSite (dim L : ℕ) : Type := ((Fin dim → ZMod L) × Fin dim) ⊕ (Fin dim → ZMod L)

/-- The energy without the interaction: the electric energy and the mass of the quarks. -/
abbrev torusEnergy (n : Type*) [Fintype n] (C : ι → ℝ) (f : (Fin dim → ZMod L) → Bool) (a M : ℝ) :
    (TorusSite dim L → (Σ J, d J × d J) × Finset n) → ℝ :=
  MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a) fun v ν ↦ M * quarkCount f v ν

/-- The constant `12 D² e⁴ 2 N`: the strength of the interaction at a site is at most this number
times the largest coupling. -/
def torusStrength (N dim : ℕ) : ℝ := (12 * dim ^ 2 : ℕ) * Real.exp (4 : ℕ) * (2 * N)

/-- The size of the terms that remain. -/
theorem exp_min_le {m : ℕ} {y g J k θ : ℝ} (hy : 0 ≤ y) (hm : y ≤ m + 1) (hθ : 0 < θ)
    (hk : 1 ≤ k) (hJ : J = k * θ) (hg : 0 < g) :
    Real.exp (-(1 / 4800 * min (m : ℝ) (g / J))) ≤
      3 * Real.exp (-(1 / (4800 * k) * min y (g / θ))) := by
  have hk0 : 0 < k := by linarith
  have h1 : 1 / k * min y (g / θ) - 1 ≤ min (m : ℝ) (g / J) := by
    refine le_min ?_ ?_
    · have h3 : 1 / k * min y (g / θ) ≤ 1 * y := by
        refine mul_le_mul ?_ (min_le_left _ _) (le_min hy (by positivity)) zero_le_one
        rwa [div_le_one hk0]
      linarith
    · have h3 : 1 / k * min y (g / θ) ≤ 1 / k * (g / θ) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have h4 : 1 / k * (g / θ) = g / J := by rw [hJ]; field_simp
      linarith
  have h5 : (1 : ℝ) / (4800 * k) * min y (g / θ) = 1 / 4800 * (1 / k * min y (g / θ)) := by
    field_simp
  calc _ ≤ Real.exp (1 + -(1 / (4800 * k) * min y (g / θ))) := by
        refine Real.exp_le_exp.2 ?_
        rw [h5]
        linarith
    _ = Real.exp 1 * _ := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num))
        (Real.exp_pos _).le

/-- The sizes in the bound of the dynamics. -/
theorem dynamics_sizes {k θ ε x y w s S₀ n₁ B : ℝ} {p : ℕ} (hk : 0 ≤ k) (hθ : 0 ≤ θ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 3 * x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hs : 0 ≤ s) (hS : 0 ≤ S₀)
    (hn : 0 ≤ n₁) (hB : 0 ≤ B) :
    54 * (k * θ) * ε * (y * ((p + 1) * 2 ^ p) * (w * s + 2) ^ p * (1 + 4 * (y * n₁) * S₀)) *
        s * B ≤
      162 * k * ((p + 1) * 4 ^ p) * (1 + 4 * n₁ * S₀) * (y + 1) ^ 2 * (θ * s) *
        (1 + w * s) ^ p * x * B := by
  have hws : 0 ≤ w * s := mul_nonneg hw hs
  have h1 : (w * s + 2) ^ p ≤ 2 ^ p * (1 + w * s) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) p
  have h2 : y * (1 + 4 * (y * n₁) * S₀) ≤ (y + 1) ^ 2 * (1 + 4 * n₁ * S₀) := by
    have : 0 ≤ n₁ * S₀ := mul_nonneg hn hS
    nlinarith [mul_nonneg hy this]
  have h3 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
  have h4 : 0 ≤ y * (1 + 4 * (y * n₁) * S₀) := by positivity
  calc _ = 54 * (k * θ) * ((p + 1) * 2 ^ p) * (y * (1 + 4 * (y * n₁) * S₀)) * (w * s + 2) ^ p *
        s * B * ε := by ring
    _ ≤ 54 * (k * θ) * ((p + 1) * 2 ^ p) * ((y + 1) ^ 2 * (1 + 4 * n₁ * S₀)) *
        (2 ^ p * (1 + w * s) ^ p) * s * B * (3 * x) := by gcongr
    _ = _ := by rw [h3]; ring

variable (R b) in
/-- **A metastable string of flux** in the representation `A` on the torus, between static charges
at the ends of the segment of length `ℓ` that starts at `x₀` in the direction `ν`. The state `Φ` is
normalized, in the sector of the static charges and in the domain of the energy, and its
idle factors are in their idle states. With
`X = e^{-c min(M / (a C(A)), a C(A) / θ)}` and a speed `w`, for all times `s ≥ 0`

* the mean of a gauge-invariant even operator `B` on a set `Y` of links and vertices changes by at
  most `K (|Y| + 1)² θ s (1 + w s)^D X ‖B‖`, and at the time zero it differs by at most
  `K (θ / (a C(A))) |Y| ‖B‖` from the mean in a bare string `Ω`: a unit vector in the same sector,
  without quarks, with the representation `A` on the segment and the trivial one elsewhere;
* the mean number of quarks at every vertex is at most
  `K (θ / (a C(A)) + θ s (1 + w s)^D X)`;
* so is the probability that a link has another representation than in the straight string, that is
  `A` on the segment and the trivial one elsewhere. -/
structure IsMetastableString (C : ι → ℝ) (o : Σ J, d J × d J) (A : ι)
    (f : (Fin dim → ZMod L) → Bool) (rk : (Fin dim → ZMod L) ↪ ℕ) (x₀ : Fin dim → ZMod L)
    (ν : Fin dim) (ℓ : ℕ) (u u' : d A → ℂ) (a M θ w c K : ℝ)
    {Hint : ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset n)} (hHs : IsSelfAdjoint Hint)
    (Φ : ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset n)) : Prop where
  norm_eq_one : ‖Φ‖ = 1
  domain : ∃ φ : ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset n),
    ∀ z, φ z = torusEnergy n C f a M z * Φ z
  idle : ∀ z, Φ z ≠ 0 → ∀ u, z ∈ idleSet o ∅ u
  chargePair : IsChargePair R b (FermionFock.basis n) (hypercubicTorus L dim)
    (fun _ ↦ FermionFock.matter D) A x₀ (x₀ + Pi.single ν (ℓ : ZMod L)) u u' Φ
  near : ∃ Ω, ‖Ω‖ = 1 ∧ IsChargePair R b (FermionFock.basis n) (hypercubicTorus L dim)
    (fun _ ↦ FermionFock.matter D) A x₀ (x₀ + Pi.single ν (ℓ : ZMod L)) u u' Ω ∧
    (∀ z, Ω z ≠ 0 → IsRefOn o ∅ (quarkFilling n f) A (torusString x₀ ν ℓ) Finset.univ z) ∧
    ∀ Y, ∀ B ∈ (quarkNet b o (hypercubicTorus L dim) rk).region Y,
      ‖⟪Φ, B Φ⟫_ℂ - ⟪Ω, B Ω⟫_ℂ‖ ≤ K * (θ / (a * C A)) * Y.card * ‖B‖
  dynamics : ∀ Y, ∀ B ∈ (quarkNet b o (hypercubicTorus L dim) rk).region Y, ∀ s : ℝ, 0 ≤ s →
    ‖⟪Φ, heisenberg (torusEnergy n C f a M) hHs s B Φ⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤
      K * (Y.card + 1) ^ 2 * (θ * s) * (1 + w * s) ^ dim *
        Real.exp (-(c * min (M / (a * C A)) (a * C A / θ))) * ‖B‖
  quarks : ∀ s : ℝ, 0 ≤ s → ∀ v, ∑' z, quarkCount f v (z (.inr v)).2 *
    ‖propagator (torusEnergy n C f a M) hHs s Φ z‖ ^ 2 ≤
      K * (θ / (a * C A) + θ * s * (1 + w * s) ^ dim *
        Real.exp (-(c * min (M / (a * C A)) (a * C A / θ))))
  flux : ∀ s : ℝ, 0 ≤ s → ∀ e : (Fin dim → ZMod L) × Fin dim, ∀ J : ι,
    (J = A ∧ (∃ k, torusString x₀ ν ℓ k = e) ∨ J = o.1 ∧ ∀ k, torusString x₀ ν ℓ k ≠ e) →
    ∑' z, {z : TorusSite dim L → (Σ J, d J × d J) × Finset n | (z (.inl e)).1.1 ≠ J}.indicator 1 z *
        ‖propagator (torusEnergy n C f a M) hHs s Φ z‖ ^ 2 ≤
      K * (θ / (a * C A) + θ * s * (1 + w * s) ^ dim *
        Real.exp (-(c * min (M / (a * C A)) (a * C A / θ))))

/-- The lifetime of the string, with a speed that contains the unit of the energies. -/
private theorem exists_isMetastableString_aux [Nonempty n] (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hUl : IsUnitaryLink b h (linkU D) (linkUrev D)) (hb : IsIrrepBasis R b)
    (hdet : ∀ g, (D g).det = 1) (hO : IsTrivialIrrep R o.1) (hC₀ : C o.1 = 0) (hA : 0 < C A)
    (hC : ∀ J, J ≠ o.1 → C A ≤ C J) (hz : ∀ J, R.rep J z₀ = (χ J : ℂ) • 1) (hχ : χ A ≠ 1)
    {t : (Fin dim → ZMod L) × Fin dim → ℂ}
    {β : (Fin dim → ZMod L) × {μν : Fin dim × Fin dim // μν.1 < μν.2} → ℂ} {a M θ : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hθ : 0 < θ) (ht : ∀ e, ‖t e‖ ≤ θ) (hβ : ∀ p, ‖β p‖ ≤ θ)
    (hθa : 2400 * torusStrength (Fintype.card n) dim * θ ≤ a * C A)
    (f : (Fin dim → ZMod L) → Bool) (rk : (Fin dim → ZMod L) ↪ ℕ) (x₀ : Fin dim → ZMod L)
    (ν : Fin dim) {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : 2 * ℓ < L) {u u' : d A → ℂ}
    (hu : u ≠ 0) (hu' : u' ≠ 0)
    {Hint : ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset n)}
    (hHint : Hint = ∑ i, quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i)
    (hHs : IsSelfAdjoint Hint) :
    ∃ Φ, IsMetastableString R b C o A f rk x₀ ν ℓ u u' a M θ
      (filterSpeed (12 * dim ^ 2) 4 (2 * Fintype.card n * θ))
      (1 / (4800 * torusStrength (Fintype.card n) dim))
      (Fintype.card n * (16 * torusStrength (Fintype.card n) dim +
        648 * torusStrength (Fintype.card n) dim * ((dim + 1) * 4 ^ dim) *
          (1 + 4 * (12 * dim ^ 2 : ℕ) * shellSum dim))) hHs Φ := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have hM' := (MatterLattice.isFermionMatter_fock_lattice (V := Fin dim → ZMod L) hU).unitary
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin dim → ZMod L) hU
  have hdim : 0 < dim := Fin.pos ν
  have hac : 0 < a * C A := mul_pos ha hA
  set N := Fintype.card n with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  set k := torusStrength N dim with hk
  have hd1 : (1 : ℝ) ≤ ((12 * dim ^ 2 : ℕ) : ℝ) := by
    have : 0 < dim ^ 2 := pow_pos hdim 2
    exact_mod_cast (by omega : 1 ≤ 12 * dim ^ 2)
  have hk1 : 1 ≤ k := by
    rw [hk, torusStrength]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd1 (Real.one_le_exp (by positivity))) (by linarith)
  have hk0 : 0 < k := by linarith
  have hS := shellSum_nonneg dim
  -- the reference
  have hE := isStringEnergy_quarks (V := Fin dim → ZMod L) hdet hO hC₀ hA hC hz hχ f
  have hp := isStringPath_torus x₀ ν (r := ℓ) (by omega : ℓ < L)
  have hstr := isStraightString_torus ℂˣ x₀ ν hℓL
  obtain ⟨Ω, hΩ, hΩs, hΩr⟩ := exists_pathState (μ₀ := (∅ : Finset n)) hl hr hM' hb hp hO
    hE.charge hℓ hu hu'
  have hv0 : torusStringVertex x₀ ν ℓ 0 = x₀ := by simp [torusStringVertex]
  have hvl : torusStringVertex x₀ ν ℓ (Fin.last ℓ) = x₀ + Pi.single ν (ℓ : ZMod L) := by
    simp [torusStringVertex]
  rw [hv0, hvl] at hΩs
  have hR := isGappedReference_string (rk := rk) (M := M) hE hl hr hM' hb hp hstr ha hΩ hΩr
    fun k l hkl g ↦ hΩs.fixed _
      (fun h0 ↦ Fin.succ_ne_zero k (hp.injective (h0.trans hv0.symm)))
      (fun h0 ↦ (Fin.castSucc_lt_last l).ne
        (hkl.symm.trans (hp.injective (h0.trans hvl.symm)))) g
  -- the interaction
  let Ψ : (quarkNet (n := n) b o (hypercubicTorus L dim) rk).Interaction
      (fermionSites (hypercubicSquares L dim)) :=
    ⟨quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk,
      quarkTerm_mem_quarkNet hU hl hr hUl⟩
  have hUn : Ψ.IsUniform (12 * dim ^ 2) 4 (2 * N * θ) :=
    { isSelfAdjoint_term := fun i ↦ hF.isSelfAdjoint hUl rk i
      bound_nonneg := by positivity
      norm_term_le := hF.norm_fermionCoupling_le' (Λ := hypercubicTorus L dim)
        (plaq := hypercubicSquares L dim) hUl rk hβ ht
      finite_setOf_mem := fun _ ↦ Set.toFinite _
      ncard_le := fun v ↦ by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
        exact (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi ↦
          fermionSites_subset_quarkSites i hi)).trans (card_filter_quarkSites_torus_le v)
      card_le := card_fermionSites_le card_links_hypercubicSquares }
  have hJ₁ : ((12 * dim ^ 2 : ℕ) : ℝ) * Real.exp (4 : ℕ) * (2 * N * θ) = k * θ := by
    rw [hk, torusStrength]; ring
  obtain ⟨Φ, hΦ, hΦd, hΦW, hclose, hdyn⟩ := hR.exists_metastable hUn (by positivity) (by positivity)
    (by rw [hJ₁]; linarith) (isOnSite_quarkNet hU hl hr hb) (Cn := fun _ ↦ True)
    (fun _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (m := ⌊M / (a * C A)⌋₊)
    fun Z hZ _ ↦ by
      have h1 : stringCard (torusString x₀ ν ℓ) Z ≤ Z.card := by
        refine Finset.card_le_card_of_injOn (fun k ↦ .inl (torusString x₀ ν ℓ k))
          (fun k hk ↦ (Finset.mem_filter.1 hk).2) fun k _ l _ hkl ↦
            hp.link_injective (Sum.inl_injective hkl)
      have h2 : ((stringCard (torusString x₀ ν ℓ) Z + 1 : ℕ) : ℝ) ≤ M / (a * C A) :=
        (Nat.cast_le.2 (by omega)).trans (Nat.floor_le (by positivity))
      rw [le_div_iff₀ hac] at h2
      push_cast at h2
      linarith
  rw [hJ₁] at hclose hdyn
  set w := filterSpeed (12 * dim ^ 2) 4 (2 * N * θ) with hw
  have hw0 : 0 ≤ w := (filterSpeed_pos (by positivity) _ _).le
  set X := Real.exp (-(1 / (4800 * k) * min (M / (a * C A)) (a * C A / θ))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hε := exp_min_le (g := a * C A) (by positivity : 0 ≤ M / (a * C A))
    (Nat.lt_floor_add_one _).le hθ hk1 rfl hac
  set K₁ : ℝ := 162 * k * ((dim + 1) * 4 ^ dim) * (1 + 4 * (12 * dim ^ 2 : ℕ) * shellSum dim)
    with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hloc : localDynamics (torusEnergy (d := d) n C f a M) hUn.isSelfAdjoint_term Finset.univ =
      heisenberg (torusEnergy n C f a M) hHs := heisenberg_congr _ (by rw [hHint]; rfl) _ _
  -- the change of the means
  have hdyn' : ∀ Y, ∀ B ∈ (quarkNet b o (hypercubicTorus L dim) rk).region Y, ∀ s : ℝ, 0 ≤ s →
      ‖⟪Φ, heisenberg (torusEnergy n C f a M) hHs s B Φ⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤
        K₁ * (Y.card + 1) ^ 2 * (θ * s) * (1 + w * s) ^ dim * X * ‖B‖ := fun Y B hB s hs ↦ by
    have h1 := hdyn Y B hB (Y.card * ((dim + 1) * 2 ^ dim)) dim (by positivity)
      (card_union_ball_hypercubicTorus_le Y) s hs
    rw [hloc] at h1
    exact h1.trans (dynamics_sizes hk0.le hθ.le (Real.exp_pos _).le hε (Nat.cast_nonneg _) hw0 hs hS
      (Nat.cast_nonneg _) (norm_nonneg _))
  set K₂ : ℝ := 16 * k + 648 * k * ((dim + 1) * 4 ^ dim) *
    (1 + 4 * (12 * dim ^ 2 : ℕ) * shellSum dim) with hK₂
  have hK₂1 : K₂ = 16 * k + 4 * K₁ := by rw [hK₂, hK₁]; ring
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂1]; positivity
  -- the observables that vanish in the bare string
  have hobs : ∀ (u : TorusSite dim L) {g : (TorusSite dim L → (Σ J, d J × d J) × Finset n) → ℝ},
      (∀ z, |g z| ≤ 1) → (∀ z w, SameSector (quarkCount f) z w → g z = g w) →
      (∀ z w : TorusSite dim L → (Σ J, d J × d J) × Finset n, z u = w u → g z = g w) →
      (∀ z, IsRefOn o ∅ (quarkFilling n f) A (torusString x₀ ν ℓ) Finset.univ z → g z = 0) →
      ∀ s : ℝ, 0 ≤ s →
      ∑' z, g z * ‖propagator (torusEnergy n C f a M) hHs s Φ z‖ ^ 2 ≤
        K₂ * (θ / (a * C A) + θ * s * (1 + w * s) ^ dim * X) := by
    intro u g hg hgS hgu hg0 s hs
    have hmem : mulOp g 1 hg ∈ (quarkNet b o (hypercubicTorus L dim) rk).region {u} :=
      mulOp_mem_quarkNet hU hl hr hb hg hgS fun z w hzw ↦
        hgu z w (hzw u (Finset.mem_singleton_self u))
    have h1 := hclose _ _ hmem
    have h2 := hdyn' _ _ hmem s hs
    have h3 := norm_mulOp_le g 1 hg zero_le_one
    have h4 : mulOp g 1 hg Ω = 0 := by
      rw [mulOp_apply_eq_zero_iff]
      exact fun z hz ↦ by_contra fun h0 ↦ hz (hg0 z (hΩr z h0))
    rw [h4, inner_zero_right, sub_zero, Finset.card_singleton, Nat.cast_one, mul_one] at h1
    rw [Finset.card_singleton, Nat.cast_one] at h2
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, tsum_propagator_eq hHs hg]
    have hws : 0 ≤ w * s := mul_nonneg hw0 hs
    have h5 : K₁ * (1 + 1) ^ 2 * (θ * s) * (1 + w * s) ^ dim * X * ‖mulOp g 1 hg‖ ≤
        K₁ * (1 + 1) ^ 2 * (θ * s) * (1 + w * s) ^ dim * X * 1 := by gcongr
    have h6 : 16 * (k * θ / (a * C A)) * ‖mulOp g 1 hg‖ ≤ 16 * (k * θ / (a * C A)) * 1 := by
      gcongr
    refine ((norm_le_norm_sub_add _ _).trans (add_le_add (h2.trans h5) (h1.trans h6))).trans ?_
    have h7 : 0 ≤ θ / (a * C A) := by positivity
    have h8 : 0 ≤ θ * s * (1 + w * s) ^ dim * X := by positivity
    rw [hK₂1]
    calc _ = 4 * K₁ * (θ * s * (1 + w * s) ^ dim * X) + 16 * k * (θ / (a * C A)) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg hK₁0 h7, mul_nonneg hk0.le h8]
  refine ⟨Φ, hΦ, hΦd, mem_idleSubmodule.1 (hΦW (idleSubmodule o ∅) isClosed_idleSubmodule
    (fun Z T hT ψ hψ ↦ apply_mem_idleSubmodule hT hψ) (mem_idleSubmodule.2 fun z hz u ↦ ?_)), ?_,
    ⟨Ω, hΩ, hΩs, hΩr, fun Y B hB ↦ (hclose Y B hB).trans ?_⟩,
    fun Y B hB s hs ↦ (hdyn' Y B hB s hs).trans ?_, fun s hs v ↦ ?_,
    fun s hs e J hJ ↦ ?_⟩
  · rcases u with e | v
    · exact (hΩr z hz).idle e (Finset.mem_univ _)
    · exact congrArg Prod.fst ((hΩr z hz).site v (Finset.mem_univ _))
  · let W := chargePairSpace R b (FermionFock.basis n) (hypercubicTorus L dim)
      (fun _ ↦ FermionFock.matter D) A x₀ (x₀ + Pi.single ν (ℓ : ZMod L)) u u'
    have hW : Ω ∈ W := hΩs
    exact hΦW W isClosed_chargePairSpace
      (fun Z T hT ψ hψ ↦ apply_mem_chargePairSpace (mem_gaugeEvenNet.1 hT).2.1 hψ) hW
  · have h1 : 16 * k ≤ N * K₂ :=
      (by rw [hK₂1]; linarith : 16 * k ≤ K₂).trans (le_mul_of_one_le_left hK₂0 hN1)
    rw [mul_div_assoc, ← mul_assoc 16 k]
    gcongr
  · have hws : 0 ≤ w * s := mul_nonneg hw0 hs
    have h1 : K₁ ≤ N * K₂ := by
      have : K₁ ≤ K₂ := by rw [hK₂1]; linarith [mul_nonneg hk0.le (by norm_num : (0 : ℝ) ≤ 16)]
      exact this.trans (le_mul_of_one_le_left hK₂0 hN1)
    gcongr
  · -- the quarks
    have hN0 : (0 : ℝ) < N := by linarith
    have h1 := hobs (.inr v) (g := fun z ↦ (N : ℝ)⁻¹ * quarkCount f v (z (.inr v)).2)
      (fun z ↦ ?_) (fun z z' hz ↦ by simp only [hz.matter v]) (fun z z' hz ↦ by rw [hz])
      (fun z hz ↦ by rw [hz.site v (Finset.mem_univ _), hE.matter_ref, mul_zero]) s hs
    · simp only [mul_assoc _ (quarkCount _ _ _)] at h1
      rw [tsum_mul_left, inv_mul_le_iff₀ hN0, ← mul_assoc] at h1
      exact h1
    · have h2 : 0 ≤ quarkCount f v (z (.inr v)).2 := quarkDefect_nonneg _ _
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hN0.le) h2), inv_mul_le_iff₀ hN0, mul_one]
      exact quarkCount_le _ _ _
  · -- the flux
    have hws : 0 ≤ w * s := mul_nonneg hw0 hs
    refine (hobs (.inl e) (fun z ↦ ?_) (fun z z' hz ↦ ?_) (fun z z' hz ↦ ?_) (fun z hz ↦ ?_) s
      hs).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK₂0 hN1) (by positivity))
    · by_cases h0 : z ∈ {z : TorusSite dim L → (Σ J, d J × d J) × Finset n |
          (z (.inl e)).1.1 ≠ J}
      · rw [Set.indicator_of_mem h0]; simp
      · rw [Set.indicator_of_notMem h0]; simp
    · simp only [Set.indicator, Set.mem_ofPred_eq, hz.link e, Pi.one_apply]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hz, Pi.one_apply]
    · refine Set.indicator_of_notMem (s := {z : TorusSite dim L → (Σ J, d J × d J) × Finset n |
        (z (.inl e)).1.1 ≠ J}) (fun h0 ↦ h0 ?_) _
      rcases hJ with ⟨rfl, k, rfl⟩ | ⟨rfl, h1⟩
      · exact hz.on k (Finset.mem_univ _)
      · exact hz.off e (Finset.mem_univ _) h1

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The terms of the interaction are linear in the couplings. -/
theorem quarkTerm_const_mul (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b h (linkU D) (linkUrev D)) (z : ℝ)
    (t : (Fin dim → ZMod L) × Fin dim → ℂ)
    (β : (Fin dim → ZMod L) × {μν : Fin dim × Fin dim // μν.1 < μν.2} → ℂ)
    (rk : (Fin dim → ZMod L) ↪ ℕ)
    (i : ((Fin dim → ZMod L) × {μν : Fin dim × Fin dim // μν.1 < μν.2}) ⊕
      ((Fin dim → ZMod L) × Fin dim)) :
    quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) (fun p ↦ (z : ℂ) * β p)
      (fun e ↦ (z : ℂ) * t e) rk i =
      (z : ℂ) • quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i := by
  have h1 := (MatterLattice.isFermionMatter_fock_lattice (V := Fin dim → ZMod L)
    hU).isL2Bounded_smul_add (Λ := hypercubicTorus L dim) (plaq := hypercubicSquares L dim) hUl rk
      (Sum.elim β t i) i
  rcases i with p | e <;>
  · rw [quarkTerm, quarkTerm, fermionCoupling, fermionCoupling, LocalCutoff.hermitianTerm,
      LocalCutoff.hermitianTerm]
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 ⊢
    rw [← extendL2_smul h1, smul_add, smul_smul, smul_smul, star_mul', Complex.star_def,
      Complex.conj_ofReal]

/-- **A straight string of flux on the torus is metastable**, for a compact gauge group with
matrices of determinant one and a central element `z₀` that acts nontrivially in the representation
`A` of the least positive electric energy. The speed is a constant times `θ`. -/
theorem exists_isMetastableString [Nonempty n] (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hUl : IsUnitaryLink b h (linkU D) (linkUrev D)) (hb : IsIrrepBasis R b)
    (hdet : ∀ g, (D g).det = 1) (hO : IsTrivialIrrep R o.1) (hC₀ : C o.1 = 0) (hA : 0 < C A)
    (hC : ∀ J, J ≠ o.1 → C A ≤ C J) (hz : ∀ J, R.rep J z₀ = (χ J : ℂ) • 1) (hχ : χ A ≠ 1)
    {t : (Fin dim → ZMod L) × Fin dim → ℂ}
    {β : (Fin dim → ZMod L) × {μν : Fin dim × Fin dim // μν.1 < μν.2} → ℂ} {a M θ : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hθ : 0 < θ) (ht : ∀ e, ‖t e‖ ≤ θ) (hβ : ∀ p, ‖β p‖ ≤ θ)
    (hθa : 2400 * torusStrength (Fintype.card n) dim * θ ≤ a * C A)
    (f : (Fin dim → ZMod L) → Bool) (rk : (Fin dim → ZMod L) ↪ ℕ) (x₀ : Fin dim → ZMod L)
    (ν : Fin dim) {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : 2 * ℓ < L) {u u' : d A → ℂ}
    (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hHs : IsSelfAdjoint
      (∑ i, quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i)) :
    ∃ Φ, IsMetastableString R b C o A f rk x₀ ν ℓ u u' a M θ
      (filterSpeed (12 * dim ^ 2) 4 (2 * Fintype.card n) * θ)
      (1 / (4800 * torusStrength (Fintype.card n) dim))
      (Fintype.card n * (16 * torusStrength (Fintype.card n) dim +
        648 * torusStrength (Fintype.card n) dim * ((dim + 1) * 4 ^ dim) *
          (1 + 4 * (12 * dim ^ 2 : ℕ) * shellSum dim))) hHs Φ := by
  classical
  have hθn := hθ.ne'
  have hθ' : 0 ≤ θ⁻¹ := (inv_pos.2 hθ).le
  have hle : ∀ z : ℂ, ‖z‖ ≤ θ → ‖((θ⁻¹ : ℝ) : ℂ) * z‖ ≤ 1 := fun z hz ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ', inv_mul_le_iff₀ hθ, mul_one]
    exact hz
  have hsum : ∑ i, quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i =
      (θ : ℂ) • ∑ i, quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim)
        (fun p ↦ ((θ⁻¹ : ℝ) : ℂ) * β p) (fun e ↦ ((θ⁻¹ : ℝ) : ℂ) * t e) rk i := by
    simp only [quarkTerm_const_mul hU hUl]
    rw [← Finset.smul_sum, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hθn, Complex.ofReal_one,
      one_smul]
  have hHs' : IsSelfAdjoint (∑ i, quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim)
      (fun p ↦ ((θ⁻¹ : ℝ) : ℂ) * β p) (fun e ↦ ((θ⁻¹ : ℝ) : ℂ) * t e) rk i) :=
    isSelfAdjoint_sum _ fun i _ ↦
      (MatterLattice.isFermionMatter_fock_lattice (V := Fin dim → ZMod L) hU).isSelfAdjoint hUl rk i
  have hd : ∀ z : TorusSite dim L → (Σ J, d J × d J) × Finset n, torusEnergy n C f a M z =
      θ * torusEnergy n C f (a / θ) (M / θ) z := fun z ↦ by
    simp only [MatterLattice.latticeEnergy, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by field_simp)
      (Finset.sum_congr rfl fun _ _ ↦ by field_simp)
  obtain ⟨Φ, H⟩ := exists_isMetastableString_aux hU hl hr hUl hb hdet hO hC₀ hA hC hz hχ
    (div_pos ha hθ) (div_nonneg hM hθ.le) one_pos (fun e ↦ hle _ (ht e)) (fun p ↦ hle _ (hβ p))
    (by rw [div_mul_eq_mul_div, le_div_iff₀ hθ, mul_one]; exact hθa) f rk x₀ ν hℓ hℓL hu hu' rfl
    hHs'
  have h1 : M / θ / (a / θ * C A) = M / (a * C A) := by
    rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hθn]
  have h2 : a / θ * C A / 1 = a * C A / θ := by rw [div_one, div_mul_eq_mul_div]
  have h3 : 1 / (a / θ * C A) = θ / (a * C A) := by rw [div_mul_eq_mul_div, one_div_div]
  refine ⟨Φ, H.norm_eq_one, ?_, H.idle, H.chargePair, ?_, fun Y B hB s hs ↦ ?_, fun s hs v ↦ ?_,
    fun s hs e J hJ ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := H.domain
    refine ⟨(θ : ℂ) • φ, fun z ↦ ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hφ, hd]
    push_cast
    ring
  · have h4 := H.near
    rwa [h3] at h4
  · have h4 := H.dynamics Y B hB (θ * s) (by positivity)
    rw [h1, h2, one_mul, mul_one, ← mul_assoc (filterSpeed _ _ _) θ s] at h4
    rwa [heisenberg_smul hd hsum hHs' hHs]
  · have h4 := H.quarks (θ * s) (by positivity) v
    rw [h1, h2, h3, one_mul, mul_one, ← mul_assoc (filterSpeed _ _ _) θ s] at h4
    simpa only [propagator_smul hd hsum hHs' hHs] using h4
  · have h4 := H.flux (θ * s) (by positivity) e J hJ
    rw [h1, h2, h3, one_mul, mul_one, ← mul_assoc (filterSpeed _ _ _) θ s] at h4
    simpa only [propagator_smul hd hsum hHs' hHs] using h4

end Torus

/-! ### The gauge group `SU(N)` -/

/-- **The centre of `SU(N)` in the irreducible representations.** There is an element of the group
that acts as a number in every irreducible representation, and this number is not one in the
representations equivalent to the fundamental one. -/
theorem exists_centralNumbers {N : ℕ} (hN : 2 ≤ N) {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) :
    ∃ (z₀ : specialUnitaryGroup (Fin N) ℂ) (χ : ι → ℂˣ),
      (∀ J, R.rep J z₀ = (χ J : ℂ) • 1) ∧ ∀ A,
        Nonempty ((mulVecRepresentation (specialUnitaryHom (Fin N))).Equiv
          (mulVecRepresentation (R.rep A))) → χ A ≠ 1 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  obtain ⟨z, hz, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup (Fin N)
  have h1 : ∀ J, ∃ c : ℂˣ, R.rep J z = (c : ℂ) • 1 := fun J ↦ by
    have := R.irreducible J
    obtain ⟨c, hc⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep J) (X := R.rep J z)
      fun h ↦ by rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz h]
    have h2 : R.rep J z = c • 1 := by rw [← hc, scalar_apply, smul_one_eq_diagonal]
    obtain ⟨i⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h3 : R.rep J z * R.rep J z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [h2, zero_smul, zero_mul] at h3
      exact zero_ne_one (congrFun (congrFun h3 i) i |>.trans (one_apply_eq i))
    exact ⟨Units.mk0 c hc0, h2⟩
  choose χ hχ using h1
  refine ⟨z, χ, hχ, ?_⟩
  rintro A ⟨φ⟩ hA
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : Fin N → ℂ)
  have h3 : φ (mulVecRepresentation (specialUnitaryHom (Fin N)) z v) =
      mulVecRepresentation (R.rep A) z (φ v) :=
    LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' z) v
  have h4 : mulVecRepresentation (specialUnitaryHom (Fin N)) z v = ζ • v := by
    change specialUnitaryHom (Fin N) z *ᵥ v = _
    rw [hzζ, smul_mulVec, one_mulVec]
  have h5 : mulVecRepresentation (R.rep A) z (φ v) = φ v := by
    change R.rep A z *ᵥ φ v = _
    rw [hχ, hA, Units.val_one, one_smul, one_mulVec]
  rw [h4, map_smul, h5] at h3
  have h6 : (ζ - 1) • φ v = 0 := by rw [sub_smul, one_smul, h3, sub_self]
  rcases smul_eq_zero.1 h6 with h7 | h7
  · exact hζ (sub_eq_zero.1 h7)
  · exact hv (φ.toLinearEquiv.map_eq_zero_iff.1 h7)

/-- **The string of flux of `SU(N)` is metastable in every space dimension.** Let `N ≥ 2` and
`D ≥ 1`, and let `R` be a complete family of irreducible unitary representations of `SU(N)`. There
are the representation basis `b` of the states of a link, which diagonalizes the electric energy, a
label `A` of the fundamental representation, and constants `x₀ > 0`, `c > 0` and `v, K ≥ 0`, with
the following property.

Consider the torus `(ℤ/L)^D` and one species of staggered fermions, with the Hamiltonian

`H = a ∑_e E_e² + M ∑_v n_v + ∑_e (t_e ψ† U_e ψ + h.c.) + ∑_p (β_p tr U_p + h.c.)`,

where `n_v` is the number of quarks at `v`, and with static charges in the fundamental
representation and its conjugate at `x` and `x + ℓ e_ν`, where `0 < ℓ < L / 2`. Let
`|t_e|, |β_p| ≤ θ` with `0 < θ ≤ x₀ a C_F`, and let `M ≥ 0`. Then there is a unit vector `Φ` in the
sector of the static charges such that for all times `s ≥ 0`, with
`X = e^{-c min(M / (a C_F), a C_F / θ)}`

* `Φ` is close to the bare straight string for local observables, up to `K θ / (a C_F)`;
* the mean number of quarks at every vertex, and the probability that a link has another
  representation than in the straight string (`A` on the segment, trivial outside), are at most
  `K (θ / (a C_F) + θ s (1 + v θ s)^D X)`;
* the mean of a gauge-invariant even operator `B` on a set `Y` of links and vertices changes by at
  most `K (|Y| + 1)² θ s (1 + v θ s)^D X ‖B‖`.

The constants do not depend on `ℓ` and `L`, and there is no cutoff of the electric field. The
condition `0 ≤ M` is enough, but for `M` of the order of `a C_F` or less the bound says nothing for
times longer than `1 / θ`. The time in which the bounds are small is exponentially long if both
`M / (a C_F)` and `a C_F / θ` are large.

**What is not covered**: a quench from the bare string, static charges that do not lie on a line
parallel to an axis, the electric energy itself, which is not bounded, and an upper bound of the
lifetime.

The hypothesis `hHs` always holds, by
`LGT.YangMills.isSelfAdjoint_sum_quarkTerm`. -/
theorem exists_metastable_string_specialUnitary {N dim : ℕ} (hN : 2 ≤ N) (hdim : 0 < dim)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (A : ι), IsIrrepBasis R b ∧
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
        (fun k ↦ C k.1) o (fundamentalCasimir (Fin N)) ∧
      Nonempty ((mulVecRepresentation (specialUnitaryHom (Fin N))).Equiv
        (mulVecRepresentation (R.rep A))) ∧ C A = fundamentalCasimir (Fin N) ∧
      ∃ x₀ c v K : ℝ, 0 < x₀ ∧ 0 < c ∧ 0 ≤ v ∧ 0 ≤ K ∧ ∀ {L ℓ : ℕ} [NeZero L] {a M θ : ℝ}
        {t : (Fin dim → ZMod L) × Fin dim → ℂ}
        {β : (Fin dim → ZMod L) × {μν : Fin dim × Fin dim // μν.1 < μν.2} → ℂ},
        0 < ℓ → 2 * ℓ < L → 0 < a → 0 ≤ M → 0 < θ → θ ≤ x₀ * (a * fundamentalCasimir (Fin N)) →
        (∀ e, ‖t e‖ ≤ θ) → (∀ p, ‖β p‖ ≤ θ) →
        ∀ (f : (Fin dim → ZMod L) → Bool) (rk : (Fin dim → ZMod L) ↪ ℕ) (x : Fin dim → ZMod L)
          (ν : Fin dim) {u u' : d A → ℂ}, u ≠ 0 → u' ≠ 0 → ∀
          (hHs : IsSelfAdjoint (∑ i, quarkTerm (n := Fin N) b (hypercubicTorus L dim)
            (hypercubicSquares L dim) β t rk i)),
          ∃ Φ, IsMetastableString R b C o A f rk x ν ℓ u u' a M θ
            (v * θ) c K hHs Φ := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  classical
  have hgap := hasLinkGap_specialUnitary hT
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  obtain ⟨b, C, l, o, hb, hlb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT hgap
  obtain ⟨A, hA, hCA⟩ := exists_fundamental_irrep R hb hT hlb.casimir_eq
  obtain ⟨z₀, χ, hz, hχ⟩ := exists_centralNumbers hN R
  have hle : ∀ J, J ≠ o.1 → C A ≤ C J := fun J hJ ↦ by
    obtain ⟨i⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    rw [hCA]
    exact hlb.le_ev ⟨J, i, i⟩ fun h ↦ hJ (by rw [← h])
  have hk : 0 < torusStrength N dim := by
    have h1 : 0 < 12 * dim ^ 2 := by positivity
    have h2 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [torusStrength]
    positivity
  have hS := shellSum_nonneg dim
  have hCF : 0 < C A := by rw [hCA]; exact hgap.pos
  refine ⟨b, C, o, A, hb, hlb, hA, hCA, 1 / (2400 * torusStrength N dim),
    1 / (4800 * torusStrength N dim), filterSpeed (12 * dim ^ 2) 4 (2 * N),
    N * (16 * torusStrength N dim +
      648 * torusStrength N dim * ((dim + 1) * 4 ^ dim) *
        (1 + 4 * (12 * dim ^ 2 : ℕ) * shellSum dim)), by positivity, by positivity,
    (filterSpeed_pos (by positivity) _ _).le, by positivity,
    fun {L ℓ _ a M θ t β} hℓ hℓL ha hM hθ hθx ht hβ f rk x ν u u' hu hu' hHs ↦ ?_⟩
  have h1 := exists_isMetastableString (C := C) (A := A) (o := o)
    specialUnitaryHom_mem_unitaryGroup
    (fun g ↦ (hlb.isAdjoint_translations g).1) (fun g ↦ (hlb.isAdjoint_translations g).2)
    (isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup μ hT
      hlb.haarInner_eq hgap.pos hlb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hC i j, coeffInv_mem_casimirCutoff hC i j⟩)
    hb (fun g ↦ (mem_specialUnitaryGroup_iff.1 g.property).2)
    (isTrivialIrrep_of_eq_algebraMap hb hlb.vacuum) hl.energy_vacuum hCF hle hz
    (hχ A hA) ha hM hθ ht hβ (by
      rw [← hCA, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hθx
      rw [Fintype.card_fin]
      linarith) f rk x ν hℓ hℓL hu hu' hHs
  rwa [Fintype.card_fin] at h1

end YangMills

end LGT

end
