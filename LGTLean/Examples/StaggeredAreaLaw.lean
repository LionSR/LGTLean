/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MassiveQuarkAreaLaw
import LGTLean.Examples.StaggeredHoles

/-!
# The area law for staggered quarks of every bounded mass at strong coupling

The Kogut–Susskind Hamiltonian for `SU(N)`, `N ≥ 3`, with one species of staggered fermions on the
square torus, without a truncation of the links. `θ` is the size of the hopping amplitudes, `a E²`
the electric energy of a link, and the coefficients of the plaquettes are at most `K θ`.

`LGT.YangMills.exists_areaLaw_staggered_squareTorus`: **for `θ ≤ x₀ a` the Hamiltonian has a gap
above one or two low states, and these states satisfy the area law, for every mass `0 ≤ m ≤ m₁`**,
with constants that depend neither on the size of the torus nor on the mass. It joins three
theorems for one basis of the states of a link:

* `m = 0`: `LGT.YangMills.IsQuarkLinkBasis.exists_areaLaw_massless_squareTorus`;
* `0 < m ≤ x₁ θ`: `LGT.YangMills.IsQuarkLinkBasis.exists_areaLaw_mass_squareTorus`;
* `x₁ θ ≤ m ≤ m₁`: `LGT.YangMills.IsLinkBasis.exists_areaLaw_large_mass`, the theorem on light
  quarks in the occupation numbers of the fermions. Here the amplitudes and the coefficients of the
  plaquettes are assumed to be periodic.

`x₀` does not depend on the bound `m₁`. The constant of the area law does, and it depends on the
period.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.TorusFolding
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterLattice MatterSites

/-- **The entropy does not change with a phase of the state.** -/
theorem MatterSites.fermionEntropy_smul {κ m V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Λ : Lattice V E) (q : V → m → ℂ) (r : V ↪ ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    (Ψ : ConfigL2 (E ⊕ V) (κ × m)) (A : Finset V) :
    fermionEntropy Λ q r (z • Ψ : ConfigL2 (E ⊕ V) (κ × m)) A = fermionEntropy Λ q r Ψ A := by
  rw [fermionEntropy, fermionEntropy, BoxEntropy.configEntropy, BoxEntropy.configEntropy,
    SiteEntropy.entanglementEntropy, SiteEntropy.entanglementEntropy]
  refine iSup_congr fun k ↦ iSup_congr fun l ↦ iSup_congr fun f ↦ iSup_congr fun g ↦
    congrArg _ ?_
  refine Eq.trans (congrArg SiteEntropy.weightedEntropy ?_)
    ((SiteEntropy.weightedEntropy_smul_complex z _).trans (by rw [hz, one_pow, one_mul]))
  ext i j
  simp only [BoxEntropy.splitMatrix, Matrix.of_apply, Matrix.smul_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- A two-colouring of the square torus has every even period. -/
theorem twoColouring_add_nsmul {L : ℕ} [NeZero L] {s : ZMod L × ZMod L → Bool}
    (hs : ∀ e, s ((squareTorus L).dst e) = !s ((squareTorus L).src e)) {ℓ : ℕ} (hℓ : Even ℓ)
    (w v : ZMod L × ZMod L) : s (v + ℓ • w) = s v := by
  have h1 : ∀ u : ZMod L × ZMod L, ∃ c : Bool, ∀ v, s (v + u) = (c ^^ s v) := by
    have hadd : ∀ u u' : ZMod L × ZMod L, (∃ c : Bool, ∀ v, s (v + u) = (c ^^ s v)) →
        (∃ c : Bool, ∀ v, s (v + u') = (c ^^ s v)) →
          ∃ c : Bool, ∀ v, s (v + (u + u')) = (c ^^ s v) := by
      rintro u u' ⟨c, hc⟩ ⟨c', hc'⟩
      refine ⟨c' ^^ c, fun v ↦ ?_⟩
      rw [← add_assoc, hc', hc, Bool.xor_assoc]
    have hnsmul : ∀ u : ZMod L × ZMod L, (∃ c : Bool, ∀ v, s (v + u) = (c ^^ s v)) →
        ∀ k : ℕ, ∃ c : Bool, ∀ v, s (v + k • u) = (c ^^ s v) := by
      intro u hu k
      induction k with
      | zero => exact ⟨false, fun v ↦ by simp⟩
      | succ k ih =>
        rw [succ_nsmul]
        exact hadd _ _ ih hu
    intro u
    have h2 : u = u.1.val • ((1, 0) : ZMod L × ZMod L) + u.2.val • ((0, 1) : ZMod L × ZMod L) := by
      ext <;> simp [ZMod.natCast_zmod_val]
    rw [h2]
    refine hadd _ _ (hnsmul _ ⟨true, fun v ↦ ?_⟩ _) (hnsmul _ ⟨true, fun v ↦ ?_⟩ _)
    · rw [Bool.true_xor, ← hs (v, false)]
      exact congrArg s (Prod.ext rfl (add_zero _))
    · rw [Bool.true_xor, ← hs (v, true)]
      exact congrArg s (Prod.ext (add_zero _) rfl)
  obtain ⟨k, rfl⟩ := hℓ
  obtain ⟨c, hc⟩ := h1 (k • w)
  rw [add_nsmul, ← add_assoc, hc, hc, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- **The low states of staggered quarks and their entropy**, on the square torus: there are one or
two orthonormal low eigenvectors on the gauge-invariant states, all other energies are at least `Δ`
above theirs, every normalized state of their span and every normalized gauge-invariant eigenvector
whose energy is not larger than theirs has an entropy of at most `S (a' + b')` on every `a' × b'`
rectangle. -/
def HasLowStatesAreaLaw {N : ℕ} {κ : Type*}
    (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ) {L : ℕ}
    [NeZero L] (t : (ZMod L × ZMod L) × Bool → ℂ) (β : ZMod L × ZMod L → ℂ)
    (s : ZMod L × ZMod L → Bool) (r : ZMod L × ZMod L ↪ ℕ) (a m S Δ : ℝ) : Prop :=
  let F := physicalSubspace b (FermionFock.basis (Fin N)) (squareTorus L)
    (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅
  let Hint := ∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i
  ∃ (J : Type) (_ : Fintype J)
    (Ψ : J → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (Fin N)))
    (En : J → ℝ) (E₀ δ : ℝ),
    1 ≤ Fintype.card J ∧ Fintype.card J ≤ 2 ∧
    IsGappedGroundSpaceOn F
      (latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s)) Hint Ψ En E₀ δ (δ + Δ) ∧
    (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
      ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) (Fin N)) r w
          (torusRectangle s a' b') ≤ ENNReal.ofReal (S * (a' + b'))) ∧
    ∀ Ω ∈ F, ‖Ω‖ = 1 → ∀ E : ℝ, (∀ j, E ≤ En j) →
      (∀ x, latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s) x * Ω x + Hint Ω x =
        E * Ω x) →
      ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) (Fin N)) r Ω
          (torusRectangle s a' b') ≤ ENNReal.ofReal (S * (a' + b'))

section Weaken

variable {N : ℕ} {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))}
  {ev : κ → ℝ} {o : κ} {L : ℕ} [NeZero L] {t : (ZMod L × ZMod L) × Bool → ℂ}
  {β : ZMod L × ZMod L → ℂ} {s : ZMod L × ZMod L → Bool} {r : ZMod L × ZMod L ↪ ℕ}
  {a m S S' Δ Δ' : ℝ}

theorem HasLowStatesAreaLaw.mono (h : HasLowStatesAreaLaw b ev o t β s r a m S Δ) (hS : S ≤ S')
    (hΔ : Δ' ≤ Δ) : HasLowStatesAreaLaw b ev o t β s r a m S' Δ' := by
  obtain ⟨J, _, Ψ, En, E₀, δ, h1, h2, h3, h4, h5⟩ := h
  have h6 (a' b' : ℕ) : ENNReal.ofReal (S * (a' + b')) ≤ ENNReal.ofReal (S' * (a' + b')) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hS (by positivity))
  exact ⟨J, _, Ψ, En, E₀, δ, h1, h2, h3.mono le_rfl (by linarith),
    fun w hw hw1 v a' b' k1 k2 k3 k4 ↦ (h4 w hw hw1 v a' b' k1 k2 k3 k4).trans (h6 a' b'),
    fun Ω hΩ hΩ1 E hE heig v a' b' k1 k2 k3 k4 ↦
      (h5 Ω hΩ hΩ1 E hE heig v a' b' k1 k2 k3 k4).trans (h6 a' b')⟩

/-- From the entropies in the span of the low states to those of the ground states. -/
theorem IsLinkBasis.hasLowStatesAreaLaw
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    [Nontrivial (Fin N)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N))) (hT : IsColourBasis T) {J : Type} [Fintype J] [Nonempty J]
    (hJ : Fintype.card J ≤ 2)
    {Ψ : J → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (Fin N))}
    {En : J → ℝ} {E₀ δ : ℝ} (hΔ : 0 < Δ)
    (h : IsGappedGroundSpaceOn (physicalSubspace b (FermionFock.basis (Fin N)) (squareTorus L)
        (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
      (latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s))
      (∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i) Ψ En E₀ δ (δ + Δ))
    (hS : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
      ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) (Fin N)) r w
          (torusRectangle s a' b') ≤ ENNReal.ofReal (S * (a' + b'))) :
    HasLowStatesAreaLaw b ev o t β s r a m S Δ :=
  ⟨J, _, Ψ, En, E₀, δ, Fintype.card_pos, hJ, h, hS, fun Ω hΩ hΩ1 E hE heig ↦
    hS Ω (hb.mem_span_of_low_eigen hT hΔ h Ω hΩ E hE heig) hΩ1⟩

end Weaken

theorem staggeredEnergy_zero {V : Type*} (n : Type*) [Fintype n] (s : V → Bool) :
    staggeredEnergy n 0 s = fun _ _ ↦ 0 :=
  funext fun _ ↦ funext fun _ ↦ zero_mul _

/-- **The gap and the area law for staggered quarks of every bounded mass**, for `SU(N)`, `N ≥ 3`,
on the square torus at strong coupling. There is an eigenbasis `b` of the electric energy of a link,
such that for all `K ≥ 1` there is `x₀ > 0` with the following property. For all `a > 0` and
`0 < θ ≤ x₀ a`, every bound `m₁` and every even number `ℓ` there are `S ≥ 0`, `Δ > 0` and `L₀`, such
that for every multiple `L ≥ L₀` of `ℓ`, every two-colouring `s` of the `L × L` torus, **every mass
`0 ≤ m ≤ m₁`**, all real hopping amplitudes with `|t_e| = θ` and all real coefficients of the
plaquettes with `|β_p| ≤ K θ`, both with the period `ℓ`, the Hamiltonian with the staggered mass `m`
(`LGT.YangMills.staggeredEnergy`) and without truncation has one or two low states with a gap `Δ`
above them and the area law with the constant `S`
(`LGT.YangMills.HasLowStatesAreaLaw`), in particular in every ground state.

`S`, `Δ` and `L₀` depend neither on `L` nor on `m`. Nothing is assumed about the ground states. For
a mass of the other sign take the other two-colouring. The periodicity is used only for masses that
are not small. -/
theorem exists_areaLaw_staggered_squareTorus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ {K : ℝ}, 1 ≤ K → ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
        ∀ (m₁ : ℝ) (ℓ : ℕ), Even ℓ → ∃ (S Δ : ℝ) (L₀ : ℕ), 0 ≤ S ∧ 0 < Δ ∧
          ∀ (L : ℕ) [NeZero L], ℓ ∣ L → L₀ ≤ L →
          ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ}
            {s : ZMod L × ZMod L → Bool} {m : ℝ} (r : ZMod L × ZMod L ↪ ℕ),
          (∀ e, s ((squareTorus L).dst e) = !s ((squareTorus L).src e)) → 0 ≤ m → m ≤ m₁ →
          (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) → (∀ p, star (β p) = β p) →
          (∀ p, ‖β p‖ ≤ K * θ) → (∀ w v i, t (v + ℓ • w, i) = t (v, i)) →
          (∀ w v, β (v + ℓ • w) = β v) → HasLowStatesAreaLaw b ev o t β s r a m S Δ := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, hq⟩ := exists_quarkModel_specialUnitary hN μ hT
  have hb := hq.isLinkBasis
  refine ⟨κ, b, ev, o, hb, fun {K} hK ↦ ?_⟩
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨x₁, hx₁, H₁⟩ := hq.exists_areaLaw_mass_squareTorus hN hT hTh hK
  obtain ⟨x₂, hx₂, H₂⟩ := hb.exists_areaLaw_large_mass hT hTh hK hx₁
  obtain ⟨x₃, hx₃, H₃⟩ := hq.exists_areaLaw_massless_squareTorus hN hT hTh hK
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
  refine ⟨min x₁ (min x₂ x₃), lt_min hx₁ (lt_min hx₂ hx₃), fun {a θ} ha hθ hθa m₁ ℓ hℓ ↦ ?_⟩
  have hle {x : ℝ} (h : min x₁ (min x₂ x₃) ≤ x) : θ ≤ x * a :=
    hθa.trans (mul_le_mul_of_nonneg_right h ha.le)
  obtain ⟨S₁, Δ₁, L₁, hS₁, hΔ₁, H₁⟩ := H₁ ha hθ (hle (min_le_left _ _))
  obtain ⟨S₂, hS₂, H₂⟩ := H₂ ha hθ (hle ((min_le_right _ _).trans (min_le_left _ _))) m₁ ℓ
  obtain ⟨S₃, L₃, hS₃, H₃⟩ := H₃ ha hθ (hle ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨j, hj⟩ : ∃ j, j = θ ^ 2 / (a * fundamentalCasimir (Fin N)) := ⟨_, rfl⟩
  have hj0 : 0 < j := by rw [hj]; positivity
  rw [← hj] at H₃
  obtain ⟨n₁, hn₁⟩ := exists_volume 3 (w := N) hN0
  have hM : 0 < 3 / 4 * (x₁ * θ) := by positivity
  have hNj : 0 < N * j := by positivity
  refine ⟨max S₁ (max S₂ S₃), min Δ₁ (min (3 / 4 * (x₁ * θ)) (N * j)),
    max (max L₁ L₃) (max n₁ 2), hS₁.trans (le_max_left _ _), lt_min hΔ₁ (lt_min hM hNj), ?_⟩
  intro L _ hℓL hL t β s m r hs hm0 hm₁ ht hteq hβ hβle htp hβp
  have hLeven : Even L := (even_iff_two_dvd.1 hℓ).trans hℓL |> even_iff_two_dvd.2
  have hL2 : 2 ≤ L := (le_max_right n₁ 2).trans ((le_max_right _ _).trans hL)
  have hLn : n₁ ≤ L := (le_max_left n₁ 2).trans ((le_max_right _ _).trans hL)
  have hL₁ : L₁ ≤ L := (le_max_left L₁ L₃).trans ((le_max_left _ _).trans hL)
  have hL₃ : L₃ ≤ L := (le_max_right L₁ L₃).trans ((le_max_left _ _).trans hL)
  rcases hm0.eq_or_lt with rfl | hm0
  · -- no mass
    obtain ⟨s', -, H₃⟩ := H₃ L hLeven hL₃
    obtain ⟨Ψ, En, E₀, h1, h2, -⟩ := H₃ r ht hteq hβ hβle
    have hvol := hn₁ (L ^ 2) (hLn.trans (Nat.le_self_pow two_ne_zero L))
    have h3 : 18 * L ^ 2 * Real.exp (-(L ^ 2 / 2)) * j ≤ N * j := by
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hvol) hj0.le
      push_cast
      ring_nf
    rw [← staggeredEnergy_zero (Fin N) s] at h1
    have h4 := h1.mono h3 (show N * j + N * j ≤ (1 - 1 / 4) * (4 * N) * j by linarith)
    exact (hb.hasLowStatesAreaLaw hT (by simp) hNj h4 h2).mono
      ((le_max_right _ _).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  rcases le_total m (x₁ * θ) with hm | hm
  · -- a small mass
    exact HasLowStatesAreaLaw.mono (H₁ L hLeven hL₁ r hs hm0 hm ht hteq hβ hβle _ rfl _ rfl)
      (le_max_left _ _) (min_le_left _ _)
  · -- a mass that is not small
    obtain ⟨Ψ, E₀, h1, h2⟩ := H₂ hL2 hℓL r (twoColouring_add_nsmul hs hℓ) htp hβp hm hm₁
      (fun e ↦ (hteq e).le) hβle
    have h3 := (isGappedGroundSpaceOn_unit h1).mono le_rfl
      (show 0 + 3 / 4 * (x₁ * θ) ≤ 3 / 4 * (x₁ * θ) by linarith)
    refine (hb.hasLowStatesAreaLaw hT (by simp) hM h3 fun w hw hw1 v a' b' k1 k2 k3 k4 ↦ ?_).mono
      ((le_max_left _ _).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
    rw [Set.range_unique, Submodule.mem_span_singleton] at hw
    obtain ⟨z, rfl⟩ := hw
    rw [norm_smul, h1.norm_eq_one, mul_one] at hw1
    rw [fermionEntropy_smul _ _ _ hw1]
    exact h2 v a' b' k1 k2 k3 k4

end YangMills

end LGT

end
