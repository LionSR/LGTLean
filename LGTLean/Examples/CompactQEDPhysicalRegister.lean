/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPhysicalFluxTail
import LGTLean.Reduction.EigenstateCut
import LGTLean.Reduction.GroundStateExistence

/-!
# The physical ground state of compact QED on a register with Gauss' law

On every finite lattice compact QED has a normalized ground state without static charges, and in
every sector of static charges a normalized state of least energy
(`LGT.CompactQED.exists_groundState_gauss`, `LGT.CompactQED.exists_groundState_charges`).

Let every link lie in at most `n` plaquettes, each passing it at most once, and let `E₀(M)` be the
least energy of the states with `div l = 0` and `|l_e| ≤ M` on every link, the hard truncation of
the fluxes within the space of physical states. Then for `δ = 2 (e√n/(g² M))^{4M}` and `|E| δ ≤ 1/2`

`E₀ ≤ E₀(M) ≤ E₀ + (n/g²) |E| δ`

(`LGT.CompactQED.groundEnergy_physicalRegister_le`), and the total error of the energy is at most
`ε` for

`M ≥ e² √n / g² + ¼ log(|E| (4 + 2n/(g² ε)))`

(`LGT.CompactQED.groundEnergy_physicalRegister_le_of_log`). The trial state is the ground state
restricted to the register, which obeys Gauss' law and differs from the ground state in norm by at
most `√(|E| δ)` (`LGT.CompactQED.norm_sq_sub_cut_le`): **a register of `log₂(2M + 1)` qubits on each
link, at a fixed coupling a number of the order of `log log(|E|/ε)`, holds the physical ground state
and its energy with the total error `ε`, at every coupling and without a gap.** That the error for
each vertex is at most `ε` with a register that does not grow with the lattice is proved in
`LGTLean/Examples/CompactQEDPhysicalRegisterDensity.lean`.

In `LGTLean/Examples/CompactQEDEnergyDensity.lean` the truncated states carry static charges, since
the resets of single links break Gauss' law. The bounds here come from the flux tails of
`LGTLean/Examples/CompactQEDPhysicalFluxTail.lean`, which hold for the physical state itself.

The Hamiltonian is that of arXiv:1503.02312, `eq:abKS` (line 726). The bounds are the library's own.

## Main definitions

* `LGT.CompactQED.physicalRegister` — the fluxes with `div l = 0` and `|l_e| ≤ M`.

## Main results

* `LGT.CompactQED.exists_groundState_gauss`, `LGT.CompactQED.exists_groundState_charges` —
  **existence of the ground state**.
* `LGT.CompactQED.norm_sq_sub_cut_le` — the ground state on the register.
* `LGT.CompactQED.groundEnergy_physicalRegister_le`,
  `LGT.CompactQED.groundEnergy_physicalRegister_le_of_log` — **the energy of the truncated theory
  with Gauss' law**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace CompactQED

open Finset FluxTail Real Filter Topology

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

/-! ### Existence of the ground state -/

omit [Fintype V] [DecidableEq V] [Fintype P] in
/-- The electric energy tends to infinity: there are finitely many fluxes below every energy. -/
theorem tendsto_diag_cofinite (hg : g ≠ 0) :
    Tendsto (hopData Λ plaq g).diag cofinite atTop := by
  have hg2 : 0 < g ^ 2 := by positivity
  refine tendsto_atTop.2 fun C ↦ ?_
  rw [eventually_cofinite]
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * C / g ^ 2 + 1)
  refine (Set.Finite.pi' fun _ : E ↦ Set.finite_Icc (-(m : ℤ)) m).subset fun l hl e ↦ ?_
  have h1 : g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 < C := not_le.1 hl
  have h2 : (l e : ℝ) ^ 2 ≤ ∑ e, (l e : ℝ) ^ 2 :=
    single_le_sum (f := fun e ↦ (l e : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ e)
  have h3 : (l e : ℝ) ^ 2 < m := by
    have h4 : (l e : ℝ) ^ 2 < 2 * C / g ^ 2 := by
      rw [lt_div_iff₀ hg2]
      nlinarith [mul_le_mul_of_nonneg_left h2 hg2.le]
    linarith
  have h5 : (l e) ^ 2 < (m : ℤ) := by exact_mod_cast h3
  rw [Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg (l e), sq_nonneg (l e - 1), sq_nonneg (l e + 1)]

omit [Fintype V] in
/-- **The least energy is attained** in every sector of static charges in which Gauss' law
`div l = q` has a solution. -/
theorem exists_groundState_charges (hg : g ≠ 0) {q : V → ℤ}
    (hq : ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v) :
    ∃ ψ : ℓ²(E → ℤ, ℂ), ‖ψ‖ = 1 ∧ (∀ l, ψ l ≠ 0 → ∀ v, Λ.divergence l v = q v) ∧
      ∀ l, (hopData Λ plaq g).act ψ l =
        ((hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} : ℂ) * ψ l := by
  obtain ⟨ψ, h1, h2, h3⟩ := (hopData Λ plaq g).exists_act_eq_groundEnergy
    (tendsto_diag_cofinite hg) (S := {l | ∀ v, Λ.divergence l v = q v}) hq fun p l ↦ by
      change (∀ v, Λ.divergence (l + (plaq p).2.flow) v = q v) ↔ ∀ v, Λ.divergence l v = q v
      simp_rw [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero]
  exact ⟨ψ, h1, fun l hl ↦ by_contra fun h ↦ hl (h2 l h), h3⟩

/-- **The ground state without static charges**: on every finite lattice there is a normalized state
that obeys Gauss' law `div l = 0` and is an eigenstate of the Hamiltonian with the ground state
energy of the theory. -/
theorem exists_groundState_gauss (hg : g ≠ 0) :
    ∃ ψ : ℓ²(E → ℤ, ℂ), ‖ψ‖ = 1 ∧ (∀ l, ψ l ≠ 0 → ∀ v, Λ.divergence l v = 0) ∧
      ∀ l, (hopData Λ plaq g).act ψ l =
        ((hopData Λ plaq g).groundEnergy Set.univ : ℂ) * ψ l := by
  have h := exists_groundState_charges (Λ := Λ) (plaq := plaq) hg (q := 0)
    ⟨0, fun v ↦ Λ.divergence_zero v⟩
  simp only [Pi.zero_apply] at h
  rwa [groundEnergy_gauss hg] at h

/-! ### The register -/

variable (Λ) in
omit [Fintype V] [DecidableEq E] in
/-- **The physical register**: the fluxes that obey Gauss' law `div l = 0` and `|l_e| ≤ M` on every
link. -/
def physicalRegister (M : ℕ) : Set (E → ℤ) :=
  {l | (∀ v, Λ.divergence l v = 0) ∧ ∀ e, (l e).natAbs ≤ M}

variable {n : ℕ} {ψ : ℓ²(E → ℤ, ℂ)} {M : ℕ}

/-- The weight of a normalized ground state at the fluxes `|l_e| ≥ M` of one link. -/
theorem norm_sq_cut_flux_le (hg : g ≠ 0) (hψ : ‖ψ‖ = 1)
    (hE : ∀ l, (hopData Λ plaq g).act ψ l = ((hopData Λ plaq g).groundEnergy Set.univ : ℂ) * ψ l)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn0 : 0 < n)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hM : √n ≤ g ^ 2 * M) (e : E) :
    ‖cut {l : E → ℤ | (M : ℤ) ≤ |l e|} ψ‖ ^ 2 ≤
      2 * (Real.exp 1 * √n / (g ^ 2 * M)) ^ (4 * M) := by
  have h := tsum_groundState_flux_tail_le hg hE (fun p ↦ hflow p e) (hn e) hn0 hM
  rwa [hψ, one_pow, mul_one, ← norm_sq_cut] at h

/-- **The ground state on the register**: the restriction to the fluxes `|l_e| ≤ M` changes a
normalized ground state by at most `√(|E| δ)`, `δ = 2 (e√n/(g² M))^{4M}`. -/
theorem norm_sq_sub_cut_le (hg : g ≠ 0) (hψ : ‖ψ‖ = 1)
    (hE : ∀ l, (hopData Λ plaq g).act ψ l = ((hopData Λ plaq g).groundEnergy Set.univ : ℂ) * ψ l)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn0 : 0 < n)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hM : √n ≤ g ^ 2 * M) :
    ‖ψ - cut {l : E → ℤ | ∀ e, (l e).natAbs ≤ M} ψ‖ ^ 2 ≤
      Fintype.card E * (2 * (Real.exp 1 * √n / (g ^ 2 * M)) ^ (4 * M)) := by
  rw [sub_cut_apply]
  refine (norm_sq_cut_le_sum (S := fun e : E ↦ {l : E → ℤ | (M : ℤ) ≤ |l e|})
    (fun l hl ↦ ?_) ψ).trans ((sum_le_sum fun e _ ↦
      norm_sq_cut_flux_le hg hψ hE hflow hn0 hn hM e).trans (le_of_eq ?_))
  · rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hl
    obtain ⟨e, he⟩ := hl
    refine ⟨e, ?_⟩
    change (M : ℤ) ≤ |l e|
    rw [Int.abs_eq_natAbs]
    omega
  · rw [sum_const, card_univ, nsmul_eq_mul]

/-- **The least energy on the physical register.** Let every link lie in at most `n` plaquettes,
each passing it at most once, `√n ≤ g² M`, and `|E| δ ≤ 1/2` for `δ = 2 (e√n/(g² M))^{4M}`. The
least energy of the states with `div l = 0` and `|l_e| ≤ M` is at most `E₀ + (n/g²) |E| δ`, `E₀`
the ground state energy. -/
theorem groundEnergy_physicalRegister_le (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn0 : 0 < n) (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hM : √n ≤ g ^ 2 * M)
    (hδ : Fintype.card E * (2 * (Real.exp 1 * √n / (g ^ 2 * M)) ^ (4 * M)) ≤ 1 / 2) :
    (hopData Λ plaq g).groundEnergy (physicalRegister Λ M) ≤
      (hopData Λ plaq g).groundEnergy Set.univ +
        n / g ^ 2 * (Fintype.card E * (2 * (Real.exp 1 * √n / (g ^ 2 * M)) ^ (4 * M))) := by
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨ψ, hψ, hgauss, hE⟩ := exists_groundState_gauss (Λ := Λ) (plaq := plaq) hg
  set δ := 2 * (Real.exp 1 * √n / (g ^ 2 * M)) ^ (4 * M) with hδd
  have hδ0 : 0 ≤ δ := by positivity
  set B : Set (E → ℤ) := {l | ∀ e, (l e).natAbs ≤ M} with hB
  set E₀ := (hopData Λ plaq g).groundEnergy Set.univ with hE₀
  -- the weight at the boundary
  have h1 := energy_cut_le (hopData Λ plaq g) hE (fun p ↦ by
    change 0 ≤ (g ^ 2)⁻¹ / 2
    positivity) (B := B) (A := fun p ↦ {l | ∃ e, (plaq p).2.flow e ≠ 0 ∧ (M : ℤ) ≤ |l e|})
    fun p l hl ↦ by
      change ¬(l ∈ B ↔ l + (plaq p).2.flow ∈ B) at hl
      have key : ∀ x y : E → ℤ, x ∈ B → y ∉ B → (∀ e, |y e - x e| ≤ 1) →
          (∀ e, y e ≠ x e → (plaq p).2.flow e ≠ 0) →
          ∃ e, (plaq p).2.flow e ≠ 0 ∧ (M : ℤ) ≤ |x e| ∧ (M : ℤ) ≤ |y e| :=
        fun x y hx hy h1 h2 ↦ by
          rw [hB, Set.mem_ofPred_eq, not_forall] at hy
          obtain ⟨e, he⟩ := hy
          have h3 := hx e
          have h4 := abs_le.1 (h1 e)
          refine ⟨e, h2 e fun h ↦ he (h ▸ h3), ?_, ?_⟩ <;> rw [Int.abs_eq_natAbs] <;> omega
      change (∃ e, (plaq p).2.flow e ≠ 0 ∧ (M : ℤ) ≤ |l e|) ∧
        ∃ e, (plaq p).2.flow e ≠ 0 ∧ (M : ℤ) ≤ |(l + (plaq p).2.flow) e|
      by_cases h : l ∈ B
      · have h' : l + (plaq p).2.flow ∉ B := fun h' ↦ hl ⟨fun _ ↦ h', fun _ ↦ h⟩
        obtain ⟨e, h2, h3, h4⟩ := key _ _ h h' (fun e ↦ by
          rw [Pi.add_apply, add_sub_cancel_left]
          exact hflow p e) fun e he h0 ↦ he (by rw [Pi.add_apply, h0, add_zero])
        exact ⟨⟨e, h2, h3⟩, e, h2, h4⟩
      · have h' : l + (plaq p).2.flow ∈ B := by
          by_contra h'
          exact hl ⟨fun h'' ↦ absurd h'' h, fun h'' ↦ absurd h'' h'⟩
        obtain ⟨e, h2, h3, h4⟩ := key _ _ h' h (fun e ↦ by
          rw [Pi.add_apply, sub_add_cancel_left, abs_neg]
          exact hflow p e) fun e he h0 ↦ he (by rw [Pi.add_apply, h0, add_zero])
        exact ⟨⟨e, h2, h4⟩, e, h2, h3⟩
  have h2 : ∑ p, (hopData Λ plaq g).bound p *
      ‖cut {l : E → ℤ | ∃ e, (plaq p).2.flow e ≠ 0 ∧ (M : ℤ) ≤ |l e|} ψ‖ ^ 2 ≤
        n / g ^ 2 * (Fintype.card E * δ) / 2 := by
    have h3 : ∀ p, ‖cut {l : E → ℤ | ∃ e, (plaq p).2.flow e ≠ 0 ∧ (M : ℤ) ≤ |l e|} ψ‖ ^ 2 ≤
        ∑ e, if (plaq p).2.flow e ≠ 0 then δ else 0 := fun p ↦ by
      refine (norm_sq_cut_le_sum (S := fun e : E ↦
        {l : E → ℤ | (plaq p).2.flow e ≠ 0 ∧ (M : ℤ) ≤ |l e|}) (fun l hl ↦ hl) ψ).trans
          (sum_le_sum fun e _ ↦ ?_)
      by_cases he : (plaq p).2.flow e = 0
      · rw [ite_eq_right (not_not.2 he), norm_sq_cut]
        refine le_of_eq ((tsum_congr fun l ↦ ?_).trans tsum_zero)
        exact Set.indicator_of_notMem (s := {l : E → ℤ | (plaq p).2.flow e ≠ 0 ∧ (M : ℤ) ≤ |l e|})
          (fun h ↦ h.1 he) _
      · rw [ite_eq_left he]
        simpa only [ne_eq, he, not_false_eq_true, true_and] using
          norm_sq_cut_flux_le hg hψ hE hflow hn0 hn hM e
    calc _ ≤ ∑ p, (g ^ 2)⁻¹ / 2 * ∑ e, (if (plaq p).2.flow e ≠ 0 then δ else 0) :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (h3 p) (by positivity)
      _ = (g ^ 2)⁻¹ / 2 * ∑ e, ∑ p, (if (plaq p).2.flow e ≠ 0 then δ else 0) := by
          rw [← mul_sum, sum_comm]
      _ ≤ (g ^ 2)⁻¹ / 2 * ∑ _e : E, n * δ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ ?_) (by positivity)
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn e) hδ0
      _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
  -- the norm of the restricted state
  have h3 : 1 / 2 ≤ ‖cut B ψ‖ ^ 2 := by
    have h4 := norm_sq_sub_cut_le hg hψ hE hflow hn0 hn hM
    have h5 : ‖cut B ψ‖ ^ 2 + ‖ψ - cut B ψ‖ ^ 2 = 1 := by
      rw [sub_cut_apply, norm_sq_cut, norm_sq_cut, ← ((summable_norm_sq ψ).indicator _).tsum_add
        ((summable_norm_sq ψ).indicator _)]
      refine Eq.trans (tsum_congr fun l ↦ ?_) ((tsum_norm_sq ψ).trans (by rw [hψ, one_pow]))
      have h6 := congrFun (Set.indicator_self_add_compl B fun l ↦ ‖ψ l‖ ^ 2) l
      exact h6
    linarith
  -- the trial state
  have hd : ∀ l, 0 ≤ (hopData Λ plaq g).diag l := fun l ↦ by
    change 0 ≤ g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2
    positivity
  have hsupp : Function.support (cut B ψ) ⊆ physicalRegister Λ M := fun l hl ↦ by
    have hlB : l ∈ B := by_contra fun h ↦ hl (cut_apply_of_notMem h ψ)
    rw [Function.mem_support, cut_apply_of_mem hlB] at hl
    exact ⟨hgauss l hl, hlB⟩
  have hfin : (physicalRegister Λ M).Finite :=
    (Set.Finite.pi' fun _ : E ↦ Set.finite_Icc (-(M : ℤ)) M).subset fun l hl e ↦ by
      have := hl.2 e
      rw [Set.mem_Icc]
      omega
  have h4 := groundEnergy_mul_le hd (hoppingPart (hopData Λ plaq g))
    ⟨hfin.subset hsupp, hsupp⟩
  set E₁ := (hopData Λ plaq g).groundEnergy (physicalRegister Λ M) with hE₁
  change E₁ * _ ≤ _ at h4
  have h5 : (E₁ - E₀) * ‖cut B ψ‖ ^ 2 ≤ n / g ^ 2 * (Fintype.card E * δ) / 2 := by
    rw [sub_mul]
    linarith
  rcases le_total E₁ E₀ with h6 | h6
  · have h7 : 0 ≤ n / g ^ 2 * (Fintype.card E * δ) := by positivity
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h6)]

/-- **A register with a number of levels of the order of the logarithm of the volume holds the
physical ground state energy.** Let every link lie in at most `n` plaquettes, each passing it at
most once. For `M ≥ e² √n/g² + ¼ log(|E| (4 + 2n/(g² ε)))` the least energy of the states with
`div l = 0` and `|l_e| ≤ M` lies above the ground state energy without static charges by at most
`ε`, in total and not for each link. -/
theorem groundEnergy_physicalRegister_le_of_log (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn0 : 0 < n)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hM : Real.exp 2 * √n / g ^ 2 +
      Real.log (Fintype.card E * (4 + 2 * n / (g ^ 2 * ε))) / 4 ≤ M) :
    (hopData Λ plaq g).groundEnergy (physicalRegister Λ M) ≤
      (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = 0} + ε := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hsn : 0 < √(n : ℝ) := sqrt_pos.2 hn1
  set c : ℝ := 4 + 2 * n / (g ^ 2 * ε) with hc
  have hc4 : 4 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log (Fintype.card E * c) := by
    rcases Nat.eq_zero_or_pos (Fintype.card E) with h | h
    · simp [h]
    · refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast h
      nlinarith
  have h1 : Real.exp 2 * √n ≤ g ^ 2 * M := by
    have h2 : Real.exp 2 * √n / g ^ 2 ≤ M := by linarith
    rwa [div_le_iff₀' hg2] at h2
  have hMpos : 0 < g ^ 2 * (M : ℝ) := lt_of_lt_of_le (by positivity) h1
  -- the weight of one link
  set δ := 2 * (Real.exp 1 * √n / (g ^ 2 * M)) ^ (4 * M) with hδ
  have h2 : δ ≤ 2 * Real.exp (-(4 * M)) := by
    have h3 : Real.exp 1 * √n / (g ^ 2 * M) ≤ Real.exp (-1) := by
      rw [div_le_iff₀ hMpos]
      calc Real.exp 1 * √n = Real.exp (-1) * (Real.exp 2 * √n) := by
            rw [← mul_assoc, ← Real.exp_add]
            norm_num
        _ ≤ _ := by gcongr
    have h4 : Real.exp (-(4 * M)) = Real.exp (-1) ^ (4 * M) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [h4, hδ]
    gcongr
  have h3 : Fintype.card E * δ ≤ 2 / c := by
    rcases Nat.eq_zero_or_pos (Fintype.card E) with h | h
    · rw [h, Nat.cast_zero, zero_mul]
      positivity
    · have hE : (0 : ℝ) < Fintype.card E := Nat.cast_pos.2 h
      have h4 : Real.log (Fintype.card E * c) ≤ 4 * M := by
        have h5 : 0 ≤ Real.exp 2 * √n / g ^ 2 := by positivity
        linarith
      have h5 : Real.exp (-(4 * M)) ≤ (Fintype.card E * c)⁻¹ := by
        rw [Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        rwa [← Real.log_le_iff_le_exp (by positivity)]
      calc Fintype.card E * δ ≤ Fintype.card E * (2 * (Fintype.card E * c)⁻¹) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = 2 / c := by field_simp
  have h4 : 2 / c ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hc0 two_pos]
    linarith
  have h5 : √n ≤ g ^ 2 * M := (le_mul_of_one_le_left hsn.le
    (Real.one_le_exp zero_le_two)).trans h1
  have h6 := groundEnergy_physicalRegister_le (Λ := Λ) (plaq := plaq) hg hflow hn0 hn h5
    (h3.trans h4)
  rw [groundEnergy_gauss hg]
  refine h6.trans ((add_le_add_iff_left _).2 ?_)
  calc n / g ^ 2 * (Fintype.card E * δ) ≤ n / g ^ 2 * (2 / c) := by gcongr
    _ ≤ ε := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity), hc]
      have h7 : ε * (g ^ 2 * (4 + 2 * n / (g ^ 2 * ε))) = 4 * (g ^ 2 * ε) + 2 * n := by
        field_simp
      rw [h7]
      nlinarith [mul_pos hg2 hε]

end CompactQED

end LGT
