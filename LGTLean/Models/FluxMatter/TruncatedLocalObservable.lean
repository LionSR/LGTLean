/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.TruncatedSimulation
import LGTLean.Reduction.Digital.TruncatedLocalObservable

/-!
# Local observables of `U(1)` lattice gauge theory with truncated links

Compact lattice QED with staggered fermions on a finite lattice, with integer flux without bound and
arbitrary electric energies `f_e(l)`, is compared with the theory whose link variables are cut off
at `|l| ≤ k + r`. For an observable `O` on a set `X` of links and vertices and a state of flux at
most `k`, the two expectation values at time `T` differ by at most `ε ‖O‖` if

`r ≥ e² χT`, `r ≥ log(8 √n C_R T / ε)`, where `R ≥ 2(1 + e) n χT + log(8 C_X T / ε)`

(`LGT.FluxMatter.norm_inner_sub_inner_cutoff_le_of_le`). Here `|t_e| + 2 ∑_{p ∋ e} |β_p| ≤ χ` for
every link, `∑_{e ∋ v} |t_e| ≤ χ` for every vertex, a plaquette has at most `n ≥ 3` links, `C_X` is
the total norm of the terms that meet `X` and `C_R` that of the terms at distance less than `R` from
`X`. The numbers of links and vertices of the lattice, the electric energies and the masses do not
enter.

*Electric energy* (`LGT.FluxMatter.abs_tsum_electricEnergy_sub_le_of_le`). For the energy `a l²` of
one link the error is at most `(ε E(k + r) + 2 e^{-2(r+1)} E(k + r + 1)) ‖x‖²` with the same `R` and
`r`, where `E(l) = a l²` is the energy at the cutoff `l`. The energy is unbounded; the
numbers of links and vertices do not enter.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
593–684 (the `U(1)` theory) and 486, where a bound on the error of a local observable that
respects locality, and one for unbounded observables such as the electric field, are asked for.
-/

open Matrix ManyBody
open scoped lp Nat InnerProductSpace

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ) (f : E → ℤ → ℝ) (m : V → ℝ) [LinearOrder V] [Fintype V] [Fintype E] {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
  (hlen : ∀ p, (plaq p).2.links.card ≤ n) {k r : ℕ}
  {X : Finset (E ⊕ V)} {d : P ⊕ E → ℕ}
  (hd : ∀ a a', ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a)
    (GaugeSystem.termSites plaq Λ.linkPath a') → d a' ≤ d a + 1)
  (hdX : ∀ a, ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → d a = 0)
  {O : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)}
  (hO : ∀ a, Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → IsAwayFrom (configBasis ℤ V E)
    (GaugeSystem.fluxTerms (system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (τ (𝕜 := ℂ)) plaq β Λ.linkPath t) (charge V E)
    (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
    (fun e q ↦ (q.2 e).natAbs) (GaugeSystem.fluxTermsAt plaq Λ.linkPath) O a)
  {U U' : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hU : IsGeneratedBy (configBasis ℤ V E) U
    (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t))
  (hU' : IsGeneratedBy (configBasis ℤ V E) U'
    (hermitianCutoffFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m
      t {l : ℤ | l.natAbs ≤ k + r}))
  {x : ℓ²(Config ℤ V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).natAbs ≤ k)

include hplaq hloop hχ0 hχE hχV hn hlen hd hdX hO hU hU' hx

/-- **The truncation error of a local observable in `U(1)` lattice gauge theory, independent of the
size of the lattice.** Let `U` be the unitary group of the Hamiltonian with all integer fluxes and
`U'` that of the Hamiltonian with links truncated at `|l| ≤ k + r`; let `O` be a bounded observable
on the set `X` of links and vertices and `d_a` a distance of the terms from `X`. For a state `x` of
flux at most `k` on every link, all `T`, `μ ≥ 1` and `R`
`|⟨U(T)x, O U(T)x⟩ - ⟨U'(T)x, O U'(T)x⟩| ≤ 4 ‖O‖ (√n ∑_{d_a < R} c_a |T| (χ|T|)^r / (r+1)! +
  ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)nχ|T|} / μ^R) ‖x‖²`,
with `c_a = 2 |β_p|` for a plaquette and `|t_e|` for a hopping term. -/
theorem norm_inner_sub_inner_cutoff_le {μ : ℝ} (hμ : 1 ≤ μ) (R : ℕ) (T : ℝ) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪U' T x, O (U' T x)⟫_ℂ‖ ≤
      4 * ‖O‖ * (√n * (∑ a with d a < R, GaugeSystem.fluxTermBound Unit β t a) *
          (|T| * (χ * |T|) ^ r / (r + 1)!) +
        (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
          GaugeSystem.fluxTermBound Unit β t a) *
          (|T| * (Real.exp (2 * ((1 + μ) * (n * χ)) * |T|) / μ ^ R))) * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  rw [hermitianCutoffFermionicHamiltonian_eq] at hU'
  exact (isUnitary _ 1 _ Λ s).norm_inner_sub_inner_truncation_le (isFluxHeight _ 1 _ Λ s
    natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    hd hdX hO hU hU' hμ R hx T

/-- **The cutoff for a local observable in `U(1)` lattice gauge theory, independent of the size of
the lattice.** The error of `LGT.FluxMatter.norm_inner_sub_inner_cutoff_le` is at most `ε ‖O‖ ‖x‖²`
if `R ≥ 2(1 + e) n χ|T| + log(8 ∑_{a ∩ X ≠ ∅} c_a |T| / ε)`, `r ≥ e² χ|T|` and
`r ≥ log(8 √n ∑_{d_a < R} c_a |T| / ε)`. -/
theorem norm_inner_sub_inner_cutoff_le_of_le {R : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (n * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (8 * √n * (∑ a with d a < R, GaugeSystem.fluxTermBound Unit β t a) *
      |T| / ε) ≤ r) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪U' T x, O (U' T x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  rw [hermitianCutoffFermionicHamiltonian_eq] at hU'
  exact (isUnitary _ 1 _ Λ s).norm_inner_sub_inner_truncation_le_of_le (isFluxHeight _ 1 _ Λ s
    natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    hd hdX hO hU hU' hx hε hR hr hr'

omit hO in
/-- **The error of a function of the flux of one link**, which may be unbounded, independent of the
size of the lattice. Let `W` be a real function of the flux `l` with `|W| ≤ Γ(|l|)` for an
increasing `Γ ≥ 0` that grows by at most the factor `K ≤ 4` in one step beyond the cutoff. Under the
conditions on `R` and `r` of `LGT.FluxMatter.norm_inner_sub_inner_cutoff_le_of_le`
the error of the expectation value is at most
`(ε Γ(k + r) + 2 e^{-2(r+1)} Γ(k + r + 1)) ‖x‖²`. -/
theorem abs_tsum_flux_sub_le_of_le {e₀ : E} (he₀ : .inl e₀ ∈ X) {W : ℤ → ℝ} {Γ : ℕ → ℝ}
    (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ) (hW : ∀ l, |W l| ≤ Γ l.natAbs) {K : ℝ} (hK4 : K ≤ 4)
    (hK : ∀ l, k + r < l → Γ (l + 1) ≤ K * Γ l) {R : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (n * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (8 * √n * (∑ a with d a < R, GaugeSystem.fluxTermBound Unit β t a) *
      |T| / ε) ≤ r) :
    |∑' q, W (q.2 e₀) * ‖U T x q‖ ^ 2 - ∑' q, W (q.2 e₀) * ‖U' T x q‖ ^ 2| ≤
      (ε * Γ (k + r) + 2 * Real.exp (-(2 * (r + 1))) * Γ (k + (r + 1))) * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  rw [hermitianCutoffFermionicHamiltonian_eq] at hU'
  have h1 := (isUnitary _ 1 _ Λ s).abs_tsum_sub_tsum_truncation_le_of_le (isFluxHeight _ 1 _ Λ s
    natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    hd hdX hU hU' (w := fun q ↦ W (q.2 e₀))
    (fun q q' h ↦ congr_arg W (h (.inl e₀) he₀)) (Y := {e₀})
    (fun e he ↦ Finset.mem_singleton.1 he ▸ he₀) hΓ0 hΓ
    (fun q ↦ by simpa using hW (q.2 e₀)) hx hε hR hr hr' hK
    (two_mul_mul_sq_le_of_exp_le hK4 (by positivity) hr)
  simpa using h1

omit hO in
/-- **The error of the electric energy of one link in `U(1)` lattice gauge theory, independent of
the size of the lattice.** For the energy `a l²`, `a ≥ 0`, of a link of `X`, under the conditions on
`R` and `r` of `LGT.FluxMatter.norm_inner_sub_inner_cutoff_le_of_le`, the expectation values in the
theory with all fluxes and in the theory cut off at `|l| ≤ k + r` differ by at most
`(ε a (k + r)² + 2 e^{-2(r+1)} a (k + r + 1)²) ‖x‖²`. -/
theorem abs_tsum_electricEnergy_sub_le_of_le {e₀ : E} (he₀ : .inl e₀ ∈ X) {a : ℝ} (ha : 0 ≤ a)
    {R : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (n * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (8 * √n * (∑ a with d a < R, GaugeSystem.fluxTermBound Unit β t a) *
      |T| / ε) ≤ r) :
    |∑' q, a * (q.2 e₀ : ℝ) ^ 2 * ‖U T x q‖ ^ 2 - ∑' q, a * (q.2 e₀ : ℝ) ^ 2 * ‖U' T x q‖ ^ 2| ≤
      (ε * (a * (k + r : ℕ) ^ 2) + 2 * Real.exp (-(2 * (r + 1))) * (a * (k + (r + 1) : ℕ) ^ 2)) *
        ‖x‖ ^ 2 :=
  abs_tsum_flux_sub_le_of_le c Λ s f m plaq β t hplaq hloop hχ0 hχE hχV hn hlen hd hdX hU hU' hx
    he₀ (W := fun l ↦ a * (l : ℝ) ^ 2) (Γ := fun l ↦ a * (l : ℝ) ^ 2) (by simp)
    (fun l l' h ↦ by dsimp only; gcongr)
    (fun l ↦ by rw [abs_of_nonneg (by positivity), Nat.cast_natAbs, Int.cast_abs, sq_abs])
    (K := 4) le_rfl (fun l hl ↦ by
      have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (Nat.zero_le _).trans_lt hl
      have h2 : ((l + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (l : ℝ) ^ 2 := by push_cast; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 ha]) hε hR hr hr'

end FluxMatter

end LGT

end
