/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.TruncatedSimulation
import LGTLean.Reduction.Digital.TruncatedLocalObservable

/-!
# Local observables of `SU(2)` lattice gauge theory with truncated links

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice, with all
spins, is compared with the Hamiltonian whose link variables are cut off at the spin `2 j ≤ k + r`.
For an observable `O` on a set `X` of links and vertices and a state of spins `2 j_e ≤ k`, the two
expectation values at time `T` differ by at most `ε ‖O‖` if

`r ≥ e² χT`, `r ≥ log(8 √s C_R T / ε)`, where `R ≥ 2(1 + e) s χT + log(8 C_X T / ε)`

(`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_cutoff_le_of_le`). Here
`2 |t_e| + 4 ∑_{p ∋ e} |β_p| ≤ χ` for every link, `2 ∑_{e ∋ v} |t_e| ≤ χ` for every vertex, a
plaquette has at most `s ≥ 3` links, `C_X` is the total norm of the terms that meet `X` and `C_R`
that of the terms at distance less than `R` from `X`. The numbers of links and vertices of the
lattice, the electric coupling and the masses do not enter.

*Electric energy* (`LGT.SU2Lattice.Untruncated.abs_tsum_electricEnergy_sub_le_of_le`). For the
energy `(g²/2) j(j+1)` of one link the error is at most
`(ε E(k + r) + 2 e^{-2(r+1)} E(k + r + 1)) ‖x‖²` with the same `R` and `r`, where
`E(l) = (g²/2) (l/2)(l/2 + 1)` is the energy at the cutoff `l`. The energy is unbounded; the numbers
of links and vertices do not enter.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
593–684 (the `SU(2)` theory) and 486, where a bound on the error of a local observable that
respects locality, and one for unbounded observables such as the electric field, are asked for.
-/

open Matrix ManyBody
open scoped lp Nat InnerProductSpace

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)
  [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ) (t : E → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {s : ℕ} (hs : 3 ≤ s)
  (hlen : ∀ p, (plaq p).2.links.card ≤ s) {k r : ℕ}
  {X : Finset (E ⊕ V)} {d : P ⊕ E → ℕ}
  (hd : ∀ a a', ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a)
    (GaugeSystem.termSites plaq Λ.linkPath a') → d a' ≤ d a + 1)
  (hdX : ∀ a, ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → d a = 0)
  {O : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
    ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hO : ∀ a, Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → IsAwayFrom (configBasis V E)
    (GaugeSystem.fluxTerms (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity)
      plaq β Λ.linkPath t) (charge V E)
    (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
    (fun e q ↦ (q.2 e).1) (GaugeSystem.fluxTermsAt plaq Λ.linkPath) O a)
  {U U' : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))
  (hU' : IsGeneratedBy (configBasis V E) U'
    (hermitianTruncatedHamiltonian D hD Λ (k + r) plaq β g2 m t))
  {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).1 ≤ k)

include hplaq hloop hχ0 hχE hχV hs hlen hd hdX hO hU hU' hx

/-- **The truncation error of a local observable in `SU(2)` lattice gauge theory, independent of the
size of the lattice.** Let `U` be the unitary group of the Kogut–Susskind Hamiltonian with all spins
and `U'` that of the Hamiltonian truncated at `2 j ≤ k + r`; let `O` be a bounded observable on the
set `X` of links and vertices and `d_a` a distance of the terms from `X`. For a state `x` with
`2 j_e ≤ k` on every link, all `T`, `μ ≥ 1` and `R`
`|⟨U(T)x, O U(T)x⟩ - ⟨U'(T)x, O U'(T)x⟩| ≤ 4 ‖O‖ (√s ∑_{d_a < R} c_a |T| (χ|T|)^r / (r+1)! +
  ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)sχ|T|} / μ^R) ‖x‖²`,
with `c_a = 4 |β_p|` for a plaquette and `2 |t_e|` for a hopping term. -/
theorem norm_inner_sub_inner_cutoff_le {μ : ℝ} (hμ : 1 ≤ μ) (R : ℕ) (T : ℝ) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪U' T x, O (U' T x)⟫_ℂ‖ ≤
      4 * ‖O‖ * (√s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
          (|T| * (χ * |T|) ^ r / (r + 1)!) +
        (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
          GaugeSystem.fluxTermBound (Fin 2) β t a) *
          (|T| * (Real.exp (2 * ((1 + μ) * (s * χ)) * |T|) / μ ^ R))) * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [hermitianTruncatedHamiltonian_eq, ← sum_diagTerms] at hU'
  exact (isUnitary D hD Λ).norm_inner_sub_inner_truncation_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hs hlen)
    hd hdX hO hU hU' hμ R hx T

/-- **The cutoff for a local observable in `SU(2)` lattice gauge theory, independent of the size of
the lattice.** The error of `LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_cutoff_le` is at most
`ε ‖O‖ ‖x‖²` if `R ≥ 2(1 + e) s χ|T| + log(8 ∑_{a ∩ X ≠ ∅} c_a |T| / ε)`, `r ≥ e² χ|T|` and
`r ≥ log(8 √s ∑_{d_a < R} c_a |T| / ε)`. -/
theorem norm_inner_sub_inner_cutoff_le_of_le {R : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (8 * √s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
      |T| / ε) ≤ r) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪U' T x, O (U' T x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [hermitianTruncatedHamiltonian_eq, ← sum_diagTerms] at hU'
  exact (isUnitary D hD Λ).norm_inner_sub_inner_truncation_le_of_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hs hlen)
    hd hdX hO hU hU' hx hε hR hr hr'

omit hO in
/-- **The error of a function of the flux of one link**, which may be unbounded, independent of the
size of the lattice. Let `W` be a real function of the label `l = 2j ≥ 0` with `|W| ≤ Γ(l)` for an
increasing `Γ ≥ 0` that grows by at most the factor `K ≤ 4` in one step beyond the cutoff. Under the
conditions on `R` and `r` of `LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_cutoff_le_of_le`
the error of the expectation value is at most
`(ε Γ(k + r) + 2 e^{-2(r+1)} Γ(k + r + 1)) ‖x‖²`. -/
theorem abs_tsum_flux_sub_le_of_le {e₀ : E} (he₀ : .inl e₀ ∈ X) {W : ℕ → ℝ} {Γ : ℕ → ℝ}
    (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ) (hW : ∀ l, |W l| ≤ Γ l) {K : ℝ} (hK4 : K ≤ 4)
    (hK : ∀ l, k + r < l → Γ (l + 1) ≤ K * Γ l) {R : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (8 * √s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
      |T| / ε) ≤ r) :
    |∑' q, W ((q.2 e₀).1) * ‖U T x q‖ ^ 2 - ∑' q, W ((q.2 e₀).1) * ‖U' T x q‖ ^ 2| ≤
      (ε * Γ (k + r) + 2 * Real.exp (-(2 * (r + 1))) * Γ (k + (r + 1))) * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [hermitianTruncatedHamiltonian_eq, ← sum_diagTerms] at hU'
  have h1 := (isUnitary D hD Λ).abs_tsum_sub_tsum_truncation_le_of_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hs hlen)
    hd hdX hU hU' (w := fun q ↦ W (q.2 e₀).1)
    (fun q q' h ↦ congr_arg W (Nat.cast_injective (R := ℤ) (h (.inl e₀) he₀))) (Y := {e₀})
    (fun e he ↦ Finset.mem_singleton.1 he ▸ he₀) hΓ0 hΓ
    (fun q ↦ by simpa using hW (q.2 e₀).1) hx hε hR hr hr' hK
    (two_mul_mul_sq_le_of_exp_le hK4 (by positivity) hr)
  simpa using h1

omit hO in
/-- **The error of the electric energy of one link in `SU(2)` lattice gauge theory, independent of
the size of the lattice.** For the energy `a j(j + 1)`, `a ≥ 0`, of a link of `X` of spin `j`, under
the conditions on `R` and `r` of
`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_cutoff_le_of_le`, the expectation values in the
theory with all spins and in the theory cut off at `2j ≤ k + r` differ by at most
`(ε E(k + r) + 2 e^{-2(r+1)} E(k + r + 1)) ‖x‖²`, with `E(l) = a (l/2)(l/2 + 1)`. -/
theorem abs_tsum_electricEnergy_sub_le_of_le {e₀ : E} (he₀ : .inl e₀ ∈ X) {a : ℝ} (ha : 0 ≤ a)
    {R : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (8 * √s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
      |T| / ε) ≤ r) :
    |∑' q, a * (((q.2 e₀).1 : ℝ) / 2 * (((q.2 e₀).1 : ℝ) / 2 + 1)) * ‖U T x q‖ ^ 2 -
        ∑' q, a * (((q.2 e₀).1 : ℝ) / 2 * (((q.2 e₀).1 : ℝ) / 2 + 1)) * ‖U' T x q‖ ^ 2| ≤
      (ε * (a * (((k + r : ℕ) : ℝ) / 2 * (((k + r : ℕ) : ℝ) / 2 + 1))) +
        2 * Real.exp (-(2 * (r + 1))) *
          (a * (((k + (r + 1) : ℕ) : ℝ) / 2 * (((k + (r + 1) : ℕ) : ℝ) / 2 + 1)))) * ‖x‖ ^ 2 :=
  abs_tsum_flux_sub_le_of_le D hD Λ plaq β g2 m t hplaq hloop hχ0 hχE hχV hs hlen hd hdX hU hU' hx
    he₀ (W := fun l ↦ a * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1)))
    (Γ := fun l ↦ a * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1))) (by simp)
    (fun l l' h ↦ by dsimp only; gcongr)
    (fun l ↦ by rw [abs_of_nonneg (by positivity)])
    (K := 4) le_rfl (fun l hl ↦ by
      have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (Nat.zero_le _).trans_lt hl
      have h2 : ((l + 1 : ℕ) : ℝ) / 2 * (((l + 1 : ℕ) : ℝ) / 2 + 1) ≤
          4 * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1)) := by push_cast; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 ha]) hε hR hr hr'

end Untruncated

end SU2Lattice

end LGT

end
