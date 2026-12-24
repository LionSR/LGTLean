/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.UnboundedObservable
import LGTLean.Reduction.Digital.TruncatedSimulation

/-!
# The truncation error of a local observable in lattice gauge theory

Cutting off the flux of every link changes the state of a lattice gauge theory by an amount that
grows with the number of links. The expectation value of an observable on a set `X` of links and
vertices changes by an amount that does not depend on the size of the lattice
(`LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_truncation_le`): for a state of flux at most `k`,
the cutoff `k + m`, any `μ ≥ 1` and any radius `R` the error is at most

`4 ‖O‖ (√s C_R |T| (χ|T|)^m / (m+1)! + C_X |T| e^{2(1+μ)sχ|T|} / μ^R)`,

where the terms at every link and vertex have total norm at most `χ`, a term acts on at most `s`
links and vertices, `C_R` is the total norm of the terms at distance less than `R` from `X`, and
`C_X` that of the terms that meet `X`. The electric and mass energies are arbitrary functions of the
flux and the occupation; they do not enter, although the electric energy is unbounded, because they
are on-site.

The distance `d_a` of a term from `X` is any function that vanishes on the terms that meet `X` and
changes by at most one between terms with a common link or vertex, for example the least number of
steps. An observable is on `X` if the terms that do not meet `X` are away from it; bounded functions
of the flux of a link of `X` or of the occupation of a vertex of `X`, loop and hopping terms on
links and vertices of `X`, and their linear combinations are examples
(`LGT.GaugeSystem.IsUnitary.isAwayFrom_charge`, `LGT.GaugeSystem.IsUnitary.isAwayFrom_fluxTerms`,
`ManyBody.IsAwayFrom.add`, `ManyBody.IsAwayFrom.smul`).

*Unbounded observables.* A function `w` of the fluxes and occupations in `X`, of size at most `Γ(l)`
when the fluxes in `X` are at most `l`, such as the electric energy of a link, satisfies the same
bound with `Γ(k + m)` in place of `‖O‖`, up to a term that decreases like `e^{-2m} Γ(k + m + 1)`
(`LGT.GaugeSystem.IsUnitary.abs_tsum_sub_tsum_truncation_le_of_le`).

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, line 486,
raise two questions: a bound for local observables that respects locality, and one for unbounded
observables such as the electric field.
-/

open Matrix ManyBody
open scoped lp Nat InnerProductSpace

noncomputable section

namespace LGT

namespace GaugeSystem

/-- A term changes the flux of at most as many links as the links and vertices on which it acts. -/
theorem ncard_fluxTermsAt_le {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
    {P H : Type*} [Fintype P] [Fintype H] (plaq : P → Σ x : V, Λ.Path x x)
    (hop : H → Σ x y : V, Λ.Path x y) {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s)
    (a : P ⊕ H) : {e | a ∈ fluxTermsAt plaq hop e}.ncard ≤ s := by
  refine le_trans ?_ (hs a)
  have h1 : {e | a ∈ fluxTermsAt plaq hop e} = ((termSites plaq hop a).toLeft : Set E) := by
    ext e; simp [mem_fluxTermsAt_iff]
  rw [h1, Set.ncard_coe_finset]
  exact Finset.card_toLeft_le

namespace IsUnitary

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL AL' : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ e, Ring (AL' e)] [∀ e, Algebra ℂ (AL' e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  {S' : GaugeSystem Λ D AL' AM (Module.End ℂ M)} {S : GaugeSystem Λ D AL AM (Module.End ℂ M)}
  {τ : ∀ v, AM v} {b : Module.Basis κ ℂ M}
  [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {P H : Type*} [Fintype P] [Fintype H]
  (h : S.IsUnitary τ b) {f : E → κ → ℕ} (hf : S.IsFluxHeight b f) {qE : E → κ → ℤ}
  (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
  (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1)
  {k m : ℕ} (hc : S'.IsCutoffOf S b f (k + m)) {D₀ : E ⊕ V → Module.End ℂ M}
  {F : E ⊕ V → ℤ → ℝ} (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
  {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ) {s : ℕ}
  (hs : ∀ a, (termSites plaq hop a).card ≤ s)
  {X : Finset (E ⊕ V)} {d : P ⊕ H → ℕ}
  (hd : ∀ a a', ¬Disjoint (termSites plaq hop a) (termSites plaq hop a') → d a' ≤ d a + 1)
  (hdX : ∀ a, ¬Disjoint (termSites plaq hop a) X → d a = 0) {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a, Disjoint (termSites plaq hop a) X → IsAwayFrom b (fluxTerms S τ plaq β hop t)
    (Sum.elim qE qV) (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) f
    (fluxTermsAt plaq hop) O a)
  {U U' : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a))
  (hU' : IsGeneratedBy b U' (∑ i, D₀ i + ∑ a, fluxTerms S' τ plaq β hop t a))
include h hf hqE hqV hplaq hhop hne hc hD hχ0 hχ hs hd hdX hO hU hU'

omit hc hχ0 hχ hs hd hdX hO hU hU' [Fintype E] in
/-- **Observables of the flux and of the occupation**: a bounded function of the flux of a link of
`X` or of the occupation of a vertex of `X` is on `X`. -/
theorem isAwayFrom_charge {i : E ⊕ V} (hi : i ∈ X) {A : Module.End ℂ M} {w : ℤ → ℝ} {C : ℝ}
    (hA : ∀ k, A (b k) = (w (Sum.elim qE qV i k) : ℂ) • b k) (hC : IsL2Bounded b A C) {a : P ⊕ H}
    (ha : Disjoint (termSites plaq hop a) X) :
    IsAwayFrom b (fluxTerms S τ plaq β hop t) (Sum.elim qE qV)
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) f (fluxTermsAt plaq hop)
      (extendL2 b A) a :=
  (h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD).isAwayFrom_of_diagonal hA hC
    fun k j hj ↦ by
      rw [(integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F).charge_eq i a
        (fun h1 ↦ Finset.disjoint_left.1 ha (Finset.mem_filter.1 h1).2 hi) k j hj]

omit hc hχ0 hχ hs hd hdX hO hU hU' [Fintype E] in
/-- **Loop and hopping terms as observables**: a term on links and vertices of `X` is on `X`. -/
theorem isAwayFrom_fluxTerms {a a' : P ⊕ H} (ha' : termSites plaq hop a' ⊆ X)
    (ha : Disjoint (termSites plaq hop a) X) :
    IsAwayFrom b (fluxTerms S τ plaq β hop t) (Sum.elim qE qV)
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) f (fluxTermsAt plaq hop)
      (extendL2 b (fluxTerms S τ plaq β hop t a')) a :=
  (h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD).isAwayFrom_term
    (integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F).charge_eq
    (not_not.2 (ha.mono_right ha'))

/-- **The truncation error of a local observable in lattice gauge theory, independent of the size of
the lattice.** Let `U` be the unitary group of the Hamiltonian with all values of the flux and `U'`
that of the Hamiltonian with link variables truncated at flux `k + m`. Let the terms at every link
and at every vertex have total norm at most `χ`, and let every term act on at most `s` links and
vertices. Let the bounded observable `O` be on the set `X` of links and vertices, and `d_a` a
distance of the terms from `X`. For a state `x` of flux at most `k` on every link, all times `T`,
`μ ≥ 1` and every radius `R`
`|⟨U(T)x, O U(T)x⟩ - ⟨U'(T)x, O U'(T)x⟩| ≤ 4 ‖O‖ (√s ∑_{d_a < R} c_a |T| (χ|T|)^m / (m+1)! +
  ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)sχ|T|} / μ^R) ‖x‖²`,
with `c_a = 2 n |β_p|` for the loops and `n |t_h|` for the hopping terms. The electric and mass
energies do not enter. -/
theorem norm_inner_sub_inner_truncation_le {μ : ℝ} (hμ : 1 ≤ μ) (R : ℕ) {x : ℓ²(κ, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) (T : ℝ) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪U' T x, O (U' T x)⟫_ℂ‖ ≤
      4 * ‖O‖ * (√s * (∑ a with d a < R, fluxTermBound n β t a) *
          (|T| * (χ * |T|) ^ m / (m + 1)!) +
        (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
          (|T| * (Real.exp (2 * ((1 + μ) * (s * χ)) * |T|) / μ ^ R))) * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hU'
  exact hU.norm_inner_sub_inner_truncation_le (R := R) (n := s) (g := s * χ)
    (t₀ := {a | ¬Disjoint (termSites plaq hop a) X}) hT hU' hχ0
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (ncard_fluxTermsAt_le plaq hop hs)
    (fun a a' haa ↦ fun h1 ↦ haa h1.symm) (by positivity)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) hd hdX
    (fun a ha ↦ (hO a (not_not.1 ha)).of_eq fun i j k hq ↦ by rw [hq]) hμ hx T

/-- **The cutoff for a local observable in lattice gauge theory, independent of the size of the
lattice.** The error of `LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_truncation_le` is at most
`ε ‖O‖ ‖x‖²` if `R ≥ 2(1 + e) s χ|T| + log(8 ∑_{a ∩ X ≠ ∅} c_a |T| / ε)`, `m ≥ e² χ|T|` and
`m ≥ log(8 √s ∑_{d_a < R} c_a |T| / ε)`. -/
theorem norm_inner_sub_inner_truncation_le_of_le {R : ℕ} {x : ℓ²(κ, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) {T ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
        |T| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |T|) ≤ m)
    (hm' : Real.log (8 * √s * (∑ a with d a < R, fluxTermBound n β t a) * |T| / ε) ≤ m) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪U' T x, O (U' T x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hU'
  exact hU.norm_inner_sub_inner_truncation_le_of_le (R := R) (n := s) (g := s * χ)
    (t₀ := {a | ¬Disjoint (termSites plaq hop a) X}) hT hU' hχ0
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (ncard_fluxTermsAt_le plaq hop hs)
    (fun a a' haa ↦ fun h1 ↦ haa h1.symm) (by positivity)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) hd hdX
    (fun a ha ↦ (hO a (not_not.1 ha)).of_eq fun i j k hq ↦ by rw [hq]) hx hε hR hm hm'

omit hO in
/-- **The truncation error of an unbounded local observable in lattice gauge theory, independent of
the size of the lattice.** In the situation of
`LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_truncation_le`, let `w` be a real function of the
fluxes and occupations in `X`, with `|w| ≤ Γ(l)` when the fluxes of the links of `Y ⊆ X` are at most
`l`, for an increasing `Γ ≥ 0`. The expectation value of `w` in the state `U(T) x` converges if the
series below does, and differs from that in the state `U'(T) x` by at most
`(4 Γ(k + m) (√s ∑_{d_a < R} c_a |T| (χ|T|)^m/(m+1)! +
  ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)sχ|T|}/μ^R) + |Y| ∑_{l > m} Γ(k + l) ((χ|T|)^l/l!)²) ‖x‖²`. -/
theorem abs_tsum_sub_tsum_truncation_le {w : κ → ℝ}
    (hwX : ∀ j j', (∀ i ∈ X, Sum.elim qE qV i j = Sum.elim qE qV i j') → w j = w j')
    {Y : Finset E} (hY : ∀ e ∈ Y, .inl e ∈ X) {Γ : ℕ → ℝ} (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ)
    (hw : ∀ j, |w j| ≤ Γ (Y.sup fun e ↦ f e j)) {μ : ℝ} (hμ : 1 ≤ μ) (R : ℕ) {x : ℓ²(κ, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) (T : ℝ)
    (hsum : Summable fun l ↦ Γ (k + (m + 1 + l)) *
      ((χ * |T|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) :
    Summable (fun j ↦ w j * ‖U T x j‖ ^ 2) ∧
    |∑' j, w j * ‖U T x j‖ ^ 2 - ∑' j, w j * ‖U' T x j‖ ^ 2| ≤
      (4 * Γ (k + m) * (√s * (∑ a with d a < R, fluxTermBound n β t a) *
          (|T| * (χ * |T|) ^ m / (m + 1)!) +
        (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
          (|T| * (Real.exp (2 * ((1 + μ) * (s * χ)) * |T|) / μ ^ R))) +
        Y.card * ∑' l, Γ (k + (m + 1 + l)) *
          ((χ * |T|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  have hq := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hU'
  exact hU.abs_tsum_sub_tsum_truncation_le (R := R) (n := s) (g := s * χ)
    (t₀ := {a | ¬Disjoint (termSites plaq hop a) X}) hT hU' hχ0
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (ncard_fluxTermsAt_le plaq hop hs)
    (fun a a' haa ↦ fun h1 ↦ haa h1.symm) (by positivity)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) hd hdX hΓ0 hΓ hw
    (fun e he a ha h1 ↦ Finset.disjoint_left.1 h1 ((mem_fluxTermsAt_iff plaq hop).1 ha) (hY e he))
    (fun a ha l j hj ↦ hwX j l fun i hi ↦ hq.charge_eq i a (fun h1 ↦
      Finset.disjoint_left.1 (not_not.1 ha) (Finset.mem_filter.1 h1).2 hi) l j hj) hμ hx T hsum

omit hO in
/-- **The cutoff for an unbounded local observable in lattice gauge theory, independent of the size
of the lattice.** In the situation of
`LGT.GaugeSystem.IsUnitary.abs_tsum_sub_tsum_truncation_le`, let `Γ` grow by at most the factor `K`
in one step beyond the cutoff `k + m`. The error is at most
`(ε Γ(k + m) + 2 |Y| e^{-2(m+1)} Γ(k + m + 1)) ‖x‖²` if
`R ≥ 2(1 + e) s χ|T| + log(8 ∑_{a ∩ X ≠ ∅} c_a |T| / ε)`, `m ≥ e² χ|T|`,
`m ≥ log(8 √s ∑_{d_a < R} c_a |T| / ε)` and `(m + 2)² ≥ 2 K (χ|T|)²`. -/
theorem abs_tsum_sub_tsum_truncation_le_of_le {w : κ → ℝ}
    (hwX : ∀ j j', (∀ i ∈ X, Sum.elim qE qV i j = Sum.elim qE qV i j') → w j = w j')
    {Y : Finset E} (hY : ∀ e ∈ Y, .inl e ∈ X) {Γ : ℕ → ℝ} (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ)
    (hw : ∀ j, |w j| ≤ Γ (Y.sup fun e ↦ f e j)) {R : ℕ} {x : ℓ²(κ, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) {T ε K : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
        |T| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |T|) ≤ m)
    (hm' : Real.log (8 * √s * (∑ a with d a < R, fluxTermBound n β t a) * |T| / ε) ≤ m)
    (hK : ∀ l, k + m < l → Γ (l + 1) ≤ K * Γ l)
    (hKm : 2 * K * (χ * |T|) ^ 2 ≤ (m + 2) ^ 2) :
    |∑' j, w j * ‖U T x j‖ ^ 2 - ∑' j, w j * ‖U' T x j‖ ^ 2| ≤
      (ε * Γ (k + m) + 2 * Y.card * Real.exp (-(2 * (m + 1))) * Γ (k + (m + 1))) * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  have hq := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hU'
  exact hU.abs_tsum_sub_tsum_truncation_le_of_le (R := R) (n := s) (g := s * χ)
    (t₀ := {a | ¬Disjoint (termSites plaq hop a) X}) hT hU' hχ0
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (ncard_fluxTermsAt_le plaq hop hs)
    (fun a a' haa ↦ fun h1 ↦ haa h1.symm) (by positivity)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) hd hdX hΓ0 hΓ hw
    (fun e he a ha h1 ↦ Finset.disjoint_left.1 h1 ((mem_fluxTermsAt_iff plaq hop).1 ha) (hY e he))
    (fun a ha l j hj ↦ hwX j l fun i hi ↦ hq.charge_eq i a (fun h1 ↦
      Finset.disjoint_left.1 (not_not.1 ha) (Finset.mem_filter.1 h1).2 hi) l j hj) hx hε hR hm hm'
    hK hKm

end IsUnitary

end GaugeSystem

end LGT

end
