/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCouplingConfinement
import LGTLean.Examples.ZNLimitSpectrum
import LGTLean.Gauge.Lattices.HypercubicTorusConnected

/-!
# Mass gap and linear confinement of untruncated compact QED at strong coupling

The bounds of `LGTLean/Models/PureFlux/StrongCouplingConfinement.lean` for compact QED with the flux cutoff
`|l_e| ≤ M` do not depend on `M`. Here the cutoff is removed. The Kogut–Susskind Hamiltonian acts on
the finitely supported wave functions of the integer fluxes, and its low spectrum on a sector is
given by the min–max values `LGT.Compression.minMaxValue`, infima over trial spaces of finitely
supported wave functions. Such a trial space lies in some flux window. The magnetic term preserves
the divergence, so the eigenvectors of the compression to the fluxes of the window with given
divergence are eigenvectors on the window, to which the bounds with a cutoff apply.

With `δ = g²/2 - 2 e d / g²` and `4 e d (k + 1) ≤ g⁴` (plaquettes of at most `k` links, at most `d`
of them through a link) the conclusions are:

* the infimum `E₀` of the spectrum is attained on the sector without charges;
* the second min–max value on the sector without charges is at least `E₀ + δ n`, with `n` the least
  number of links of a nonzero closed flux, four on the hypercubic torus with `L ≥ 4`;
* the infimum of the spectrum with two static charges `±q ≠ 0` at `x ≠ y` is at least
  `E₀ + δ dist(x, y)`.

The constants do not depend on the lattice. So the volume-uniform mass gap and the bound
`σ ≥ δ` on the string tension hold for the `U(1)` gauge group itself.

**Scope restriction (strong coupling, fixed lattice spacing):** the lattice spacing is fixed and `g`
is larger than an explicit constant; nothing is said about the continuum limit. The statements are
about the min–max values (`LGT.Compression.minMaxValue`); that they are the eigenvalues of the
self-adjoint closure is in `LGTLean/Examples/StrongCouplingU1Spectrum.lean`. See
`docs/paper-gaps/zcr16_strong_coupling_string_tension.tex`.

The section `LGT.Compression` states no gauge theory; it belongs with the min–max values of
`LGTLean/Examples/ZNLimitSpectrum.lean`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1157, at the order zero in the
magnetic term. The theorems here are at nonzero magnetic coupling and are not statements of the
source.

## Main results

* `LGT.Compression.exists_eigenvectors_of_mem_minMaxBounds` — a Rayleigh bound `e` at level `k` on a
  finite set gives `k + 1` orthonormal eigenvectors with eigenvalues at most `e`.
* `LGT.StrongCoupling.IsConfiningVacuum.minMaxValue_eq`,
  `LGT.StrongCoupling.IsConfiningVacuum.add_mul_le_minMaxValue_one`,
  `LGT.StrongCoupling.IsConfiningVacuum.add_mul_le_minMaxValue_pairCharge` — the vacuum energy, the
  mass gap and linear confinement for the min–max values on a finite set of fluxes.
* `LGT.StrongCoupling.minMaxValue_univ_eq`, `LGT.StrongCoupling.mass_gap_hamiltonianKS`,
  `LGT.StrongCoupling.linear_confinement_hamiltonianKS` — the three statements above.
* `LGT.StrongCoupling.hypercubic_untruncated` — on the hypercubic torus.
-/

open LGT.Compression LGT.ZNLimit LGT.AbelianFlux Real Filter Topology

noncomputable section

namespace LGT

namespace Compression

variable {X : Type*} [DecidableEq X] {T : Module.End ℂ (X →₀ ℂ)}

/-- **Eigenvectors from a Rayleigh bound**: on a finite set `t` of basis states, a Rayleigh bound
`e` at level `k` gives `k + 1` orthonormal eigenvectors of the compression with eigenvalues at most
`e`. -/
theorem exists_eigenvectors_of_mem_minMaxBounds {t : Finset X} (hT : IsHermitianKernel T) {k : ℕ}
    {e : ℝ} (he : e ∈ minMaxBounds T t k) :
    ∃ v : Fin (k + 1) → EuclideanSpace ℂ t, Orthonormal ℂ v ∧
      ∀ i, ∃ μ : ℝ, compress t T (v i) = (μ : ℂ) • v i ∧ μ ≤ e := by
  have hS : (compress t T).IsSymmetric := isSymmetric_compressAlong id hT
  obtain ⟨W, hW, -, hb⟩ := exists_of_mem_minMaxBounds t subset_rfl he
  set n := Module.finrank ℂ (EuclideanSpace ℂ t) with hn
  have hkn : k + 1 ≤ n := hW ▸ Submodule.finrank_le W
  let j : Fin (k + 1) → Fin n := fun i ↦ ⟨n - 1 - i, by omega⟩
  have hj : Function.Injective j := fun a b h ↦ by
    have := congrArg Fin.val h
    simp only [j] at this
    exact Fin.ext (by omega)
  refine ⟨fun i ↦ hS.eigenvectorBasis hn.symm (j i),
    (hS.eigenvectorBasis hn.symm).orthonormal.comp j hj, fun i ↦
      ⟨hS.eigenvalues hn.symm (j i), hS.apply_eigenvectorBasis hn.symm (j i), ?_⟩⟩
  refine (hS.eigenvalues_antitone hn.symm (?_ : j (Fin.last k) ≤ j i)).trans
    (hS.eigenvalue_le_of_trial_subspace hn.symm W e hb _
      (by rw [hW]; simp only [j, Fin.val_last]; omega))
  simp only [j, Fin.mk_le_mk, Fin.val_last]
  omega

/-- The coordinates of a vector of `ℓ²(t)` extended by zero to `s ⊇ t`. -/
theorem embedAlong_id_apply {s t : Finset X} (x : EuclideanSpace ℂ t) (y : s) :
    embedAlong id t s x y = if h : (y : X) ∈ t then x ⟨y, h⟩ else 0 := by
  rw [embedAlong_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨y, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h' ↦ hb (Subtype.ext h')
    · simp
  · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h' ↦ h (by rw [← h']; exact c.property)

/-- **Eigenvectors of a sector are eigenvectors**: if `T` preserves the function `r` on the basis
states, an eigenvector of the compression to the states of `s` with `r = q`, extended by zero, is an
eigenvector of the compression to `s`. -/
theorem compress_embedAlong_sector {Q : Type*} [DecidableEq Q] {r : X → Q} (hr : ∀ c c',
    T (Finsupp.single c 1) c' ≠ 0 → r c' = r c) {s : Finset X} {q : Q} {μ : ℂ}
    {x : EuclideanSpace ℂ (s.filter fun c ↦ r c = q)}
    (hx : compress (s.filter fun c ↦ r c = q) T x = μ • x) :
    compress s T (embedAlong id _ s x) = μ • embedAlong id _ s x := by
  have hts := Finset.filter_subset (fun c ↦ r c = q) s
  ext y
  rw [compress_embedAlong_apply (ι := id) (fun c hc ↦ hts hc), PiLp.smul_apply, embedAlong_id_apply]
  split_ifs with h
  · have := congrArg (fun z ↦ z ⟨(y : X), h⟩) hx
    rw [compress_apply] at this
    exact this
  · rw [smul_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_contra h'
    refine h (Finset.mem_filter.mpr ⟨y.property, ?_⟩)
    rw [hr _ _ (left_ne_zero_of_mul h')]
    exact (Finset.mem_filter.mp c.property).2

end Compression

namespace StrongCoupling

/-! ### Min–max values on the sectors of a finite set of fluxes -/

section FluxSector

variable {V E F : Type*} [DecidableEq V] [Fintype E] [AddCommGroup F] (Λ : Lattice V E)

/-- **The fluxes with static charges `q`**: the fluxes with divergence `q`. -/
def fluxSector (q : V → F) : Set (E → F) :=
  {l | Λ.divergence l = q}

theorem zero_mem_fluxSector : (0 : E → F) ∈ fluxSector Λ (0 : V → F) :=
  funext fun v ↦ by simp [Lattice.divergence]

variable {Λ} [DecidableEq F] {s : Finset (E → F)} {h0 : 0 ∈ s} {T : Module.End ℂ ((E → F) →₀ ℂ)}
  (hT : IsHermitianKernel T)
  (hdiv : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → Λ.divergence l' = Λ.divergence l)

include hT hdiv in
/-- **A Rayleigh bound of a sector gives eigenvectors**: for an operator that preserves the
divergence, `k + 1` linearly independent eigenvectors of the compression to a finite set `s` of
fluxes, with divergence `q` and energies at most `e`. -/
theorem exists_eigenvectors_fluxSector {q : V → F} {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds T (s ∩ fluxSector Λ q) k) :
    ∃ v : Fin (k + 1) → EuclideanSpace ℂ s, LinearIndependent ℂ v ∧
      ∀ i, (∀ l, v i l ≠ 0 → Λ.divergence l.val = q) ∧
        ∃ μ : ℝ, compress s T (v i) = (μ : ℂ) • v i ∧ μ ≤ e := by
  classical
  obtain ⟨r, W, hs, hW, hb⟩ := he
  set t := s.filter fun l ↦ Λ.divergence l = q
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hst : (r : Set (E → F)) ⊆ t := fun l hl ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr (hs hl))
  obtain ⟨v, hv, hμ⟩ := exists_eigenvectors_of_mem_minMaxBounds (t := t) hT ⟨r, W, hst, hW, hb⟩
  have hinj : Function.Injective (embedAlong id t s) :=
    embedAlong_injective (fun c hc ↦ hts hc) (Set.injOn_id _)
  refine ⟨fun i ↦ embedAlong id t s (v i),
    hv.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj), fun i ↦ ⟨fun l hl ↦ ?_, ?_⟩⟩
  · rw [embedAlong_id_apply] at hl
    split_ifs at hl with h
    · exact (Finset.mem_filter.mp h).2
    · exact absurd rfl hl
  · obtain ⟨μ, h1, h2⟩ := hμ i
    exact ⟨μ, compress_embedAlong_sector hdiv h1, h2⟩

namespace IsConfiningVacuum

variable {δ E₀ : ℝ} {Ω : EuclideanSpace ℂ s}

/-- **The energy of a confining vacuum is a Rayleigh bound of the sector without charges.** -/
theorem mem_minMaxBounds (h : IsConfiningVacuum Λ s h0 (compress s T) δ E₀ Ω) :
    E₀ ∈ minMaxBounds T (s ∩ fluxSector Λ 0) 0 := by
  classical
  set t := s.filter fun l ↦ Λ.divergence l = 0
  have hts : ∀ c ∈ t, id c ∈ s := fun c hc ↦ Finset.filter_subset _ _ hc
  set x := restrictAlong id t s Ω
  have hx : embedAlong id t s x = Ω := by
    ext l
    rw [embedAlong_restrictAlong_apply hts (Set.injOn_id _), Finset.image_id]
    refine ite_eq_left_iff.mpr fun hl ↦ ?_
    by_contra h0
    exact hl (Finset.mem_filter.mpr
      ⟨l.property, funext (h.isDivergenceFree l (Ne.symm h0))⟩)
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have := h.apply_zero
    rw [← hx, h0, map_zero] at this
    simp at this
  refine ⟨t, Submodule.span ℂ {x}, fun l hl ↦ Finset.mem_filter.mp hl,
    finrank_span_singleton hx0, fun y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [compress_eq_compressAlong, ← inner_embedAlong_compress hts,
    ← norm_embedAlong hts (Set.injOn_id _), map_smul, hx, map_smul, h.apply_eq, smul_comm c,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((E₀ : ℂ) * ((‖c • Ω‖ : ℝ) : ℂ) ^ 2).re ≤ _
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]

include hT in
/-- The energy of a confining vacuum is a lower bound of all Rayleigh bounds. -/
theorem le_of_mem_minMaxBounds (h : IsConfiningVacuum Λ s h0 (compress s T) δ E₀ Ω) (hδ : 0 ≤ δ)
    {e : ℝ} (he : e ∈ minMaxBounds T s 0) : E₀ ≤ e := by
  classical
  obtain ⟨v, hv, hμ⟩ := exists_eigenvectors_of_mem_minMaxBounds (t := s) hT he
  obtain ⟨μ, h1, h2⟩ := hμ 0
  refine le_trans ?_ h2
  by_cases h' : (μ : ℂ) = E₀
  · exact (Complex.ofReal_injective h').ge
  · have := h.gap μ (v 0) (hv.linearIndependent.ne_zero 0) h1 h'
    rw [Complex.ofReal_re] at this
    linarith

include hT hdiv in
/-- **The mass gap as a bound of the second min–max value** of the sector without charges. -/
theorem add_mul_le_of_mem_minMaxBounds_one (h : IsConfiningVacuum Λ s h0 (compress s T) δ E₀ Ω)
    {n : ℕ} (hn : ∀ l ∈ s, Λ.IsDivergenceFree l → l ≠ 0 →
      n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) {e : ℝ}
    (he : e ∈ minMaxBounds T (s ∩ fluxSector Λ 0) 1) : E₀ + δ * n ≤ e := by
  obtain ⟨v, hv, hvi⟩ := exists_eigenvectors_fluxSector hT hdiv he
  -- Two independent eigenvectors are not both ground states.
  obtain ⟨i, hi⟩ : ∃ i, ¬ ∃ c : ℂ, v i = c • Ω := by
    by_contra! hall
    obtain ⟨a, ha⟩ := hall 0
    obtain ⟨b, hb⟩ := hall 1
    have h3 := Fintype.linearIndependent_iff.mp hv ![b, -a] (by
      rw [Fin.sum_univ_two, ha, hb]
      simp [smul_smul, mul_comm]) 1
    have h4 : a = 0 := by simpa using h3
    exact hv.ne_zero 0 (by rw [ha, h4, zero_smul])
  obtain ⟨hq, μ, hμ, hμe⟩ := hvi i
  have h1 := h.mass_gap hn (hv.ne_zero i) hμ (fun l hl v ↦ congrFun (hq l hl) v)
    fun h' ↦ hi ⟨_, h.eq_smul _ (by rw [hμ, h'])⟩
  rw [Complex.ofReal_re] at h1
  linarith

include hT hdiv in
/-- **Linear confinement as a bound of the Rayleigh bounds** of a sector with two static charges. -/
theorem add_mul_le_of_mem_minMaxBounds_pairCharge [Finite V]
    (h : IsConfiningVacuum Λ s h0 (compress s T) δ E₀ Ω) {x y : V} (hxy : x ≠ y) {q : F}
    (hq : q ≠ 0) {n : ℕ} (hn : ∀ p : Λ.Path x y, n ≤ p.length) {e : ℝ}
    (he : e ∈ minMaxBounds T (s ∩ fluxSector Λ (Lattice.pairCharge x y q)) 0) :
    E₀ + δ * n ≤ e := by
  obtain ⟨v, hv, hvi⟩ := exists_eigenvectors_fluxSector hT hdiv he
  obtain ⟨hdiv', μ, hμ, hμe⟩ := hvi 0
  have h1 := h.linear_confinement hxy hq hn (hv.ne_zero 0) hμ hdiv'
  rw [Complex.ofReal_re] at h1
  linarith

/-! ### The min–max values -/

include hT in
/-- **The vacuum energy is the least min–max value** on all fluxes of the finite set, and on those
without charges. -/
theorem minMaxValue_eq (h : IsConfiningVacuum Λ s h0 (compress s T) δ E₀ Ω) (hδ : 0 ≤ δ) :
    minMaxValue T s 0 = E₀ ∧ minMaxValue T (s ∩ fluxSector Λ 0) 0 = E₀ := by
  have hsub : minMaxBounds T (s ∩ fluxSector Λ 0) 0 ⊆ minMaxBounds T s 0 := by
    rintro e ⟨r, W, hr, hW⟩
    exact ⟨r, W, hr.trans Set.inter_subset_left, hW⟩
  have hle : ∀ e ∈ minMaxBounds T s 0, E₀ ≤ e := fun e ↦ h.le_of_mem_minMaxBounds hT hδ
  have hmem := h.mem_minMaxBounds
  exact ⟨le_antisymm (csInf_le ⟨E₀, hle⟩ (hsub hmem)) (le_csInf ⟨_, hsub hmem⟩ hle),
    le_antisymm (csInf_le ⟨E₀, fun e he ↦ hle e (hsub he)⟩ hmem)
      (le_csInf ⟨_, hmem⟩ fun e he ↦ hle e (hsub he))⟩

include hT hdiv in
/-- **The mass gap for the min–max values** of the sector without charges, if the finite set has a
nonzero closed flux. -/
theorem add_mul_le_minMaxValue_one (h : IsConfiningVacuum Λ s h0 (compress s T) δ E₀ Ω) {n : ℕ}
    (hn : ∀ l ∈ s, Λ.IsDivergenceFree l → l ≠ 0 →
      n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card)
    (hne : ∃ l ∈ s, Λ.IsDivergenceFree l ∧ l ≠ 0) :
    E₀ + δ * n ≤ minMaxValue T (s ∩ fluxSector Λ 0) 1 := by
  classical
  refine le_csInf ?_ fun e he ↦ h.add_mul_le_of_mem_minMaxBounds_one hT hdiv hn he
  obtain ⟨l, hls, hl, hl0⟩ := hne
  refine minMaxBounds_nonempty _ (s := {0, l}) ?_ (by rw [Finset.card_pair hl0.symm])
  rw [Finset.coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨⟨h0, zero_mem_fluxSector Λ⟩, hls, funext hl⟩

include hT hdiv in
/-- **Linear confinement for the min–max values**, if the finite set has a flux with the given
charges. -/
theorem add_mul_le_minMaxValue_pairCharge [Finite V]
    (h : IsConfiningVacuum Λ s h0 (compress s T) δ E₀ Ω) {x y : V} (hxy : x ≠ y) {q : F}
    (hq : q ≠ 0) {n : ℕ} (hn : ∀ p : Λ.Path x y, n ≤ p.length)
    (hne : ∃ l ∈ s, Λ.divergence l = Lattice.pairCharge x y q) :
    E₀ + δ * n ≤ minMaxValue T (s ∩ fluxSector Λ (Lattice.pairCharge x y q)) 0 := by
  classical
  refine le_csInf ?_ fun e he ↦ h.add_mul_le_of_mem_minMaxBounds_pairCharge hT hdiv hxy hq hn he
  obtain ⟨l, hls, hl⟩ := hne
  exact minMaxBounds_nonempty _ (s := {l}) (by simpa using ⟨hls, hl⟩) (by simp)

end IsConfiningVacuum

end FluxSector

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- The Kogut–Susskind Hamiltonian preserves the divergence of the flux. -/
theorem divergence_eq_of_hamiltonianKS {g : ℝ} (l l' : E → ℤ)
    (h : hamiltonianKS Λ plaq g (Finsupp.single l 1) l' ≠ 0) :
    Λ.divergence l' = Λ.divergence l := by
  by_contra hne
  refine h ?_
  have h0 : ∀ u : E → ℤ, Λ.divergence u = Λ.divergence l → u ≠ l' := fun u hu h ↦
    hne (h ▸ hu)
  have hloop : ∀ p, Λ.divergence (plaq p).2.flow = 0 := fun p ↦
    funext (plaq p).2.divergence_flow_loop
  have hadd : ∀ p, Λ.divergence (l + (plaq p).2.flow) = Λ.divergence l := fun p ↦ by
    funext v
    rw [Lattice.divergence_add, hloop p, Pi.zero_apply, add_zero]
  have hsub : ∀ p, Λ.divergence (l - (plaq p).2.flow) = Λ.divergence l := fun p ↦ by
    funext v
    rw [sub_eq_add_neg, Lattice.divergence_add, Lattice.divergence_neg, hloop p, Pi.zero_apply,
      neg_zero, add_zero]
  rw [hamiltonianKS_eq]
  simp [h0 l rfl, h0 _ (hadd _), h0 _ (hsub _)]

/-- **The Kogut–Susskind Hamiltonian is bounded below** by `-|P| / g²`: so are its Rayleigh
bounds. -/
theorem neg_le_of_mem_minMaxBounds_hamiltonianKS {g : ℝ} {S : Set (E → ℤ)} {k : ℕ}
    {e : ℝ} (he : e ∈ minMaxBounds (hamiltonianKS Λ plaq g) S k) :
    -(Fintype.card P * (g ^ 2)⁻¹) ≤ e := by
  set K := Finset.univ.sup fun p ↦ Finset.univ.sup fun e ↦ ((plaq p).2.flow e).natAbs
  have hK : ∀ p e, |(plaq p).2.flow e| ≤ K := fun p e ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun e ↦ ((plaq p).2.flow e).natAbs)
      (Finset.mem_univ e)).trans (Finset.le_sup
        (f := fun p ↦ Finset.univ.sup fun e ↦ ((plaq p).2.flow e).natAbs) (Finset.mem_univ p))
  obtain ⟨M, hM⟩ := exists_mem_minMaxBounds_hamiltonianZN Λ plaq hK g
    (S' := fun _ ↦ Set.univ) (fun _ _ _ ↦ Set.mem_univ _) he
  have h0 : Tendsto (fun N : ℕ ↦ 2 * π / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlim : Tendsto (fun N : ℕ ↦ e + Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24) atTop
      (𝓝 e) := by
    have := ((((h0.pow 2).const_mul (Fintype.card E * g ^ 2 : ℝ)).mul_const
      ((M : ℝ) ^ 4)).div_const 24).const_add e
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop (2 * M + K)] with N hN
  have : NeZero N := ⟨by omega⟩
  exact neg_le_of_mem_minMaxBounds Λ plaq g (hM N hN)

omit [DecidableEq E] in
/-- A finite set of integer fluxes lies in a flux window. -/
theorem exists_subset_window [DecidableEq E] (s : Finset (E → ℤ)) : ∃ M, s ⊆ window E M := by
  refine ⟨s.sup fun l ↦ Finset.univ.sup fun e ↦ (l e).natAbs, fun l hl ↦ mem_window.mpr fun e ↦ ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun e ↦ (l e).natAbs) (Finset.mem_univ e)).trans
    (Finset.le_sup (f := fun l ↦ Finset.univ.sup fun e ↦ (l e).natAbs) hl)

/-! ### Removing the cutoff -/

section Bounds

variable {Λ plaq} {g δ : ℝ}

omit [Fintype V] [DecidableEq V] [Fintype P] in
/-- A Rayleigh bound on a set of integer fluxes is one on the fluxes of a window. -/
theorem exists_mem_minMaxBounds_window {T : Module.End ℂ ((E → ℤ) →₀ ℂ)} {S : Set (E → ℤ)} {k : ℕ}
    {e : ℝ} (he : e ∈ minMaxBounds T S k) : ∃ M, e ∈ minMaxBounds T (window E M ∩ S) k := by
  obtain ⟨s, W, hs, hW⟩ := he
  obtain ⟨M, hM⟩ := exists_subset_window s
  exact ⟨M, s, W, fun l hl ↦ ⟨hM hl, hs hl⟩, hW⟩

/-- **The ground state energy with a cutoff is a Rayleigh bound of the sector without charges**, so
at least the infimum of the spectrum without a cutoff. -/
theorem minMaxValue_le_of_isConfiningVacuum {M : ℕ} {E₀ : ℝ}
    {Ω : EuclideanSpace ℂ (window E M)}
    (h : IsConfiningVacuum Λ (window E M) (zero_mem_window M)
      (compress (window E M) (hamiltonianKS Λ plaq g)) δ E₀ Ω) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 ≤ E₀ := by
  obtain ⟨s, W, hs, hW⟩ := h.mem_minMaxBounds
  exact csInf_le ⟨_, fun _ he ↦ neg_le_of_mem_minMaxBounds_hamiltonianKS Λ plaq he⟩
    ⟨s, W, hs.trans Set.inter_subset_right, hW⟩

/-- The bounds with a cutoff `M`, with the same `δ` for every `M`. -/
abbrev IsConfiningForAllCutoffs (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g δ : ℝ) :
    Prop :=
  ∀ M : ℕ, ∃ E₀ Ω, IsConfiningVacuum Λ (window E M) (zero_mem_window M)
    (compress (window E M) (hamiltonianKS Λ plaq g)) δ E₀ Ω

/-- Linear confinement without a cutoff, from the bounds with a cutoff. -/
theorem IsConfiningForAllCutoffs.linear_confinement (h : IsConfiningForAllCutoffs Λ plaq g δ)
    {x y : V} (hxy : x ≠ y) {q : ℤ} (hq : q ≠ 0) {n : ℕ}
    (hn : ∀ p : Λ.Path x y, n ≤ p.length) (hp : Nonempty (Λ.Path x y)) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 + δ * n ≤
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ (Lattice.pairCharge x y q)) 0 := by
  refine le_csInf ?_ fun e he ↦ ?_
  · obtain ⟨p⟩ := hp
    refine minMaxBounds_nonempty _ (s := {q • p.flow}) ?_ (by simp)
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    funext v
    rw [Lattice.divergence_zsmul, Lattice.Path.divergence_flow]
    simp only [Lattice.pairCharge, Pi.sub_apply, Pi.single_apply, eq_comm (a := v), smul_eq_mul]
    split_ifs <;> simp
  · obtain ⟨M, hM⟩ := exists_mem_minMaxBounds_window he
    obtain ⟨E₀, Ω, hΩ⟩ := h M
    exact (add_le_add_left (minMaxValue_le_of_isConfiningVacuum hΩ) _).trans
      (hΩ.add_mul_le_of_mem_minMaxBounds_pairCharge (isHermitianKernel_hamiltonianKS Λ plaq g)
        (divergence_eq_of_hamiltonianKS Λ plaq) hxy hq hn hM)

/-- The mass gap without a cutoff, from the bounds with a cutoff. -/
theorem IsConfiningForAllCutoffs.mass_gap (h : IsConfiningForAllCutoffs Λ plaq g δ)
    {n : ℕ} (hn : ∀ l : E → ℤ, Λ.IsDivergenceFree l → l ≠ 0 →
      n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card)
    (hne : ∃ l : E → ℤ, Λ.IsDivergenceFree l ∧ l ≠ 0) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 + δ * n ≤
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 1 := by
  refine le_csInf ?_ fun e he ↦ ?_
  · obtain ⟨l, hl, hl0⟩ := hne
    refine minMaxBounds_nonempty _ (s := {0, l}) ?_ (by rw [Finset.card_pair hl0.symm])
    rw [Finset.coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨funext fun v ↦ by simp [Lattice.divergence], funext hl⟩
  · obtain ⟨M, hM⟩ := exists_mem_minMaxBounds_window he
    obtain ⟨E₀, Ω, hΩ⟩ := h M
    exact (add_le_add_left (minMaxValue_le_of_isConfiningVacuum hΩ) _).trans
      (hΩ.add_mul_le_of_mem_minMaxBounds_one (isHermitianKernel_hamiltonianKS Λ plaq g)
        (divergence_eq_of_hamiltonianKS Λ plaq) (fun l _ ↦ hn l) hM)

/-- The infimum of the spectrum is attained without charges, from the bounds with a cutoff. -/
theorem IsConfiningForAllCutoffs.minMaxValue_univ (h : IsConfiningForAllCutoffs Λ plaq g δ)
    (hδ : 0 ≤ δ) :
    minMaxValue (hamiltonianKS Λ plaq g) Set.univ 0 =
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 := by
  have hsub : (({0} : Finset (E → ℤ)) : Set (E → ℤ)) ⊆ fluxSector Λ 0 := by
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact funext fun v ↦ by simp [Lattice.divergence]
  refine le_antisymm (csInf_le_csInf
    ⟨_, fun _ he ↦ neg_le_of_mem_minMaxBounds_hamiltonianKS Λ plaq he⟩
    (minMaxBounds_nonempty _ hsub (by simp)) ?_)
    (le_csInf (minMaxBounds_nonempty _ (Set.subset_univ _) (Finset.card_singleton 0).ge)
      fun e he ↦ ?_)
  · rintro e ⟨s, W, -, hW⟩
    exact ⟨s, W, Set.subset_univ _, hW⟩
  · obtain ⟨M, hM⟩ := exists_mem_minMaxBounds_window he
    rw [Set.inter_univ] at hM
    obtain ⟨E₀, Ω, hΩ⟩ := h M
    exact (minMaxValue_le_of_isConfiningVacuum hΩ).trans
      (hΩ.le_of_mem_minMaxBounds (isHermitianKernel_hamiltonianKS Λ plaq g) hδ hM)

end Bounds

section Theorems

variable {g : ℝ} (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
  (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
  (hstrong : 4 * exp 1 * d * (k + 1) ≤ g ^ 4)

include hg hk hplaq hlink hstrong

/-- **The vacuum of untruncated compact QED carries no charge**: at strong coupling the infimum of
the spectrum on all fluxes is that of the sector without charges. -/
theorem minMaxValue_univ_eq :
    minMaxValue (hamiltonianKS Λ plaq g) Set.univ 0 =
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 := by
  refine IsConfiningForAllCutoffs.minMaxValue_univ
    (exists_isConfiningVacuum_hamiltonianKS Λ plaq hg hk hplaq hlink hstrong) ?_
  have hg2 : 0 < g ^ 2 := by positivity
  have hk' : (0 : ℝ) ≤ k := k.cast_nonneg
  have hd : 0 ≤ 4 * exp 1 * d := by positivity
  rw [sub_nonneg, div_le_div_iff₀ hg2 two_pos]
  nlinarith [mul_nonneg hd hk']

/-- **Mass gap of untruncated compact QED at strong coupling**: if every nonzero closed flux
occupies at least `n` links, the second min–max value on the sector without charges exceeds the
first by at least `(g²/2 - 2 e d / g²) n`, uniformly in the size of the lattice. -/
theorem mass_gap_hamiltonianKS {n : ℕ} (hn : ∀ l : E → ℤ, Λ.IsDivergenceFree l → l ≠ 0 →
      n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card)
    (hne : ∃ l : E → ℤ, Λ.IsDivergenceFree l ∧ l ≠ 0) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 +
        (g ^ 2 / 2 - 2 * exp 1 * d / g ^ 2) * n ≤
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 1 :=
  IsConfiningForAllCutoffs.mass_gap
    (exists_isConfiningVacuum_hamiltonianKS Λ plaq hg hk hplaq hlink hstrong) hn hne

/-- **Linear confinement of untruncated compact QED at strong coupling**: with static charges
`q ≠ 0` at `x` and `-q` at `y ≠ x`, joined by paths all of at least `n` links, the infimum of
the spectrum exceeds that without charges by at least `(g²/2 - 2 e d / g²) n`. So the string tension
is at least `g²/2 - 2 e d / g²`, uniformly in the size of the lattice. At order zero in the
magnetic term it is `g²/2` (arXiv:1503.02312v2, lines 1133–1157). -/
theorem linear_confinement_hamiltonianKS {x y : V} (hxy : x ≠ y) {q : ℤ} (hq : q ≠ 0) {n : ℕ}
    (hn : ∀ p : Λ.Path x y, n ≤ p.length) (hp : Nonempty (Λ.Path x y)) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 +
        (g ^ 2 / 2 - 2 * exp 1 * d / g ^ 2) * n ≤
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ (Lattice.pairCharge x y q)) 0 :=
  IsConfiningForAllCutoffs.linear_confinement
    (exists_isConfiningVacuum_hamiltonianKS Λ plaq hg hk hplaq hlink hstrong) hxy hq hn hp

end Theorems

/-- **Untruncated compact QED on the hypercubic torus** `(ℤ_L)^D`, `L ≥ 4`, `D ≥ 1`, for
`g⁴ ≥ 40 e (D - 1)`: with `δ = g²/2 - 4 e (D - 1) / g² ≥ (4/5) g²/2`, the infimum of the spectrum
is that of the sector without charges, the gap of that sector is at least `4 δ`, and static charges
`±q ≠ 0` at `x ≠ y` cost at least `δ n` if every path from `x` to `y` has at least `n` links. The
constants do not depend on `L`. -/
theorem hypercubic_untruncated {L D : ℕ} [NeZero L] (hL : 4 ≤ L) (hD : 1 ≤ D) {g : ℝ} (hg : g ≠ 0)
    (hstrong : 40 * exp 1 * (D - 1 : ℕ) ≤ g ^ 4) :
    let δ := g ^ 2 / 2 - 4 * exp 1 * (D - 1 : ℕ) / g ^ 2
    let H := hamiltonianKS (hypercubicTorus L D) (hypercubicSquares L D) g
    let E₀ := minMaxValue H (fluxSector (hypercubicTorus L D) 0) 0
    4 / 5 * (g ^ 2 / 2) ≤ δ ∧ minMaxValue H Set.univ 0 = E₀ ∧
      E₀ + 4 * δ ≤ minMaxValue H (fluxSector (hypercubicTorus L D) 0) 1 ∧
      ∀ (x y : Fin D → ZMod L) (q : ℤ) (n : ℕ), x ≠ y → q ≠ 0 →
        (∀ p : (hypercubicTorus L D).Path x y, n ≤ p.length) →
        E₀ + δ * n ≤
          minMaxValue H (fluxSector (hypercubicTorus L D) (Lattice.pairCharge x y q)) 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hg2 : 0 < g ^ 2 := by positivity
  intro δ H E₀
  have hs : 4 * exp 1 * (2 * (D - 1) : ℕ) * ((4 : ℕ) + 1) ≤ g ^ 4 := by push_cast; linarith
  have hc := fun p ↦ (card_links_hypercubicSquares (L := L) (d := D) p).le
  have hδ : g ^ 2 / 2 - 2 * exp 1 * (2 * (D - 1) : ℕ) / g ^ 2 = δ := by
    simp only [δ]
    push_cast
    ring
  refine ⟨?_, minMaxValue_univ_eq _ _ hg (by norm_num) hc
    card_filter_mem_links_hypercubicSquares_le hs, ?_, fun x y q n hxy hq hn ↦ ?_⟩
  · have : 4 * exp 1 * (D - 1 : ℕ) / g ^ 2 ≤ g ^ 2 / 10 := by
      rw [div_le_div_iff₀ hg2 (by norm_num)]
      linarith
    simp only [δ]
    linarith
  · have h := mass_gap_hamiltonianKS _ _ hg (by norm_num) hc
      card_filter_mem_links_hypercubicSquares_le hs (n := 4)
      (fun l hl h0 ↦ four_le_card_support_hypercubic hL hl h0) ?_
    · rw [hδ] at h
      push_cast at h
      linarith
    · -- The flux one on every link of the first direction is closed.
      let μ : Fin D := ⟨0, hD⟩
      refine ⟨fun e ↦ if e.2 = μ then 1 else 0, fun v ↦ ?_, fun h ↦ ?_⟩
      · simp [Lattice.divergence, Fintype.sum_prod_type, ← eq_sub_iff_add_eq,
          Finset.sum_comm (s := (Finset.univ : Finset (Fin D → ZMod L)))]
      · simpa using congrFun h (0, μ)
  · have h := linear_confinement_hamiltonianKS _ _ hg (by norm_num) hc
      card_filter_mem_links_hypercubicSquares_le hs hxy hq hn
      (hypercubicTorus_connected x y)
    rwa [hδ] at h

end StrongCoupling

end LGT

end
