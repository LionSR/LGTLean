/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.MagneticSpectrum

/-!
# Vortices of a finite group on the torus

The magnetic Hamiltonian `H_B = -β Σ_p (W_p + W_p†)` of a finite group `G` on the `L × L`
square torus. Its energy above the ground energy `E₀ = -2βn L²` is a sum of vortex energies
`2β (n - Re χ_D(h_p))` over the plaquettes `p` with nontrivial holonomy `h_p`
(`LGT.GroupElement.magneticEnergy_eq_add_sum_vortexEnergy`), so its spectrum on the
gauge-invariant subspace is a question about which holonomies the torus allows.

**The torus constraint.** The relation of a flat plaquette at `v`,
`g(v, →) g(v + x̂, ↑) = g(v, ↑) g(v + ŷ, →)`, carries the holonomy of each row up the column
`x = 0` to that of the row above. If every plaquette but the one at `(-1, -1)` is flat, this
transport closes around the torus everywhere except at that plaquette, and the defect is measured
by the windings `a`, `b` (`LGT.QuantumDouble.winding`): **the holonomy of a single vortex is a
conjugate of the commutator `a b a⁻¹ b⁻¹` of the windings**, and so itself a commutator. By
translation the same holds for a single vortex at any plaquette. Conversely the configuration
`LGT.QuantumDouble.windingConfig a b` is a single vortex of holonomy `a b a⁻¹ b⁻¹`. So the
holonomies of single vortices on the torus are exactly the commutators of `G`; for an abelian
group the only commutator is `1` and there is no single vortex
(`LGT.QuantumDouble.card_excited_ne_one`).

**The gap.** A configuration that is not flat has either exactly one excited plaquette, whose
holonomy is a nontrivial commutator `c`, or at least two, each costing at least the least vortex
energy `2β (n - Re χ_D(a))` over `a ≠ 1`. For a unitary representation, `β ≥ 0` and `L ≥ 2`
the gap of `H_B` on the gauge-invariant subspace is therefore the minimum of the energy of a
single vortex, minimized over the nontrivial commutators, and twice the least vortex energy,
attained by a pair of vortices `a`, `a⁻¹` on the two sides of one link. The minimum is positive,
and so the gap, when the representation is faithful and `β > 0`.

**A representation that is not faithful.** Vortices with holonomy in the kernel `K` of `D` cost
nothing. Passing to the image of the configuration in `G / K`, the range of `D`, a configuration
whose holonomies lie in `K` at every plaquette but one has there a holonomy on which `D` takes the
value of a commutator. The gap is therefore the minimum of `2β (n - Re χ_D(c))` over the
commutators `c ∉ K` and twice `2β (n - Re χ_D(a))` over `a ∉ K`; when every commutator lies in
`K` it is the second alone.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `HB` and `discmag` (lines 585–599) and lines
600–601 (a plaquette in the class `C` is a localized magnetic vortex of mass proportional to
`dim(j) - χ_j(C)`). The constraint on the torus, the classification of single vortices and the
gap are not stated in the source; they are proved here. See `docs/paper-gaps/qd_torus_scope.tex`.

## Main definitions

* `LGT.QuantumDouble.translate` — the translate of a configuration on the torus.

## Main results

* `LGT.QuantumDouble.exists_holonomy_neg_one_eq_conj_commutator` — **the torus constraint**: if
  every plaquette other than the one at `(-1, -1)` is flat, its holonomy is a conjugate of the
  commutator of the windings.
* `LGT.QuantumDouble.holonomy_mem_commutatorSet_of_single` — the holonomy of a single vortex on
  the torus is a commutator.
* `LGT.QuantumDouble.exists_single_iff_mem_commutatorSet` — **the holonomies of single vortices on
  the torus are exactly the commutators.**
* `LGT.QuantumDouble.add_min_le_magneticEnergy` — a configuration that is not flat costs at least
  the least single vortex or twice the least vortex.
* `LGT.QuantumDouble.physical_gap` — **the gap of `H_B` on the gauge-invariant subspace of the
  torus**, for any finite group: both candidate values are eigenvalues, and every other
  gauge-invariant eigenvalue is at least their minimum.
* `LGT.QuantumDouble.isLeast_physical_gap` — for a faithful representation and `β > 0`, the gap
  is exactly that minimum.
* `LGT.QuantumDouble.exists_map_holonomy_eq_of_single` — modulo a homomorphism, the holonomy of a
  single vortex is the image of a commutator.
* `LGT.QuantumDouble.isLeast_physical_gap_of_map_ne_one` — **the exact gap for any unitary
  representation**, faithful or not, as a minimum over holonomies outside its kernel.
* `LGT.QuantumDouble.isLeast_physical_gap_of_commutatorSet_subset_ker` — the exact gap when
  every commutator lies in the kernel: twice the least vortex outside the kernel.
-/

open ManyBody
open scoped commutatorElement

noncomputable section

namespace LGT

namespace QuantumDouble

open GroupElement

variable {G : Type*} [Group G] {L : ℕ}

/-! ### Plaquette relations with defects -/

section Relations

variable {g : (ZMod L × ZMod L) × Bool → G}

/-- The relation of a flat plaquette: the two paths from its lower left to its upper right corner
have the same holonomy. -/
theorem plaquette_relation_of_holonomy_eq_one {v : ZMod L × ZMod L}
    (h : (squarePlaquette v).holonomy g = 1) :
    g (v, false) * g ((v.1 + 1, v.2), true) = g (v, true) * g ((v.1, v.2 + 1), false) := by
  rw [holonomy_squarePlaquette, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- If the first `x` plaquettes of the row at height `y` are flat, the vertical link at `x` is the
vertical link at `0` transported along the rows at heights `y` and `y + 1`. -/
theorem rowHol_mul_vertical_of_holonomy (y : ZMod L) (x : ℕ)
    (h : ∀ s < x, (squarePlaquette ((s : ZMod L), y)).holonomy g = 1) :
    rowHol g y x * g (((x : ZMod L), y), true) = g ((0, y), true) * rowHol g (y + 1) x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [rowHol_succ, rowHol_succ, Nat.cast_succ, mul_assoc,
      plaquette_relation_of_holonomy_eq_one (h x (Nat.lt_succ_self x)), ← mul_assoc,
      ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs), mul_assoc]

/-- If the plaquettes of the first `n` rows are flat, the holonomy of the row at height `n`,
transported to the origin along the column `x = 0`, is the holonomy of the row `y = 0`. -/
theorem colHol_mul_rowHol_of_holonomy (n : ℕ)
    (h : ∀ t < n, ∀ s < L, (squarePlaquette ((s : ZMod L), (t : ZMod L))).holonomy g = 1) :
    colHol g n * rowHol g (n : ZMod L) L = rowHol g 0 L * colHol g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := rowHol_mul_vertical_of_holonomy (n : ZMod L) L (h n (Nat.lt_succ_self n))
    rw [ZMod.natCast_self] at h'
    rw [colHol_succ, Nat.cast_succ, mul_assoc, ← h', ← mul_assoc,
      ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht), mul_assoc]

/-- The group identity behind the torus constraint. -/
private theorem eq_conj_commutator_aux {a b c r u s t r₀ f : G} (ha : a = r₀ * f)
    (hb : b = c * s) (hB : c * (r * u) = a * c) (hA : r * t = s * r₀) :
    u * s * f⁻¹ * t⁻¹ = (c * r)⁻¹ * (a * b * a⁻¹ * b⁻¹) * (c * r) := by
  subst ha hb
  obtain rfl : s = r * t * r₀⁻¹ := by rw [hA]; group
  obtain rfl : f = r₀⁻¹ * (c * (r * u)) * c⁻¹ := by rw [hB]; group
  group

/-- **The torus constraint**: if every plaquette other than the one at `(-1, -1)` is flat, the
holonomy of that plaquette is a conjugate of the commutator `a b a⁻¹ b⁻¹` of the windings
`(a, b)` of the configuration. The conjugating element is the holonomy along the column `x = 0`
to the height `L - 1` and then along that row to `L - 1`. Not stated in arXiv:1409.3085v2; see
`docs/paper-gaps/qd_torus_scope.tex`. -/
theorem exists_holonomy_neg_one_eq_conj_commutator [NeZero L]
    {g : (ZMod L × ZMod L) × Bool → G}
    (h : ∀ v, v ≠ -1 → (squarePlaquette v).holonomy g = 1) :
    ∃ w : G, (squarePlaquette (-1 : ZMod L × ZMod L)).holonomy g =
      w * ((winding g).1 * (winding g).2 * (winding g).1⁻¹ * (winding g).2⁻¹) * w⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hc : ((m : ℕ) : ZMod (m + 1)) + 1 = 0 := by
    rw [← Nat.cast_succ, ZMod.natCast_self]
  have hm : (-1 : ZMod (m + 1) × ZMod (m + 1)) = ((m : ZMod (m + 1)), (m : ZMod (m + 1))) :=
    Prod.ext (eq_neg_of_add_eq_zero_left hc).symm (eq_neg_of_add_eq_zero_left hc).symm
  have hne : ∀ k < m, (k : ZMod (m + 1)) ≠ m := fun k hk he ↦
    natCast_add_one_ne_zero (L := m + 1) (n := k) (by omega) (by rw [he, hc])
  have hB := colHol_mul_rowHol_of_holonomy (g := g) m fun t ht s _ ↦
    h _ fun he ↦ hne t ht (by rw [hm] at he; exact congrArg Prod.snd he)
  have hA := rowHol_mul_vertical_of_holonomy (g := g) (m : ZMod (m + 1)) m fun s hs ↦
    h _ fun he ↦ hne s hs (by rw [hm] at he; exact congrArg Prod.fst he)
  rw [rowHol_succ g (m : ZMod (m + 1)) m] at hB
  rw [hc] at hA
  rw [hm, holonomy_squarePlaquette]
  simp only [hc]
  refine ⟨(colHol g m * rowHol g (m : ZMod (m + 1)) m)⁻¹, ?_⟩
  rw [inv_inv]
  exact eq_conj_commutator_aux (rowHol_succ g 0 m) (colHol_succ g m) hB hA

end Relations

/-! ### Translations -/

section Translate

/-- The translate of a configuration on the torus by `t`: the link at `v` carries what the link
at `v + t` carried. -/
def translate (t : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → G) :
    (ZMod L × ZMod L) × Bool → G :=
  fun e ↦ g (e.1 + t, e.2)

/-- The plaquette at `v` of the translate by `t` is the plaquette at `v + t`. -/
theorem holonomy_translate (t v : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → G) :
    (squarePlaquette v).holonomy (translate t g) = (squarePlaquette (v + t)).holonomy g := by
  obtain ⟨t₁, t₂⟩ := t
  obtain ⟨v₁, v₂⟩ := v
  simp only [holonomy_squarePlaquette, translate, Prod.mk_add_mk, add_right_comm _ (1 : ZMod L)]

end Translate

/-! ### Single vortices -/

section Single

variable [NeZero L]

/-- The holonomy of a single vortex on the torus, at any plaquette `i`, is a commutator. -/
theorem holonomy_mem_commutatorSet_of_single {g : (ZMod L × ZMod L) × Bool → G}
    (i : ZMod L × ZMod L) (h : ∀ v, v ≠ i → (squarePlaquette v).holonomy g = 1) :
    (squarePlaquette i).holonomy g ∈ commutatorSet G := by
  have h' : ∀ v, v ≠ -1 → (squarePlaquette v).holonomy (translate (i + 1) g) = 1 := by
    intro v hv
    rw [holonomy_translate]
    refine h _ fun he ↦ hv ?_
    linear_combination he
  obtain ⟨w, hw⟩ := exists_holonomy_neg_one_eq_conj_commutator h'
  have hi : (-1 : ZMod L × ZMod L) + (i + 1) = i := by ring
  rw [holonomy_translate, hi, ← commutatorElement_def, conjugate_commutatorElement] at hw
  exact mem_commutatorSet_iff.2 ⟨_, _, hw.symm⟩

omit [NeZero L] in
/-- The configuration of a pair `(a, b)` is a single vortex at `(-1, -1)`, with holonomy the
commutator `⁅a, b⁆`. -/
theorem holonomy_windingConfig_eq_ite (a b : G) (v : ZMod L × ZMod L) :
    (squarePlaquette v).holonomy (windingConfig a b) = if v = -1 then ⁅a, b⁆ else 1 := by
  rw [holonomy_windingConfig, commutatorElement_def]
  simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
    add_eq_zero_iff_eq_neg]

/-- **The holonomies of single vortices on the torus are exactly the commutators**: there is a
configuration whose only excited plaquette is `i`, with holonomy `x`, if and only if `x` is a
commutator. For an abelian group the only commutator is `1`, and there is no single vortex. -/
theorem exists_single_iff_mem_commutatorSet (i : ZMod L × ZMod L) (x : G) :
    (∃ g : (ZMod L × ZMod L) × Bool → G,
        (∀ v, v ≠ i → (squarePlaquette v).holonomy g = 1) ∧ (squarePlaquette i).holonomy g = x) ↔
      x ∈ commutatorSet G := by
  refine ⟨fun ⟨g, hg, hx⟩ ↦ hx ▸ holonomy_mem_commutatorSet_of_single i hg, fun hx ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.1 hx
  refine ⟨translate (-1 - i) (windingConfig a b), fun v hv ↦ ?_, ?_⟩
  · rw [holonomy_translate, holonomy_windingConfig_eq_ite, ite_eq_right]
    intro he
    exact hv (by linear_combination he)
  · rw [holonomy_translate, holonomy_windingConfig_eq_ite, ite_eq_left (by ring)]

end Single

/-! ### The gap -/

section Gap

variable [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {β : ℝ}

/-- **A configuration on the torus that is not flat costs at least the least single vortex or
twice the least vortex**: if `Re χ_D ≤ m₁` on the nontrivial commutators, `Re χ_D ≤ m₂ ≤ n` off
the identity and `β ≥ 0`, its energy is at least
`-2βn L² + min (2β (n - m₁)) (2 · 2β (n - m₂))`. A single vortex has a nontrivial commutator as
holonomy (`LGT.QuantumDouble.holonomy_mem_commutatorSet_of_single`); otherwise at least two
plaquettes are excited. -/
theorem add_min_le_magneticEnergy (hβ : 0 ≤ β) {m₁ m₂ : ℝ}
    (hm₁ : ∀ h ∈ commutatorSet G, h ≠ 1 → (D h).trace.re ≤ m₁)
    (hm₂ : ∀ h, h ≠ 1 → (D h).trace.re ≤ m₂) (hmn : m₂ ≤ Fintype.card n)
    {g : (ZMod L × ZMod L) × Bool → G} (hg : ¬IsFlat (squareTorusPlaquettes L) g) :
    -(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
        min (2 * β * (Fintype.card n - m₁)) (2 * (2 * β * (Fintype.card n - m₂))) ≤
      magneticEnergy (squareTorusPlaquettes L) D β g := by
  classical
  by_cases hs : ∃ i, ∀ v, v ≠ i → (squarePlaquette v).holonomy g = 1
  · obtain ⟨i, hi⟩ := hs
    rw [magneticEnergy_eq_of_single _ D β i hi]
    have hi1 : (squarePlaquette i).holonomy g ≠ 1 := fun h1 ↦ hg fun v ↦ by
      by_cases hv : v = i
      · subst hv
        exact h1
      · exact hi v hv
    have hle := hm₁ _ (holonomy_mem_commutatorSet_of_single i hi) hi1
    have : 2 * β * (Fintype.card n - m₁) ≤ vortexEnergy D β ((squarePlaquette i).holonomy g) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have := min_le_left (2 * β * (Fintype.card n - m₁)) (2 * (2 * β * (Fintype.card n - m₂)))
    change _ ≤ _ + vortexEnergy D β ((squarePlaquette i).holonomy g)
    linarith
  · simp only [not_exists, not_forall] at hs
    have h := card_mul_le_magneticEnergy_add (plaq := squareTorusPlaquettes L) hβ hm₂ g
    have h' : ((Finset.univ.filter fun v ↦ (squarePlaquette v).holonomy g ≠ 1).card : ℝ) *
        (2 * β * (Fintype.card n - m₂)) ≤ magneticEnergy (squareTorusPlaquettes L) D β g +
          2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L) := h
    obtain ⟨i, hi⟩ := not_forall.1 hg
    obtain ⟨j, hji, hj⟩ := hs i
    have hc : (2 : ℝ) ≤ (Finset.univ.filter fun v ↦ (squarePlaquette v).holonomy g ≠ 1).card := by
      have : 1 < (Finset.univ.filter fun v ↦ (squarePlaquette v).holonomy g ≠ 1).card :=
        Finset.one_lt_card.2 ⟨j, by simpa using hj, i, by simpa using hi, hji⟩
      exact_mod_cast this
    have h0 : 0 ≤ 2 * β * (Fintype.card n - m₂) := mul_nonneg (by positivity) (sub_nonneg.2 hmn)
    have := min_le_right (2 * β * (Fintype.card n - m₁)) (2 * (2 * β * (Fintype.card n - m₂)))
    nlinarith

/-- **A single vortex is a gauge-invariant excitation** of the magnetic Hamiltonian on the
torus: for every commutator `c`, `-2βn L² + 2β (n - Re χ_D(c))` is an eigenvalue on the
gauge-invariant subspace. -/
theorem physical_inf_eigenspace_single_ne_bot [Finite G] (β : ℝ) {c : G}
    (hc : c ∈ commutatorSet G) :
    (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
      Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β)
        (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
          vortexEnergy D β c : ℝ) ≠ ⊥ := by
  obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.1 hc
  rw [physical_inf_eigenspace_magneticHamiltonian_ne_bot_iff]
  exact ⟨windingConfig a b, by rw [magneticEnergy_windingConfig, commutatorElement_def]⟩

variable [Finite G]

/-- **The gap of the magnetic Hamiltonian on the gauge-invariant subspace of the torus**, for any
finite group, a unitary representation, `β ≥ 0` and `L ≥ 2`. Let `c` maximize `Re χ_D` on the
nontrivial commutators and `a` maximize it off the identity. Then
`-2βn L² + 2β (n - Re χ_D(c))`, a single vortex, and `-2βn L² + 2 · 2β (n - Re χ_D(a))`, a pair
of vortices `a`, `a⁻¹`, are eigenvalues on the gauge-invariant subspace, and every other
gauge-invariant eigenvalue than `-2βn L²` is real and at least the smaller of the two. The
statement is meant for a nonabelian group, with `c ≠ 1`; for an abelian group the only
commutator is `c = 1`, the bound is then trivial, and the gap is
`LGT.QuantumDouble.physical_gap_of_comm`. For a faithful representation and
`β > 0` the minimum is positive and is the gap (`LGT.QuantumDouble.isLeast_physical_gap`). Not
stated in arXiv:1409.3085v2; see `docs/paper-gaps/qd_torus_scope.tex`. -/
theorem physical_gap (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hL : 1 < L) (hβ : 0 ≤ β)
    {a c : G} (hc : c ∈ commutatorSet G)
    (hcmax : ∀ h ∈ commutatorSet G, h ≠ 1 → (D h).trace.re ≤ (D c).trace.re)
    (ha : ∀ h, h ≠ 1 → (D h).trace.re ≤ (D a).trace.re) :
    (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
        Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β)
          (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
            vortexEnergy D β c : ℝ) ≠ ⊥ ∧
      (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
        Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β)
          (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
            2 * vortexEnergy D β a : ℝ) ≠ ⊥ ∧
      ∀ μ : ℂ, (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
          Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β) μ ≠ ⊥ →
        μ ≠ (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) : ℝ) →
        μ.im = 0 ∧ -(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
          min (vortexEnergy D β c) (2 * vortexEnergy D β a) ≤ μ.re := by
  refine ⟨physical_inf_eigenspace_single_ne_bot β hc,
    physical_inf_eigenspace_vortexPair_ne_bot hL β hD a, fun μ hμ hne ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (physical_inf_eigenspace_magneticHamiltonian_ne_bot_iff _ D β μ).1 hμ
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact add_min_le_magneticEnergy hβ hcmax ha (re_trace_le_card hD a) fun hg ↦
    hne (by rw [magneticEnergy_of_isFlat _ D β hg])

/-- **The gap is exactly the minimum**, for a faithful unitary representation, `β > 0`, `L ≥ 2`
and a nonabelian group: with `c ≠ 1` maximizing `Re χ_D` on the nontrivial commutators and
`a ≠ 1` maximizing it off the identity, the least `x ≠ 0` such that `-2βn L² + x` is an
eigenvalue on the gauge-invariant subspace is `min (2β (n - Re χ_D(c))) (2 · 2β (n - Re χ_D(a)))`.
-/
theorem isLeast_physical_gap (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hinj : Function.Injective D) (hL : 1 < L) (hβ : 0 < β) {a c : G}
    (hc : c ∈ commutatorSet G) (hc1 : c ≠ 1)
    (hcmax : ∀ h ∈ commutatorSet G, h ≠ 1 → (D h).trace.re ≤ (D c).trace.re) (ha1 : a ≠ 1)
    (ha : ∀ h, h ≠ 1 → (D h).trace.re ≤ (D a).trace.re) :
    IsLeast {x : ℝ | x ≠ 0 ∧ (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
        Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β)
          (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) + x : ℝ) ≠ ⊥}
      (min (vortexEnergy D β c) (2 * vortexEnergy D β a)) := by
  obtain ⟨h1, h2, h3⟩ := physical_gap (β := β) hD hL hβ.le hc hcmax ha
  have hpc := vortexEnergy_pos hD hinj hβ hc1
  have hpa := vortexEnergy_pos hD hinj hβ ha1
  refine ⟨?_, fun x ⟨hx, hμ⟩ ↦ ?_⟩
  · rcases min_choice (vortexEnergy D β c) (2 * vortexEnergy D β a) with h | h <;> rw [h]
    · exact ⟨hpc.ne', h1⟩
    · exact ⟨by positivity, h2⟩
  · have := (h3 _ hμ fun he ↦ hx (by exact_mod_cast add_eq_left.1 (Complex.ofReal_injective he))).2
    rw [Complex.ofReal_re] at this
    linarith

end Gap

/-! ### The gap for a representation that is not faithful -/

section Kernel

variable [NeZero L]

/-- **A single vortex modulo a homomorphism**: if `φ` sends the holonomy of every plaquette other
than `i` to `1`, it sends the holonomy around `i` to the image of a commutator. This is the torus
constraint of `LGT.QuantumDouble.holonomy_mem_commutatorSet_of_single` for the image of the
configuration in the range of `φ`, a quotient of `G`. -/
theorem exists_map_holonomy_eq_of_single {H : Type*} [Group H] (φ : G →* H)
    {g : (ZMod L × ZMod L) × Bool → G} (i : ZMod L × ZMod L)
    (h : ∀ v, v ≠ i → φ ((squarePlaquette v).holonomy g) = 1) :
    ∃ c ∈ commutatorSet G, φ ((squarePlaquette i).holonomy g) = φ c := by
  have h' : ∀ v, v ≠ i → (squarePlaquette v).holonomy (φ.rangeRestrict ∘ g) = 1 := fun v hv ↦ by
    rw [Lattice.Path.holonomy_map]
    exact Subtype.ext (h v hv)
  obtain ⟨x, y, hxy⟩ := mem_commutatorSet_iff.1 (holonomy_mem_commutatorSet_of_single i h')
  obtain ⟨a, rfl⟩ := φ.rangeRestrict_surjective x
  obtain ⟨b, rfl⟩ := φ.rangeRestrict_surjective y
  refine ⟨⁅a, b⁆, commutator_mem_commutatorSet a b, ?_⟩
  rw [Lattice.Path.holonomy_map, ← map_commutatorElement] at hxy
  exact congrArg Subtype.val hxy.symm

variable {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {β : ℝ}

/-- **A single vortex outside the kernel**: if the holonomy of every plaquette other than `i`
lies in the kernel of `D`, then `D` takes on the holonomy around `i` the value it takes on a
commutator. -/
theorem exists_map_holonomy_eq_of_single_ker {g : (ZMod L × ZMod L) × Bool → G}
    (i : ZMod L × ZMod L) (h : ∀ v, v ≠ i → D ((squarePlaquette v).holonomy g) = 1) :
    ∃ c ∈ commutatorSet G, D ((squarePlaquette i).holonomy g) = D c := by
  obtain ⟨c, hc, he⟩ := exists_map_holonomy_eq_of_single D.toHomUnits i fun v hv ↦
    Units.ext (h v hv)
  exact ⟨c, hc, congrArg Units.val he⟩

/-- **A configuration on the torus with a vortex outside the kernel of `D` costs at least the
least single vortex or twice the least vortex**: if `Re χ_D ≤ m₁` on the commutators outside the
kernel of `D`, `Re χ_D ≤ m₂ ≤ n` outside the kernel and `β ≥ 0`, its energy is at least
`-2βn L² + min (2β (n - m₁)) (2 · 2β (n - m₂))`. Vortices in the kernel cost nothing; if only one
plaquette has its holonomy outside the kernel, `D` takes there the value of a commutator
(`LGT.QuantumDouble.exists_map_holonomy_eq_of_single_ker`). No faithfulness is assumed. -/
theorem add_min_le_magneticEnergy_of_map_ne_one (hβ : 0 ≤ β) {m₁ m₂ : ℝ}
    (hm₁ : ∀ h ∈ commutatorSet G, D h ≠ 1 → (D h).trace.re ≤ m₁)
    (hm₂ : ∀ h, D h ≠ 1 → (D h).trace.re ≤ m₂) (hmn : m₂ ≤ Fintype.card n)
    {g : (ZMod L × ZMod L) × Bool → G} (hg : ∃ v, D ((squarePlaquette v).holonomy g) ≠ 1) :
    -(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
        min (2 * β * (Fintype.card n - m₁)) (2 * (2 * β * (Fintype.card n - m₂))) ≤
      magneticEnergy (squareTorusPlaquettes L) D β g := by
  classical
  by_cases hs : ∃ i, ∀ v, v ≠ i → D ((squarePlaquette v).holonomy g) = 1
  · obtain ⟨i, hi⟩ := hs
    rw [magneticEnergy_eq_add_sum_vortexEnergy, Fintype.sum_eq_single i fun v hv ↦
      vortexEnergy_of_map_eq_one (hi v hv)]
    have hi1 : D ((squarePlaquette i).holonomy g) ≠ 1 := by
      obtain ⟨v, hv⟩ := hg
      by_cases hvi : v = i
      · exact hvi ▸ hv
      · exact absurd (hi v hvi) hv
    obtain ⟨c, hc, hce⟩ := exists_map_holonomy_eq_of_single_ker i hi
    have hle := hm₁ c hc (hce ▸ hi1)
    have : 2 * β * (Fintype.card n - m₁) ≤ vortexEnergy D β ((squarePlaquette i).holonomy g) := by
      rw [vortexEnergy_eq_of_map_eq hce]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have := min_le_left (2 * β * (Fintype.card n - m₁)) (2 * (2 * β * (Fintype.card n - m₂)))
    change _ ≤ _ + vortexEnergy D β ((squarePlaquette i).holonomy g)
    linarith
  · simp only [not_exists, not_forall] at hs
    have h := card_mul_le_magneticEnergy_add_of_map_ne_one
      (plaq := squareTorusPlaquettes L) hβ hm₂ g
    have h' : ((Finset.univ.filter fun v ↦ D ((squarePlaquette v).holonomy g) ≠ 1).card : ℝ) *
        (2 * β * (Fintype.card n - m₂)) ≤ magneticEnergy (squareTorusPlaquettes L) D β g +
          2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L) := h
    obtain ⟨i, hi⟩ := hg
    obtain ⟨j, hji, hj⟩ := hs i
    have hc : (2 : ℝ) ≤
        (Finset.univ.filter fun v ↦ D ((squarePlaquette v).holonomy g) ≠ 1).card := by
      have : 1 < (Finset.univ.filter fun v ↦ D ((squarePlaquette v).holonomy g) ≠ 1).card :=
        Finset.one_lt_card.2 ⟨j, by simpa using hj, i, by simpa using hi, hji⟩
      exact_mod_cast this
    have h0 : 0 ≤ 2 * β * (Fintype.card n - m₂) := mul_nonneg (by positivity) (sub_nonneg.2 hmn)
    have := min_le_right (2 * β * (Fintype.card n - m₁)) (2 * (2 * β * (Fintype.card n - m₂)))
    nlinarith

variable [Finite G]

/-- **The exact gap for a representation that is not faithful**, for a unitary representation,
`β > 0` and `L ≥ 2`, with kernel `K`. Let `c` maximize `Re χ_D` on the commutators outside `K`
and `a` maximize it outside `K`. Then the least `x ≠ 0` such that `-2βn L² + x` is an eigenvalue
on the gauge-invariant subspace is `min (2β (n - Re χ_D(c))) (2 · 2β (n - Re χ_D(a)))`: a single
vortex of holonomy `c`, or a pair of vortices `a`, `a⁻¹`. Vortices with holonomy in `K` cost
nothing. For a faithful representation this is `LGT.QuantumDouble.isLeast_physical_gap`; when
every commutator lies in `K` it is
`LGT.QuantumDouble.isLeast_physical_gap_of_commutatorSet_subset_ker`. Not stated in
arXiv:1409.3085v2; see `docs/paper-gaps/qd_torus_scope.tex`. -/
theorem isLeast_physical_gap_of_map_ne_one (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hL : 1 < L) (hβ : 0 < β) {a c : G} (hc : c ∈ commutatorSet G) (hc1 : D c ≠ 1)
    (hcmax : ∀ h ∈ commutatorSet G, D h ≠ 1 → (D h).trace.re ≤ (D c).trace.re) (ha1 : D a ≠ 1)
    (ha : ∀ h, D h ≠ 1 → (D h).trace.re ≤ (D a).trace.re) :
    IsLeast {x : ℝ | x ≠ 0 ∧ (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
        Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β)
          (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) + x : ℝ) ≠ ⊥}
      (min (vortexEnergy D β c) (2 * vortexEnergy D β a)) := by
  have hpc := vortexEnergy_pos_of_map_ne_one hD hβ hc1
  have hpa := vortexEnergy_pos_of_map_ne_one hD hβ ha1
  refine ⟨?_, fun x ⟨hx, hμ⟩ ↦ ?_⟩
  · rcases min_choice (vortexEnergy D β c) (2 * vortexEnergy D β a) with h | h <;> rw [h]
    · exact ⟨hpc.ne', physical_inf_eigenspace_single_ne_bot β hc⟩
    · exact ⟨by positivity, physical_inf_eigenspace_vortexPair_ne_bot hL β hD a⟩
  · obtain ⟨g, hg, he⟩ := exists_map_ne_one_of_physical_inf_eigenspace_ne_bot hx hμ
    have := add_min_le_magneticEnergy_of_map_ne_one hβ.le hcmax ha (re_trace_le_card hD a) hg
    rw [he] at this
    change _ + min (vortexEnergy D β c) (2 * vortexEnergy D β a) ≤ _ at this
    linarith

/-- **The exact gap when every commutator lies in the kernel**, for a unitary representation,
`β > 0` and `L ≥ 2`: if `D` is trivial on the commutators of `G` (for instance if `G` or the image
of `D` is abelian) and `a` maximizes `Re χ_D` outside the kernel, the least `x ≠ 0` such that
`-2βn L² + x` is an eigenvalue on the gauge-invariant subspace is `2 · 2β (n - Re χ_D(a))`, a
pair of vortices `a`, `a⁻¹`: no single vortex costs energy. Not stated in arXiv:1409.3085v2; see
`docs/paper-gaps/qd_torus_scope.tex`. -/
theorem isLeast_physical_gap_of_commutatorSet_subset_ker
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hL : 1 < L) (hβ : 0 < β)
    (hK : ∀ h ∈ commutatorSet G, D h = 1) {a : G} (ha1 : D a ≠ 1)
    (ha : ∀ h, D h ≠ 1 → (D h).trace.re ≤ (D a).trace.re) :
    IsLeast {x : ℝ | x ≠ 0 ∧ (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
        Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β)
          (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) + x : ℝ) ≠ ⊥}
      (2 * vortexEnergy D β a) := by
  have hpa := vortexEnergy_pos_of_map_ne_one hD hβ ha1
  refine ⟨⟨by positivity, physical_inf_eigenspace_vortexPair_ne_bot hL β hD a⟩,
    fun x ⟨hx, hμ⟩ ↦ ?_⟩
  obtain ⟨g, hg, he⟩ := exists_map_ne_one_of_physical_inf_eigenspace_ne_bot hx hμ
  have := add_min_le_magneticEnergy_of_map_ne_one (m₁ := 2 * (D a).trace.re - Fintype.card n)
    hβ.le (fun h hh hh1 ↦ absurd (hK h hh) hh1) ha (re_trace_le_card hD a) hg
  rw [he] at this
  have hmin : min (2 * β * (Fintype.card n - (2 * (D a).trace.re - Fintype.card n)))
      (2 * (2 * β * (Fintype.card n - (D a).trace.re))) = 2 * vortexEnergy D β a := by
    rw [show 2 * β * (Fintype.card n - (2 * (D a).trace.re - Fintype.card n)) =
      2 * (2 * β * (Fintype.card n - (D a).trace.re)) by ring, min_self, vortexEnergy]
  linarith

end Kernel

end QuantumDouble

end LGT

end
