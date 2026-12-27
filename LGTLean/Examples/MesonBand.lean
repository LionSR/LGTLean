/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexTorus
import LGTLean.Examples.MesonStates
import LGTLean.Examples.QuarkMatterStaircase
import LGTLean.Models.YangMills.GlueballDispersion

/-!
# Heavy-quark mesons at strong coupling

Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, with one species of staggered quarks in the defining
representation, on the hypercubic torus `(ℤ/L)^D`, `D ≥ 1`, `L ≥ 3` (even, since there is a
staggered mass), without truncation of the links:

`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.) + Σ_x m_x ψ†_x ψ_x + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`,

`m_x = ± M` with opposite signs at neighbouring vertices, on the gauge-invariant states with
`N L^D / 2` quarks. Let `C_F = (N² - 1) / (2 N)`, `M = ρ a` and

`(N + 1) / (4 N) < ρ < (3 / 2) C_F`.

`LGT.YangMills.exists_meson_band`: there are `x₀, K, g > 0`, which depend on `N`, `D` and `ρ` only,
such that for `|β_p|, |t_e| ≤ θ ≤ x₀ a`

* the lowest energy `E_0` is simple;
* there are exactly `D L^D` further eigenvalues, counted with multiplicity, one for each link, with
  **`|E - E_0 - (2 M + a C_F)| ≤ K θ² / a`**: the energy of a quark, a hole and one flux quantum;
* all other energies are at least `E_0 + 2 M + a C_F + g a`.

The first excited states are **mesons**, a quark and an antiquark at neighbouring vertices. The band
has an orthonormal basis labelled by the links, in which `H` is a hopping matrix, with
`E_0 + 2 M + a C_F` on the diagonal, up to elements of the size `K θ² / a` with an exponential decay
in the distance.

**The window of the mass.** For a larger mass the lightest closed flux, a glueball with the energy
`4 a C_F`, is below the mesons. For a smaller one a baryon and an antibaryon without flux, `2 N M`,
are: here the energy per quark is that of the bare mass, without the energy of flux. The other
states have two quarks and two holes, or more flux.

*Proof.* `LGT.PatternGap.exists_band_of_first_order_eq_zero` with the unperturbed states of
`LGT.YangMills.MatterSites.IsFreeModel.isUnperturbedBand_mesonState`. There is no first order in
`θ`, since no plaquette and no single hop leads from a meson on one link to one on the same or
another link.

**Limits.** The quarks are heavy and the coupling is strong, the lattice spacing is fixed, and there
is one species of staggered quarks. The splitting of the band, of the order `θ² / a`, is not
resolved, so nothing is said on the order of the momenta or on the spin of the mesons. Nothing is
claimed on the continuum limit. That mesons are isolated particles at strong coupling is known in
the Euclidean formulation; see `docs/conjectures/particle_spectrum.md`, section 11.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-! ### The torus -/

section Torus

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]

/-- **The decay factor of two links** in terms of their distance. -/
theorem bandDecay_hopSites_le (e e' : (Fin D → ZMod L) × Fin D) :
    bandDecay (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D)) 1
      (hopSites (hypercubicTorus L D)) e e' ≤
        Real.exp 1 * Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ))) := by
  classical
  have h1 : coverSize (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
      (hopSites (hypercubicTorus L D) e) ≤ 3 := by
    refine (coverSize_le (fermionSites_mem_siteClass
      (plaq := (PEmpty.elim : PEmpty.{1} → Σ x, (hypercubicTorus L D).Path x x)) (fun p ↦ p.elim)
        (fun e ↦ hypercubicNeighbours_adj_single e.1 e.2) (.inr e)) subset_rfl).trans ?_
    exact Finset.card_le_three
  have h2 : (hypercubicNeighbours L D).dist e.1 e'.1 <
      coverSize (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
        (hopSites (hypercubicTorus L D) e ∪ hopSites (hypercubicTorus L D) e') :=
    dist_lt_coverSize (Λ := siteLattice (hypercubicTorus L D)) (e := .inl e) (e' := .inl e')
      (by rw [Fintype.card_sum]; exact Nat.le_add_left _ _)
      (Finset.mem_union_left _ (inl_mem_hopSites.2 rfl))
      (Finset.mem_union_right _ (inl_mem_hopSites.2 rfl))
  have h3 : ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ) + 1 ≤
      coverSize (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
        (hopSites (hypercubicTorus L D) e ∪ hopSites (hypercubicTorus L D) e') := by
    exact_mod_cast h2
  have h4 : (coverSize (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
      (hopSites (hypercubicTorus L D) e) : ℝ) ≤ 3 := by exact_mod_cast h1
  have h5 : (0 : ℝ) ≤ (hypercubicNeighbours L D).dist e.1 e'.1 := Nat.cast_nonneg _
  rw [bandDecay, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

theorem sum_bandDecay_hopSites_le (e : (Fin D → ZMod L) × Fin D) :
    ∑ e', bandDecay (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D)) 1
      (hopSites (hypercubicTorus L D)) e e' ≤ Real.exp 1 * plaquetteSum D D := by
  refine (Finset.sum_le_sum fun e' _ ↦ bandDecay_hopSites_le e e').trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
  have h1 := sum_exp_dist_plaquette_le (L := L) (Q := Fin D) e.1
  rwa [Fintype.card_fin] at h1

end Torus

/-! ### The energies of all configurations -/

/-- **The energy of a meson is isolated** among the energies of all configurations, uniformly in the
lattice: the values `a ev`, `a ρ` for each quark and hole and `a j` for an idle factor. -/
theorem exists_gap_quarkHoleEnergy {κ : Type} {ev : κ → ℝ} {C ρ j : ℝ} (hj : 0 < j) (hjC : j ≤ C)
    (hjρ : j ≤ ρ) (N : ℕ) {o : κ} (hev : ∀ k, ev k = 0 ∨ C ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (y : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V E : Type} [Fintype V] [Fintype E] {s : V → Bool}
      {u : Bool → E → κ → ℝ} {a : ℝ}, 0 < a → (∀ e k, u false e k + u true e k = a * ev k) →
      ∀ x : E ⊕ V → κ × Finset (Fin N),
        ∑ i, quarkHoleEnergy o u s (ρ * a) (a * j) i x = a * y ∨
          a * δ ≤ |∑ i, quarkHoleEnergy o u s (ρ * a) (a * j) i x - a * y| := by
  classical
  let W : κ ⊕ (Fin (N + 1) ⊕ Bool) → ℝ :=
    Sum.elim ev (Sum.elim (fun i ↦ ρ * i) fun b ↦ if b then j else 0)
  have hρ : 0 < ρ := hj.trans_le hjρ
  obtain ⟨δ, hδ, H⟩ := exists_gap_sum (C := W) hj (fun w ↦ by
    rcases w with k | i | b
    · exact (hev k).imp id fun h ↦ hjC.trans h
    · rcases Nat.eq_zero_or_pos i.val with h | h
      · exact .inl (by change ρ * (i.val : ℝ) = 0; rw [h, Nat.cast_zero, mul_zero])
      · right
        have h1 : (1 : ℝ) ≤ i.val := by exact_mod_cast h
        change j ≤ ρ * (i.val : ℝ)
        nlinarith
    · cases b
      exacts [.inl rfl, .inr le_rfl]) (fun r ↦ by
    refine ((hfin r).image Sum.inl |>.union (Set.finite_range (Sum.inr :
      Fin (N + 1) ⊕ Bool → κ ⊕ (Fin (N + 1) ⊕ Bool)))).subset ?_
    rintro (k | w) h
    exacts [.inl ⟨k, h, rfl⟩, .inr ⟨w, rfl⟩]) y
  refine ⟨δ, hδ, fun {V E} _ _ {s u a} ha hadd x ↦ ?_⟩
  -- the configuration as a family of values
  have hle : ∀ v, (x (.inr v)).2.card ≤ N := fun v ↦
    (Finset.card_le_univ _).trans (Fintype.card_fin N).le
  let w : E ⊕ (V ⊕ (E ⊕ V)) → κ ⊕ (Fin (N + 1) ⊕ Bool) := Sum.elim (fun e ↦ .inl (x (.inl e)).1)
    (Sum.elim (fun v ↦ .inr (.inl (if s v then ⟨N - (x (.inr v)).2.card, by omega⟩ else
      ⟨(x (.inr v)).2.card, by have := hle v; omega⟩)))
        fun c ↦ .inr (.inr (decide (idleValue o ∅ c x ≠ 1))))
  have h1 : ∑ i, quarkHoleEnergy o u s (ρ * a) (a * j) i x = a * ∑ i, W (w i) := by
    have h2 : ∑ i, W (w i) = ∑ e, W (w (.inl e)) + (∑ v, W (w (.inr (.inl v))) +
        ∑ c, W (w (.inr (.inr c)))) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type fun i ↦ W (w (.inr i))]
    rw [sum_quarkHoleEnergy hadd, h2, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      change _ = a * (ρ * ((if s v then (⟨N - (x (.inr v)).2.card, _⟩ : Fin (N + 1)) else
        ⟨(x (.inr v)).2.card, _⟩).val : ℝ))
      split_ifs
      · rw [Nat.cast_sub (hle v), Fintype.card_fin]; ring
      · ring
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      change _ = a * (if decide (idleValue o ∅ c x ≠ 1) = true then j else 0)
      by_cases h : idleValue o ∅ c x = 1 <;> simp [h]
  rw [h1, ← mul_sub, abs_mul, abs_of_pos ha]
  rcases H w with h | h
  · exact .inl (by rw [h])
  · exact .inr (mul_le_mul_of_nonneg_left h ha.le)

/-- The numbers in the proof of `LGT.YangMills.exists_meson_band`. -/
theorem meson_bounds {a₁ K Q j Y g a θ : ℝ} (hK : 0 < K) (hQ : 0 < Q) (hj : 0 < j)
    (hY : 0 < Y) (hg : 0 < g) (ha : 0 < a) (hθ : 0 < θ)
    (hle : θ ≤ min (a₁ * j / Q) (g * j / (2 * K * Q * (Y + g))) * a) :
    Q * (θ / (a * j)) ≤ a₁ ∧ a * Y + g / 2 * a ≤
      (1 - K * (Q * (θ / (a * j)))) * (a * j * (Y / j + g / j)) ∧
      ∀ K' : ℝ, K' * (a * j * (Q * (θ / (a * j))) ^ 2) = K' * Q ^ 2 / j * (θ ^ 2 / a) := by
  have h1 := hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have h2 := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
  refine ⟨?_, ?_, fun K' ↦ by field_simp⟩
  · calc Q * (θ / (a * j)) ≤ Q * (a₁ * j / Q * a / (a * j)) := by gcongr
      _ = a₁ := by field_simp
  · have h3 : K * (Q * (θ / (a * j))) * (Y + g) ≤ g / 2 := by
      calc K * (Q * (θ / (a * j))) * (Y + g) ≤
            K * (Q * (g * j / (2 * K * Q * (Y + g)) * a / (a * j))) * (Y + g) := by gcongr
        _ = g / 2 := by field_simp
    have h4 : (1 - K * (Q * (θ / (a * j)))) * (a * j * (Y / j + g / j)) =
        a * (Y + g - K * (Q * (θ / (a * j))) * (Y + g)) := by
      field_simp
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left h3 ha.le
    linarith

/-- The mass `M` for every quark at a vertex of `A` and every hole at a vertex of `B`. -/
def pairMass (N : ℕ) {V : Type*} (s : V → Bool) (M : ℝ) (v : V) (S : Finset (Fin N)) : ℝ :=
  if s v then M * (N - (S.card : ℝ)) else M * S.card

/-- **Heavy-quark mesons at strong coupling.** Let `N ≥ 2`, `D ≥ 1` and
`(N + 1) / (4 N) < ρ < (3 / 2) C_F`. There are an orthonormal basis `b` of the functions of a link
with the electric energies `ev` and numbers `x₀, K, g > 0`, which depend on `N`, `D` and `ρ` only,
with the following property. On the hypercubic torus of a period `L ≥ 3` with the staggered mass
`m_x = ± ρ a` let `0 < a`, `0 < θ ≤ x₀ a` and `|β_p|, |t_e| ≤ θ`. On the gauge-invariant states with
`Q = N L^D / 2` quarks the Hamiltonian

`H = a Σ_e E_e² + Σ_x m_x ψ†_x ψ_x + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

has an isolated band (`LGT.PatternGap.IsIsolatedBand`) of `D L^D` eigenvectors `Ψ_k`, `k ≠ 0`, one
for each link, above the simple ground state `Ψ_0`:

* `|E_k - E_0 - (2 ρ + C_F) a| ≤ K θ² / a` for `k ≠ 0`;
* the energy of the states orthogonal to all `Ψ_k` is at least `E_0 + (2 ρ + C_F) a + g a`;
* the band has an orthonormal basis `Φ_e`, labelled by the links, in which `H` is the Hermitian
  matrix `t'`, and
  `|t'_{e e'} - (E_0 + (2 ρ + C_F) a) δ_{e e'}| ≤ K (θ² / a) e^{-dist(e, e') / 4}`, with the
  distance of the initial vertices in the maximum norm on the torus. -/
theorem exists_meson_band {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {L : ℕ} [NeZero L], 3 ≤ L →
        ∀ (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ} {m : (Fin D → ZMod L) → ℝ}
          {β : PlaquetteIndex L D → ℂ} {t : (Fin D → ZMod L) × Fin D → ℂ} {Q : ℕ},
        0 < a → 0 < θ → θ ≤ x₀ * a → IsStaggeredMass L D (ρ * a) m → (∀ p, ‖β p‖ ≤ θ) →
        (∀ e, ‖t e‖ ≤ θ) → 2 * Q = N * Fintype.card (Fin D → ZMod L) →
        ∃ (Ψ : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) →
            ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
          (E : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) → ℝ)
          (Φ : (Fin D → ZMod L) × Fin D →
            ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
          (t' : Matrix ((Fin D → ZMod L) × Fin D) ((Fin D → ZMod L) × Fin D) ℂ),
          IsIsolatedBand (physicalSubspace b (basis (Fin N)) (hypercubicTorus L D)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
                numberSubspace κ (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)
                  (Finset.card : Finset (Fin N) → ℕ) Q)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun v S ↦ m v * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ E Φ t'
            (E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) ∧
          (∀ k, k ≠ 0 → |E k - (E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a)| ≤
            K * (θ ^ 2 / a)) ∧
          ∀ e e', ‖t' e e' - if e = e' then
              ((E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a : ℝ) : ℂ) else 0‖ ≤
            K * (θ ^ 2 / a) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  have hdet : ∀ g, (specialUnitaryHom (Fin N) g).det = 1 := fun g ↦
    (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2
  have hgap := hasLinkGap_specialUnitary hT
  obtain ⟨κ, b, ev, o, u₀, hb, hu, -, htr⟩ := exists_isLinkBasis_isFluxLabel μ
    continuous_specialUnitaryHom hU specialUnitaryHom_injective hT
    hgap isDualHom_specialUnitaryConj continuous_specialUnitaryConj surjective_specialUnitaryConj
  rw [Fintype.card_fin] at hu
  have hcas := hT.sum_mul_self_eq_fundamentalCasimir
  obtain ⟨f, hUl⟩ : ∃ f : κ → ℕ, IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
      (linkUrev (specialUnitaryHom (Fin N))) := ⟨_, isUnitaryLink_linkU
    continuous_specialUnitaryHom hU μ hT hb.haarInner_eq hgap.pos hb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hcas i j, coeffInv_mem_casimirCutoff hcas i j⟩⟩
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  refine ⟨κ, b, ev, o, hb, ?_⟩
  -- the numbers
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hCN : fundamentalCasimir (Fin N) = ((N : ℝ) ^ 2 - 1) / (2 * N) := by
    rw [fundamentalCasimir, Fintype.card_fin]
  set C := fundamentalCasimir (Fin N) with hCdef
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hbar : 0 < 2 * (N - 1) * ρ - C := by
    have h1 : C = 2 * (N - 1) * ((N + 1) / (4 * N)) := by rw [hCN]; field_simp; ring
    have h2 : (0 : ℝ) < 2 * (N - 1) := by linarith
    have h3 := mul_lt_mul_of_pos_left hρ h2
    linarith
  set g₀ := min (min (3 * C - 2 * ρ) (2 * (N - 1) * ρ - C)) (min (2 * ρ) C) with hg₀
  have hg₀0 : 0 < g₀ := lt_min (lt_min (by linarith) hbar) (lt_min (by linarith) hC)
  have hg1 : g₀ ≤ 3 * C - 2 * ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hg2 : g₀ ≤ 2 * (N - 1) * ρ - C := (min_le_left _ _).trans (min_le_right _ _)
  have hg3 : g₀ ≤ 2 * ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hg4 : g₀ ≤ C := (min_le_right _ _).trans (min_le_right _ _)
  set j := min C ρ / 4 with hj
  have hj0 : 0 < j := by positivity
  have hjC : j ≤ C / 4 := by rw [hj]; linarith [min_le_left C ρ]
  have hjρ : j ≤ ρ / 4 := by rw [hj]; linarith [min_le_right C ρ]
  have hevC : ∀ k, ev k = 0 ∨ C ≤ ev k := fun k ↦ by
    by_cases h : k = o
    · exact .inl (by rw [h, hb.ev_vacuum])
    · exact .inr (hb.le_ev k h)
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ (hevC k).elim (fun h ↦ h.ge) fun h ↦ hC.le.trans h
  obtain ⟨δ₀, hδ₀, hiso⟩ := exists_gap_quarkHoleEnergy (o := o) hj0 (by linarith : j ≤ C)
    (by linarith : j ≤ ρ) N hevC hb.finite (2 * ρ + C)
  have hY : 0 < 2 * ρ + C := by positivity
  obtain ⟨a₁, K, ha₁, hK, H⟩ := exists_band_of_first_order_eq_zero (κ₀ := 1) one_pos
    (y := (2 * ρ + C) / j) (g := g₀ / j) (δ := δ₀ / j) (S := Real.exp 1 * plaquetteSum D D)
    (by positivity) (by positivity) (by positivity)
    (mul_nonneg (Real.exp_pos 1).le (zero_le_one.trans (one_le_plaquetteSum D D)))
  set Qs := quarkHoleSize N (4 * N ^ 2) 4 (2 * D) with hQs
  have hQs0 : 0 < Qs := by rw [hQs, quarkHoleSize]; positivity
  refine ⟨min (a₁ * j / Qs) (g₀ * j / (2 * K * Qs * (2 * ρ + C + g₀))),
    K * Real.exp 1 * Qs ^ 2 / j, g₀ / 2, by positivity, by positivity, by positivity, ?_⟩
  intro L _ hL r a θ m β t Q ha hθ hle hm hβ ht hQ
  have : Fact (1 < L) := ⟨by omega⟩
  have hM : 0 < ρ * a := mul_pos hρ0 ha
  obtain ⟨n1, n2, n3⟩ := meson_bounds (Y := 2 * ρ + C) hK hQs0 hj0 hY hg₀0 ha hθ hle
  -- the model
  obtain ⟨s, hms, hs, hB⟩ := hm.exists_colour (N := N) (by omega) hM hD
  have hQm := isQuarkModel_splitEnergy (Λ := hypercubicTorus L D) (plaq := hypercubicSquares L D)
    hb hC hu hcas hC ha (fun p ↦ (hypercubicSquares_nodup p).1)
    (fun p ↦ by rw [card_links_hypercubicSquares]; omega)
    (fun p p' ↦ MatterSites.links_hypercubicSquares_injective)
  set u := MatterSites.splitEnergy (E := (Fin D → ZMod L) × Fin D) (fun _ ↦ a) ev u₀ with hudef
  have hfree : IsFreeModel o u (a * j) (ρ * a) s a C ev (Fin N) T (hypercubicTorus L D) (a * j) :=
    { vacuum := hQm.vacuum
      pos := by positivity
      le_electric := fun g e k hk ↦ le_trans (by nlinarith) (hQm.le_electric g e k hk)
      add_eq := hQm.add_eq
      casimir := hQm.casimir
      flux_pos := hC
      coupling_pos := ha
      le_mass := by nlinarith
      le_idle := le_rfl
      bipartite := hs }
  have hcomm := commute_splitEnergy (E := (Fin D → ZMod L) × Fin D) hb hT htr fun _ ↦ a
  have hsp := hasSimplePlaquettes_torus (d := D) hL
  obtain ⟨v, hloc⟩ := hfree.exists_isLocalInteraction (plaq := hypercubicSquares L D) (β := β)
    (t := t) r hU hUl hb hcomm hu (fun _ _ ↦ rfl) (fun p ↦ (hypercubicSquares_nodup p).2)
    (by nlinarith) hθ hβ ht (k := 4) (d := 2 * D)
    (card_fermionSites_le fun p ↦ card_links_hypercubicSquares p)
    (fun c ↦ by convert card_filter_fermionSites_hypercubicTorus_le hD c)
    (Γ := hypercubicNeighbours L D) links_mem_connectedLinks_hypercubicSquares
    fun e ↦ hypercubicNeighbours_adj_single e.1 e.2
  rw [Fintype.card_fin, ← hQs] at hloc
  have hband := hfree.isUnperturbedBand_mesonState r hU hUl hb hcomm hdet
    (fun Y hY ↦ mem_range_scalar_of_commute_specialUnitary hY) hζ' hz₀ le_rfl
    (fun e e' ↦ eq_of_ends_torus (s := s) (d := D) hL e e') (g := g₀ * a) (by nlinarith)
    (by rw [Fintype.card_fin]; nlinarith) (by nlinarith) (by nlinarith)
  have hsil := hfree.isSilent_mesonState (β := β) (t := t) r hU hUl hb hsp
  have hsumV := sum_couplingFamily_apply (b := b) (Λ := hypercubicTorus L D)
    (plaq := hypercubicSquares L D) (β := β) (t := t) r Finset.univ
  have e1 : a * j * ((2 * ρ + C) / j) = 2 * (ρ * a) + a * C := by field_simp
  have e2 : a * j * ((2 * ρ + C) / j + g₀ / j) = 2 * (ρ * a) + a * C + g₀ * a := by field_simp
  have e3 : a * j * (δ₀ / j) = a * δ₀ := by field_simp
  have e4 : a * (2 * ρ + C) = 2 * (ρ * a) + a * C := by ring
  -- the energies on the configurations that occur
  have hsum : ∀ x : (Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L) → κ × Finset (Fin N),
      (∀ c, idleValue o ∅ c x = 1) → ∑ i, quarkHoleEnergy o u s (ρ * a) (a * j) i x =
        MatterLattice.latticeEnergy ev (fun _ ↦ a) (pairMass N s (ρ * a)) x := fun x hx ↦ by
    rw [sum_quarkHoleEnergy hfree.add_eq, Finset.sum_eq_zero fun c _ ↦ ite_eq_left (hx c), add_zero,
      MatterLattice.latticeEnergy]
    simp only [pairMass, Fintype.card_fin]
  obtain ⟨Ψ, E, Φ, t', hI, hE, ht'⟩ := H (Sc := {x | ∀ c, idleValue o ∅ c x = 1})
    (d' := idleEnergy ev (fun _ ↦ a) (pairMass N s (ρ * a))) hloc n1
    (tendsto_idleEnergy (M₁ := ρ * a * N) ha (fun _ ↦ le_rfl) (fun v S ↦ by
      have h1 : (S.card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_univ S).trans (Fintype.card_fin N).le
      have h2 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      rw [pairMass]
      split_ifs
      · rw [abs_of_nonneg (mul_nonneg hM.le (by linarith))]
        exact mul_le_mul_of_nonneg_left (by linarith) hM.le
      · rw [abs_of_nonneg (mul_nonneg hM.le h2)]
        exact mul_le_mul_of_nonneg_left h1 hM.le) hev0 hb.finite)
    (fun x hx ↦ by
      rw [hsum x hx, idleEnergy, Finset.sum_eq_zero fun v _ ↦ ?_, add_zero]
      rw [idleValue_inr_eq_one.1 (hx (.inr v)), hb.ev_vacuum])
    (fun ψ hψ x hx ↦ by
      obtain ⟨c, hc⟩ := not_forall.1 hx
      exact hψ.1.2 x c hc)
    (fun x ↦ by
      rw [e1, e3, ← e4]
      exact hiso ha hfree.add_eq x) rfl (by rw [e1, e2]; exact hband)
    (by rw [hsumV]; exact hsil) sum_bandDecay_hopSites_le
  rw [hsumV] at hI
  -- the number of the quarks, and the energy of the filled sublattice
  have hfull : vacuumQuarks (Fin N) s = N * (Finset.univ.filter fun v ↦ s v = true).card := by
    rw [vacuumQuarks, Fintype.card_fin, fullNumber]
    simp only [Bool.or_false]
  obtain rfl : Q = vacuumQuarks (Fin N) s := by
    have h1 : 2 * (Finset.univ.filter fun v ↦ s v = true).card = Fintype.card (Fin D → ZMod L) := by
      exact_mod_cast hB
    rw [hfull]
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [hQ, ← h1]
    ring
  have hI' := hI.shift (d' := MatterLattice.latticeEnergy ev (fun _ ↦ a) fun v S ↦ m v * S.card)
    (z₀ := -(ρ * a * vacuumQuarks (Fin N) s)) fun ψ hψ x hx ↦ by
      have h1 : ∀ c, idleValue o ∅ c x = 1 := fun c ↦ by_contra fun h ↦ hx (hψ.1.2 x c h)
      have h2 : ∑ v, pairMass N s (ρ * a) v (x (.inr v)).2 =
          ∑ v, m v * (x (.inr v)).2.card + ρ * a * vacuumQuarks (Fin N) s := by
        rw [hfull, Finset.card_filter]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [pairMass, hms]
        split_ifs <;> ring
      rw [hsum x h1, MatterLattice.latticeEnergy, MatterLattice.latticeEnergy, h2]
      ring
  set z := -(ρ * a * (vacuumQuarks (Fin N) s : ℝ)) with hz
  have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h0 : 0 ≤ θ ^ 2 / a := by positivity
  refine ⟨Ψ, fun k ↦ E k + z, Φ, _, hI'.mono ?_, fun k hk ↦ ?_, fun e e' ↦ ?_⟩
  · have h1 : (2 * ρ + C) * a + g₀ / 2 * a = a * (2 * ρ + C) + g₀ / 2 * a := by ring
    linarith
  · have h1 := hE k hk
    rw [n3 K, e1] at h1
    have h2 : E k + z - (E 0 + z + (2 * ρ + C) * a) = E k - (E 0 + (2 * (ρ * a) + a * C)) := by ring
    rw [h2]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ h0)
    gcongr
    exact le_mul_of_one_le_right hK.le hexp
  · have h1 := ht' e e'
    rw [n3 K, e1] at h1
    have h2 : (t' + (z : ℂ) • (1 : Matrix ((Fin D → ZMod L) × Fin D)
        ((Fin D → ZMod L) × Fin D) ℂ)) e e' - (if e = e' then
        ((E 0 + z + (2 * ρ + C) * a : ℝ) : ℂ) else 0) =
          t' e e' - if e = e' then ((E 0 + (2 * (ρ * a) + a * C) : ℝ) : ℂ) else 0 := by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
      split_ifs
      · push_cast
        rw [smul_eq_mul]
        ring
      · rw [smul_zero, add_zero]
    rw [h2]
    refine h1.trans ((mul_le_mul_of_nonneg_left (bandDecay_hopSites_le e e')
      (by positivity)).trans (le_of_eq ?_))
    have h3 : -(1 / 2 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ)) =
        -((hypercubicNeighbours L D).dist e.1 e'.1 / 4) := by ring
    rw [h3]
    ring

end YangMills

end LGT

end
