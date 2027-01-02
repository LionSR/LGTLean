/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexTorus
import LGTLean.Examples.MesonHopping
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
      (∀ K' : ℝ, K' * (a * j * (Q * (θ / (a * j))) ^ 2) = K' * Q ^ 2 / j * (θ ^ 2 / a)) ∧
      ∀ K' : ℝ, K' * (a * j * (Q * (θ / (a * j))) ^ 3) =
        K' * Q ^ 3 / j ^ 2 * (θ ^ 3 / a ^ 2) := by
  have h1 := hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have h2 := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
  refine ⟨?_, ?_, fun K' ↦ by field_simp, fun K' ↦ by field_simp⟩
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

/-- A bound `x₀` can be made so small that the error of the second order is at most half of `m`. -/
theorem exists_small_bound {x₀ K m : ℝ} (hx₀ : 0 < x₀) (hK : 0 < K) (hm : 0 < m) :
    ∃ x₁, 0 < x₁ ∧ x₁ ≤ x₀ ∧ 2 * (K * x₁ ^ 2) ≤ m := by
  refine ⟨min x₀ (min 1 (m / (2 * K))), by positivity, min_le_left _ _, ?_⟩
  set x := min x₀ (min 1 (m / (2 * K))) with hx
  have h0 : 0 < x := by positivity
  have h1 : x ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : x ≤ m / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : x ^ 2 ≤ x := pow_le_of_le_one h0.le h1 two_ne_zero
  nlinarith [mul_le_mul_of_nonneg_left h3 hK.le]

/-- The error of the second order for `θ ≤ x₀ a`. -/
theorem second_order_error_le {x₀ K m a θ : ℝ} (hK : 0 < K) (ha : 0 < a) (hθ : 0 < θ)
    (h : θ ≤ x₀ * a) (hm : 2 * (K * x₀ ^ 2) ≤ m) : K * (θ ^ 2 / a) ≤ m / 2 * a := by
  have h1 : θ ^ 2 / a ≤ x₀ ^ 2 * a := by
    rw [div_le_iff₀ ha]
    calc θ ^ 2 ≤ (x₀ * a) ^ 2 := pow_le_pow_left₀ hθ.le h 2
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_left h1 hK.le
  have h3 := mul_le_mul_of_nonneg_right hm ha.le
  linarith

/-- The mass `M` for every quark at a vertex of `A` and every hole at a vertex of `B`. -/
def pairMass (N : ℕ) {V : Type*} (s : V → Bool) (M : ℝ) (v : V) (S : Finset (Fin N)) : ℝ :=
  if s v then M * (N - (S.card : ℝ)) else M * S.card

section Band

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}

/-- **The basis of the functions on a link** of `SU(N)` for the theorems on mesons, with a label
`u₀` of the flux that splits the electric energy. -/
structure IsMesonLink (T : ι → lieAlgebra (specialUnitaryHom (Fin N))) {κ : Type}
    (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ) (u₀ : κ → ℝ)
    (f : κ → ℕ) : Prop where
  basis : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
    (fundamentalCasimir (Fin N))
  label : IsFluxLabel b ev o (fundamentalCasimir (Fin N)) (4 * N ^ 2) u₀
  commute : ∀ g, Commute (leftHom (specialUnitaryHom (Fin N)) g)
      (b.constr ℂ fun k ↦ (u₀ k : ℂ) • b k) ∧
    Commute (rightHom (specialUnitaryHom (Fin N)) g) (b.constr ℂ fun k ↦ (u₀ k : ℂ) • b k)
  unitary : IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
    (linkUrev (specialUnitaryHom (Fin N)))

variable [μ.IsMulLeftInvariant] [DecidableEq ι] {μ}

variable (μ) in
theorem exists_isMesonLink (hN : 2 ≤ N) (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
      (u₀ : κ → ℝ) (f : κ → ℕ), IsMesonLink μ T b ev o u₀ f := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hU := specialUnitaryHom_mem (n := Fin N)
  have hgap := hasLinkGap_specialUnitary hT
  obtain ⟨κ, b, ev, o, u₀, hb, hu, -, htr⟩ := exists_isLinkBasis_isFluxLabel μ
    continuous_specialUnitaryHom hU specialUnitaryHom_injective hT
    hgap isDualHom_specialUnitaryConj continuous_specialUnitaryConj surjective_specialUnitaryConj
  rw [Fintype.card_fin] at hu
  have hcas := hT.sum_mul_self_eq_fundamentalCasimir
  exact ⟨κ, b, ev, o, u₀, _, hb, hu, htr, isUnitaryLink_linkU
    continuous_specialUnitaryHom hU μ hT hb.haarInner_eq hgap.pos hb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hcas i j, coeffInv_mem_casimirCutoff hcas i j⟩⟩

/-- The energy of an idle factor that is not idle, in units of `a`. -/
def idleNumber (N : ℕ) (ρ : ℝ) : ℝ := min (fundamentalCasimir (Fin N)) ρ / 4

variable {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
  {u₀ : κ → ℝ} {f : κ → ℕ}

variable (N o ev u₀) in
/-- **The energy of quarks, holes, flux and idle factors** on the torus, for the mass `ρ a`. -/
abbrev quarkHoleTotal {L D : ℕ} [NeZero L] (s : (Fin D → ZMod L) → Bool) (ρ a : ℝ)
    (x : (Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L) → κ × Finset (Fin N)) : ℝ :=
  ∑ i, quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) s (ρ * a)
    (a * idleNumber N ρ) i x

variable (b o ev u₀) in
/-- **The second order of the energy of the mesons** on the torus, minus that of the ground state,
as a matrix on the links. -/
abbrev mesonSecondForm {L D : ℕ} [NeZero L] (r : (Fin D → ZMod L) ↪ ℕ) (s : (Fin D → ZMod L) → Bool)
    (ρ a : ℝ) (β : PlaquetteIndex L D → ℂ) (t : (Fin D → ZMod L) × Fin D → ℂ)
    (e e' : (Fin D → ZMod L) × Fin D) : ℂ :=
  secondForm (quarkHoleTotal N ev o u₀ s ρ a) (2 * (ρ * a) + a * fundamentalCasimir (Fin N))
    (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i)
    (staggeredVacuum (Fin N) _ o s) (mesonState b (hypercubicTorus L D) o s r e)
    (mesonState b (hypercubicTorus L D) o s r e')

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
theorem abs_pairMass_le {V : Type*} {s : V → Bool} {M : ℝ} (hM : 0 ≤ M) (v : V)
    (S : Finset (Fin N)) : |pairMass N s M v S| ≤ M * N := by
  have h1 : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ S).trans (Fintype.card_fin N).le
  have h2 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  rw [pairMass]
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg hM (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hM
  · rw [abs_of_nonneg (mul_nonneg hM h2)]
    exact mul_le_mul_of_nonneg_left h1 hM

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
/-- The energy of a configuration with idle factors in the idle state. -/
theorem quarkHoleTotal_eq {L D : ℕ} [NeZero L] {s : (Fin D → ZMod L) → Bool} {ρ a : ℝ}
    {x : (Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L) → κ × Finset (Fin N)}
    (hx : ∀ c, idleValue o ∅ c x = 1) : quarkHoleTotal N ev o u₀ s ρ a x =
      MatterLattice.latticeEnergy ev (fun _ ↦ a) (pairMass N s (ρ * a)) x := by
  rw [quarkHoleTotal, sum_quarkHoleEnergy (a₀ := a) (ev := ev) (fun e k ↦ by
      change a * (ev k - u₀ k) + a * u₀ k = _
      ring),
    Finset.sum_eq_zero fun c _ ↦ ite_eq_left (hx c), add_zero, MatterLattice.latticeEnergy]
  simp only [pairMass, Fintype.card_fin]

/-- The decay factor of two links on the torus. -/
theorem bandDecay_hopSites_le' {L D : ℕ} [NeZero L] [Fact (1 < L)]
    (e e' : (Fin D → ZMod L) × Fin D) : bandDecay (siteClass (hypercubicTorus L D)
      (hypercubicNeighbours L D)) 1 (hopSites (hypercubicTorus L D)) e e' ≤
        Real.exp 1 * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) := by
  refine (bandDecay_hopSites_le e e').trans_eq ?_
  congr 2
  ring

variable (b) in
/-- The hopping term `ψ†_x U_e ψ_y + h.c.` of the link `e` with the amplitude one. -/
abbrev unitHop {L D : ℕ} [NeZero L] (r : (Fin D → ZMod L) ↪ ℕ) (e : (Fin D → ZMod L) × Fin D) :=
  quarkTerm (n := Fin N) b (hypercubicTorus L D) (hypercubicSquares L D) (fun _ ↦ 0) (fun _ ↦ 1) r
    (.inr e)

/-- The constant of the states created by a hop. -/
def hopConstant (N : ℕ) (K : ℝ) : ℝ :=
  K * (Real.exp 4 * ((((4 * N ^ 2 + 1) ^ 4 : ℕ) : ℝ) ^ (5 * 4) * (2 * N * 1))) + 1

omit [DecidableEq ι] in
/-- **The states `(ψ†_x U_e ψ_y + h.c.) Ψ_0`** are close to one factor times the states `Φ_e` in
their scalar products with these. -/
theorem IsMesonLink.exists_created_hop (hN : 2 ≤ N)
    (hl : IsMesonLink μ T b ev o u₀ f) {L D : ℕ} [NeZero L] (hL : 3 ≤ L)
    (r : (Fin D → ZMod L) ↪ ℕ) {a j M x K : ℝ} {s : (Fin D → ZMod L) → Bool}
    (hm : IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * j) M s a
        (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D) (a * j)) (hx : 0 ≤ x)
    (hK : 0 ≤ K)
    {Φ : (Fin D → ZMod L) × Fin D →
      ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    {Ω : ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    (h : HasCreatedStates
      (quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) s M (a * j))
      quarkHoleSupport (a * j) (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
      (quarkHoleSpace b (hypercubicTorus L D) o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * j)
        M s (hypercubicNeighbours L D) r) 1 x K (2 * N * 1) (staggeredVacuum (Fin N) _ o s)
      (mesonState b (hypercubicTorus L D) o s r) Φ (hopSites (hypercubicTorus L D)) Ω) :
    ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ e e', ‖⟪Φ e, unitHop b r e' Ω⟫_ℂ -
      if e = e' then ζ * ((Real.sqrt N : ℝ) : ℂ) else 0‖ ≤
        x * hopConstant N K * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have : Nonempty κ := ⟨o⟩
  have hU := specialUnitaryHom_mem (n := Fin N)
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin D → ZMod L) hU
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hJ := hm.pos
  have hlt := fun g ↦ (hl.basis.isAdjoint_translations g).1
  have hrt := fun g ↦ (hl.basis.isAdjoint_translations g).2
  set B : ℝ := (((4 * N ^ 2 + 1) ^ 4 : ℕ) : ℝ) ^ (5 * 4) * (2 * N * 1) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨ζ, h1, h2, H⟩ := h
  refine ⟨ζ, h1, h2, fun e e' ↦ ?_⟩
  have hclass : hopSites (hypercubicTorus L D) e' ∈
      siteClass (hypercubicTorus L D) (hypercubicNeighbours L D) :=
    fermionSites_mem_siteClass (plaq := hypercubicSquares L D)
      links_mem_connectedLinks_hypercubicSquares
      (fun e ↦ hypercubicNeighbours_adj_single e.1 e.2) (.inr e')
  have hcard : (hopSites (hypercubicTorus L D) e').card ≤ 4 :=
    card_fermionSites_le (fun p ↦ card_links_hypercubicSquares p) (.inr e')
  have hnorm : ‖unitHop (N := N) b r e'‖ ≤ 2 * N * 1 := by
    have h3 := hF.norm_fermionCoupling_le' (plaq := hypercubicSquares L D) (β := fun _ ↦ 0)
      (t := fun _ ↦ 1) (B := 1) hl.unitary r (fun _ ↦ by simp) (fun _ ↦ by simp) (.inr e')
    rwa [Fintype.card_fin] at h3
  have hcol := hasColumn_quarkTerm_quarkHole (β := fun _ ↦ 0) (t := fun _ ↦ 1) (s := s) (M := M)
    (Ji := a * j) r hU hl.unitary hl.label (fun _ ↦ hm.coupling_pos.ne') (fun _ _ ↦ rfl) hm.add_eq
    (fun p ↦ (hypercubicSquares_nodup (L := L) (D := D) p).2) (by nlinarith) (.inr e') hnorm hcard
  have h3 := H _ ⟨_, inl_mem_hopSites.2 rfl⟩ hclass _ ((mem_quarkHoleSpace r hclass).2
    (quarkTerm_mem_freeSpace hlt hrt hU r hl.unitary (.inr e')))
    (hF.isSelfAdjoint hl.unitary r (.inr e')) hnorm (B / (a * j)) (div_nonneg hB0 hJ.le)
    (hasEnergyColumn_of_const hJ hB0 hcol) e
  -- the states created from the state without energy
  have h4 : unitHop b r e' (ketL2 (staggeredVacuum (Fin N) _ o s)) =
      ((Real.sqrt N : ℝ) : ℂ) • mesonState b (hypercubicTorus L D) o s r e' := by
    have h5 : hopAmplitude (hypercubicTorus L D) s (fun _ ↦ 1) e' = 1 := by
      rw [hopAmplitude]; split_ifs <;> simp
    rw [unitHop, quarkTerm_hop_eq (s := s) hU hl.unitary r e', h5, star_one, one_smul, one_smul,
      _root_.add_apply, hm.downHop_vacuum r hU hl.unitary, add_zero,
      hm.upHop_vacuum r hU hl.unitary, Fintype.card_fin]
  rw [h4, inner_smul_right, orthonormal_iff_ite.1
    (hm.orthonormal_mesonState r hU hl.unitary hl.basis)] at h3
  refine (le_of_eq (congrArg _ ?_)).trans (h3.trans ?_)
  · split_ifs <;> ring
  have h6 : ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ) + 1 ≤
      coverSize (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
        (hopSites (hypercubicTorus L D) e' ∪ hopSites (hypercubicTorus L D) e) := by
    exact_mod_cast dist_lt_coverSize (Λ := siteLattice (hypercubicTorus L D)) (e := .inl e)
      (e' := .inl e') (by rw [Fintype.card_sum]; exact Nat.le_add_left _ _)
      (Finset.mem_union_right _ (inl_mem_hopSites.2 rfl))
      (Finset.mem_union_left _ (inl_mem_hopSites.2 rfl))
  have h7 : (0 : ℝ) ≤ (hypercubicNeighbours L D).dist e.1 e'.1 := Nat.cast_nonneg _
  have h8 : ((hopSites (hypercubicTorus L D) e').card : ℝ) ≤ 4 := by exact_mod_cast hcard
  rw [div_mul_cancel₀ _ hJ.ne', hopConstant, ← hB, mul_right_comm]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hx) (Real.exp_le_exp.2 (by linarith))
    (Real.exp_pos _).le (by positivity)
  gcongr
  linarith

/-- **The model on the torus**: the energies of quarks and holes, the local interaction above the
state without energy, and the unperturbed band of the mesons with the gap `g₀ a`. -/
theorem IsMesonLink.exists_model (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} (hD : 1 ≤ D) {ρ g₀ : ℝ} (hρ0 : 0 < ρ)
    (hg1 : g₀ ≤ 3 * fundamentalCasimir (Fin N) - 2 * ρ)
    (hg2 : g₀ ≤ 2 * (N - 1) * ρ - fundamentalCasimir (Fin N)) (hg3 : g₀ ≤ 2 * ρ)
    (hg4 : g₀ ≤ fundamentalCasimir (Fin N)) {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ} {s : (Fin D → ZMod L) → Bool}
    {β : PlaquetteIndex L D → ℂ} {t : (Fin D → ZMod L) × Fin D → ℂ} (ha : 0 < a) (hθ : 0 < θ)
    (hs : ∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e))
    (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ) :
    IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * idleNumber N ρ) (ρ * a) s a
      (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D) (a * idleNumber N ρ) ∧
    (∃ v, IsLocalInteraction
      (quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) s (ρ * a) (a * idleNumber N ρ))
      quarkHoleSupport (a * idleNumber N ρ)
      (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
      (quarkHoleSpace b (hypercubicTorus L D) o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀)
        (a * idleNumber N ρ) (ρ * a) s (hypercubicNeighbours L D) r)
      (∑ i, couplingFamily b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) v 1
      (quarkHoleSize N (4 * N ^ 2) 4 (2 * D) * (θ / (a * idleNumber N ρ)))
      (staggeredVacuum (Fin N) _ o s) (neutralSubspace b (hypercubicTorus L D) o s)) ∧
    IsUnperturbedBand (neutralSubspace b (hypercubicTorus L D) o s) (quarkHoleTotal N ev o u₀ s ρ a)
      (staggeredVacuum (Fin N) _ o s) (mesonState b (hypercubicTorus L D) o s r)
      (2 * (ρ * a) + a * fundamentalCasimir (Fin N))
      (2 * (ρ * a) + a * fundamentalCasimir (Fin N) + g₀ * a) ∧
    IsSilent (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i)
      (staggeredVacuum (Fin N) _ o s) (mesonState b (hypercubicTorus L D) o s r)
      (hopSites (hypercubicTorus L D)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have : Fact (1 < L) := ⟨by omega⟩
  have hU := specialUnitaryHom_mem (n := Fin N)
  have hdet : ∀ g, (specialUnitaryHom (Fin N) g).det = 1 := fun g ↦
    (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2
  have hcas := hT.sum_mul_self_eq_fundamentalCasimir
  obtain ⟨hb, hu, htr, hUl⟩ := hl
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  set C := fundamentalCasimir (Fin N) with hCdef
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set j := idleNumber N ρ with hj
  have hj0 : 0 < j := by rw [hj, idleNumber]; positivity
  have hjC : j ≤ C / 4 := by rw [hj, idleNumber]; linarith [min_le_left C ρ]
  have hjρ : j ≤ ρ / 4 := by rw [hj, idleNumber]; linarith [min_le_right C ρ]
  have hM : 0 < ρ * a := mul_pos hρ0 ha
  -- the model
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
  rw [Fintype.card_fin] at hloc
  have hband := hfree.isUnperturbedBand_mesonState r hU hUl hb hcomm hdet
    (fun Y hY ↦ mem_range_scalar_of_commute_specialUnitary hY) hζ' hz₀ le_rfl
    (fun e e' ↦ eq_of_ends_torus (s := s) (d := D) hL e e') (g := g₀ * a) (by nlinarith)
    (by rw [Fintype.card_fin]; nlinarith) (by nlinarith) (by nlinarith)
  exact ⟨hfree, ⟨v, hloc⟩, hband, hfree.isSilent_mesonState (β := β) (t := t) r hU hUl hb hsp⟩

variable (b o ev u₀) in
/-- **The band of the mesons of one torus with the states that local operators create**, above the
ground state `Ψ_0`: the energy of a meson has the distance `a g` from the other values of the free
energy, the energies of the band agree with it up to `K θ² / a`, and for every `m₀` the band has a
basis `Φ` with the scalar products of `LGT.PatternGap.HasCreatedStates` with the states `T Ψ_0` for
the local operators `T` with the norm at most `m₀`, and with a hopping matrix that agrees with the
second order of perturbation theory up to `K θ³ / a²`. -/
def HasMesonBand {L D : ℕ} [NeZero L] (r : (Fin D → ZMod L) ↪ ℕ) (s : (Fin D → ZMod L) → Bool)
    (β : PlaquetteIndex L D → ℂ) (t : (Fin D → ZMod L) × Fin D → ℂ) (ρ a θ K Q K' g : ℝ) : Prop :=
  (∀ x : (Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L) → κ × Finset (Fin N),
    quarkHoleTotal N ev o u₀ s ρ a x = 2 * (ρ * a) + a * fundamentalCasimir (Fin N) ∨ a * g ≤
      |quarkHoleTotal N ev o u₀ s ρ a x - (2 * (ρ * a) + a * fundamentalCasimir (Fin N))|) ∧
  ∃ (Ψ : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) →
      ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
    (E : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) → ℝ),
    (∀ k, k ≠ 0 → |E k - (E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a)| ≤
      K * (θ ^ 2 / a)) ∧ ∀ m₀ : ℝ, 0 ≤ m₀ →
    ∃ (Φ : (Fin D → ZMod L) × Fin D →
      ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
    (t' : Matrix ((Fin D → ZMod L) × Fin D) ((Fin D → ZMod L) × Fin D) ℂ),
    IsIsolatedBand (neutralSubspace b (hypercubicTorus L D) o s)
      (quarkHoleTotal N ev o u₀ s ρ a)
      (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ E Φ t'
      (E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) ∧
    HasCreatedStates
      (quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) s (ρ * a)
        (a * idleNumber N ρ))
      quarkHoleSupport (a * idleNumber N ρ)
      (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
      (quarkHoleSpace b (hypercubicTorus L D) o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀)
        (a * idleNumber N ρ) (ρ * a) s (hypercubicNeighbours L D) r) 1 (Q * (θ / a)) K' m₀
      (staggeredVacuum (Fin N) _ o s) (mesonState b (hypercubicTorus L D) o s r) Φ
      (hopSites (hypercubicTorus L D)) (Ψ 0) ∧
    ∀ e e', ‖t' e e' - if e = e' then
          ((E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a : ℝ) : ℂ) else 0‖ ≤
        K * (θ ^ 2 / a) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) ∧
      ‖mesonSecondForm b ev o u₀ r s ρ a β t e e'‖ ≤
        K * (θ ^ 2 / a) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) ∧
      ‖t' e e' - (if e = e' then
          ((E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a : ℝ) : ℂ) else 0) -
        mesonSecondForm b ev o u₀ r s ρ a β t e e'‖ ≤
        K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4))

/-- The decay factor of two links on the torus, in an error with the constants `c` and `q`. -/
theorem mul_bandDecay_hopSites_le {L D : ℕ} [NeZero L] [Fact (1 < L)] {c q K₁ : ℝ} (hc : 0 ≤ c)
    (hq : 0 ≤ q) (h : c * Real.exp 1 ≤ K₁) (e e' : (Fin D → ZMod L) × Fin D) :
    c * q * bandDecay (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D)) 1
      (hopSites (hypercubicTorus L D)) e e' ≤
        K₁ * q * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) := by
  refine (mul_le_mul_of_nonneg_left (bandDecay_hopSites_le' e e') (by positivity)).trans ?_
  calc _ = c * Real.exp 1 * q *
        Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) := by ring
    _ ≤ _ := by gcongr

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
/-- **The window of the energies of a meson**: a distance to the energies of the other states. -/
theorem exists_mesonWindow (hN : 2 ≤ N) {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ 3 * fundamentalCasimir (Fin N) - 2 * ρ ∧
      g₀ ≤ 2 * (N - 1) * ρ - fundamentalCasimir (Fin N) ∧ g₀ ≤ 2 * ρ ∧
      g₀ ≤ fundamentalCasimir (Fin N) := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hCN : fundamentalCasimir (Fin N) = ((N : ℝ) ^ 2 - 1) / (2 * N) := by
    rw [fundamentalCasimir, Fintype.card_fin]
  set C := fundamentalCasimir (Fin N)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hbar : 0 < 2 * (N - 1) * ρ - C := by
    have h1 : C = 2 * (N - 1) * ((N + 1) / (4 * N)) := by rw [hCN]; field_simp; ring
    have h2 : (0 : ℝ) < 2 * (N - 1) := by linarith
    have h3 := mul_lt_mul_of_pos_left hρ h2
    linarith
  exact ⟨min (min (3 * C - 2 * ρ) (2 * (N - 1) * ρ - C)) (min (2 * ρ) C),
    lt_min (lt_min (by linarith) hbar) (lt_min (by linarith) hC),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

/-- **The band of the mesons of one torus from the isolated bands without a first order**
(`LGT.PatternGap.HasSilentBands`), for the numbers of the model: the window `g₀`, the distance `δ₀`
of the energy of a meson from the other values of the free energy, and the size `Q` of the
interaction. -/
theorem IsMesonLink.hasMesonBand (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} (hD : 1 ≤ D) {ρ g₀ δ₀ a₁ K K₁ g Q : ℝ} (hρ0 : 0 < ρ)
    (hg₀ : 0 < g₀) (hg1 : g₀ ≤ 3 * fundamentalCasimir (Fin N) - 2 * ρ)
    (hg2 : g₀ ≤ 2 * (N - 1) * ρ - fundamentalCasimir (Fin N)) (hg3 : g₀ ≤ 2 * ρ)
    (hg4 : g₀ ≤ fundamentalCasimir (Fin N)) (hK : 0 < K) (hgg : g ≤ g₀ / 2) (hgδ : g ≤ δ₀)
    (hQ : Q = quarkHoleSize N (4 * N ^ 2) 4 (2 * D))
    (hK₁ : K * Q ^ 2 / idleNumber N ρ * Real.exp 1 ≤ K₁)
    (hK₂ : K * Q ^ 3 / idleNumber N ρ ^ 2 * Real.exp 1 ≤ K₁)
    (H : HasSilentBands.{0, 0, 0, 0} 1
      ((2 * ρ + fundamentalCasimir (Fin N)) / idleNumber N ρ) (g₀ / idleNumber N ρ)
      (δ₀ / idleNumber N ρ) (Real.exp 1 * plaquetteSum D D) a₁ K)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ}
    {s : (Fin D → ZMod L) → Bool} {β : PlaquetteIndex L D → ℂ}
    {t : (Fin D → ZMod L) × Fin D → ℂ} (ha : 0 < a) (hθ : 0 < θ)
    (hle : θ ≤ min (a₁ * idleNumber N ρ / Q) (g₀ * idleNumber N ρ /
      (2 * K * Q * (2 * ρ + fundamentalCasimir (Fin N) + g₀))) * a)
    (hs : ∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e))
    (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (hiso : ∀ x : (Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L) → κ × Finset (Fin N),
      quarkHoleTotal N ev o u₀ s ρ a x = a * (2 * ρ + fundamentalCasimir (Fin N)) ∨ a * δ₀ ≤
        |quarkHoleTotal N ev o u₀ s ρ a x - a * (2 * ρ + fundamentalCasimir (Fin N))|) :
    HasMesonBand b ev o u₀ r s β t ρ a θ K₁ (Q / idleNumber N ρ) K g := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hj0 : 0 < idleNumber N ρ := by rw [idleNumber]; positivity
  have hQs0 : 0 < Q := by rw [hQ, quarkHoleSize]; positivity
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨hfree, ⟨v, hloc⟩, hband, hsil⟩ := hl.exists_model hN hT hD hρ0 hg1 hg2 hg3 hg4 hL r ha hθ
    hs hβ ht
  rw [← hQ] at hloc
  have hev0 : ∀ k, 0 ≤ ev k := hl.basis.ev_nonneg hC
  set C := fundamentalCasimir (Fin N)
  set j := idleNumber N ρ
  obtain ⟨n1, n2, n3, n4⟩ := meson_bounds (Y := 2 * ρ + C) hK hQs0 hj0 (by positivity) hg₀ ha hθ hle
  have hsumV := sum_couplingFamily_apply (b := b) (Λ := hypercubicTorus L D)
    (plaq := hypercubicSquares L D) (β := β) (t := t) r Finset.univ
  have e1 : a * j * ((2 * ρ + C) / j) = 2 * (ρ * a) + a * C := by field_simp
  have e2 : a * j * ((2 * ρ + C) / j + g₀ / j) = 2 * (ρ * a) + a * C + g₀ * a := by field_simp
  have e3 : a * j * (δ₀ / j) = a * δ₀ := by field_simp
  have e4 : a * (2 * ρ + C) = 2 * (ρ * a) + a * C := by ring
  have e5 : 2 * (ρ * a) + a * C = (2 * ρ + C) * a := by ring
  have e6 : Q * (θ / (a * j)) = Q / j * (θ / a) := by field_simp
  obtain ⟨Ψ, E, hE, H₁⟩ := H (Sc := {x | ∀ c, idleValue o ∅ c x = 1})
    (d' := idleEnergy ev (fun _ ↦ a) (pairMass N s (ρ * a))) hloc n1
    (tendsto_idleEnergy (M₁ := ρ * a * N) ha (fun _ ↦ le_rfl) (abs_pairMass_le (by positivity))
      hev0 hl.basis.finite)
    (fun x hx ↦ by
      rw [show ∑ i, quarkHoleEnergy o _ s (ρ * a) (a * j) i x = _ from quarkHoleTotal_eq hx,
        idleEnergy, Finset.sum_eq_zero fun v _ ↦ ?_, add_zero]
      rw [idleValue_inr_eq_one.1 (hx (.inr v)), hl.basis.ev_vacuum])
    (fun ψ hψ x hx ↦ by
      obtain ⟨c, hc⟩ := not_forall.1 hx
      exact hψ.1.2 x c hc)
    (fun x ↦ by
      rw [e1, e3, ← e4]
      exact hiso x) rfl (by rw [e1, e2]; exact hband)
    (by rw [hsumV]; exact hsil) sum_bandDecay_hopSites_le
  have hpu : ∀ x, (∀ i, quarkHoleEnergy (n := Fin N) o
      (MatterSites.splitEnergy (E := (Fin D → ZMod L) × Fin D) (fun _ ↦ a) ev u₀) s (ρ * a)
        (a * j) i x = 0) → x = staggeredVacuum (Fin N) _ o s := fun x hx ↦ funext fun c ↦
    hfree.eq_staggeredVacuum Finset.univ x (fun i _ ↦ hx i) c (Finset.mem_univ c)
  rw [e1, e5] at hE
  simp only [HasMesonBand, mesonSecondForm, quarkHoleTotal]
  rw [e5]
  refine ⟨fun x ↦ ?_, Ψ, E, fun k hk ↦ ?_, fun m₀ hm₀ ↦ ?_⟩
  · have h1 := hiso x
    rw [e4, e5] at h1
    exact h1.imp id fun h ↦ (mul_le_mul_of_nonneg_left hgδ ha.le).trans h
  · have h1 := hE k hk
    rw [n3 K] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hK₁) (by positivity))
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one)
  obtain ⟨Φ, t', hI, hcr, ht'⟩ := H₁ m₀ hm₀
  rw [hsumV] at hI ht'
  rw [e1, e5, n3 K, n4 K] at ht'
  rw [e6] at hcr
  have hsq := mul_bandDecay_hopSites_le (L := L) (D := D) (q := θ ^ 2 / a) (by positivity)
    (by positivity) hK₁
  exact ⟨Φ, t', hI.mono (by linarith [mul_le_mul_of_nonneg_right hgg ha.le]), hcr hpu,
    fun e e' ↦ ⟨(ht' e e').1.trans (hsq e e'), (ht' e e').2.1.trans (hsq e e'),
      (ht' e e').2.2.trans
        (mul_bandDecay_hopSites_le (by positivity) (by positivity) hK₂ e e')⟩⟩

/-- **The band of the mesons with the states that local operators create**
(`LGT.YangMills.HasMesonBand`), on all tori and for a coupling `θ ≤ x₀ a`. The eigenvectors and the
constants do not depend on `m₀`. -/
theorem IsMesonLink.exists_band_created (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ}
    (hρ : (N + 1 : ℝ) / (4 * N) < ρ) (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) :
    ∃ x₀ K Q K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < Q ∧ 0 < K' ∧ 0 < g ∧ Q * hopConstant N K' ≤ K ∧
      ∀ {L : ℕ} [NeZero L], 3 ≤ L →
      ∀ (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ} {s : (Fin D → ZMod L) → Bool}
        {β : PlaquetteIndex L D → ℂ} {t : (Fin D → ZMod L) × Fin D → ℂ},
      0 < a → 0 < θ → θ ≤ x₀ * a →
      (∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e)) →
      (∀ p, ‖β p‖ ≤ θ) → (∀ e, ‖t e‖ ≤ θ) →
      IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * idleNumber N ρ) (ρ * a) s a
        (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D) (a * idleNumber N ρ) ∧
      HasMesonBand b ev o u₀ r s β t ρ a θ K Q K' g := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hb := hl.basis
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  obtain ⟨g₀, hg₀0, hg1, hg2, hg3, hg4⟩ := exists_mesonWindow hN hρ hρ'
  have hj0 : 0 < idleNumber N ρ := by rw [idleNumber]; positivity
  have hjC : idleNumber N ρ ≤ fundamentalCasimir (Fin N) := by
    rw [idleNumber]; linarith [min_le_left (fundamentalCasimir (Fin N)) ρ]
  have hjρ : idleNumber N ρ ≤ ρ := by
    rw [idleNumber]; linarith [min_le_right (fundamentalCasimir (Fin N)) ρ]
  have hevC : ∀ k, ev k = 0 ∨ fundamentalCasimir (Fin N) ≤ ev k := fun k ↦ by
    by_cases h : k = o
    · exact .inl (by rw [h, hb.ev_vacuum])
    · exact .inr (hb.le_ev k h)
  obtain ⟨δ₀, hδ₀, hiso⟩ := exists_gap_quarkHoleEnergy (o := o) hj0 hjC hjρ N hevC hb.finite
    (2 * ρ + fundamentalCasimir (Fin N))
  obtain ⟨a₁, K, ha₁, hK, H⟩ := exists_band_of_first_order_eq_zero.{0, 0, 0, 0} (κ₀ := 1) one_pos
    (y := (2 * ρ + fundamentalCasimir (Fin N)) / idleNumber N ρ) (g := g₀ / idleNumber N ρ)
    (δ := δ₀ / idleNumber N ρ) (S := Real.exp 1 * plaquetteSum D D)
    (by positivity) (by positivity) (by positivity)
    (mul_nonneg (Real.exp_pos 1).le (zero_le_one.trans (one_le_plaquetteSum D D)))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = quarkHoleSize N (4 * N ^ 2) 4 (2 * D) := ⟨_, rfl⟩
  have hQs0 : 0 < Q := by rw [hQ, quarkHoleSize]; positivity
  have hK₀ : 0 < hopConstant N K := by rw [hopConstant]; positivity
  have k0 : 0 ≤ Q / idleNumber N ρ * hopConstant N K := by positivity
  have k1 : 0 ≤ K * Q ^ 2 / idleNumber N ρ * Real.exp 1 := by positivity
  have k2 : 0 ≤ K * Q ^ 3 / idleNumber N ρ ^ 2 * Real.exp 1 := by positivity
  refine ⟨min (a₁ * idleNumber N ρ / Q) (g₀ * idleNumber N ρ /
      (2 * K * Q * (2 * ρ + fundamentalCasimir (Fin N) + g₀))),
    K * Q ^ 2 / idleNumber N ρ * Real.exp 1 + K * Q ^ 3 / idleNumber N ρ ^ 2 * Real.exp 1 +
      Q / idleNumber N ρ * hopConstant N K,
    Q / idleNumber N ρ, K, min (g₀ / 2) δ₀, by positivity, by positivity, by positivity, hK,
    lt_min (by positivity) hδ₀, by linarith, ?_⟩
  intro L _ hL r a θ s β t ha hθ hle hs hβ ht
  obtain ⟨hfree, -⟩ := hl.exists_model hN hT hD hρ0 hg1 hg2 hg3 hg4 hL r ha hθ hs hβ ht
  exact ⟨hfree, hl.hasMesonBand hN hT hD hρ0 hg₀0 hg1 hg2 hg3 hg4 hK (min_le_left _ _)
    (min_le_right _ _) hQ (by linarith) (by linarith) H hL r ha hθ hle hs hβ ht
    (hiso ha hfree.add_eq)⟩

/-- **The band of the mesons with its second order.** The theorem `LGT.YangMills.exists_meson_band`,
in terms of the energies of quarks and holes `d = ∑_i h_i`
(`LGT.YangMills.MatterSites.quarkHoleEnergy`), and the following on the hopping matrix `t'`: up to
elements of the size `K (θ³ / a²) e^{-dist / 4}` it is the second order of perturbation theory
`LGT.PatternGap.secondForm` for the states `LGT.YangMills.MatterSites.mesonState`. -/
theorem IsMesonLink.exists_band (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ}
    (hρ : (N + 1 : ℝ) / (4 * N) < ρ) (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) :
    ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {L : ℕ} [NeZero L], 3 ≤ L →
      ∀ (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ} {s : (Fin D → ZMod L) → Bool}
        {β : PlaquetteIndex L D → ℂ} {t : (Fin D → ZMod L) × Fin D → ℂ},
      0 < a → 0 < θ → θ ≤ x₀ * a →
      (∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e)) →
      (∀ p, ‖β p‖ ≤ θ) → (∀ e, ‖t e‖ ≤ θ) →
      IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * idleNumber N ρ) (ρ * a) s a
        (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D) (a * idleNumber N ρ) ∧
      (∀ x : (Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L) → κ × Finset (Fin N),
        quarkHoleTotal N ev o u₀ s ρ a x = 2 * (ρ * a) + a * fundamentalCasimir (Fin N) ∨ a * g ≤
          |quarkHoleTotal N ev o u₀ s ρ a x - (2 * (ρ * a) + a * fundamentalCasimir (Fin N))|) ∧
      ∃ (Ψ : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) →
          ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
        (E : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) → ℝ)
        (Φ : (Fin D → ZMod L) × Fin D →
          ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
        (t' : Matrix ((Fin D → ZMod L) × Fin D) ((Fin D → ZMod L) × Fin D) ℂ),
        IsIsolatedBand (neutralSubspace b (hypercubicTorus L D) o s)
          (quarkHoleTotal N ev o u₀ s ρ a)
          (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ E Φ t'
          (E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) ∧
        (∀ k, k ≠ 0 → |E k - (E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a)| ≤
          K * (θ ^ 2 / a)) ∧
        (∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ e e', ‖⟪Φ e, unitHop b r e' (Ψ 0)⟫_ℂ -
          if e = e' then ζ * ((Real.sqrt N : ℝ) : ℂ) else 0‖ ≤
            K * (θ / a) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4))) ∧
        ∀ e e', ‖t' e e' - if e = e' then
              ((E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a : ℝ) : ℂ) else 0‖ ≤
            K * (θ ^ 2 / a) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) ∧
          ‖mesonSecondForm b ev o u₀ r s ρ a β t e e'‖ ≤
            K * (θ ^ 2 / a) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) ∧
          ‖t' e e' - (if e = e' then
              ((E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a : ℝ) : ℂ) else 0) -
            mesonSecondForm b ev o u₀ r s ρ a β t e e'‖ ≤
            K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨x₀, K, Q, K', g, hx₀, hK, hQ, hK', hg, hQK, H⟩ :=
    hl.exists_band_created hN hT hD hρ hρ'
  refine ⟨x₀, K, g, hx₀, hK, hg, fun {L} _ hL r {a θ s β t} ha hθ hle hs hβ ht ↦ ?_⟩
  obtain ⟨hfree, hval, Ψ, E, hE, H₁⟩ := H hL r ha hθ hle hs hβ ht
  obtain ⟨Φ, t', hI, hcr, ht'⟩ := H₁ (2 * N * 1) (by positivity)
  obtain ⟨ζ, hζ₁, hζ₂, hcr⟩ := hl.exists_created_hop hN hL r hfree (by positivity) hK'.le hcr
  refine ⟨hfree, hval, Ψ, E, Φ, t', hI, hE, ⟨ζ, hζ₁, hζ₂, fun e e' ↦ (hcr e e').trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)⟩, ht'⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hQK (by positivity)

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
/-- **The staggered mass instead of the energies of quarks and holes**: an isolated band for the
former is one for the latter, up to the energy of the full vertices. -/
theorem isIsolatedBand_staggered {L D : ℕ} [NeZero L] {a ρ : ℝ}
    {s : (Fin D → ZMod L) → Bool} {m : (Fin D → ZMod L) → ℝ}
    (hms : ∀ v, m v = if s v then -(ρ * a) else ρ * a) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {m' : ℕ}
    {T' : ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    {Ψ : Fin (m' + 1) →
      ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    {E : Fin (m' + 1) → ℝ}
    {Φ : ι' → ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    {t' : Matrix ι' ι' ℂ} {γ : ℝ}
    (hI : IsIsolatedBand (neutralSubspace b (hypercubicTorus L D) o s)
      (quarkHoleTotal N ev o u₀ s ρ a) T' Ψ E Φ t' γ) :
    IsIsolatedBand (neutralSubspace b (hypercubicTorus L D) o s)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun v S ↦ m v * S.card) T' Ψ
      (fun k ↦ E k + -(ρ * a * vacuumQuarks (Fin N) s)) Φ
      (t' + ((-(ρ * a * vacuumQuarks (Fin N) s) : ℝ) : ℂ) • 1)
      (γ + -(ρ * a * vacuumQuarks (Fin N) s)) := by
  refine hI.shift fun ψ hψ x hx ↦ ?_
  have hx' : ∀ c, idleValue o ∅ c x = 1 := fun c ↦ by_contra fun h ↦ hx (hψ.1.2 x c h)
  have hfull : vacuumQuarks (Fin N) s = N * (Finset.univ.filter fun v ↦ s v = true).card := by
    rw [vacuumQuarks, Fintype.card_fin, fullNumber]
    simp only [Bool.or_false]
  have h2 : ∑ v, pairMass N s (ρ * a) v (x (.inr v)).2 =
      ∑ v, m v * (x (.inr v)).2.card + ρ * a * vacuumQuarks (Fin N) s := by
    rw [hfull, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [pairMass, hms]
    split_ifs <;> ring
  rw [quarkHoleTotal_eq hx', MatterLattice.latticeEnergy, MatterLattice.latticeEnergy, h2]
  ring

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
/-- The number of the quarks at half filling. -/
theorem vacuumQuarks_of_half {L D Q : ℕ} [NeZero L] {s : (Fin D → ZMod L) → Bool}
    (hB : (2 * (Finset.univ.filter fun v ↦ s v = true).card : ℝ) = Fintype.card (Fin D → ZMod L))
    (hQ : 2 * Q = N * Fintype.card (Fin D → ZMod L)) : Q = vacuumQuarks (Fin N) s := by
  have h1 : 2 * (Finset.univ.filter fun v ↦ s v = true).card = Fintype.card (Fin D → ZMod L) := by
    exact_mod_cast hB
  rw [vacuumQuarks, Fintype.card_fin, fullNumber]
  simp only [Bool.or_false]
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [hQ, ← h1]
  ring

end Band

/-- **Heavy-quark mesons at strong coupling.** Let `N ≥ 2`, `D ≥ 1` and
`(N + 1) / (4 N) < ρ < (3 / 2) C_F`. There are an orthonormal basis `b` of the functions of a link
with the electric energies `ev` and numbers `x₀, K, g > 0`, which depend on `N`, `D` and `ρ` only,
with the following property. On the hypercubic torus of a period `L ≥ 3` with the staggered mass
`m_x = ± ρ a` let `0 < a`, `0 < θ ≤ x₀ a` and `|β_p|, |t_e| ≤ θ`. On the gauge-invariant states with
`Q = N L^D / 2` quarks the Hamiltonian

`H = a Σ_e E_e² + Σ_x m_x ψ†_x ψ_x + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

has an isolated band (`LGT.PatternGap.IsIsolatedBand`) of `D L^D` eigenvectors `Ψ_k`, `k ≠ 0`, one
for each link, above the simple ground state `Ψ_0`:

* `|E_k - E_0 - (2 ρ + C_F) a| ≤ K θ² / a` for `k ≠ 0`, and `2 K x₀² ≤ min(g, 2 ρ + C_F)`, so the
  ground state is simple and the band is separated from the other states by at least `g a / 2`;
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
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
        2 * (K * x₀ ^ 2) ≤ min g (2 * ρ + fundamentalCasimir (Fin N)) ∧
        ∀ {L : ℕ} [NeZero L], 3 ≤ L →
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
  obtain ⟨κ, b, ev, o, u₀, f, hl⟩ := exists_isMesonLink μ hN hT
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := hl.exists_band hN hT hD hρ hρ'
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨x₁, hx₁, hx₁₀, hx₁K⟩ := exists_small_bound hx₀ hK
    (lt_min hg (by positivity : 0 < 2 * ρ + fundamentalCasimir (Fin N)))
  refine ⟨κ, b, ev, o, hl.basis, x₁, K, g, hx₁, hK, hg, hx₁K, ?_⟩
  intro L _ hL r a θ m β t Q ha hθ hle hm hβ ht hQ
  replace hle := hle.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)
  obtain ⟨s, hms, hs, hB⟩ := hm.exists_colour (N := N) (by omega) (mul_pos hρ0 ha) hD
  obtain rfl := vacuumQuarks_of_half hB hQ
  obtain ⟨-, -, Ψ, E, Φ, t', hI, hE, -, ht'⟩ := H hL r ha hθ hle hs hβ ht
  refine ⟨Ψ, _, Φ, _, (isIsolatedBand_staggered hms hI).mono (le_of_eq (by ring)),
    fun k hk ↦ ?_, fun e e' ↦ ?_⟩
  · refine le_of_eq_of_le (congrArg _ ?_) (hE k hk)
    ring
  · refine le_of_eq_of_le (congrArg _ ?_) (ht' e e').1
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · push_cast
      rw [smul_eq_mul]
      ring
    · rw [smul_zero, add_zero]

end YangMills

end LGT

end
