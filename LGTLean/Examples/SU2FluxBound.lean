/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Prepotential.Comparison
import LGTLean.Models.Schwinger.Defs

/-!
# The flux in the simulation of the `SU(2)` theory in one dimension

Zohar, Cirac and Reznik obtain from ultracold atoms the hopping Hamiltonian
`H_β = (β/√2) Σ_n (ψ†_n √(N_L + 1) U_n √(N_R + 1) ψ_{n+1} + h.c.)` in place of the hopping
`β Σ_n (ψ†_n U_n ψ_{n+1} + h.c.)` of Kogut and Susskind (after `ψ_n → i^n ψ_n` the latter is
`iβ Σ_n (ψ†_n U_n ψ_{n+1} - h.c.)`). The initial state has no flux, and every other site is doubly
occupied.

**Corrected (false-source, accuracy to all orders):** the source states that in the states
`H_β^k |vac⟩` the flux never exceeds `j = 1/2`, and that the two Hamiltonians therefore agree to all
orders. They agree to the third order, on every finite lattice without loops and parallel links, and
to all orders if every link ends at a vertex without other links, as on a chain of at most three
sites. On every lattice with three consecutive links between four vertices, in particular on the
open chain with at least four sites, `H_β^4 |vac⟩` has a component with the flux `j = 1` on the
middle link, and the two Hamiltonians differ in the fourth order. The flux is bounded by the
triangle inequality at the vertices instead (`LGT.PrepotentialLattice.endNumber_le`,
`LGT.PrepotentialLattice.endNumber_le_rank`). See `docs/paper-gaps/zcr12c_flux_bound.tex`.

Source: arXiv:1211.2241, lines 300–325, and the supplemental material, lines 484–498.

## Main results

* `LGT.PrepotentialLattice.simulation_pow_eq` — the two Hamiltonians agree to the third order.
* `LGT.PrepotentialLattice.simulation_pow_eq_of_leaf` — they agree to all orders if every link ends
  at a vertex without other links.
* `LGT.PrepotentialLattice.not_fluxLeHalf` — the flux `j = 1` in the fourth order, for all weights
  `p` that do not vanish at `0, 1, 2`.
* `LGT.PrepotentialLattice.simulation_pow_four_ne` — the two Hamiltonians differ in the fourth
  order.
* `LGT.PrepotentialLattice.chain_simulation_pow_four_ne` — the open chain of the source.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace PrepotentialLattice

open Boson FermionFock

/-! ### Four hops on three consecutive links -/

section Hops

variable {n : Type*} [DecidableEq n]

/-- The state after the hops `u₀ → z₀`, `y₀ → x₀`, `z₀ → y₀` of one colour and then `y₁ → z₁` of
the other, each into an empty mode. -/
def fourHops (x₀ y₀ y₁ z₀ z₁ u₀ : n) (F : FermionFock.Fock n) : FermionFock.Fock n :=
  (cdag z₁ * c y₁ : Module.End ℂ (FermionFock.Fock n))
    ((cdag y₀ * c z₀ : Module.End ℂ (FermionFock.Fock n))
      ((cdag x₀ * c y₀ : Module.End ℂ (FermionFock.Fock n))
        ((cdag z₀ * c u₀ : Module.End ℂ (FermionFock.Fock n)) F)))

/-- The sum over the orders of the hops on three consecutive links `x — y — z — u`, each raising the
flux, with two hops on the middle link: with `x, z` empty and `y, u` doubly occupied only the
product of four different hops is left. -/
theorem eq_smul_fourHops {x₀ x₁ y₀ y₁ z₀ z₁ u₀ u₁ : n}
    (hne : [x₀, x₁, y₀, y₁, z₀, z₁, u₀, u₁].Nodup) {F : FermionFock.Fock n}
    (hx : c x₁ F = 0) (hy : cdag y₀ F = 0) (hz : c z₀ F = 0) (hu : cdag u₁ F = 0)
    {R₁ R₂ R₃ : Module.End ℂ (FermionFock.Fock n)} (h1 : R₁ = cdag x₀ * c y₀ + cdag y₁ * c x₁)
    (h2 : R₂ = cdag y₀ * c z₀ + cdag z₁ * c y₁) (h3 : R₃ = cdag z₀ * c u₀ + cdag u₁ * c z₁)
    {w : ℕ → ℂ} {g : ℕ → ℕ → ℕ → FermionFock.Fock n} (h0 : g 0 0 0 = F) (hw : w 0 = 0)
    (hg : ∀ a b c, a + b + c ≠ 0 → g a b c = w a • R₁ (g (a - 1) b c) + w b • R₂ (g a (b - 1) c) +
      w c • R₃ (g a b (c - 1))) :
    g 1 2 1 = (8 * w 1 ^ 3 * w 2) • fourHops x₀ y₀ y₁ z₀ z₁ u₀ F := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b2, b3, b4, b5, b6, b7⟩, ⟨c3, c4, c5, c6, c7⟩,
    ⟨d4, d5, d6, d7⟩, ⟨e5, e6, e7⟩, ⟨f6, f7⟩, g7⟩ := hne
  set X₁ : Module.End ℂ (FermionFock.Fock n) := cdag x₀ * c y₀ with hX₁
  set X₂ : Module.End ℂ (FermionFock.Fock n) := cdag y₀ * c z₀ with hX₂
  set X₃ : Module.End ℂ (FermionFock.Fock n) := cdag z₀ * c u₀ with hX₃
  set Y₂ : Module.End ℂ (FermionFock.Fock n) := cdag z₁ * c y₁ with hY₂
  have cX₁ (v : FermionFock.Fock n) : X₁ (Y₂ v) = Y₂ (X₁ v) :=
    LinearMap.congr_fun (commute_hop_hop a3 c5).eq v
  have cX₂ (v : FermionFock.Fock n) : X₂ (Y₂ v) = Y₂ (X₂ v) :=
    LinearMap.congr_fun (commute_hop_hop c3 e5).eq v
  have cX₃ (v : FermionFock.Fock n) : X₃ (Y₂ v) = Y₂ (X₃ v) :=
    LinearMap.congr_fun (commute_hop_hop (Ne.symm d4) (Ne.symm f6)).eq v
  have cX₃₁ (v : FermionFock.Fock n) : X₃ (X₁ v) = X₁ (X₃ v) :=
    LinearMap.congr_fun (commute_hop_hop (Ne.symm c4) (Ne.symm a6)).eq v
  have sX₂ (v : FermionFock.Fock n) : X₂ (X₂ v) = 0 :=
    LinearMap.congr_fun (hop_mul_self (Ne.symm c4)) v
  have sY₂ (v : FermionFock.Fock n) : Y₂ (Y₂ v) = 0 := LinearMap.congr_fun (hop_mul_self d5) v
  -- the first site has no second colour to give away, the last one no place for it
  have hY₁ (v : FermionFock.Fock n) (hv : c x₁ v = 0) : (cdag y₁ * c x₁) v = 0 := by
    rw [Module.End.mul_apply, hv, map_zero]
  have hY₃ (v : FermionFock.Fock n) (hv : cdag u₁ v = 0) : (cdag u₁ * c z₁) v = 0 := by
    have h : cdag u₁ * c z₁ = -(c z₁ * cdag u₁) :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (c_cdag_of_ne f7))
    rw [h, LinearMap.neg_apply, Module.End.mul_apply, hv, map_zero, neg_zero]
  have kX₂ : X₂ F = 0 := by rw [hX₂, Module.End.mul_apply, hz, map_zero]
  have kX₂₁ : X₂ (X₁ F) = 0 := by
    rw [hX₂, Module.End.mul_apply, ← Module.End.mul_apply (c z₀), (commute_c_hop (Ne.symm a4)).eq,
      Module.End.mul_apply, hz, map_zero, map_zero]
  have kX₂₃ : X₂ (X₃ F) = 0 := by
    have h : X₂ = -(c z₀ * cdag y₀) :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (c_cdag_of_ne (Ne.symm c4)))
    rw [h, LinearMap.neg_apply, Module.End.mul_apply, ← Module.End.mul_apply (cdag y₀),
      (commute_cdag_hop c6).eq, Module.End.mul_apply, hy, map_zero, map_zero, neg_zero]
  have xX₃ (v : FermionFock.Fock n) (hv : c x₁ v = 0) : c x₁ (X₃ v) = 0 := by
    rw [← Module.End.mul_apply, (commute_c_hop b4).eq, Module.End.mul_apply, hv, map_zero]
  have xY₂ (v : FermionFock.Fock n) (hv : c x₁ v = 0) : c x₁ (Y₂ v) = 0 := by
    rw [← Module.End.mul_apply, (commute_c_hop b5).eq, Module.End.mul_apply, hv, map_zero]
  have uX₁ (v : FermionFock.Fock n) (hv : cdag u₁ v = 0) : cdag u₁ (X₁ v) = 0 := by
    rw [← Module.End.mul_apply, (commute_cdag_hop (Ne.symm c7)).eq, Module.End.mul_apply, hv,
      map_zero]
  have uY₂ (v : FermionFock.Fock n) (hv : cdag u₁ v = 0) : cdag u₁ (Y₂ v) = 0 := by
    rw [← Module.End.mul_apply, (commute_cdag_hop (Ne.symm d7)).eq, Module.End.mul_apply, hv,
      map_zero]
  subst h1 h2 h3
  change g 1 2 1 = (8 * w 1 ^ 3 * w 2) • Y₂ (X₂ (X₁ (X₃ F)))
  have g100 : g 1 0 0 = w 1 • X₁ F := by
    rw [hg _ _ _ (by simp), h0]
    simp [hw, hY₁ _ hx]
  have g001 : g 0 0 1 = w 1 • X₃ F := by
    rw [hg _ _ _ (by simp), h0]
    simp [hw, hY₃ _ hu]
  have g010 : g 0 1 0 = w 1 • Y₂ F := by
    rw [hg _ _ _ (by simp), h0]
    simp [hw, kX₂]
  have g101 : g 1 0 1 = (2 * w 1 ^ 2) • X₁ (X₃ F) := by
    rw [hg _ _ _ (by simp), g001, g100]
    simp only [hw, zero_smul, add_zero, map_smul, LinearMap.add_apply, hY₁ _ (xX₃ _ hx),
      hY₃ _ (uX₁ _ hu), cX₃₁]
    module
  have g110 : g 1 1 0 = (2 * w 1 ^ 2) • Y₂ (X₁ F) := by
    rw [hg _ _ _ (by simp), g010, g100]
    simp only [hw, zero_smul, add_zero, map_smul, LinearMap.add_apply, hY₁ _ (xY₂ _ hx), kX₂₁, cX₁]
    module
  have g011 : g 0 1 1 = (2 * w 1 ^ 2) • Y₂ (X₃ F) := by
    rw [hg _ _ _ (by simp), g010, g001]
    simp only [hw, zero_smul, zero_add, add_zero, map_smul, LinearMap.add_apply,
      hY₃ _ (uY₂ _ hu), kX₂₃, cX₃]
    module
  have g020 : g 0 2 0 = 0 := by
    rw [hg _ _ _ (by simp), show 2 - 1 = 1 from rfl, g010]
    simp [hw, cX₂, kX₂, sY₂]
  have g120 : g 1 2 0 = 0 := by
    rw [hg _ _ _ (by simp), show 2 - 1 = 1 from rfl, show 1 - 1 = 0 from rfl, g020, g110]
    simp [hw, cX₂, kX₂₁, sY₂]
  have g021 : g 0 2 1 = 0 := by
    rw [hg _ _ _ (by simp), show 2 - 1 = 1 from rfl, show 1 - 1 = 0 from rfl, g020, g011]
    simp [hw, cX₂, kX₂₃, sY₂]
  have g111 : g 1 1 1 = w 1 ^ 3 • (6 • Y₂ (X₁ (X₃ F)) + 2 • X₂ (X₁ (X₃ F))) := by
    rw [hg _ _ _ (by simp), g011, g101, g110]
    simp only [map_smul, LinearMap.add_apply, hY₁ _ (xY₂ _ (xX₃ _ hx)),
      hY₃ _ (uY₂ _ (uX₁ _ hu)), cX₁, cX₃, cX₃₁]
    module
  rw [hg _ _ _ (by simp), show 2 - 1 = 1 from rfl, show 1 - 1 = 0 from rfl, g021, g111, g120]
  simp only [map_smul, map_add, map_nsmul, LinearMap.add_apply, cX₂, sX₂, sY₂, map_zero]
  module

/-- The four hops do not annihilate the state. -/
theorem fourHops_ne_zero {x₀ y₀ y₁ z₀ z₁ u₀ : n} (hne : [x₀, y₀, y₁, z₀, z₁, u₀].Nodup)
    {F : FermionFock.Fock n} (hF : F ≠ 0) (hx : c x₀ F = 0) (hy : cdag y₀ F = 0)
    (hy₁ : cdag y₁ F = 0) (hz : c z₀ F = 0) (hz₁ : c z₁ F = 0) (hu : cdag u₀ F = 0) :
    fourHops x₀ y₀ y₁ z₀ z₁ u₀ F ≠ 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b2, b3, b4, b5⟩, ⟨c3, c4, c5⟩, ⟨d4, d5⟩, e5⟩ := hne
  have kc {k i j : n} (h : k ≠ i) {v : FermionFock.Fock n} (hv : c k v = 0) :
      c k ((cdag i * c j) v) = 0 := by
    rw [← Module.End.mul_apply, (commute_c_hop h).eq, Module.End.mul_apply, hv, map_zero]
  have kd {k i j : n} (h : k ≠ j) {v : FermionFock.Fock n} (hv : cdag k v = 0) :
      cdag k ((cdag i * c j) v) = 0 := by
    rw [← Module.End.mul_apply, (commute_cdag_hop h).eq, Module.End.mul_apply, hv, map_zero]
  have full {i j : n} (v : FermionFock.Fock n) : cdag i ((cdag i * c j) v) = 0 := by
    rw [← Module.End.mul_apply, ← mul_assoc, cdag_mul_self, zero_mul, LinearMap.zero_apply]
  have empty {i j : n} (h : j ≠ i) (v : FermionFock.Fock n) : c j ((cdag i * c j) v) = 0 := by
    rw [← Module.End.mul_apply, (commute_c_hop h).eq, mul_assoc, c_mul_self, mul_zero,
      LinearMap.zero_apply]
  refine hop_ne_zero (hop_ne_zero (hop_ne_zero (hop_ne_zero hF hz hu)
    (kc a3 hx) (kd b5 hy)) (empty (Ne.symm a1) _) (kd (Ne.symm b3) (full _)))
    (kc (Ne.symm b4) (kc (Ne.symm a4) (kc (Ne.symm d4) hz₁)))
    (kd c3 (kd (Ne.symm b2) (kd c5 hy₁)))

end Hops

/-! ### The flux in the fourth order -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}

/-- The flux of `a, b, c` units on three links. -/
def flux₃ (e : Fin 3 → E) (a b c : ℕ) : E → ℕ :=
  Pi.single (e 0) a + Pi.single (e 1) b + Pi.single (e 2) c

/-- The recursion for the component of highest weight on three links. -/
theorem comp_flux₃ {e : Fin 3 → E} (he : Function.Injective e) (F : FermionFock.Fock (V × Fin 2))
    (p : ℕ → ℂ) {a b c k : ℕ} (hk : a + b + c = k + 1) :
    comp V (top (flux₃ e a b c)) ((hopping Λ p ^ (k + 1)) (noFluxState E F)) =
      (p a * a * p (a - 1)) • raise Λ (e 0)
        (comp V (top (flux₃ e (a - 1) b c)) ((hopping Λ p ^ k) (noFluxState E F))) +
      (p b * b * p (b - 1)) • raise Λ (e 1)
        (comp V (top (flux₃ e a (b - 1) c)) ((hopping Λ p ^ k) (noFluxState E F))) +
      (p c * c * p (c - 1)) • raise Λ (e 2)
        (comp V (top (flux₃ e a b (c - 1))) ((hopping Λ p ^ k) (noFluxState E F))) := by
  have h01 : e 0 ≠ e 1 := he.ne (by decide)
  have h02 : e 0 ≠ e 2 := he.ne (by decide)
  have h12 : e 1 ≠ e 2 := he.ne (by decide)
  have hf0 : flux₃ e a b c (e 0) = a := by simp [flux₃, h01, h02]
  have hf1 : flux₃ e a b c (e 1) = b := by simp [flux₃, h01.symm, h12]
  have hf2 : flux₃ e a b c (e 2) = c := by simp [flux₃, h02.symm, h12.symm]
  have hd0 : flux₃ e a b c - Pi.single (e 0) 1 = flux₃ e (a - 1) b c := by
    funext f
    by_cases hf : f = e 0
    · subst hf
      simp [flux₃, h01, h02]
    · simp [flux₃, hf]
  have hd1 : flux₃ e a b c - Pi.single (e 1) 1 = flux₃ e a (b - 1) c := by
    funext f
    by_cases hf : f = e 1
    · subst hf
      simp [flux₃, h01.symm, h12]
    · simp [flux₃, hf]
  have hd2 : flux₃ e a b c - Pi.single (e 2) 1 = flux₃ e a b (c - 1) := by
    funext f
    by_cases hf : f = e 2
    · subst hf
      simp [flux₃, h02.symm, h12.symm]
    · simp [flux₃, hf]
  have hsum : ∑ f, flux₃ e a b c f = k + 1 := by simp [flux₃, Finset.sum_add_distrib, hk]
  rw [pow_succ', Module.End.mul_apply, comp_top_hopping (comp_pow_eq_zero Λ F p k) p hsum,
    ← Finset.sum_subset (Finset.subset_univ {e 0, e 1, e 2}),
    Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, hf0, hf1, hf2, hd0, hd1, hd2,
    add_assoc]
  intro f _ hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
  have h : flux₃ e a b c f = 0 := by simp [flux₃, hf.1, hf.2.1, hf.2.2]
  simp [h]

/-- **The component with the flux `j = 1` on the middle of three consecutive links in the fourth
order.** The links `e₀, e₁, e₂` go through four distinct vertices, of which the first and the third
are empty and the second and the fourth doubly occupied. -/
theorem exists_comp_pow_four {e : Fin 3 → E} {v : Fin 4 → V} (hv : Function.Injective v)
    (hs : ∀ i, Λ.src (e i) = v i.castSucc) (hd : ∀ i, Λ.dst (e i) = v i.succ) {O : Set V}
    (h0 : v 0 ∉ O) (h1 : v 1 ∈ O) (h2 : v 2 ∉ O) (h3 : v 3 ∈ O)
    {F : FermionFock.Fock (V × Fin 2)} (hF0 : F ≠ 0) (hF : IsSea O F) :
    ∃ B : FermionFock.Fock (V × Fin 2), B ≠ 0 ∧ ∀ p : ℕ → ℂ,
      comp V (top (flux₃ e 1 2 1)) ((hopping Λ p ^ 4) (noFluxState E F)) =
        ((p 0 * p 1) ^ 3 * (p 1 * p 2)) • B := by
  have he : Function.Injective e := fun i j h ↦
    Fin.castSucc_injective _ (hv (by rw [← hs, ← hs, h]))
  have hr (i : Fin 3) : raise Λ (e i) = cdag (v i.castSucc, 0) * c (v i.succ, 0) +
      cdag (v i.succ, 1) * c (v i.castSucc, 1) := by rw [raise, hs, hd]
  refine ⟨(16 : ℂ) • fourHops (v 0, 0) (v 1, 0) (v 1, 1) (v 2, 0) (v 2, 1) (v 3, 0) F,
    smul_ne_zero (by norm_num) ?_, fun p ↦ ?_⟩
  · exact fourHops_ne_zero (by simp [hv.eq_iff]) hF0 ((hF _ _).2 h0) ((hF _ _).1 h1)
      ((hF _ _).1 h1) ((hF _ _).2 h2) ((hF _ _).2 h2) ((hF _ _).1 h3)
  have h := eq_smul_fourHops (x₀ := (v 0, 0)) (x₁ := (v 0, 1)) (y₀ := (v 1, 0)) (y₁ := (v 1, 1))
    (z₀ := (v 2, 0)) (z₁ := (v 2, 1)) (u₀ := (v 3, 0)) (u₁ := (v 3, 1))
    (by simp [hv.eq_iff]) ((hF _ _).2 h0) ((hF _ _).1 h1) ((hF _ _).2 h2) ((hF _ _).1 h3)
    (hr 0) (hr 1) (hr 2) (w := fun a ↦ p a * a * p (a - 1))
    (g := fun a b c ↦ comp V (top (flux₃ e a b c)) ((hopping Λ p ^ (a + b + c)) (noFluxState E F)))
    ?_ (by simp) ?_
  · refine h.trans ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring
  · have h0 : top (flux₃ e 0 0 0) = 0 := by
      funext x
      simp [top, flux₃]
    simp only [h0, pow_zero, Module.End.one_apply, add_zero, comp_noFluxState_zero]
  · intro a b c habc
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero habc
    have h1 := comp_flux₃ (Λ := Λ) he F p hk
    rw [hk, h1]
    congr 1
    · congr 1
      · rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp
        · rw [show a - 1 + b + c = k by omega]
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp
        · rw [show a + (b - 1) + c = k by omega]
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp
      · rw [show a + b + (c - 1) = k by omega]

/-- **The flux exceeds `1/2` in the fourth order**, for every hopping whose weights do not vanish at
`0, 1, 2`, on every lattice with three consecutive links between four vertices that are
alternately empty and doubly occupied. -/
theorem not_fluxLeHalf {e : Fin 3 → E} {v : Fin 4 → V} (hv : Function.Injective v)
    (hs : ∀ i, Λ.src (e i) = v i.castSucc) (hd : ∀ i, Λ.dst (e i) = v i.succ) {O : Set V}
    (h0 : v 0 ∉ O) (h1 : v 1 ∈ O) (h2 : v 2 ∉ O) (h3 : v 3 ∈ O)
    {F : FermionFock.Fock (V × Fin 2)} (hF0 : F ≠ 0) (hF : IsSea O F) {p : ℕ → ℂ}
    (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) (hp2 : p 2 ≠ 0) :
    ¬ FluxLeHalf ((hopping Λ p ^ 4) (noFluxState E F)) := by
  obtain ⟨B, hB, h⟩ := exists_comp_pow_four hv hs hd h0 h1 h2 h3 hF0 hF
  intro hle
  have h4 := h p
  have h5 : endNumber (e 1) false (top (flux₃ e 1 2 1)) = flux₃ e 1 2 1 (e 1) := by
    simp [endNumber, top]
  rw [hle _ (e 1) false (by
    rw [h5]
    simp only [flux₃, Pi.add_apply, Pi.single_eq_same]
    omega)] at h4
  exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hp0 hp1)) (mul_ne_zero hp1 hp2)) hB
    h4.symm

/-! ### The two Hamiltonians -/

variable (Λ) in
/-- The hopping of the simulation, `(1/√2) Σ (ψ† √(N_L + 1) U √(N_R + 1) ψ + h.c.)`. Source:
arXiv:1211.2241, line 300, in units of `β`. -/
def simulation : Module.End ℂ (State V E) :=
  (Boson.sq 2)⁻¹ • hopping Λ fun _ ↦ 1

theorem simulation_pow_apply (k : ℕ) (Φ : State V E) :
    (simulation Λ ^ k) Φ = (Boson.sq 2)⁻¹ ^ k • (hopping Λ (fun _ ↦ 1) ^ k) Φ := by
  rw [simulation, smul_pow, LinearMap.smul_apply]

/-- If the flux is at most `1/2` in all orders up to `m`, the simulation agrees with the hopping of
Kogut and Susskind to these orders. -/
theorem simulation_pow_eq_of_fluxLeHalf {F : FermionFock.Fock (V × Fin 2)} {m : ℕ}
    (h : ∀ p : ℕ → ℂ, ∀ k ≤ m, FluxLeHalf ((hopping Λ p ^ k) (noFluxState E F))) {k : ℕ}
    (hk : k ≤ m) :
    (simulation Λ ^ k) (noFluxState E F) = (hopping Λ invSqrt ^ k) (noFluxState E F) := by
  have h2 : Boson.sq 2 ≠ 0 := Boson.sq_ne_zero (by norm_num)
  rw [simulation_pow_apply, pow_hopping_congr (q := invSqrt) (z := Boson.sq 2)
    (by simp [invSqrt, Boson.sq]) (h _) (h _) k hk, smul_smul, ← mul_pow,
    inv_mul_cancel₀ h2, one_pow, one_smul]

/-- **The simulation agrees with the hopping of Kogut and Susskind to the third order**, on every
finite lattice without loops and parallel links. -/
theorem simulation_pow_eq [Finite V] (hloop : ∀ f, Λ.src f ≠ Λ.dst f)
    (hpar : ∀ f g, s(Λ.src f, Λ.dst f) = s(Λ.src g, Λ.dst g) → f = g) {O : Set V}
    {F : FermionFock.Fock (V × Fin 2)} (hF : IsSea O F) {k : ℕ} (hk : k ≤ 3) :
    (simulation Λ ^ k) (noFluxState E F) = (hopping Λ invSqrt ^ k) (noFluxState E F) :=
  simulation_pow_eq_of_fluxLeHalf (fun p _ hk ↦ fluxLeHalf_of_le_three hloop hpar hF p hk) hk

/-- The simulation agrees with the hopping of Kogut and Susskind to all orders if every link ends at
a vertex without other links. -/
theorem simulation_pow_eq_of_leaf [Finite V] (hΛ : ∀ f, ∃ s, otherEnds Λ (f, s) = ∅) {O : Set V}
    {F : FermionFock.Fock (V × Fin 2)} (hF : IsSea O F) (k : ℕ) :
    (simulation Λ ^ k) (noFluxState E F) = (hopping Λ invSqrt ^ k) (noFluxState E F) :=
  simulation_pow_eq_of_fluxLeHalf (fun p k _ ↦ fluxLeHalf_of_leaf hΛ hF p k) le_rfl

/-- **The simulation differs from the hopping of Kogut and Susskind in the fourth order**, on every
lattice with three consecutive links between four vertices that are alternately empty and doubly
occupied. -/
theorem simulation_pow_four_ne {e : Fin 3 → E} {v : Fin 4 → V} (hv : Function.Injective v)
    (hs : ∀ i, Λ.src (e i) = v i.castSucc) (hd : ∀ i, Λ.dst (e i) = v i.succ) {O : Set V}
    (h0 : v 0 ∉ O) (h1 : v 1 ∈ O) (h2 : v 2 ∉ O) (h3 : v 3 ∈ O)
    {F : FermionFock.Fock (V × Fin 2)} (hF0 : F ≠ 0) (hF : IsSea O F) :
    (simulation Λ ^ 4) (noFluxState E F) ≠ (hopping Λ invSqrt ^ 4) (noFluxState E F) := by
  obtain ⟨B, hB, h⟩ := exists_comp_pow_four hv hs hd h0 h1 h2 h3 hF0 hF
  intro heq
  have h4 := congrArg (comp V (top (flux₃ e 1 2 1))) heq
  rw [simulation_pow_apply, map_smul, h, h, smul_smul, ← sub_eq_zero, ← sub_smul] at h4
  have h5 := (smul_eq_zero.mp h4).resolve_right hB
  have a2 : Boson.sq 2 ≠ 0 := Boson.sq_ne_zero (by norm_num)
  have a3 : Boson.sq 3 ≠ 0 := Boson.sq_ne_zero (by norm_num)
  have b2 : Boson.sq 2 * Boson.sq 2 = 2 := by simpa using Boson.sq_mul_sq 2
  have b3 : Boson.sq 3 * Boson.sq 3 = 3 := by simpa using Boson.sq_mul_sq 3
  have b1 : Boson.sq 1 = 1 := by simp [Boson.sq]
  simp only [invSqrt, zero_add, Nat.reduceAdd, b1] at h5
  field_simp at h5
  have h6 : Boson.sq 3 = 1 := by linear_combination h5
  rw [h6] at b3
  norm_num at b3

/-- **The open chain of the source**, with at least four sites, the even sites empty and the odd
sites doubly occupied: the flux `j = 1` occurs in the fourth order, and there the simulation differs
from the hopping of Kogut and Susskind. -/
theorem chain_simulation_pow_four_ne {L : ℕ} (hL : 3 ≤ L)
    {F : FermionFock.Fock (Fin (L + 1) × Fin 2)} (hF0 : F ≠ 0)
    (hF : IsSea {n : Fin (L + 1) | Odd (n : ℕ)} F) :
    ¬ FluxLeHalf ((simulation (Schwinger.chain L) ^ 4) (noFluxState (Fin L) F)) ∧
      (simulation (Schwinger.chain L) ^ 4) (noFluxState (Fin L) F) ≠
        (hopping (Schwinger.chain L) invSqrt ^ 4) (noFluxState (Fin L) F) := by
  have hv : Function.Injective (Fin.castLE (Nat.succ_le_succ hL)) := Fin.castLE_injective _
  have hs (i : Fin 3) : (Schwinger.chain L).src (Fin.castLE hL i) =
      Fin.castLE (Nat.succ_le_succ hL) i.castSucc := rfl
  have hd (i : Fin 3) : (Schwinger.chain L).dst (Fin.castLE hL i) =
      Fin.castLE (Nat.succ_le_succ hL) i.succ := rfl
  refine ⟨fun h ↦ not_fluxLeHalf hv hs hd (by simp) odd_one (by simp) (by decide : Odd 3) hF0 hF
    (p := fun _ ↦ 1) one_ne_zero one_ne_zero one_ne_zero fun n f s hn ↦ ?_,
    simulation_pow_four_ne hv hs hd (by simp) odd_one (by simp) (by decide : Odd 3) hF0 hF⟩
  have h1 := h n f s hn
  rw [simulation_pow_apply, map_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_left
    (pow_ne_zero _ (inv_ne_zero (Boson.sq_ne_zero (by norm_num))))

end PrepotentialLattice

end LGT

end
