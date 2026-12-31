/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.HypercubicOpen
import LGTLean.Models.FluxMatter.RegisterGap
import LGTLean.States.GroundStatePEPS.Matter
import LGTLean.States.GroundStatePEPS.PolynomialPEPS

/-!
# Ground states of lattice QED with fermions in 2+1 dimensions are gauge-invariant PEPS

Consider `U(1)` gauge theory with one fermionic mode at every vertex on the open square
`{0, …, L - 1}²`,

`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†) + Σ_v m_v n_v +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

with Gauss' law `(div l)_v = n_v - s_v` and the fluxes in a finite set.

**Theorem** (`LGT.GroundStatePEPS.exists_isMatterPEPS_strongCoupling`). At strong coupling,
`10368 e max(|t|, 1/g²) < g²`, there are constants `C` and `κ` such that for every `L ≥ 2` the
ground state `Ω` among the states that obey Gauss' law is unique, with a gap that does not depend on
`L`, and is within `2/L` of a unit vector `Ψ` that obeys Gauss' law exactly and whose amplitudes, up
to explicit signs, are those of a projected entangled pair state of bond dimension at most `C L^κ`.

**The signs.** The amplitudes are those in the basis of the occupations and fluxes, with an order of
the vertices, and the hopping terms carry the usual strings of signs. The signs
`LGT.FluxMatter.fluxSign` depend on the electric fluxes only, and after multiplication by them the
Hamiltonian is local: this is the elimination of the fermions of Zohar and Cirac, arXiv:1805.05347,
in the presence of the gauge field. The energies, the plaquette terms and the hopping terms are
local spin operators in this picture, and the theorem concerns the state of this local spin system.
The signs themselves are not local, and nothing is claimed about a projected entangled pair state
without them; the fermionic networks of arXiv:1503.02312 and arXiv:1511.08426 would be the natural
class.

**The proof.** The excitations above the state without flux are variables at the vertices and links
that obey Gauss' law. With an energy for its violation they form a Hamiltonian of finite range on
the square, with a unique ground state and a gap among all states
(`LGTLean/Models/FluxMatter/RegisterGap.lean`). The theorem of TNLean on gapped ground states of
square lattices applies (`LGT.GroundStatePEPS.exists_isGridPEPS_of_isGapped`), and Gauss' law is
imposed on the network by the labels of its bonds. The step from the graph to the network is stated
for every graph placed on the square (`LGT.GroundStatePEPS.exists_isGridPEPS_excitation`).

**What is not claimed.** The constants depend on `g`, on the bounds of the masses and of the hopping
amplitudes and on the set of fluxes; they are large and not optimized. The gap at weak coupling, the
theory without a bound on the fluxes, fermions with several modes at a vertex, and the continuum
limit are not treated. A polynomial bond dimension does not make the contraction of the network
efficient.
-/

open Finset Matrix ManyBody TNLean.PEPS TNLean.PEPS.Approximation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace GroundStatePEPS

open FluxMatter FluxTail

variable {L : ℕ}

/-! ### Gauss' law with matter -/

/-- **Gauss' law with matter is a local constraint**, with the fluxes as the labels of the edges. -/
theorem isLocalConstraint_isExcitation [LinearOrder (Fin 2 → Fin L)] {R : Finset ℤ}
    [Fact ((0 : ℤ) ∈ R)] (s : (Fin 2 → Fin L) → Bool) :
    IsLocalConstraint (matterPos L) (0 : R) (Fintype.card R)
      fun l ↦ IsExcitation (hypercubicOpen L 2) s 0 (lift l) := by
  refine isLocalConstraint_of_divergence (val := fun b : R ↦ (b : ℤ)) rfl (a := Fin.succ)
    (ι := Sum.inr) (fun _ ↦ rfl) (fun i v μ h ↦ ?_)
    (fun v y a ↦ ((y 0 : ℤ) = 0 ∨ (y 0 : ℤ) = 1) ∧
      (if s v then -(y 0 : ℤ) else (y 0 : ℤ)) = a + 0) fun x ↦ isExcitation_iff_forall
  cases i with
  | inl v' => exact absurd (Prod.ext_iff.1 h).2.symm (Fin.succ_ne_zero _)
  | inr e => exact ⟨e, Prod.ext (Prod.ext_iff.1 h).1 (Fin.succ_injective _ (Prod.ext_iff.1 h).2)⟩

/-! ### The range of the terms -/

/-- The vertex `v` is at most `r` steps from `u`. -/
private def Near (u : SquareLatticeVertex L L) (r : ℕ) (v : Fin 2 → Fin L) : Prop :=
  ∃ p : (squareLatticeGraph L L).Walk (vertexEquiv L v) u, p.length ≤ r

private theorem near_self (v : Fin 2 → Fin L) : Near (vertexEquiv L v) 0 v :=
  ⟨SimpleGraph.Walk.nil, le_rfl⟩

private theorem Near.mono {u : SquareLatticeVertex L L} {r r' : ℕ} {v : Fin 2 → Fin L}
    (h : Near u r v) (hr : r ≤ r') : Near u r' v :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.trans hr⟩

private theorem Near.dst {u : SquareLatticeVertex L L} {r : ℕ} {e : HypercubicOpenLink L 2}
    (h : Near u r ((hypercubicOpen L 2).src e)) : Near u (r + 1) ((hypercubicOpen L 2).dst e) :=
  let ⟨p, hp⟩ := h
  ⟨SimpleGraph.Walk.cons (linkEdge e).2.2.symm p, Nat.succ_le_succ hp⟩

private theorem Near.src {u : SquareLatticeVertex L L} {r : ℕ} {e : HypercubicOpenLink L 2}
    (h : Near u r ((hypercubicOpen L 2).dst e)) : Near u (r + 1) ((hypercubicOpen L 2).src e) :=
  let ⟨p, hp⟩ := h
  ⟨SimpleGraph.Walk.cons (linkEdge e).2.2 p, Nat.succ_le_succ hp⟩

/-- A link with an end near `u`. -/
private theorem Near.of_touch {u : SquareLatticeVertex L L} {r : ℕ} {e f : HypercubicOpenLink L 2}
    (h : Near u r ((hypercubicOpen L 2).src e)) (h' : Near u r ((hypercubicOpen L 2).dst e))
    (hf : (hypercubicOpen L 2).Touches e f) : Near u (r + 1) ((hypercubicOpen L 2).src f) := by
  rcases hf with hf | hf | hf | hf
  · exact (hf ▸ h).mono (Nat.le_succ r)
  · exact (hf ▸ h : Near u r ((hypercubicOpen L 2).dst f)).src
  · exact (hf ▸ h').mono (Nat.le_succ r)
  · exact (hf ▸ h' : Near u r ((hypercubicOpen L 2).dst f)).src

private theorem hasGridRange_of_near {T : Finset ((Fin 2 → Fin L) ⊕ HypercubicOpenLink L 2)}
    (hT : T.Nonempty) {u : SquareLatticeVertex L L} (h : ∀ v, .inl v ∈ T → Near u 3 v)
    (h' : ∀ e, .inr e ∈ T → Near u 3 ((hypercubicOpen L 2).src e)) :
    HasGridRange (matterPos L) 6 T :=
  hasGridRange_of_walk (r := 3) hT fun i hi ↦ by
    cases i with
    | inl v => exact h v hi
    | inr e => exact h' e hi

/-- The ends of a link of a plaquette are at most two steps from the corner of the plaquette. -/
private theorem near_of_mem_squareLinks {p : HypercubicOpenSquare L 2} {e : HypercubicOpenLink L 2}
    (he : e ∈ squareLinks p) : Near (vertexEquiv L p.1.1.1) 2 ((hypercubicOpen L 2).src e) ∧
      Near (vertexEquiv L p.1.1.1) 2 ((hypercubicOpen L 2).dst e) := by
  have h1 : e ∈ ({p.1.link₁, p.1.link₂, p.1.link₃, p.1.link₄} : Finset _) := by
    rw [← links_hypercubicOpenPlaquette]
    exact by_contra fun h ↦ (mem_filter.1 he).2 (Lattice.Path.flow_eq_zero_of_notMem_links _ h)
  have h0 := near_self p.1.1.1
  have key {e : HypercubicOpenLink L 2} {r : ℕ} (hr : r ≤ 1)
      (h : Near (vertexEquiv L p.1.1.1) r ((hypercubicOpen L 2).src e)) :
      Near (vertexEquiv L p.1.1.1) 2 ((hypercubicOpen L 2).src e) ∧
        Near (vertexEquiv L p.1.1.1) 2 ((hypercubicOpen L 2).dst e) :=
    ⟨h.mono (by omega), h.dst.mono (by omega)⟩
  simp only [mem_insert, mem_singleton] at h1
  rcases h1 with rfl | rfl | rfl | rfl
  · exact key zero_le_one h0
  · exact key le_rfl (Near.dst (e := p.1.link₁) h0)
  · exact key le_rfl (Near.dst (e := p.1.link₄) h0)
  · exact key zero_le_one h0

theorem hasGridRange_excitationSupport [LinearOrder (Fin 2 → Fin L)]
    (k : HypercubicOpenSquare L 2 ⊕ HypercubicOpenLink L 2) :
    HasGridRange (matterPos L) 6 (excitationSupport (hypercubicOpen L 2) hypercubicOpenSquare
      (touching (hypercubicOpen L 2) hypercubicOpenSquare) k) := by
  cases k with
  | inl p =>
    obtain ⟨e₀, he₀⟩ := (isAround_squareLinks p).1
    refine hasGridRange_of_near ⟨.inr e₀, inr_mem_excitationSupport_touching.2 ⟨e₀,
      (mem_filter.1 he₀).2, Lattice.touches_self _ e₀⟩⟩ (u := vertexEquiv L p.1.1.1)
      (fun v hv ↦ ?_) fun f hf ↦ ?_
    · obtain ⟨e, he, -⟩ := inl_mem_excitationSupport_touching.1 hv
      cases he
    · obtain ⟨e, he, h1⟩ := inr_mem_excitationSupport_touching.1 hf
      have h2 := near_of_mem_squareLinks (p := p) (mem_filter.2 ⟨mem_univ e, he⟩)
      exact h2.1.of_touch h2.2 h1
  | inr e =>
    have h0 := near_self ((hypercubicOpen L 2).src e)
    refine hasGridRange_of_near ⟨.inl ((hypercubicOpen L 2).src e),
      inl_mem_excitationSupport_touching.2 ⟨e, rfl, Or.inl rfl⟩⟩
      (u := vertexEquiv L ((hypercubicOpen L 2).src e)) (fun v hv ↦ ?_) fun f hf ↦ ?_
    · obtain ⟨e', he, h1⟩ := inl_mem_excitationSupport_touching.1 hv
      cases he
      rcases h1 with rfl | rfl
      · exact h0.mono (by omega)
      · exact h0.dst.mono (by omega)
    · obtain ⟨e', he, h1⟩ := inr_mem_excitationSupport_touching.1 hf
      obtain rfl : e' = e := by_contra fun h ↦ he (Pi.single_eq_of_ne h _)
      exact ((h0.mono zero_le_one).of_touch h0.dst h1).mono (by omega)

theorem hasGridRange_starSupport [LinearOrder (Fin 2 → Fin L)] (v : Fin 2 → Fin L) :
    HasGridRange (matterPos L) 6 (starSupport (hypercubicOpen L 2) v) := by
  have h0 := near_self v
  refine hasGridRange_of_near ⟨.inl v, inl_mem_starSupport.2 rfl⟩
    (u := vertexEquiv L v) (fun v' hv ↦ ?_) fun e he ↦ ?_
  · rw [inl_mem_starSupport.1 hv]
    exact h0.mono (by omega)
  · rcases inr_mem_starSupport.1 he with h | h
    · rw [h]
      exact h0.mono (by omega)
    · exact (h ▸ h0 : Near _ 0 ((hypercubicOpen L 2).dst e)).src.mono (by omega)

/-! ### Fermions on a graph placed on the square -/

/-- **The ground state of a gauge theory with fermions on a graph placed on the square is a
gauge-invariant projected entangled pair state**, at strong coupling and in the variables of the
excitations. -/
theorem exists_isGridPEPS_excitation {R : Finset ℤ} [Fact ((0 : ℤ) ∈ R)] (h1R : (1 : ℤ) ∈ R)
    {g v : ℝ} (hg : g ≠ 0) (hgv : (g ^ 2)⁻¹ ≤ v) (μ : ℝ) {k₀ n k Rg M : ℕ} (hk₀ : 0 < k₀)
    (hsmall : 12 * (k₀ + 2) * Real.exp 1 * n * v < g ^ 2) (hk0 : 0 < k) (hRg : 1 ≤ Rg)
    (hM : 0 < M) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ, 2 ≤ L → ∀ {V E P : Type} [Fintype V] [LinearOrder V]
      [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x}
      {s : V → Bool} {m : V → ℝ} {t : E → ℂ} {r : E → ℕ}
      (pos : V ⊕ E ↪ SquareLatticeVertex L L × Fin k), (∀ e, Λ.src e ≠ Λ.dst e) →
      Function.Injective r → (∀ e, ‖t e‖ ≤ v) →
      (∀ x, |m x| ≤ μ) → (∀ x, 0 ≤ excitationMass s m x) →
      (∀ k, (excitationSupport Λ plaq (touching Λ plaq) k).card ≤ k₀) →
      (∀ i, (univ.filter fun k ↦ i ∈ excitationSupport Λ plaq (touching Λ plaq) k).card ≤ n) →
      (∀ i, HasGridRange pos Rg {i}) →
      (∀ k, HasGridRange pos Rg (excitationSupport Λ plaq (touching Λ plaq) k)) →
      (∀ x, HasGridRange pos Rg (starSupport Λ x)) →
      IsLocalConstraint pos (0 : R) M (fun l ↦ IsExcitation Λ s 0 (lift l)) →
      ∃ (E₀ : ℝ) (Ω Ψ : EuclideanSpace ℂ ((V → Bool) × (E → R)))
        (Φ : EuclideanSpace ℂ (V ⊕ E → R)),
        IsSectorGroundState (truncatedHamiltonian Λ plaq g m t R) (truncatedSector Λ s R) Ω E₀
          (g ^ 2 / 2 - 6 * Real.exp 1 * n * v) ∧
        ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧ (∀ c, Ψ c ≠ 0 → c ∈ truncatedSector Λ s R) ∧
        IsGridPEPS pos (0 : R) (C * (L : ℝ) ^ κ) Φ ∧ ∀ c, fluxSign Λ r (lift c.2) * Ψ c =
          Φ (Sum.elim (fun x ↦ if c.1 x = s x then 0 else ⟨1, h1R⟩) c.2) := by
  have hv0 : 0 ≤ v := (by positivity : 0 ≤ (g ^ 2)⁻¹).trans hgv
  have hx : 0 ≤ Real.exp 1 * n * v := by positivity
  have : Nontrivial R := ⟨0, ⟨1, h1R⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  -- a bound of the terms
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ b ∈ R, g ^ 2 / 2 * (b : ℝ) ^ 2 ≤ A :=
    ⟨∑ b ∈ R, g ^ 2 / 2 * (b : ℝ) ^ 2, sum_nonneg fun _ _ ↦ by positivity, fun b hb ↦
      single_le_sum (f := fun b : ℤ ↦ g ^ 2 / 2 * (b : ℝ) ^ 2) (fun _ _ ↦ by positivity) hb⟩
  have hΔ : 0 < g ^ 2 / 2 - 6 * Real.exp 1 * n * v := by
    have h1 : (0 : ℝ) ≤ k₀ * (Real.exp 1 * n * v) := by positivity
    have h2 : 12 * (k₀ + 2) * Real.exp 1 * n * v =
      12 * (k₀ * (Real.exp 1 * n * v)) + 24 * (Real.exp 1 * n * v) := by ring
    linarith
  obtain ⟨C, κ, hC, hκ, h⟩ := exists_isGridPEPS_of_isGapped.{0, 0} (0 : R) hk0 hRg hM (n + 3)
    (J := |μ| + A + 2 * v + g ^ 2 / 2) (by positivity) hΔ
  refine ⟨C, κ, hC, hκ, fun L hL V E P _ _ inst _ _ _ Λ plaq s m t r pos hΛ hr ht hμ hs hk hn h1
    h2 h3 hQ ↦ ?_⟩
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  -- the system of local shifts
  have hsign : IsFluxSign Λ plaq (occNum s) (fun c ↦ fluxSign Λ r c.2)
      (localSign Λ plaq (occNum s) r) (touching Λ plaq) := by
    have h1 := isFluxSign (plaq := plaq) hΛ (occNum s) 0 hr
    have h2 (occ : V → Bool) : chargeSign 0 occ = 1 := by simp [chargeSign]
    simpa only [add_zero, h2, mul_one] using h1
  have hsys := isLocalShiftSystem (g := g) (m := m) (t := t) hΛ hsign (fun _ ↦ hgv) ht
  obtain ⟨E₀, Ω, hΩ, -, hΩs, hgap, hspan⟩ := exists_isGapped_excitationInteraction (R := R) hg
    hΛ hsys hs hv0 hk₀ hk hn hsmall (κ := g ^ 2 / 2) (by linarith)
  obtain ⟨Ψ, hΨ, hΨΩ, hΨs, hP⟩ := h L hL _ pos _ _ (excitationInteraction hsys R (g ^ 2 / 2))
    (by rintro ((i | k) | x); exacts [h1 i, h2 k, h3 x])
    (card_filter_mem_excitationInteraction_le hn) (isHermitian_excitationInteraction hsys R _)
    (norm_excitationInteraction_le hsys hv0 (abs_nonneg μ) (fun x ↦ (hμ x).trans (le_abs_self μ))
      hA0 hA (by positivity)) E₀ Ω hΩ hgap hspan _ hQ hΩs
  have he' (c) (_ : boxEmbedding V E R c ∈ vacuumSector Λ s) (i) :
      excitation s (boxEmbedding V E R c) i ∈ R := excitation_mem Fact.out h1R s c i
  refine ⟨_, _, IsLocalShiftSystem.fromRegister (vacuumSector Λ s) (excitation s)
    (fun c ↦ fluxSign Λ r c.2) (boxEmbedding V E R) Ψ, Ψ,
    isSectorGroundState_of_excitationInteraction h1R hsys hΔ hΩ hΩs hgap hspan,
    (hsys.norm_fromRegister (fun _ ↦ mem_range_boxEmbedding) he' hΨs).trans hΨ, ?_,
    fun c hc ↦ by_contra fun h1 ↦ hc (IsLocalShiftSystem.fromRegister_of_notMem h1 Ψ), hP,
    mul_fromRegister_boxEmbedding h1R hsys hΨs⟩
  rw [← IsLocalShiftSystem.fromRegister_sub, hsys.norm_fromRegister
    (fun _ ↦ mem_range_boxEmbedding) he' fun l hl ↦ ?_]
  · exact hΨΩ
  · by_contra h1
    refine hl ?_
    change Ψ l - Ω l = 0
    rw [by_contra fun h2 ↦ h1 (hΨs l h2), by_contra fun h2 ↦ h1 (hΩs l h2), sub_zero]

/-! ### The theorem -/

/-- **The ground state of `U(1)` gauge theory with fermions in 2+1 dimensions at strong coupling is
a gauge-invariant projected entangled pair state of polynomial bond dimension.** Let the fluxes have
the values `R`, a finite set that contains zero and one, let `|t_e| ≤ v`, `1/g² ≤ v` and
`10368 e v < g²`, `e` Euler's number, and let the masses be bounded by `μ`. There are constants `C`
and `κ` such that the following holds for the square `{0, …, L - 1}²` for every `L ≥ 2`, for all
such masses and hopping amplitudes, and for all static charges `s` with the least mass energy. The
truncated Hamiltonian has a unique ground state `Ω` among the states that obey Gauss' law, with a
gap of at least `g²/2 - 144 e v`; and there is a unit vector `Ψ` with `‖Ψ - Ω‖ ≤ 2 / L` that obeys
Gauss' law and whose amplitudes, multiplied by the signs `LGT.FluxMatter.fluxSign`, are those of a
projected entangled pair state of bond dimension at most `C L^κ`. -/
theorem exists_isMatterPEPS_strongCoupling {R : Finset ℤ} [Fact ((0 : ℤ) ∈ R)] (h1R : (1 : ℤ) ∈ R)
    {g v μ : ℝ} (hg : g ≠ 0) (hgv : (g ^ 2)⁻¹ ≤ v) (hsmall : 10368 * Real.exp 1 * v < g ^ 2) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ, 2 ≤ L → ∀ [LinearOrder (Fin 2 → Fin L)]
      {s : (Fin 2 → Fin L) → Bool} {m : (Fin 2 → Fin L) → ℝ} {t : HypercubicOpenLink L 2 → ℂ}
      {r : HypercubicOpenLink L 2 → ℕ}, (∀ x, |m x| ≤ μ) → (∀ x, 0 ≤ excitationMass s m x) →
      (∀ e, ‖t e‖ ≤ v) → Function.Injective r →
      ∃ (E₀ : ℝ) (Ω Ψ : EuclideanSpace ℂ
          (((Fin 2 → Fin L) → Bool) × (HypercubicOpenLink L 2 → R))),
        IsSectorGroundState (truncatedHamiltonian (hypercubicOpen L 2) hypercubicOpenSquare g m t R)
          (truncatedSector (hypercubicOpen L 2) s R) Ω E₀ (g ^ 2 / 2 - 144 * Real.exp 1 * v) ∧
        ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧
        (∀ c, Ψ c ≠ 0 → c ∈ truncatedSector (hypercubicOpen L 2) s R) ∧
        IsMatterPEPS (0 : R) (C * (L : ℝ) ^ κ)
          fun c ↦ fluxSign (hypercubicOpen L 2) r (lift c.2) * Ψ c := by
  obtain ⟨C, κ, hC, hκ, h⟩ := exists_isGridPEPS_excitation h1R hg hgv μ (k₀ := 34) (n := 24)
    (k := 3) (Rg := 6) (M := Fintype.card R) (by norm_num)
    (lt_of_eq_of_lt (by push_cast; ring) hsmall) (by norm_num) (by norm_num) Fintype.card_pos
  refine ⟨C, κ, hC, hκ, fun L hL _ s m t r hμ hs ht hr ↦ ?_⟩
  have hz (x : Fin 2 → Fin L) := card_star_hypercubicOpen_le (inst := LinearOrder.toDecidableEq) x
  have hk (k) := (card_excitationSupport_touching_le (plaq := hypercubicOpenSquare) hz
    (by norm_num) card_filter_flow_square_le k).trans (by norm_num : _ ≤ 34)
  have hn (i : (Fin 2 → Fin L) ⊕ HypercubicOpenLink L 2) :
      (univ.filter fun k ↦ i ∈ excitationSupport (hypercubicOpen L 2) hypercubicOpenSquare
        (touching (hypercubicOpen L 2) hypercubicOpenSquare) k).card ≤ 24 := by
    refine (le_of_eq ?_).trans ((card_filter_mem_excitationSupport_le hz
      card_filter_flow_hypercubicOpenSquare_le i).trans (by norm_num))
    congr!
  have h0 (i) : HasGridRange (matterPos L) 6 {i} :=
    hasGridRange_of_walk (r := 3) (singleton_nonempty i) (v := (matterPos L i).1) fun i' hi ↦ by
      rw [mem_singleton.1 hi]
      exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
  obtain ⟨E₀, Ω, Ψ, Φ, h1, h2, h3, h4, h5, h6⟩ := h L hL (matterPos L) hypercubicOpen_src_ne_dst
    hr ht hμ hs
    hk
    hn h0 hasGridRange_excitationSupport hasGridRange_starSupport (isLocalConstraint_isExcitation s)
  have h7 : g ^ 2 / 2 - 6 * Real.exp 1 * ((24 : ℕ) : ℝ) * v =
      g ^ 2 / 2 - 144 * Real.exp 1 * v := by
    push_cast
    ring
  rw [h7] at h1
  have h8 : (fun c ↦ fluxSign (hypercubicOpen L 2) r (lift c.2) * Ψ c) =
      fun c ↦ Φ (Sum.elim (fun x ↦ if c.1 x = s x then 0 else ⟨1, h1R⟩) c.2) := funext h6
  refine ⟨E₀, Ω, Ψ, h1, h2, h3, h4, ?_⟩
  rw [h8]
  exact h5.isMatterPEPS fun x b ↦ if b = s x then 0 else ⟨1, h1R⟩

end GroundStatePEPS

end LGT
