/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.ZNLimit
import LGTLean.Gauge.ChargeDistance
import LGTLean.Gauge.DivergenceFree
import LGTLean.Reduction.ProductVacuum.Gap

/-!
# Mass gap and linear confinement of a truncated abelian theory at strong coupling

On the flux basis the Hamiltonian of a pure abelian gauge theory is a diagonal electric energy
`Σ_e f(l_e)` plus shifts of the fluxes by the flows of closed paths, `Σ_p b_p |l + w_p⟩⟨l|`. When
the fluxes of the links are restricted to a finite set `K` containing `0`, this is a system of
finitely many sites, the links, each with the states `K` and the vacuum `0`. Its strong-coupling
regime is a weak perturbation of the product vacuum of no flux
(`LGTLean/Reduction/ProductVacuum/Gap.lean`). The divergence of the flux is a charge preserved by
the shifts. So there is a unique ground state, dressed by the magnetic term and divergence free, and
every other energy with an eigenvector of divergence `q` exceeds the ground state energy by at
least `δ` for each link that a flux of divergence `q` must excite.

For two static charges `±a` at `x ≠ y` this number of links is the distance from `x` to `y`
(`LGT.Lattice.le_card_support_of_divergence_eq`): the energy grows at least linearly with the
distance, with a string tension at least `δ`. All constants are independent of the size of the
lattice and of the set `K`.

This file states the result for an arbitrary shift Hamiltonian, also with matrix elements that
depend on the fluxes; the `ℤ_N` theory and compact QED with a flux cutoff are
`LGTLean/Models/PureFlux/StrongCouplingConfinement.lean`, theories with link operators of norm at most one
`LGTLean/Examples/StrongCouplingWeighted.lean`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1157, treat the electric
Hamiltonian, that is the order zero in the magnetic term. The statements here are at nonzero
magnetic coupling and are not statements of the source. They concern a fixed lattice spacing.

## Main definitions

* `LGT.StrongCoupling.IsConfiningVacuum` — a divergence-free ground state with an energy cost `δ`
  for every link that the Gauss law forces to carry flux.

## Main results

* `LGT.StrongCoupling.exists_isConfiningVacuum_of_weights` — an abelian theory at strong coupling
  has one, for link operators whose matrix elements depend on the fluxes and are bounded.
* `LGT.StrongCoupling.exists_isConfiningVacuum` — the case of link operators that are shifts.
* `LGT.StrongCoupling.exists_isConfiningVacuum_plaquettes` — the same for a magnetic term with both
  orientations of every plaquette.
* `LGT.StrongCoupling.IsConfiningVacuum.mass_gap` — the gap of the sector without charges is `δ`
  times the least number of links of a nonzero closed flux.
* `LGT.StrongCoupling.IsConfiningVacuum.linear_confinement` — the energy of two opposite static
  charges grows at least linearly with their distance.
-/

open ManyBody LGT.Compression LGT.AbelianFlux
open scoped Matrix

noncomputable section

namespace LGT

namespace StrongCoupling

variable {V E F : Type*} [DecidableEq V] [Fintype E] [AddCommGroup F] [DecidableEq F]
  (Λ : Lattice V E)

/-- **A confining vacuum** of an operator `T` on the span of a finite set `s` of flux
configurations containing `0`: a divergence-free eigenstate `Ω` of energy `E₀` with component one on
the state without flux, unique up to a scalar, such that every other energy exceeds `E₀` by at
least `δ`, and by at least `δ n` if it has an eigenstate of divergence `q` and every nonzero flux of
`s` with divergence `q` is carried by at least `n` links. -/
structure IsConfiningVacuum (s : Finset (E → F)) (h0 : 0 ∈ s)
    (T : Module.End ℂ (EuclideanSpace ℂ s)) (δ E₀ : ℝ) (Ω : EuclideanSpace ℂ s) : Prop where
  /-- `Ω` is an eigenstate of energy `E₀`. -/
  apply_eq : T Ω = (E₀ : ℂ) • Ω
  /-- The component of `Ω` on the state without flux is one. -/
  apply_zero : Ω ⟨0, h0⟩ = 1
  /-- `Ω` satisfies the Gauss law without charges. -/
  isDivergenceFree : ∀ l : s, Ω l ≠ 0 → Λ.IsDivergenceFree l.val
  /-- The ground state is unique. -/
  eq_smul : ∀ φ, T φ = (E₀ : ℂ) • φ → φ = φ ⟨0, h0⟩ • Ω
  /-- Every other energy exceeds `E₀` by at least `δ`. -/
  gap : ∀ (lam : ℂ) (φ : EuclideanSpace ℂ s), φ ≠ 0 → T φ = lam • φ → lam ≠ E₀ →
    E₀ + δ ≤ lam.re
  /-- Every other energy of a sector exceeds `E₀` by at least `δ` for every link that carries flux
  by the Gauss law of the sector. -/
  charge_gap : ∀ (q : V → F) (n : ℕ), (∀ l ∈ s, Λ.divergence l = q → l ≠ 0 →
      n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) →
    ∀ (lam : ℂ) (φ : EuclideanSpace ℂ s), φ ≠ 0 → T φ = lam • φ →
      (∀ l : s, φ l ≠ 0 → Λ.divergence l.val = q) → lam ≠ E₀ → E₀ + δ * n ≤ lam.re

namespace IsConfiningVacuum

variable {Λ} {s : Finset (E → F)} {h0 : 0 ∈ s} {T : Module.End ℂ (EuclideanSpace ℂ s)}
  {δ E₀ : ℝ} {Ω : EuclideanSpace ℂ s}

/-- **Mass gap of the sector without charges**: if every nonzero divergence-free flux of `s` is
carried by at least `n` links, every other energy with a divergence-free eigenstate exceeds the
ground state energy by at least `δ n`. -/
theorem mass_gap (h : IsConfiningVacuum Λ s h0 T δ E₀ Ω) {n : ℕ}
    (hn : ∀ l ∈ s, Λ.IsDivergenceFree l → l ≠ 0 →
      n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) {lam : ℂ} {φ : EuclideanSpace ℂ s}
    (hφ : φ ≠ 0) (hlam : T φ = lam • φ) (hq : ∀ l : s, φ l ≠ 0 → Λ.IsDivergenceFree l.val)
    (hne : lam ≠ E₀) : E₀ + δ * n ≤ lam.re :=
  h.charge_gap 0 n (fun l hl hl0 ↦ hn l hl (congrFun hl0)) lam φ hφ hlam
    (fun l hl ↦ funext (hq l hl)) hne

/-- A constant added to the operator shifts the ground state energy. -/
theorem of_add_smul_one {T : Module.End ℂ ((E → F) →₀ ℂ)} {c : ℝ}
    (h : IsConfiningVacuum Λ s h0 (compress s (T + (c : ℂ) • 1)) δ E₀ Ω) :
    IsConfiningVacuum Λ s h0 (compress s T) δ (E₀ - c) Ω := by
  classical
  have hT : ∀ (φ : EuclideanSpace ℂ s) (lam : ℂ), compress s T φ = lam • φ ↔
      compress s (T + (c : ℂ) • 1) φ = (lam + c) • φ := by
    intro φ lam
    have h1 : compress s (T + (c : ℂ) • 1) φ = compress s T φ + (c : ℂ) • φ := by
      ext l
      simp only [compress_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb
        simp [Subtype.coe_injective.ne (Ne.symm hb)]
      · simp
    rw [h1, add_smul, add_left_inj]
  have hE : ((E₀ - c : ℝ) : ℂ) + c = E₀ := by push_cast; ring
  refine ⟨(hT _ _).mpr (by rw [hE, h.apply_eq]), h.apply_zero, h.isDivergenceFree,
    fun φ hφ ↦ h.eq_smul φ (by rw [← hE]; exact (hT _ _).mp hφ), fun lam φ hφ hlam hne ↦ ?_,
    fun q n hn lam φ hφ hlam hq hne ↦ ?_⟩
  · have := h.gap (lam + c) φ hφ ((hT _ _).mp hlam) fun h' ↦ hne (by push_cast; rw [← h']; ring)
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  · have := h.charge_gap q n hn (lam + c) φ hφ ((hT _ _).mp hlam) hq
      fun h' ↦ hne (by push_cast; rw [← h']; ring)
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith

/-- **Linear confinement**: every energy with an eigenstate of static charges `a ≠ 0` at `x` and
`-a` at `y ≠ x` exceeds the ground state energy without charges by at least `δ n`, when every path
from `x` to `y` has at least `n` links. So the static potential grows at least linearly with the
distance, with string tension at least `δ`. Compare arXiv:1503.02312v2, lines 1133–1157, for the
order zero in the magnetic term. -/
theorem linear_confinement [Finite V] (h : IsConfiningVacuum Λ s h0 T δ E₀ Ω) {x y : V}
    (hxy : x ≠ y) {a : F} (ha : a ≠ 0) {n : ℕ} (hn : ∀ p : Λ.Path x y, n ≤ p.length) {lam : ℂ}
    {φ : EuclideanSpace ℂ s} (hφ : φ ≠ 0) (hlam : T φ = lam • φ)
    (hq : ∀ l : s, φ l ≠ 0 → Λ.divergence l.val = Lattice.pairCharge x y a) :
    E₀ + δ * n ≤ lam.re := by
  refine h.charge_gap _ n
    (fun l _ hl _ ↦ Lattice.le_card_support_of_divergence_eq ha hl hn) lam φ hφ hlam hq ?_
  rintro rfl
  have h1 := h.eq_smul φ hlam
  obtain ⟨l, hl⟩ : ∃ l, φ l ≠ 0 := by
    by_contra! h2
    exact hφ (PiLp.ext h2)
  have h2 : Ω l ≠ 0 := fun h3 ↦ hl (by rw [h1, PiLp.smul_apply, h3, smul_zero])
  exact Lattice.pairCharge_ne_zero hxy ha
    ((hq l hl).symm.trans (funext (h.isDivergenceFree l h2)))

end IsConfiningVacuum

/-- **An abelian theory with weighted link operators at strong coupling has a confining vacuum.**
Let `K e` be a finite set of fluxes of the link `e` containing `0`, `s` the configurations with
fluxes in the sets `K e`, and let `T` be the sum of the electric energy `Σ_e f_e(l_e)`, with
`f_e(0) = 0` and `f_e ≥ Δ > 0` on the other fluxes of `K e`, and of terms `W_p |l⟩ = a_p(l) |l +
w_p⟩`. The fluxes `w_p` are divergence free and vanish outside a set `S_p` of at most `k` links,
`a_p(l)` depends on the fluxes of the links of `S_p` only, and at most `d` of these sets contain
any link. If `|a_p| ≤ v` and `2 e v d (k + 1) ≤ Δ`, the compression of `T` to `s` has a confining
vacuum with `δ = Δ - 2 e v d`. The constants do not depend on the lattice, on the sets `K e` or on
the weights. -/
theorem exists_isConfiningVacuum_of_weights [DecidableEq E] {K : E → Finset F}
    {s : Finset (E → F)} (hs : ∀ l, l ∈ s ↔ ∀ e, l e ∈ K e) (h0 : 0 ∈ s) {ι : Type*} [Fintype ι]
    {S : ι → Finset E} {w : ι → E → F} {a : ι → (E → F) → ℂ}
    {W : ι → Module.End ℂ ((E → F) →₀ ℂ)} {f : E → F → ℝ} {T : Module.End ℂ ((E → F) →₀ ℂ)}
    (hT : T = diagEnd (fun l ↦ ((∑ e, f e (l e) : ℝ) : ℂ)) + ∑ p, W p)
    (hW : ∀ p l, W p (Finsupp.single l 1) = Finsupp.single (l + w p) (a p l))
    (hherm : IsHermitianKernel T) {Δ v : ℝ} {k d : ℕ} (hf0 : ∀ e, f e 0 = 0)
    (hf : ∀ e, ∀ x ∈ K e, x ≠ 0 → Δ ≤ f e x) (hΔ : 0 < Δ) (hw : ∀ p, Λ.IsDivergenceFree (w p))
    (hS : ∀ p, ∀ e ∉ S p, w p e = 0)
    (haS : ∀ p l l', (∀ e ∈ S p, l e = l' e) → a p l = a p l')
    (hSk : ∀ p, (S p).card ≤ k) (hk : 1 ≤ k)
    (hSd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d) (hv : 0 ≤ v)
    (ha : ∀ p l, ‖a p l‖ ≤ v) (hweak : 2 * Real.exp 1 * v * d * (k + 1) ≤ Δ) :
    ∃ E₀ Ω, IsConfiningVacuum Λ s h0 (compress s T) (Δ - 2 * Real.exp 1 * v * d) E₀ Ω := by
  classical
  have h0K : ∀ e : E, (0 : F) ∈ K e := fun e ↦ (hs 0).mp h0 e
  let X : E → Type _ := fun e ↦ K e
  let o : Config X := fun e ↦ ⟨0, h0K e⟩
  -- Configurations of the links with fluxes in `K e` are the elements of `s`.
  let u : Config X ≃ s :=
    { toFun x := ⟨fun e ↦ x e, (hs _).mpr fun e ↦ (x e).property⟩
      invFun l e := ⟨l.val e, (hs _).mp l.property e⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hu : ∀ x e, (u x : E → F) e = x e := fun _ _ ↦ rfl
  have hu0 : u o = ⟨0, h0⟩ := rfl
  have hexc : ∀ x : Config X, ProductVacuum.excited o x =
      Finset.univ.filter fun e ↦ (u x : E → F) e ≠ 0 := fun x ↦ by
    ext e
    rw [ProductVacuum.mem_excited, Finset.mem_filter, and_iff_right (Finset.mem_univ e)]
    exact not_congr Subtype.ext_iff
  let Φ : Interaction X S :=
    { term p := Matrix.of fun x y ↦ if (u y : E → F) + w p = u x then a p (u y) else 0
      mem p := by
        refine mem_supportedOperators_iff.mpr ⟨fun x y ⟨e, he, hne⟩ ↦ ?_,
          fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
        · refine ite_eq_right fun h ↦ hne (Subtype.ext ?_)
          have := congrFun h e
          rw [Pi.add_apply, hS p e he, add_zero] at this
          exact this.symm
        · refine if_congr ?_ (haS p _ _ fun e he ↦ congrArg Subtype.val (h2 e he)) rfl
          rw [funext_iff, funext_iff]
          refine forall_congr' fun e ↦ ?_
          simp only [Pi.add_apply, hu]
          by_cases he : e ∈ S p
          · rw [h1 e he, h2 e he]
          · simp [hS p e he, h3 e he, h4 e he] }
  have hweakP : ProductVacuum.IsWeakPerturbation o (fun e x ↦ f e x) Φ Δ v k d :=
    { energy_vacuum e := hf0 e
      le_energy e x ha := hf e x x.property fun h ↦ ha (Subtype.ext h)
      gap_pos := hΔ
      card_support_le := hSk
      one_le := hk
      card_terms_le := hSd
      nonneg := hv
      column_sum_le p y := by
        by_cases h : ∃ x, (u y : E → F) + w p = u x
        · obtain ⟨x, hx⟩ := h
          rw [Finset.sum_eq_single x]
          · simpa [Φ, hx] using ha p (u y)
          · intro x' _ hne
            simp only [Φ, Matrix.of_apply, norm_eq_zero]
            exact ite_eq_right fun h' ↦ hne (u.injective (Subtype.ext (h'.symm.trans hx)))
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · push Not at h
          refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans_le hv
          simp [Φ, h x]
      weak := hweak }
  let q : Config X → V → F := fun x ↦ Λ.divergence (u x : E → F)
  have hq : ∀ x y, ProductVacuum.Apart o x y → q (ProductVacuum.join o x y) = q x + q y := by
    intro x y hxy
    have h1 : (u (ProductVacuum.join o x y) : E → F) = (u x : E → F) + u y := by
      funext e
      rw [Pi.add_apply, hu, hu, hu, ProductVacuum.join]
      rcases hxy e with h | h
      · rw [ite_eq_left h, h, zero_add]
      · split_ifs with h'
        · rw [h', zero_add]
        · rw [h, add_zero]
    funext z
    simp only [q, h1, Lattice.divergence_add, Pi.add_apply]
  have hΦq : ∀ p x y, Φ.term p x y ≠ 0 → q x = q y := by
    intro p x y h
    have h1 : (u y : E → F) + w p = u x := by
      by_contra h2
      exact h (ite_eq_right h2)
    funext z
    simp only [q, ← h1, Lattice.divergence_add, hw p z, add_zero]
  obtain ⟨E₀, ψ, hψ⟩ := hweakP.exists_isDressedVacuum hq hΦq
  set H := Matrix.diagonal
      (fun x ↦ (ProductVacuum.energy (fun e : E ↦ fun a : K e ↦ f e a) x : ℂ)) +
    Φ.hamiltonian with hH
  -- The matrix elements of `T` between the configurations.
  have hHT : ∀ x y, H x y = T (Finsupp.single (u y : E → F) 1) (u x) := by
    intro x y
    rw [hT, hH, Matrix.add_apply, LocalInteraction.hamiltonian, Matrix.sum_apply]
    simp only [LinearMap.add_apply, diagEnd_single, mul_one, LinearMap.sum_apply,
      hW, Finsupp.add_apply,
      Finsupp.finsetSum_apply, Finsupp.single_apply, Matrix.diagonal_apply]
    congr 1
    by_cases h : x = y
    · subst h
      simp [ProductVacuum.energy, hu]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (u.injective (Subtype.ext h'))]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Φ, Matrix.of_apply, eq_comm]
  have hHherm : H.IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply, hHT, hHT, hherm (u y : E → F) (u x)]
    rfl
  have hE := hψ.ofReal_re hHherm
  -- Eigenvectors correspond.
  have heig : ∀ (φ : EuclideanSpace ℂ s) (lam : ℂ), compress s T φ = lam • φ ↔
      H *ᵥ (fun x ↦ φ (u x)) = lam • fun x ↦ φ (u x) := by
    intro φ lam
    have h1 : ∀ x, (H *ᵥ fun x ↦ φ (u x)) x = compress s T φ (u x) := fun x ↦ by
      rw [compress_apply, ← u.sum_comp]
      exact Finset.sum_congr rfl fun y _ ↦ congrArg (· * φ (u y)) (hHT x y)
    constructor
    · intro h
      funext x
      rw [h1, h]
      rfl
    · intro h
      ext l
      obtain ⟨x, rfl⟩ := u.surjective l
      rw [← h1, h]
      rfl
  have hnz : ∀ φ : EuclideanSpace ℂ s, φ ≠ 0 → (fun x ↦ φ (u x)) ≠ 0 := by
    intro φ hφ h
    refine hφ (PiLp.ext fun l ↦ ?_)
    obtain ⟨x, rfl⟩ := u.surjective l
    exact congrFun h x
  refine ⟨E₀.re, WithLp.toLp 2 fun l ↦ ψ (u.symm l), ?_, ?_, fun l hl z ↦ ?_, fun φ hφ ↦ ?_,
    fun lam φ hφ hlam hne ↦ ?_, fun c n hn lam φ hφ hlam hc hne ↦ ?_⟩
  · rw [heig, hE]
    simpa using hψ.mulVec_eq
  · change ψ (u.symm ⟨0, h0⟩) = 1
    rw [← hu0, u.symm_apply_apply, hψ.apply_vacuum]
  · by_contra h
    refine hl (hψ.neutral _ fun h' ↦ h ?_)
    have := congrFun h' z
    simpa [q] using this
  · rw [heig, hE] at hφ
    ext l
    have := congrFun (hψ.eq_smul _ hφ) (u.symm l)
    simpa [hu0] using this
  · rw [← hE] at hψ
    exact hψ.gap lam _ (hnz φ hφ) ((heig φ lam).mp hlam) hne
  · rw [← hE] at hψ
    refine hψ.charge_gap c n (fun x hx hxo ↦ ?_) lam _ (hnz φ hφ) ((heig φ lam).mp hlam)
      (fun x hx ↦ ?_) hne
    · rw [hexc]
      refine hn _ (u x).property hx fun h ↦ hxo (u.injective (Subtype.ext ?_))
      exact h
    · by_contra h
      exact hx (hc (u x) h)

/-- **A truncated abelian theory at strong coupling has a confining vacuum.** Let `K` be a finite
set of fluxes of a link containing `0`, `s` the configurations with all fluxes in `K`, and let `T`
be the sum of the electric energy `Σ_e f(l_e)`, with `f(0) = 0` and `f ≥ Δ > 0` on the other fluxes
of `K`, and of the shifts `b_p |l + w_p⟩⟨l|` by divergence-free fluxes `w_p` vanishing outside a set
of at most `k` links, at most `d` of these sets containing any link. If `|b_p| ≤ v` and
`2 e v d (k + 1) ≤ Δ`, the compression of `T` to `s` has a confining vacuum with
`δ = Δ - 2 e v d`. The constants do not depend on the lattice or on `K`. -/
theorem exists_isConfiningVacuum [DecidableEq E] {K : Finset F} {s : Finset (E → F)}
    (hs : ∀ l, l ∈ s ↔ ∀ e, l e ∈ K) (h0 : 0 ∈ s) {ι : Type*} [Fintype ι] {S : ι → Finset E}
    {w : ι → E → F} {b : ι → ℂ} {f : F → ℝ} {T : Module.End ℂ ((E → F) →₀ ℂ)}
    (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) + ∑ p, b p • raise (w p))
    (hherm : IsHermitianKernel T) {Δ v : ℝ} {k d : ℕ} (hf0 : f 0 = 0)
    (hf : ∀ a ∈ K, a ≠ 0 → Δ ≤ f a) (hΔ : 0 < Δ) (hw : ∀ p, Λ.IsDivergenceFree (w p))
    (hS : ∀ p, ∀ e ∉ S p, w p e = 0) (hSk : ∀ p, (S p).card ≤ k) (hk : 1 ≤ k)
    (hSd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d) (hv : 0 ≤ v)
    (hb : ∀ p, ‖b p‖ ≤ v) (hweak : 2 * Real.exp 1 * v * d * (k + 1) ≤ Δ) :
    ∃ E₀ Ω, IsConfiningVacuum Λ s h0 (compress s T) (Δ - 2 * Real.exp 1 * v * d) E₀ Ω := by
  subst hT
  exact exists_isConfiningVacuum_of_weights Λ hs h0 (S := S) (w := w) (a := fun p _ ↦ b p)
    (W := fun p ↦ b p • raise (w p)) (f := fun _ ↦ f) rfl
    (fun p l ↦ by rw [LinearMap.smul_apply, raise_single, Finsupp.smul_single_one])
    hherm (fun _ ↦ hf0) (fun _ ↦ hf) hΔ hw hS (fun _ _ _ _ ↦ rfl) hSk hk hSd hv (fun p _ ↦ hb p)
    hweak

/-- **The same for the two orientations of plaquettes**: the magnetic term
`Σ_p c (|l + w_p⟩⟨l| + |l - w_p⟩⟨l|)` counts every plaquette twice, so the smallness is
`4 e |c| d (k + 1) ≤ Δ` and the energy of a link `δ = Δ - 4 e |c| d`, when every plaquette has at
most `k` links and every link lies in at most `d` plaquettes. -/
theorem exists_isConfiningVacuum_plaquettes [DecidableEq E] {K : Finset F} {s : Finset (E → F)}
    (hs : ∀ l, l ∈ s ↔ ∀ e, l e ∈ K) (h0 : 0 ∈ s) {ι : Type*} [Fintype ι] {S : ι → Finset E}
    {w : ι → E → F} {c : ℝ} {f : F → ℝ} {T : Module.End ℂ ((E → F) →₀ ℂ)}
    (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
      ∑ p, (c : ℂ) • (raise (w p) + lower (w p)))
    (hherm : IsHermitianKernel T) {Δ : ℝ} {k d : ℕ} (hf0 : f 0 = 0)
    (hf : ∀ a ∈ K, a ≠ 0 → Δ ≤ f a) (hΔ : 0 < Δ) (hw : ∀ p, Λ.IsDivergenceFree (w p))
    (hS : ∀ p, ∀ e ∉ S p, w p e = 0) (hSk : ∀ p, (S p).card ≤ k) (hk : 1 ≤ k)
    (hSd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d)
    (hweak : 4 * Real.exp 1 * |c| * d * (k + 1) ≤ Δ) :
    ∃ E₀ Ω, IsConfiningVacuum Λ s h0 (compress s T) (Δ - 4 * Real.exp 1 * |c| * d) E₀ Ω := by
  have hlow : ∀ u : E → F, lower (𝕜 := ℂ) u = raise (-u) := fun u ↦ by
    simp only [lower, raise, sub_eq_add_neg]
  have h := exists_isConfiningVacuum Λ (ι := ι ⊕ ι) (S := Sum.elim S S)
    (w := Sum.elim w fun p ↦ -w p) (b := fun _ ↦ (c : ℂ)) (T := T) (v := |c|) (k := k)
    (d := d + d) hs h0 ?_ hherm hf0 hf hΔ ?_ ?_ ?_ hk ?_ (abs_nonneg c) ?_ ?_
  · obtain ⟨E₀, Ω, h⟩ := h
    refine ⟨E₀, Ω, ?_⟩
    convert h using 1
    push_cast
    ring
  · rw [hT, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_add, Finset.sum_add_distrib, hlow]
  · rintro (p | p) v
    · exact hw p v
    · simp only [Sum.elim_inr, Lattice.divergence_neg, hw p v, neg_zero]
  · rintro (p | p) e he
    · exact hS p e he
    · simp only [Sum.elim_inr, Pi.neg_apply, hS p e he, neg_zero]
  · rintro (p | p) <;> exact hSk p
  · intro e
    rw [Finset.card_filter, Fintype.sum_sum_type]
    have h := hSd e
    rw [Finset.card_filter] at h
    exact add_le_add h h
  · intro p
    rw [Complex.norm_real, Real.norm_eq_abs]
  · push_cast
    linarith

end StrongCoupling

end LGT

end
