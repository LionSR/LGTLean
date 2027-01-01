/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TruncationOrder
import LGTLean.Reduction.ProductSymmetry
import LGTLean.States.PEPS.Fermionic.ExpansionNetwork

/-!
# Ground vectors of weakly coupled fermions near fermionic tensor networks

Let the sites of a finite system with fermions be the vertices of a graph, with any number of states
of a site, and let the Hamiltonian `H = Σ_s u_s + Σ_p T_p` consist of energies of the sites and of
weak terms that are local for the exchange factor of the fermions, each on a set of sites connected
by the bonds of the graph. Then `H` has a ground vector `Ω` with a gap, and at every order `M` there
is a vector `φ` with

`‖φ - Ω‖ ≤ exp (K (e^{1/(2k)} - 1) / lam^{M+1}) - 1 + δ`, `K` the number of sites, any `δ > 0`,

that is a multiple of the state of a **fermionic** projected entangled pair state on the graph,
with a bond space of dimension at most `4 (1 + 2 (e k d Z^k / z^r)^M)`
(`LGT.FermionicPEPS.exists_groundVector_fermionicNetwork`). There is no cutoff of the states of a
site in the hypotheses or in the bounds; the heights of the states of `φ` are at most `r M`.

The vector `φ` is fixed by every family of product symmetries of the Hamiltonian
(`LGT.LocalCutoff.IsProductSymmetry`), abelian or not, for which the states of a site are a union of
finite blocks. For a gauge theory these are the gauge transformations. The invariance is that of the
state `φ`; the individual tensors are not shown to transform covariantly.
-/

open Filter Finset ManyBody Topology LGT.ProductVacuum LGT.LocalCutoff LGT.FluxTail LGT.FermionFock
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace FermionicPEPS

variable {𝕊 𝔹 : Type*} [Fintype 𝕊] [LinearOrder 𝕊] [Fintype 𝔹] [LinearOrder 𝔹] {κ : Type*}

/-- **The vector `φ` is a multiple of the state of a fermionic network** on the graph `Λ`, with a
bond space of dimension at most `D`. The sites have the fermion modes `n s`, and the state of a site
is a function `st s` of the occupied modes there, with the parity `p s` of their number. For every
such family `st` the vector `Σ_B φ(st B) (c†)^B |0⟩` is a multiple, with one factor, of the
contraction of even tensors, and the tensor of a site depends on the function `st s` of this site
only. If a site has no modes, `st s` is a state of the site, a parameter of its tensor. -/
def HasFermionicNetwork (Λ : Lattice 𝕊 𝔹) (p : 𝕊 → κ → ZMod 2) (n : 𝕊 → Type*)
    [∀ s, Fintype (n s)] [∀ s, LinearOrder (n s)] (D : ℝ) (φ : ConfigL2 𝕊 κ) : Prop :=
  ∃ (N : ℕ) (C : (∀ s, Finset (n s) → κ) → ∀ s, Finset (n s) → (𝔹 × Bool → Finset (Fin N)) → ℂ)
    (w : ℂ), (2 : ℝ) ^ N ≤ D ∧ (∀ st st' s, st s = st' s → C st s = C st' s) ∧
      ∀ st : ∀ s, Finset (n s) → κ, (∀ s B, p s (st s B) = (B.card : ZMod 2)) →
        ∃ hC : IsEvenTensor Λ (C st), ∑ B : ∀ s, Finset (n s),
          φ (fun s ↦ st s (B s)) • occupiedState 𝔹 (Fin N) B =
            w • (ofTensors (C st) hC).projectedState 1

/-- A larger bound of the dimension of the bond space. -/
theorem HasFermionicNetwork.mono {Λ : Lattice 𝕊 𝔹} {p : 𝕊 → κ → ZMod 2} {n : 𝕊 → Type*}
    [∀ s, Fintype (n s)] [∀ s, LinearOrder (n s)] {D D' : ℝ} {φ : ConfigL2 𝕊 κ}
    (h : HasFermionicNetwork Λ p n D φ) (hD : D ≤ D') : HasFermionicNetwork Λ p n D' φ := by
  obtain ⟨N, C, w, h1, h2⟩ := h
  exact ⟨N, C, w, h1.trans hD, h2⟩

variable [DecidableEq κ] {o : κ} {p : 𝕊 → κ → ZMod 2} (hp : ∀ s, p s o = 0) {P : Type*} [Fintype P]
  {S : P → Finset 𝕊} {u : 𝕊 → κ → ℝ} {T : P → ConfigL2 𝕊 κ →L[ℂ] ConfigL2 𝕊 κ} {Δ v ρ lam : ℝ}
  {k d : ℕ} (n : 𝕊 → Type*) [∀ s, Fintype (n s)] [∀ s, LinearOrder (n s)]

omit [Fintype P] in
/-- A network for the states in a finite box is one for all states: the tensor of a site vanishes if
its state is outside the box. -/
theorem hasFermionicNetwork_boxIncl {Λ : Lattice 𝕊 𝔹} {s : Finset κ} {n : 𝕊 → Type*}
    [∀ s, Fintype (n s)] [∀ s, LinearOrder (n s)] {D : ℝ} {N : ℕ}
    {C : (∀ t, Finset (n t) → Option s) → ∀ t, Finset (n t) → (𝔹 × Bool → Finset (Fin N)) → ℂ}
    (hN : (2 : ℝ) ^ N ≤ D) (hloc : ∀ st st' t, st t = st' t → C st t = C st' t)
    {ψ : Config (fun _ : 𝕊 ↦ s) → ℂ}
    (hnet : ∀ (st : ∀ t, Finset (n t) → Option s) (a : (∀ t, Finset (n t)) → ℂ),
      (∀ t B y, st t B = some y → p t y = (B.card : ZMod 2)) →
      (∀ B x, (∀ t, st t (B t) = some (x t)) → a B = ψ x) →
      (∀ B t, st t (B t) = none → a B = 0) →
      ∃ hC : IsEvenTensor Λ (C st), (ofTensors (C st) hC).projectedState 1 =
        ∑ B : ∀ t, Finset (n t), a B • occupiedState 𝔹 (Fin N) B) (c : ℂ) :
    HasFermionicNetwork Λ p n D (c • boxIncl (boxConfig fun _ : 𝕊 ↦ s) (WithLp.toLp 2 ψ)) := by
  let toBox (a : κ) : Option s := if h : a ∈ s then some ⟨a, h⟩ else none
  have htoBox : ∀ {a b}, toBox a = some b → (b : κ) = a := fun {a b} h ↦ by
    simp only [toBox] at h
    split_ifs at h with h1
    exact congrArg Subtype.val (Option.some_injective _ h).symm
  have hnone : ∀ {a}, toBox a = none → a ∉ s := fun {a} h h1 ↦ by
    simp only [toBox, dite_eq_left h1] at h
    exact Option.some_ne_none _ h
  refine ⟨N, fun st ↦ C fun t B ↦ toBox (st t B), c, hN, fun st st' t h ↦ hloc _ _ t
    (funext fun B ↦ by rw [h]), fun st hst ↦ ?_⟩
  obtain ⟨hC, h1⟩ := hnet (fun t B ↦ toBox (st t B))
    (fun B ↦ boxIncl (boxConfig fun _ : 𝕊 ↦ s) (WithLp.toLp 2 ψ) fun t ↦ st t (B t))
    (fun t B b hb ↦ by rw [← hst t B, ← htoBox hb])
    (fun B x hx ↦ by
      have h2 : (fun t ↦ st t (B t)) = boxConfig (fun _ : 𝕊 ↦ s) x :=
        funext fun t ↦ (htoBox (hx t)).symm
      rw [h2, boxIncl_apply_self])
    fun B t h ↦ boxIncl_apply_of_notMem _ _ (by
      rintro ⟨x, hx⟩
      refine hnone h ?_
      rw [← congrFun hx t]
      exact (x t).property)
  refine ⟨hC, ?_⟩
  rw [h1, smul_sum]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [smul_smul]
  rfl

open Classical in
/-- **Ground vectors of weakly coupled fermions are near fermionic tensor networks.** Let the
hypotheses of `LGT.LocalCutoff.IsLocalFor.exists_isGappedGroundState` hold for the exchange factor
of the fermions, let every term act on sites that are connected by the bonds of `Λ`, let a site be
in a common term with at most `N ≥ 1` sites, itself included, and let `lam ρ N e^{1/2} ≤ 1/3`,
`lam ≥ 1`. Let every term raise the total height `Σ_s f(x_s)` by at most `r`, `f o = 0`, and let
`Σ_a z^{f a} ≤ Z` for a number `0 < z ≤ 1`. Let `W g`, `g ∈ 𝒢`, be product symmetries that commute
with the terms, such that every finite set of states of a site is in a finite union of blocks of
their matrices. Then the vectors near `Ω` are fixed by all `W g`. The family may be empty. -/
theorem exists_groundVector_fermionicNetwork (Λ : Lattice 𝕊 𝔹)
    (hσ : IsLocalFor (siteFactor (o := fun _ ↦ o) p hp)
      (ProductVacuum.parity (X := fun _ : 𝕊 ↦ κ) p) S T) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (h : IsWeakCoupling (fun _ : 𝕊 ↦ o) u S Δ (√2 ^ k * v) k d) (hsa : ∀ i, IsSelfAdjoint (T i))
    (hT : ∀ i, ‖T i‖ ≤ ρ * v) (hS : ∀ i, IsSiteConnected Λ (S i)) (hd1 : 1 ≤ d) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ∀ s, (univ.filter fun s' ↦ ∃ i, s ∈ S i ∧ s' ∈ S i).card ≤ N)
    (hlam : 1 ≤ lam) (hq : lam * ρ * N * Real.exp (1 / 2) ≤ 1 / 3) {f : κ → ℕ} (hfo : f o = 0)
    {r : ℕ} (hr1 : 1 ≤ r)
    (hr : ∀ i x y, T i (ketL2 y) x ≠ 0 → ∑ s, f (x s) ≤ ∑ s, f (y s) + r) {z Z : ℝ} (hz : 0 < z)
    (hz1 : z ≤ 1) (hZ : ∀ t : Finset κ, ∑ a ∈ t, z ^ f a ≤ Z) {𝒢 : Type*}
    {W : 𝒢 → ConfigL2 𝕊 κ →L[ℂ] ConfigL2 𝕊 κ} {w : 𝒢 → 𝕊 → Matrix κ κ ℂ}
    (hW : ∀ g, IsProductSymmetry (siteFactor (o := fun _ ↦ o) p hp) u (W g) (w g))
    (hWT : ∀ g i, Commute (W g) (T i))
    (hblock : ∀ t : Finset κ, ∃ t', t ⊆ t' ∧ ∀ g e a b, w g e a b ≠ 0 → (a ∈ t' ↔ b ∈ t')) :
    ∃ (Ω : ConfigL2 𝕊 κ) (E₀ : ℝ), FluxTail.IsGappedGroundState (fun k ↦ ∑ s, u s (k s))
        (∑ i, T i) Ω E₀ (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) ∧
      ∀ (M : ℕ) (δ : ℝ), 0 < δ → ∃ φ : ConfigL2 𝕊 κ,
        ‖φ - Ω‖ ≤ Real.exp (Fintype.card 𝕊 * ((Real.exp (1 / (2 * k)) - 1) / lam ^ (M + 1))) - 1 +
          δ ∧ (∀ x, φ x ≠ 0 → ∀ s, f (x s) ≤ r * M) ∧
        (∀ g, W g φ = φ) ∧ HasFermionicNetwork Λ p n
          (4 * (1 + 2 * (Real.exp 1 * k * d * (Z ^ k / z ^ r)) ^ M)) φ := by
  obtain ⟨Ω, E₀, χ, hΩ, hlim, hχ⟩ := hσ.exists_isGappedGroundState hρ0 hρ h hsa hT
  refine ⟨Ω, E₀, hΩ, fun M δ hδ ↦ ?_⟩
  -- a box in which the ground vector is near `Ω`
  set ε := min (2 * δ) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hev : ∀ᶠ s in atTop, 1 - ε ^ 2 / 8 ≤ ‖⟪Ω, boxIncl (boxConfig fun _ : 𝕊 ↦ insert o s)
      (WithLp.toLp 2 (χ s))⟫_ℂ‖ ^ 2 := by
    have h1 := hlim.pow 2
    rw [one_pow] at h1
    exact h1.eventually_const_le (by nlinarith)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hev
  obtain ⟨s, hs₀s, hsW⟩ := hblock (insert o s₀)
  have hs := hs₀ s ((subset_insert o s₀).trans hs₀s)
  have hos : insert o s = s := insert_eq_of_mem (hs₀s (mem_insert_self o s₀))
  obtain ⟨hχ1, w', hw⟩ := hχ s
  set ι := boxIncl (boxConfig fun _ : 𝕊 ↦ insert o s) with hι
  obtain ⟨y, hy, hyΩ⟩ := exists_phase_norm_sub_le hΩ.norm_eq_one
    (((ι).norm_map _).trans hχ1) hε0 hs
  have hyδ : ‖y • ι (WithLp.toLp 2 (χ s)) - Ω‖ ≤ δ :=
    hyΩ.trans (by have := min_le_left (2 * δ) 1; linarith)
  -- the truncated expansion in the box
  have hwp := hσ.isWeakPerturbationIn hρ0 h hT s
  have hch := hσ.isCentralCharge (ρ := ρ) s
  set c₁ : P → ℂ := fun _ ↦ 1 with hc₁
  have hc₁1 : ‖c₁‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp [hc₁]
  have hcρ : (ρ : ℂ) • c₁ = fun _ : P ↦ (ρ : ℂ) := funext fun _ ↦ by simp [hc₁]
  have hhigh : ∀ i (x y : Config fun _ : 𝕊 ↦ (insert o s : Finset κ)), boxTerm T ρ o s i x y ≠ 0 →
      ∑ s, f (x s) ≤ ∑ s, f (y s) + r := fun i x y hxy ↦ hr i _ _ fun h0 ↦ hxy (by
    change (ρ : ℂ)⁻¹ * _ = 0
    rw [mul_eq_zero]
    exact .inr h0)
  set ψ := truncatedVacuum S ((siteFactor (o := fun _ ↦ o) p hp).restrict (fun _ ↦ insert o s)
    (incl_boxVacuum o s)) (fun e (a : (insert o s : Finset κ)) ↦ u e a) (boxTerm T ρ o s) c₁ ρ M
    with hψ
  have herr := norm_truncatedVacuum_sub_le (M := M) hwp hch hc₁1 hN1
    (fun e ↦ by convert hN e) hρ0.le hlam hq
  rw [hcρ, ← hψ] at herr
  set Ω₀ := WithLp.ofLp (NormedSpace.exp (creation
    ((siteFactor (o := fun _ ↦ o) p hp).restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
      (dressingWith ((siteFactor (o := fun _ ↦ o) p hp).restrict (fun _ ↦ insert o s)
        (incl_boxVacuum o s)) (fun e (a : (insert o s : Finset κ)) ↦ u e a) (boxTerm T ρ o s)
          fun _ ↦ (ρ : ℂ))) (ket (boxVacuum o s))) with hΩ₀
  have hχw : χ s = w' • Ω₀ := funext hw
  have herr' : ‖WithLp.toLp 2 (w' • ψ) - WithLp.toLp 2 (χ s)‖ ≤
      Real.exp (Fintype.card 𝕊 * ((Real.exp (1 / (2 * k)) - 1) / lam ^ (M + 1))) - 1 := by
    have h1 : ‖w'‖ * ‖WithLp.toLp 2 Ω₀‖ = 1 := by
      rwa [hχw, WithLp.toLp_smul, norm_smul] at hχ1
    rw [hχw, ← WithLp.toLp_sub, ← smul_sub, WithLp.toLp_smul, norm_smul]
    refine (mul_le_mul_of_nonneg_left herr (norm_nonneg w')).trans (le_of_eq ?_)
    rw [mul_left_comm, h1, mul_one]
  obtain ⟨m, C, hm, hloc, hnet⟩ := exists_projectedState_eq_truncatedVacuum (n := n)
    (o := (⟨o, mem_insert_self o s⟩ : ↥(insert o s))) (p := fun t (a : ↥(insert o s)) ↦ p t a) hp
    Λ hwp hch
    hc₁1 hρ0.le hρ hd1 hS (f := fun a ↦ f a) (r := r) hfo
    (fun j x hx ↦ hwp.sum_height_le_of_dressingCoeff_ne_zero hch
      (ht := fun _ a ↦ f a) (fun _ ↦ hfo) hr1 hhigh hc₁1 hx) hz hz1 (Z := Z) (by
        have h5 := hZ (insert o s)
        rwa [← Finset.sum_coe_sort] at h5) M
  refine ⟨y • ι (WithLp.toLp 2 (w' • ψ)), ?_, fun x hx ↦ ?_, fun g ↦ ?_, ?_⟩
  · calc _ ≤ ‖y • ι (WithLp.toLp 2 (w' • ψ)) - y • ι (WithLp.toLp 2 (χ s))‖ +
          ‖y • ι (WithLp.toLp 2 (χ s)) - Ω‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [← smul_sub, ← map_sub, norm_smul, hy, one_mul, LinearIsometry.norm_map]
        exact add_le_add herr' hyδ
  · -- the heights
    have h1 : ι (WithLp.toLp 2 (w' • ψ)) x ≠ 0 := fun h0 ↦ hx (by
      rw [lp.coeFn_smul, Pi.smul_apply, h0, smul_zero])
    obtain ⟨x', rfl⟩ : x ∈ Set.range (boxConfig fun _ : 𝕊 ↦ insert o s) :=
      not_not.1 fun h2 ↦ h1 (boxIncl_apply_of_notMem _ _ h2)
    rw [hι, boxIncl_apply_self] at h1
    exact height_le_of_truncatedVacuum_ne_zero hwp hch hc₁1 hρ0.le hρ (ht := fun _ a ↦ f a)
      (r := r) (fun _ ↦ hfo) (fun j x hx ↦ hwp.sum_height_le_of_dressingCoeff_ne_zero hch
        (ht := fun _ a ↦ f a) (fun _ ↦ hfo) hr1 hhigh hc₁1 hx) (right_ne_zero_of_mul h1)
  · -- the symmetries
    rw [WithLp.toLp_smul, map_smul, map_smul, map_smul, (hW g).apply_truncatedVacuum (hWT g) hσ hρ0
      hρ h hT (fun e a b hab ↦ by rw [hos]; exact hsW g e a b hab) hc₁1]
  · have h1 : y • ι (WithLp.toLp 2 (w' • ψ)) = (y * w') • ι (WithLp.toLp 2 ψ) := by
      rw [WithLp.toLp_smul, map_smul, smul_smul]
    rw [h1]
    exact hasFermionicNetwork_boxIncl hm hloc hnet (y * w')

end FermionicPEPS

end LGT

end
