/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxCut
import LGTLean.Gauge.FluxTube
import LGTLean.Gauge.Divergence
import LGTLean.Reduction.ClusterSector
import LGTLean.Reduction.EnergyDensityGauge
import LGTLean.Reduction.WilsonColumns

/-!
# Static charges of a pure gauge theory at strong coupling

Consider on a finite lattice the Hamiltonian

`H = Σ_e φ(l_e) + Σ_p (β_p tr W_p + h.c.)`

of a pure gauge theory, in a product basis whose labels `l_e` are, for a compact gauge group, the
representation on the link `e` together with two states of it. The electric energy `φ` vanishes at
one label `z₀`, the trivial representation, and is at least `Δ > 0` at all others. The set of labels
may be infinite: there is no truncation.

*The charges.* Let `π(z)` be an additive charge of the labels, with values in an abelian group,
which the entries of the link variable raise by a fixed element `a₀`. If a central element `c` of
the gauge group acts on the fundamental representation by a scalar, the scalar by which `c` acts on
the representation of a link is an example; for `SU(2)` it is the parity of `2 j`. The divergence of
the flux `e ↦ π(l_e)` is then conserved at every vertex, since a plaquette is a closed path
(`LGT.GaugeSystem.IsUniform.elementsIn_magneticOp`). It is the part of the static charge that the
centre sees. No other part of Gauss' law is imposed.

*The result.* Let a plaquette have at most `k` links and a link lie in at most `N` plaquettes, let
the entries of the link variable and of its inverse have columns with sums of absolute values at
most `c`, `|β_p| ≤ β₀` and `v = 2 (r c)^k β₀`, `r` the dimension of the fundamental representation.
If `2 (k + 2) e N v < Δ`, with Euler's number `e`, the magnetic terms are a weak coupling in the
sense of `LGT.IsWeaklyCoupled` (`LGT.GaugeSystem.IsUniform.isWeaklyCoupled`). Hence

* a state whose charge `q ≠ 0` needs at least `m` links with a flux has energy at least
  `E₀ + (Δ - 2 e N v) m` (`LGT.IsWeaklyCoupled.add_mul_card_le`);
* if `q` is nonzero at `x` and zero away from `x` and `y`, the energy is at least
  `E₀ + (Δ - 2 e N v) (ϕ(y) - ϕ(x))` for every function `ϕ` of the vertices that changes by at most
  one along a link, for instance the distance from `x` (`LGT.IsWeaklyCoupled.add_mul_sub_le`): **a
  linear potential between static charges**, with a constant that does not depend on the size of the
  lattice.

Here `E₀` is any lower bound of the energy in the sector without charges.

Sources: that static charges are confined at strong coupling is due to Wilson (Phys. Rev. D 10
(1974) 2445), in the Hamiltonian formulation to Kogut and Susskind (Phys. Rev. D 11 (1975) 395); the
expansion used here is that of `LGTLean/Reduction/ClusterEquation.lean`. The constants are the
library's own and not optimized.

## Main definitions

* `LGT.GaugeSystem.magneticOp` — the magnetic term of a plaquette.
* `LGT.GaugeSystem.FluxStep` — the selection rule of a Wilson line.

## Main results

* `LGT.Lattice.sub_le_card_of_divergence` — a flux between two charges is nonzero on at least as
  many links as their distance.
* `LGT.IsWeaklyCoupled.add_mul_card_le`, `LGT.IsWeaklyCoupled.add_mul_sub_le` — **the energy of
  static charges**.
* `LGT.GaugeSystem.IsUniform.isWeaklyCoupled` — a pure gauge theory at strong coupling.
-/

open ManyBody Matrix

noncomputable section

namespace LGT

/-! ### Fluxes with two charges -/

namespace Lattice

/-- The reversed path has as many links. -/
theorem Path.length_reverse {V E : Type*} {Λ : Lattice V E} : ∀ {x y : V} (p : Λ.Path x y),
    p.reverse.length = p.length
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    rw [reverse, length_append, length_reverse p]
    rfl
  | _, _, .backward e p => by
    rw [reverse, length_append, length_reverse p]
    rfl

variable {V E X : Type*} [Fintype E] [DecidableEq V] [AddCommGroup X] {Λ : Lattice V E}

/-- **A flux between two charges crosses every cut between them**: if the divergence of `l` is
nonzero at `x` and zero away from `x` and `y`, then every set of vertices that contains `x` but not
`y` has a boundary link on which `l` is nonzero. -/
theorem exists_ne_zero_of_divergence [Finite V] {l : E → X} {x y : V} (hx : Λ.divergence l x ≠ 0)
    (hl : ∀ v, v ≠ x → v ≠ y → Λ.divergence l v = 0) {A : Set V} (hxA : x ∈ A) (hyA : y ∉ A) :
    ∃ e, l e ≠ 0 ∧ (Λ.src e ∈ A ↔ Λ.dst e ∉ A) := by
  classical
  have := Fintype.ofFinite V
  by_contra h
  push Not at h
  have h1 := sum_zsmul_divergence (Λ := Λ) l fun v ↦ if v ∈ A then 1 else 0
  rw [Finset.sum_eq_single x, Finset.sum_eq_zero, ite_eq_left hxA, one_smul] at h1
  · exact hx h1
  · intro e _
    by_cases he : l e = 0
    · rw [he, smul_zero]
    · have h2 := h e he
      by_cases hs : Λ.src e ∈ A <;> by_cases hd : Λ.dst e ∈ A <;> simp_all
  · intro v _ hv
    by_cases hvA : v ∈ A
    · rw [hl v hv fun h2 ↦ hyA (h2 ▸ hvA), smul_zero]
    · rw [ite_eq_right hvA, zero_smul]
  · exact fun h2 ↦ absurd (Finset.mem_univ x) h2

/-- **A flux between two charges is nonzero on at least as many links as their distance.** -/
theorem sub_le_card_of_divergence [Finite V] [DecidableEq X] {l : E → X} {x y : V}
    (hx : Λ.divergence l x ≠ 0) (hl : ∀ v, v ≠ x → v ≠ y → Λ.divergence l v = 0) (ϕ : V → ℤ)
    (hϕ : ∀ e, |ϕ (Λ.src e) - ϕ (Λ.dst e)| ≤ 1) :
    ϕ y - ϕ x ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card := by
  refine Λ.sub_le_card_of_forall_cut _ ϕ hϕ fun A hxA hyA ↦ ?_
  obtain ⟨e, he, h⟩ := exists_ne_zero_of_divergence hx hl hxA hyA
  exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩, h⟩

end Lattice

/-! ### The number of excited sites -/

namespace IsWeaklyCoupled

variable {Y E Z M 𝒬 ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq Z] [AddCommGroup M]
  [Module ℂ M] [AddCommGroup 𝒬] [Fintype ι] {b : Module.Basis (Y × (E → Z)) ℂ M}
  {A : ι → Module.End ℂ M} {S : ι → Finset E} {φ : Z → ℝ} {σ : (E → Z) → 𝒬} {z₀ : Z} {v Δ : ℝ}
  {n k : ℕ}

omit [Fintype E] in
/-- The energy of an excited site is positive. -/
theorem sub_pos (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) :
    0 < Δ - 2 * Real.exp 1 * n * v := by
  have h3 : 0 ≤ Real.exp 1 * n * v := mul_nonneg (by positivity) h.zero_le
  have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [h.small, mul_nonneg h4 h3]

open FluxTail in
/-- **The energy of charges grows with the number of sites that they excite.** If every
configuration of charge `q ≠ 0` with labels in `R` has at least `N` excited sites, the energy of the
vectors of charge `q` is at least `E₀ + (Δ - 2 e n v) N`, for every lower bound `E₀` of the energy
of the vectors of charge zero. -/
theorem add_mul_card_le (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) {d : Y × (E → Z) → ℝ}
    {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e)) {R : Set Z} (hR : z₀ ∈ R) {E₀ : ℝ}
    (hE₀ : ∀ y, (∀ x, b.repr y x ≠ 0 → (∀ e, x.2 e ∈ R) ∧ σ x.2 = 0) →
      E₀ * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + ∑ i, A i) y)).re)
    {q : 𝒬} (hq : q ≠ 0) {N : ℕ} (hN : ∀ l : E → Z, (∀ e, l e ∈ R) → σ l = q →
      N ≤ (Finset.univ.filter fun e ↦ l e ≠ z₀).card) {y : M}
    (hy : ∀ x, b.repr y x ≠ 0 → (∀ e, x.2 e ∈ R) ∧ σ x.2 = q) :
    (E₀ + (Δ - 2 * Real.exp 1 * n * v) * N) * (basisInner b y y).re ≤
      (basisInner b y ((diagOp b d + ∑ i, A i) y)).re := by
  refine h.add_mul_le hd hR hE₀ hq (fun l hl hσ ↦ ?_) hy
  have h1 : Δ * (Finset.univ.filter fun e ↦ l e ≠ z₀).card ≤ ∑ e, φ (l e) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ l e ≠ z₀) fun e ↦ φ (l e),
      Finset.sum_eq_zero (s := Finset.univ.filter fun e ↦ ¬l e ≠ z₀), add_zero, mul_comm,
      ← nsmul_eq_mul]
    · exact Finset.card_nsmul_le_sum _ _ _ fun e he ↦ h.le_energy _ (Finset.mem_filter.1 he).2
    · intro e he
      rw [not_not.1 (Finset.mem_filter.1 he).2, h.energy_zero]
  have h2 : 0 ≤ Δ - 2 * Real.exp 1 * n * v := h.sub_pos.le
  have h5 : (N : ℝ) ≤ (Finset.univ.filter fun e ↦ l e ≠ z₀).card := by
    exact_mod_cast hN l hl hσ
  nlinarith [mul_le_mul_of_nonneg_left h5 h2]

open FluxTail in
/-- **A linear potential between two charges.** Let the charge of a configuration be the divergence
of the flux `e ↦ π(l_e)` on a lattice, with `π(z₀) = 0`, and let `q` be nonzero at `x` and zero away
from `x` and `y`. For every function `ϕ` of the vertices that changes by at most one along a link,
the energy of the vectors of charge `q` is at least `E₀ + (Δ - 2 e n v) (ϕ(y) - ϕ(x))`, for every
lower bound `E₀` of the energy of the vectors without charges. -/
theorem add_mul_sub_le {V X : Type*} [Finite V] [DecidableEq V] [AddCommGroup X] {Λ : Lattice V E}
    {π : Z → X} (h : IsWeaklyCoupled b A S φ (fun l ↦ Λ.divergence fun e ↦ π (l e)) z₀ v Δ n k)
    (hπ : π z₀ = 0) {d : Y × (E → Z) → ℝ} {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e))
    {R : Set Z} (hR : z₀ ∈ R) {E₀ : ℝ} (hE₀ : ∀ u, (∀ s, b.repr u s ≠ 0 →
      (∀ e, s.2 e ∈ R) ∧ Λ.divergence (fun e ↦ π (s.2 e)) = 0) →
        E₀ * (basisInner b u u).re ≤ (basisInner b u ((diagOp b d + ∑ i, A i) u)).re)
    {q : V → X} {x y : V} (hx : q x ≠ 0) (hq : ∀ v, v ≠ x → v ≠ y → q v = 0) (ϕ : V → ℤ)
    (hϕ : ∀ e, |ϕ (Λ.src e) - ϕ (Λ.dst e)| ≤ 1) {u : M} (hu : ∀ s, b.repr u s ≠ 0 →
      (∀ e, s.2 e ∈ R) ∧ Λ.divergence (fun e ↦ π (s.2 e)) = q) :
    (E₀ + (Δ - 2 * Real.exp 1 * n * v) * (ϕ y - ϕ x : ℤ)) * (basisInner b u u).re ≤
      (basisInner b u ((diagOp b d + ∑ i, A i) u)).re := by
  classical
  refine le_trans ?_ (h.add_mul_card_le hd hR hE₀ (q := q) (fun h1 ↦ hx (congrFun h1 x))
    (N := (ϕ y - ϕ x).toNat) (fun l _ hl ↦ ?_) hu)
  · refine mul_le_mul_of_nonneg_right ?_ (re_basisInner_self_nonneg b u)
    gcongr
    · exact h.sub_pos.le
    · exact_mod_cast Int.self_le_toNat _
  · have h1 := Lattice.sub_le_card_of_divergence (l := fun e ↦ π (l e)) (x := x) (y := y)
      (by rwa [hl]) (fun v h1 h2 ↦ by rw [hl, hq v h1 h2]) ϕ hϕ
    refine Int.toNat_le.2 (h1.trans (Nat.cast_le.2 (Finset.card_le_card fun e he ↦ ?_)))
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, fun h2 ↦ he.2 (by rw [h2, hπ])⟩

end IsWeaklyCoupled

/-! ### Pure gauge theories -/

namespace GaugeSystem

open FluxTail

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {AL AM Y Z M : Type*} [Ring AL]
  [Algebra ℂ AL] [Ring AM] [Algebra ℂ AM] [AddCommGroup M] [Module ℂ M] {P : Type*}

/-- **The magnetic term of a plaquette**, `β_p tr W_p + h.c.`, with the Wilson loop of the reversed
path for the adjoint of `tr W_p`. -/
def magneticOp (S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M))
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (p : P) : Module.End ℂ M :=
  β p • S.wilsonLoop (plaq p).2 + star (β p) • S.wilsonLoop (plaq p).2.reverse

/-- **The selection rule of a Wilson line** from `x` to `y`, for a charge `π` of the labels of a
link that the link variable raises by `a₀`: the labels of the matter are the same, and the
divergence of the flux `e ↦ π(l_e)` differs by `a₀` at `x` and by `-a₀` at `y`. -/
def FluxStep [Fintype E] (Λ : Lattice V E) {𝒬 : Type*} [AddCommGroup 𝒬] (π : Z → 𝒬) (a₀ : 𝒬)
    (x y : V) (s s' : (V → Y) × (E → Z)) : Prop :=
  s.1 = s'.1 ∧ ∀ v, Λ.divergence (fun e ↦ π (s.2 e)) v = Λ.divergence (fun e ↦ π (s'.2 e)) v +
    ((if x = v then a₀ else 0) - if y = v then a₀ else 0)

variable {S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M)}
  {b : Module.Basis ((V → Y) × (E → Z)) ℂ M} {ℓ : GaugeLink D AL} {μ : Matter D AM}
  {ρ : AL → Z → Z →₀ ℂ} {η : AM → Y → Y →₀ ℂ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {𝒬 : Type*} [AddCommGroup 𝒬] {π : Z → 𝒬} {a₀ : 𝒬}

namespace IsUniform

variable (h : S.IsUniform b ℓ μ ρ η) (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))

include h hadj

/-- **Selection rules of a pure gauge theory.** -/
theorem elementsIn_wilsonLine [Fintype E]
    (hπ : ∀ i j z z', ρ (ℓ.U i j) z z' ≠ 0 → π z' = π z + a₀) {x y : V} (p : Λ.Path x y)
    (i j : n) : ElementsIn b (FluxStep Λ π a₀ x y) (S.wilsonLine p i j) := by
  have hU : ∀ e i j, ElementsIn b (FluxStep Λ π a₀ (Λ.src e) (Λ.dst e)) (S.U e i j) :=
    fun e i j ↦ by
      rw [h.U_apply]
      refine (h.elementsIn_linkEmb _ e).mono fun s s' hs ↦ ?_
      obtain ⟨z, hz, rfl⟩ := hs
      refine ⟨rfl, fun v ↦ ?_⟩
      rw [← Lattice.divergence_single, ← Lattice.divergence_add]
      congr 1
      funext e'
      by_cases he : e' = e
      · subst he
        simp [hπ i j _ _ hz]
      · simp [he]
  refine GaugeSystem.elementsIn_wilsonLine (r := FluxStep Λ π a₀) (fun x s ↦ ⟨rfl, fun v ↦ by simp⟩)
    (fun x y z s s' s'' h1 h2 ↦ ⟨h1.1.trans h2.1, fun v ↦ ?_⟩) hU (fun e i j s s' hs ↦ ?_) p i j
  · rw [h1.2, h2.2]
    abel
  · have h1 := hU e j i s' s fun h2 ↦ hs (by
      rw [← isAdjoint_iff_repr.1 (hadj e i j).symm, h2, star_zero])
    refine ⟨h1.1.symm, fun v ↦ ?_⟩
    rw [h1.2 v]
    abel

/-- The magnetic terms conserve the divergence of the flux `e ↦ π(l_e)` and the labels of the
matter. -/
theorem elementsIn_magneticOp [Fintype E]
    (hπ : ∀ i j z z', ρ (ℓ.U i j) z z' ≠ 0 → π z' = π z + a₀) (p : P) :
    ElementsIn b (fun s s' ↦ s.1 = s'.1 ∧
      Λ.divergence (fun e ↦ π (s.2 e)) = Λ.divergence fun e ↦ π (s'.2 e))
        (S.magneticOp plaq β p) := by
  have key : ∀ {x : V} (p : Λ.Path x x), ElementsIn b (fun s s' ↦ s.1 = s'.1 ∧
      Λ.divergence (fun e ↦ π (s.2 e)) = Λ.divergence fun e ↦ π (s'.2 e)) (S.wilsonLoop p) :=
    fun p ↦ ElementsIn.sum _ fun i _ ↦
      (h.elementsIn_wilsonLine hadj hπ p i i).mono fun s s' hs ↦ ⟨hs.1, funext fun v ↦ by
        rw [hs.2, sub_self, add_zero]⟩
  exact ((key _).smul _).add ((key _).smul _)

end IsUniform

omit [DecidableEq V] [DecidableEq E] in
/-- The magnetic terms are symmetric. -/
theorem isAdjoint_magneticOp (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i)) (p : P) :
    IsAdjoint b (S.magneticOp plaq β p) (S.magneticOp plaq β p) := by
  have h1 := S.isAdjoint_wilsonLoop hadj (plaq p).2
  have h2 := (h1.smul (β p)).add (h1.symm.smul (star (β p)))
  rw [star_star, add_comm (star (β p) • _)] at h2
  exact h2

omit [DecidableEq V] [DecidableEq E] in
/-- An operator that commutes with the link variables commutes with the Wilson lines. -/
theorem commute_wilsonLine_of_commute {X : Module.End ℂ M} (hU : ∀ e i j, Commute (S.U e i j) X)
    (hUrev : ∀ e i j, Commute (S.Urev e i j) X) :
    ∀ {x y : V} (p : Λ.Path x y) (i j : n), Commute (S.wilsonLine p i j) X
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact Commute.one_left _
    · exact Commute.zero_left _
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_left _ _ _ fun l _ ↦
      (hU e i l).mul_left (commute_wilsonLine_of_commute hU hUrev p l j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_left _ _ _ fun l _ ↦
      (hUrev e i l).mul_left (commute_wilsonLine_of_commute hU hUrev p l j)

omit [DecidableEq V] [DecidableEq E] in
/-- An operator that commutes with the link variables commutes with the magnetic terms. -/
theorem commute_magneticOp_of_commute {X : Module.End ℂ M} (hU : ∀ e i j, Commute (S.U e i j) X)
    (hUrev : ∀ e i j, Commute (S.Urev e i j) X) (p : P) : Commute (S.magneticOp plaq β p) X :=
  ((Commute.sum_left _ _ _ fun i _ ↦
    commute_wilsonLine_of_commute hU hUrev _ i i).smul_left _).add_left
      ((Commute.sum_left _ _ _ fun i _ ↦
        commute_wilsonLine_of_commute hU hUrev _ i i).smul_left _)

omit [DecidableEq V] in
/-- A magnetic term commutes with the matrix units of the links that the plaquette does not
follow. -/
theorem commute_magneticOp_indexUnit [DecidableEq Z]
    (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
    (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z') {p : P} {e : E}
    (he : e ∉ (plaq p).2.links) (z z' : Z) :
    Commute (S.magneticOp plaq β p) (indexUnit b e z z') := by
  have h1 : ∀ z z', Commute (S.wilsonLoop (plaq p).2) (indexUnit b e z z') := fun z z' ↦
    Commute.sum_left _ _ _ fun i _ ↦
      S.commute_wilsonLine_indexUnit hunit (plaq p).2 he i i z z'
  exact ((h1 z z').smul_left _).add_left
    ((commute_indexUnit_of_isAdjoint (S.isAdjoint_wilsonLoop hadj (plaq p).2) h1 z z').smul_left _)

omit [DecidableEq V] [DecidableEq E] in
/-- **The columns of a magnetic term** have sums of absolute values at most `2 |β_p| (r c)^k`. -/
theorem isColumnBounded_magneticOp {c : ℝ} (hc : 1 ≤ Fintype.card n * c)
    (hU : ∀ e i j, IsColumnBounded b (S.U e i j) c)
    (hUrev : ∀ e i j, IsColumnBounded b (S.Urev e i j) c) {k : ℕ} {β₀ : ℝ} {p : P}
    (hp : 0 < (plaq p).2.length) (hpk : (plaq p).2.length ≤ k) (hβ : ‖β p‖ ≤ β₀) :
    IsColumnBounded b (S.magneticOp plaq β p) (2 * (Fintype.card n * c) ^ k * β₀) := by
  have hc0 : 0 ≤ c := by
    by_contra h
    have h1 : (Fintype.card n : ℝ) * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 h).le
    linarith
  have key : ∀ {x : V} (q : Λ.Path x x), 0 < q.length → q.length ≤ k → ∀ z : ℂ, ‖z‖ ≤ β₀ →
      IsColumnBounded b (z • S.wilsonLoop q) ((Fintype.card n * c) ^ k * β₀) :=
    fun q h0 hk z hz ↦ ((isColumnBounded_wilsonLoop hc0 hU hUrev q h0).smul z).mono (by
      rw [mul_comm]
      exact mul_le_mul (pow_le_pow_right₀ hc hk) hz (norm_nonneg _) (by positivity))
  refine ((key _ hp hpk _ hβ).add (key _ (by rwa [Lattice.Path.length_reverse])
    (by rwa [Lattice.Path.length_reverse]) _ (by rwa [norm_star]))).mono (le_of_eq (by ring))

/-- **A pure gauge theory at strong coupling is weakly coupled** in the sense of
`LGT.IsWeaklyCoupled`. -/
theorem IsUniform.isWeaklyCoupled [Fintype E] [Fintype P] [DecidableEq Z]
    (h : S.IsUniform b ℓ μ ρ η) (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
    (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z') {c : ℝ}
    (hc : 1 ≤ Fintype.card n * c)
    (hU : ∀ i j z, ∑ z' ∈ (ρ (ℓ.U i j) z).support, ‖ρ (ℓ.U i j) z z'‖ ≤ c)
    (hUrev : ∀ i j z, ∑ z' ∈ (ρ (ℓ.Urev i j) z).support, ‖ρ (ℓ.Urev i j) z z'‖ ≤ c)
    (hπ : ∀ i j z z', ρ (ℓ.U i j) z z' ≠ 0 → π z' = π z + a₀) {z₀ : Z} (hπ₀ : π z₀ = 0)
    {φ : Z → ℝ} {Δ : ℝ} (hφ₀ : φ z₀ = 0) (hφ : ∀ z ≠ z₀, Δ ≤ φ z) (hΔ : 0 < Δ) {N k : ℕ}
    (hk : 0 < k) (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k)
    (hN : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ N) {β₀ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ : ∀ p, ‖β p‖ ≤ β₀)
    (hsmall : 2 * (k + 2) * Real.exp 1 * N * (2 * (Fintype.card n * c) ^ k * β₀) < Δ) :
    IsWeaklyCoupled b (S.magneticOp plaq β) (fun p ↦ (plaq p).2.links) φ
      (fun l ↦ Λ.divergence fun e ↦ π (l e)) z₀ (2 * (Fintype.card n * c) ^ k * β₀) Δ N k where
  commute p e he z z' := commute_magneticOp_indexUnit hadj hunit he z z'
  fst_eq p x x' hx := (h.elementsIn_magneticOp hadj hπ p x x' hx).1
  charge_eq p x x' hx := (h.elementsIn_magneticOp hadj hπ p x x' hx).2
  charge_add l C := by
    funext v
    rw [Pi.add_apply, ← Lattice.divergence_add]
    congr 1
    funext e
    by_cases he : e ∈ C <;> simp [he, hπ₀]
  isAdjoint p := isAdjoint_magneticOp hadj p
  isColumnBounded p := isColumnBounded_magneticOp hc
    (fun e i j ↦ h.U_apply e i j ▸ h.isColumnBounded_linkEmb (hU i j) e)
    (fun e i j ↦ h.Urev_apply e i j ▸ h.isColumnBounded_linkEmb (hUrev i j) e) (hp p) (hpk p) (hβ p)
  energy_zero := hφ₀
  le_energy := hφ
  card_le p := (Lattice.Path.card_links_le_length _).trans (hpk p)
  card_filter_le := hN
  gap_pos := hΔ
  card_pos := hk
  zero_le := by positivity
  small := hsmall

end GaugeSystem

end LGT
