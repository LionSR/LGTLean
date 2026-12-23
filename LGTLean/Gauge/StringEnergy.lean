/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Gauge.JordanWigner

/-!
# The energy of a flux string

A string operator `ψ†_x W(p) ψ_y` along a path `p` creates a particle at `x`, removes one at `y`
and puts flux on the links of `p`. In the strong-coupling limit, where the Hamiltonian is the sum
of a mass term `Σ_v m_v N_v` and an electric term `Σ_e C_e`, the string changes the energy by a
fixed amount:

* **mass**: if the local number operator satisfies `N ψ† = ψ† (N + 1)` and `N ψ = ψ (N - 1)` and
  commutes with the Jordan–Wigner string element, then
  `H_m (ψ†_x W ψ_y) = (ψ†_x W ψ_y) (H_m + m_x - m_y)`, an operator identity;
* **flux**: if the electric term `C` of a link and the projection `P₀` onto the link without
  flux satisfy `C U_{ab} P₀ = c U_{ab} P₀`, `C P₀ = 0` and `[C, P₀] = 0`, then on a path whose
  links are followed forwards and are all distinct, `H_E W(p) Π = W(p) H_E Π + c |p| W(p) Π`
  with `Π` the product of the projections `P₀` of the links of the path.

Applied to a state without flux on the path that is an eigenvector of `H_m + H_E`, the string
state is an eigenvector with the energy raised by `m_x - m_y + c |p|`. For the `SU(2)` chain
with links truncated at `j = ½` this is `2m + (3/8) g² l` (`LGT.SU2Chain.H0_string`).

Source: Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 79–83: the string "generates a
particle-antiparticle pair … connected by a flux tube of length `l`. Such configurations will
have an excess of energy of `2m` … plus a flux energy proportional to the string length".

## Main definitions

* `LGT.Lattice.Path.IsForwardSimple` — a path following its links forwards, each once.

## Main results

* `LGT.GaugeSystem.matterNumber_mul_fermionHopping` — the mass term.
* `LGT.GaugeSystem.isLadder_sum_matterEmb_fermionHopping` — the hop shifts the number of
  particles on a set `s` of vertices by `[x ∈ s] - [y ∈ s]` (`LGT.IsLadder`).
* `LGT.GaugeSystem.isPhased_jwStringOn_fermionHopping` — a product `Π_v u_v` of on-site elements
  multiplies the hop by `ζ_x ζ'_y` (`LGT.IsPhased`), the gauge transformation removing a static
  `U(1)` potential of arXiv:1607.08121, lines 1812–1819.
* `LGT.GaugeSystem.electric_mul_wilsonLine_mul_proj` — the electric term.
* `LGT.GaugeSystem.electric_mul_fermionHopping_mul_proj` — the electric term along the string
  operator.
* `LGT.GaugeSystem.strongCoupling_fermionHopping` — the energy of the string state.
* `LGT.GaugeSystem.electric_mul_wilsonLine_mul_proj_of_card`,
  `LGT.GaugeSystem.electric_wilsonLine_of_card`, `LGT.GaugeSystem.electric_wilsonLoop_of_card` —
  the electric term along a Wilson line or loop that follows no link twice, in either direction,
  when the reverse link variable also raises the flux-free state to energy `c`.
-/

open Matrix

namespace LGT

namespace Lattice.Path

variable {V E : Type*} {Λ : Lattice V E} [DecidableEq E]

/-- A path that follows each of its links forwards, and each link at most once. -/
def IsForwardSimple : ∀ {x y : V}, Λ.Path x y → Prop
  | _, _, .nil _ => True
  | _, _, .forward e p => e ∉ p.links ∧ IsForwardSimple p
  | _, _, .backward _ _ => False

theorem links_append : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).links = p.links ∪ q.links
  | _, _, _, .nil _, q => by simp [append, links]
  | _, _, _, .forward e p, q => by
    simp [append, links, links_append p q, Finset.insert_union]
  | _, _, _, .backward e p, q => by
    simp [append, links, links_append p q, Finset.insert_union]

/-- A forward-simple path follows no link twice. -/
theorem IsForwardSimple.card_links : ∀ {x y : V} {p : Λ.Path x y}, p.IsForwardSimple →
    p.links.card = p.length
  | _, _, .nil _, _ => rfl
  | _, _, .forward _ p, hp => by
    rw [links, Finset.card_insert_of_notMem hp.1, IsForwardSimple.card_links hp.2, length]
  | _, _, .backward _ _, hp => hp.elim

/-- Extending a forward-simple path by a new link keeps it forward-simple. -/
theorem IsForwardSimple.append_forward : ∀ {x : V} {e : E} (p : Λ.Path x (Λ.src e)),
    p.IsForwardSimple → e ∉ p.links → (p.append (.forward e (.nil _))).IsForwardSimple
  | _, _, .nil _, _, _ => by simp [append, IsForwardSimple, links]
  | _, e, .forward e' p, hp, he => by
    simp only [links, Finset.mem_insert, not_or] at he
    refine ⟨?_, IsForwardSimple.append_forward p hp.2 he.2⟩
    rw [links_append]
    simp only [links, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false,
      not_or]
    exact ⟨hp.1, Ne.symm he.1⟩
  | _, _, .backward _ _, hp, _ => hp.elim

end Lattice.Path

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- Matter operators commute with the entries of every Wilson line. -/
theorem commute_matterEmb_wilsonLine (v : V) (b : AM v) :
    ∀ {x y : V} (p : Λ.Path x y) (i j : n), Commute (S.matterEmb v b) (S.wilsonLine p i j)
  | _, _, .nil _, i, j => by
    simp only [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      ((S.link_matter_commute e v _ b).symm).mul_right (commute_matterEmb_wilsonLine v b p k j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      ((S.link_matter_commute e v _ b).symm).mul_right (commute_matterEmb_wilsonLine v b p k j)

/-- Link operators of a link not on a path commute with the entries of its Wilson line. -/
theorem commute_linkEmb_wilsonLine [DecidableEq E] {e : E} (a : AL e) :
    ∀ {x y : V} (p : Λ.Path x y), e ∉ p.links → ∀ i j : n,
      Commute (S.linkEmb e a) (S.wilsonLine p i j)
  | _, _, .nil _, _, i, j => by
    simp only [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | _, _, .forward e' p, h, i, j => by
    simp only [Lattice.Path.links, Finset.mem_insert, not_or] at h
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (S.link_commute h.1 _ _).mul_right (commute_linkEmb_wilsonLine a p h.2 k j)
  | _, _, .backward e' p, h, i, j => by
    simp only [Lattice.Path.links, Finset.mem_insert, not_or] at h
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (S.link_commute h.1 _ _).mul_right (commute_linkEmb_wilsonLine a p h.2 k j)

section Strings

variable (τ : ∀ v, AM v)

/-- The entries of a Wilson line commute with the strings. -/
theorem commute_wilsonLine_jwStringOn {x y : V} (p : Λ.Path x y) (i j : n) (s : Finset V) :
    Commute (S.wilsonLine p i j) (S.jwStringOn τ s) :=
  Finset.noncommProd_commute _ _ _ _ fun l _ ↦
    (S.commute_matterEmb_wilsonLine l (τ l) p i j).symm

variable [LinearOrder V] [Fintype V]

/-- The entries of a Wilson line commute with the global creation operators. -/
theorem commute_wilsonLine_jwCreation {x y : V} (p : Λ.Path x y) (i j : n) (z : V) (c : n) :
    Commute (S.wilsonLine p i j) (S.jwCreation τ z c) :=
  (S.commute_wilsonLine_jwStringOn τ p i j _).mul_right
    (S.commute_matterEmb_wilsonLine z _ p i j).symm

/-- The entries of a Wilson line commute with the global annihilation operators. -/
theorem commute_wilsonLine_jwAnnihilation {x y : V} (p : Λ.Path x y) (i j : n) (z : V)
    (c : n) : Commute (S.wilsonLine p i j) (S.jwAnnihilation τ z c) :=
  (S.commute_wilsonLine_jwStringOn τ p i j _).mul_right
    (S.commute_matterEmb_wilsonLine z _ p i j).symm

end Strings

section Mass

variable [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) (N : ∀ v, AM v)

omit [Fintype V] in
theorem commute_matterEmb_jwStringOn (hNτ : ∀ v, Commute (N v) (τ v)) (x : V) (s : Finset V) :
    Commute (S.matterEmb x (N x)) (S.jwStringOn τ s) :=
  Finset.noncommProd_commute _ _ _ _ fun l _ ↦ by
    by_cases h : l = x
    · subst h
      exact (hNτ l).map (S.matterEmb l)
    · exact S.matter_commute (Ne.symm h) _ _

/-- The local number operator moves past a global creation operator, raising by one at its own
vertex. -/
theorem matterNumber_mul_jwCreation (hNτ : ∀ v, Commute (N v) (τ v))
    (hN : ∀ v a, N v * (S.matter v).ψdag a = (S.matter v).ψdag a * (N v + 1)) (x y : V) (a : n) :
    S.matterEmb x (N x) * S.jwCreation τ y a =
      S.jwCreation τ y a * (S.matterEmb x (N x) + if x = y then 1 else 0) := by
  unfold jwCreation creation jwString
  rw [← mul_assoc, (S.commute_matterEmb_jwStringOn τ N hNτ x _).eq, mul_assoc, mul_assoc]
  congr 1
  simp only [Function.comp_apply]
  split_ifs with h
  · subst h
    rw [← map_mul, hN, map_mul, map_add, map_one]
  · rw [(S.matter_commute h _ _).eq, add_zero]

/-- The local number operator moves past a global annihilation operator, lowering by one at its
own vertex. -/
theorem matterNumber_mul_jwAnnihilation (hNτ : ∀ v, Commute (N v) (τ v))
    (hN : ∀ v a, N v * (S.matter v).ψ a = (S.matter v).ψ a * (N v - 1)) (x y : V) (a : n) :
    S.matterEmb x (N x) * S.jwAnnihilation τ y a =
      S.jwAnnihilation τ y a * (S.matterEmb x (N x) - if x = y then 1 else 0) := by
  unfold jwAnnihilation annihilation jwString
  rw [← mul_assoc, (S.commute_matterEmb_jwStringOn τ N hNτ x _).eq, mul_assoc, mul_assoc]
  congr 1
  simp only [Function.comp_apply]
  split_ifs with h
  · subst h
    rw [← map_mul, hN, map_mul, map_sub, map_one]
  · rw [(S.matter_commute h _ _).eq, sub_zero]

/-- **The mass term moves past the string**, shifted by `m_x - m_y`:
`H_m (ψ†_x W ψ_y) = (ψ†_x W ψ_y) (H_m + m_x - m_y)`. -/
theorem matterNumber_mul_fermionHopping (hNτ : ∀ v, Commute (N v) (τ v))
    (hN₁ : ∀ v a, N v * (S.matter v).ψdag a = (S.matter v).ψdag a * (N v + 1))
    (hN₂ : ∀ v a, N v * (S.matter v).ψ a = (S.matter v).ψ a * (N v - 1)) (m : V → 𝕜)
    {x y : V} (p : Λ.Path x y) :
    (∑ v, m v • S.matterEmb v (N v)) * S.fermionHopping τ p =
      S.fermionHopping τ p * ((∑ v, m v • S.matterEmb v (N v)) + algebraMap 𝕜 𝒜 (m x - m y)) := by
  have hterm : ∀ v a b, S.matterEmb v (N v) *
      (S.jwCreation τ x a * (S.wilsonLine p a b * S.jwAnnihilation τ y b)) =
      S.jwCreation τ x a * (S.wilsonLine p a b * S.jwAnnihilation τ y b) *
        (S.matterEmb v (N v) + ((if v = x then 1 else 0) - (if v = y then 1 else 0))) := by
    intro v a b
    have hcr := S.matterNumber_mul_jwCreation τ N hNτ hN₁ v x a
    have han := S.matterNumber_mul_jwAnnihilation τ N hNτ hN₂ v y b
    have hW := (S.commute_matterEmb_wilsonLine v (N v) p a b).eq
    calc S.matterEmb v (N v) * (S.jwCreation τ x a * (S.wilsonLine p a b * S.jwAnnihilation τ y b))
        = (S.matterEmb v (N v) * S.jwCreation τ x a) *
            (S.wilsonLine p a b * S.jwAnnihilation τ y b) := (mul_assoc _ _ _).symm
      _ = S.jwCreation τ x a * (S.wilsonLine p a b * (S.matterEmb v (N v) *
            S.jwAnnihilation τ y b)) + S.jwCreation τ x a * (if v = x then 1 else 0) *
            (S.wilsonLine p a b * S.jwAnnihilation τ y b) := by
          rw [hcr, mul_add, add_mul, mul_assoc (S.jwCreation τ x a),
            ← mul_assoc (S.matterEmb v (N v)), hW, mul_assoc]
      _ = _ := by
          rw [han]
          split_ifs <;> noncomm_ring
  have hv : ∀ v, S.matterEmb v (N v) * S.fermionHopping τ p =
      S.fermionHopping τ p * (S.matterEmb v (N v) + ((if v = x then 1 else 0) -
        (if v = y then 1 else 0))) := by
    intro v
    unfold fermionHopping
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, hterm]
  simp only [Finset.sum_mul, smul_mul_assoc, hv, mul_add, Algebra.algebraMap_eq_smul_one,
    mul_sub, sub_smul, mul_smul_comm, mul_one, mul_ite, mul_zero, smul_add, smul_sub, smul_ite,
    smul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]

/-- **A hop shifts the number of fermions** (appendix B): if the on-site operators `ν_v` satisfy
`[ν, ψ†] = ψ†`, `[ν, ψ] = -ψ` and commute with the string elements, the hop `ψ†_x W(p) ψ_y`
along any path from `x` to `y` shifts `Σ_{v ∈ s} ν_v` by `[x ∈ s] - [y ∈ s]`. For the numbers of
fermions this is `N F = F (N + 1)` and `N B = B (N - 1)` of the source. Source:
arXiv:1607.08121, lines 1768–1797. -/
theorem isLadder_sum_matterEmb_fermionHopping (ν : ∀ v, AM v) (hτ : ∀ v, Commute (ν v) (τ v))
    (hψdag : ∀ v a, IsLadder (ν v) (1 : 𝕜) ((S.matter v).ψdag a))
    (hψ : ∀ v a, IsLadder (ν v) (-1 : 𝕜) ((S.matter v).ψ a)) (s : Finset V) {x y : V}
    (p : Λ.Path x y) :
    IsLadder (∑ v ∈ s, S.matterEmb v (ν v))
      ((if x ∈ s then 1 else 0) + (if y ∈ s then -1 else 0) : 𝕜) (S.fermionHopping τ p) := by
  classical
  have h := S.matterNumber_mul_fermionHopping τ ν hτ
    (fun v a ↦ by simpa using (hψdag v a).mul_eq) (fun v a ↦ by
      simpa [sub_eq_add_neg] using (hψ v a).mul_eq) (fun v ↦ if v ∈ s then 1 else 0) p
  have hs : ∑ v, (if v ∈ s then (1 : 𝕜) else 0) • S.matterEmb v (ν v) =
      ∑ v ∈ s, S.matterEmb v (ν v) := by
    simp [ite_smul, Finset.sum_ite_mem]
  rw [hs, Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_one] at h
  rw [IsLadder, h, add_sub_cancel_left]
  congr 1
  split_ifs <;> ring

/-- **The product of on-site operators multiplies a hop by a phase**: if `u_v ψ† = ζ_v ψ† u_v`,
`u_v ψ = ζ'_v ψ u_v` and `u_v` commutes with the string element, then `Π_v u_v` multiplies the
hop `ψ†_x W(p) ψ_y` by `ζ_x ζ'_y`. For `u_v = u_v^{n_v}` this is `ζ_x ζ'_y = u_x / u_y`, the
gauge transformation removing a static `U(1)` potential. Source: arXiv:1607.08121,
lines 1812–1819. -/
theorem isPhased_jwStringOn_fermionHopping (u : ∀ v, AM v) (ζ ζ' : V → 𝕜)
    (hτ : ∀ v, Commute (u v) (τ v))
    (hψdag : ∀ v a, IsPhased (u v) (ζ v) ((S.matter v).ψdag a))
    (hψ : ∀ v a, IsPhased (u v) (ζ' v) ((S.matter v).ψ a)) {x y : V} (p : Λ.Path x y) :
    IsPhased (S.jwStringOn u Finset.univ) (ζ x * ζ' y) (S.fermionHopping τ p) := by
  have hstr : ∀ t, IsPhased (S.jwStringOn u Finset.univ) (1 : 𝕜) (S.jwStringOn τ t) := fun t ↦
    IsPhased.of_commute (Finset.noncommProd_commute _ _ _ _ fun l _ ↦
      (S.commute_matterEmb_jwStringOn u τ (fun v ↦ (hτ v).symm) l _).symm)
  have hW : ∀ a b, IsPhased (S.jwStringOn u Finset.univ) (1 : 𝕜) (S.wilsonLine p a b) :=
    fun a b ↦ IsPhased.of_commute (Finset.noncommProd_commute _ _ _ _ fun l _ ↦
      (S.commute_matterEmb_wilsonLine l (u l) p a b).symm).symm
  have h := IsPhased.dotProduct_mulVec
    (fun a ↦ (hstr (Finset.univ.filter (· < x))).mul
      (S.isPhased_jwStringOn_matterEmb u (Finset.mem_univ x) (hψdag x a))) hW
    (fun b ↦ (hstr (Finset.univ.filter (· < y))).mul
      (S.isPhased_jwStringOn_matterEmb u (Finset.mem_univ y) (hψ y b)))
  simp only [one_mul] at h
  exact h

end Mass

/-- One step of the induction along a string, in any algebra: if `H U P = U H P + c U P`, `W`
and `Q` commute with `P`, and `H W Q = W H Q + d W Q`, then
`H (U W) (P Q) = U W H (P Q) + (d + c) U W (P Q)`. -/
theorem electric_step {R : Type*} [Ring R] [Algebra 𝕜 R] {H U W P Q : R} {c d : 𝕜}
    (hHU : H * U * P = U * H * P + c • (U * P)) (hWP : W * P = P * W) (hQP : Q * P = P * Q)
    (ih : H * W * Q = W * H * Q + d • (W * Q)) :
    H * (U * W) * (P * Q) = U * W * H * (P * Q) + (d + c) • (U * W * (P * Q)) := by
  have e1 : H * (U * W) * (P * Q) = H * U * P * (W * Q) := by
    calc H * (U * W) * (P * Q) = H * U * (W * P) * Q := by noncomm_ring
      _ = H * U * (P * W) * Q := by rw [hWP]
      _ = H * U * P * (W * Q) := by noncomm_ring
  have e2 : U * H * P * (W * Q) = U * (H * W * Q) * P := by
    calc U * H * P * (W * Q) = U * H * (P * W) * Q := by noncomm_ring
      _ = U * H * (W * P) * Q := by rw [hWP]
      _ = U * (H * W * (P * Q)) := by noncomm_ring
      _ = U * (H * W * (Q * P)) := by rw [hQP]
      _ = U * (H * W * Q) * P := by noncomm_ring
  have e3 : U * P * (W * Q) = U * W * (P * Q) := by
    calc U * P * (W * Q) = U * (P * W) * Q := by noncomm_ring
      _ = U * (W * P) * Q := by rw [hWP]
      _ = U * W * (P * Q) := by noncomm_ring
  have e4 : U * (W * H * Q) * P = U * W * H * (P * Q) := by
    calc U * (W * H * Q) * P = U * W * H * (Q * P) := by noncomm_ring
      _ = U * W * H * (P * Q) := by rw [hQP]
  have e5 : U * (W * Q) * P = U * W * (P * Q) := by
    calc U * (W * Q) * P = U * W * (Q * P) := by noncomm_ring
      _ = U * W * (P * Q) := by rw [hQP]
  rw [e1, hHU, add_mul, e2, ih, smul_mul_assoc, e3, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, e4, e5, add_smul]
  abel

section Flux

variable [DecidableEq E] [Fintype E] (C P₀ : ∀ e, AL e) (c : 𝕜)

/-- The electric term `H_E = Σ_e C_e`. -/
def electric : 𝒜 :=
  ∑ e, S.linkEmb e (C e)

/-- The product of the projections `P₀` of a set of links. -/
def fluxFree (s : Finset E) : 𝒜 :=
  s.noncommProd (fun e ↦ S.linkEmb e (P₀ e)) fun _ _ _ _ h ↦ S.link_commute h _ _

omit [DecidableEq E] [Fintype E] in
theorem commute_linkEmb_fluxFree {e : E} (a : AL e) {s : Finset E} (he : e ∉ s) :
    Commute (S.linkEmb e a) (S.fluxFree P₀ s) :=
  Finset.noncommProd_commute _ _ _ _ fun e' he' ↦
    S.link_commute (by rintro rfl; exact he he') _ _

omit [DecidableEq E] [Fintype E] in
theorem commute_matterEmb_fluxFree {v : V} (b : AM v) (s : Finset E) :
    Commute (S.matterEmb v b) (S.fluxFree P₀ s) :=
  Finset.noncommProd_commute _ _ _ _ fun e _ ↦ (S.link_matter_commute e v _ b).symm

omit [Fintype E] in
theorem fluxFree_insert {e : E} {s : Finset E} (he : e ∉ s) :
    S.fluxFree P₀ (insert e s) = S.linkEmb e (P₀ e) * S.fluxFree P₀ s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ he

omit [DecidableEq E] in
/-- **One link of a string**: if an operator `u` of the link `e` satisfies `C u P₀ = c u P₀`
and `C P₀ = 0`, then `H_E u P₀ = u H_E P₀ + c u P₀`, the operators acting on the link `e`. -/
theorem electric_mul_linkEmb_mul_proj (hCP₀ : ∀ e, C e * P₀ e = 0) (e : E) {u : AL e}
    (hu : C e * u * P₀ e = c • (u * P₀ e)) :
    S.electric C * S.linkEmb e u * S.linkEmb e (P₀ e) =
      S.linkEmb e u * S.electric C * S.linkEmb e (P₀ e) +
        c • (S.linkEmb e u * S.linkEmb e (P₀ e)) := by
  classical
  have hsplit : S.electric C = S.linkEmb e (C e) + ∑ e' ∈ Finset.univ.erase e,
      S.linkEmb e' (C e') := by
    rw [electric, ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have hrest : (∑ e' ∈ Finset.univ.erase e, S.linkEmb e' (C e')) * S.linkEmb e u =
      S.linkEmb e u * ∑ e' ∈ Finset.univ.erase e, S.linkEmb e' (C e') :=
    (Commute.sum_left _ _ _ fun e' he' ↦ S.link_commute (Finset.ne_of_mem_erase he') _ _).eq
  have hU : S.linkEmb e (C e) * S.linkEmb e u * S.linkEmb e (P₀ e) =
      c • (S.linkEmb e u * S.linkEmb e (P₀ e)) := by
    rw [← map_mul, ← map_mul, hu, map_smul, map_mul]
  have hCP' : S.linkEmb e (C e) * S.linkEmb e (P₀ e) = 0 := by
    rw [← map_mul, hCP₀, map_zero]
  rw [hsplit, add_mul, add_mul, hU, hrest, mul_add, add_mul, mul_assoc (S.linkEmb e u)
    (S.linkEmb e (C e)), hCP', mul_zero, zero_add, mul_assoc (S.linkEmb e u)]
  abel

/-- **The electric term along a string**: on a path following distinct links forwards,
`H_E W(p)_{ij} Π = W(p)_{ij} H_E Π + c |p| W(p)_{ij} Π`, where `Π` projects every link of the
path onto the flux-free state. -/
theorem electric_mul_wilsonLine_mul_proj
    (hCU : ∀ e a b, C e * (S.link e).U a b * P₀ e = c • ((S.link e).U a b * P₀ e))
    (hCP₀ : ∀ e, C e * P₀ e = 0) (hCP : ∀ e, Commute (C e) (P₀ e)) :
    ∀ {x y : V} (p : Λ.Path x y), p.IsForwardSimple → ∀ i j : n,
      S.electric C * S.wilsonLine p i j * S.fluxFree P₀ p.links =
        S.wilsonLine p i j * S.electric C * S.fluxFree P₀ p.links +
          (c * p.length) • (S.wilsonLine p i j * S.fluxFree P₀ p.links)
  | _, _, .nil _, _, i, j => by
    simp only [wilsonLine_nil, Matrix.one_apply, Lattice.Path.length, Nat.cast_zero, mul_zero,
      zero_smul, add_zero]
    split_ifs <;> simp
  | _, _, .forward e p, hp, i, j => by
    obtain ⟨he, hp⟩ := hp
    have ih := electric_mul_wilsonLine_mul_proj hCU hCP₀ hCP p hp
    simp only [wilsonLine_forward, Matrix.mul_apply, Lattice.Path.links, Lattice.Path.length,
      S.fluxFree_insert P₀ he, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hWP : S.wilsonLine p k j * S.linkEmb e (P₀ e) = S.linkEmb e (P₀ e) * S.wilsonLine p k j :=
      (S.commute_linkEmb_wilsonLine (P₀ e) p he k j).symm.eq
    have hQP : S.fluxFree P₀ p.links * S.linkEmb e (P₀ e) =
        S.linkEmb e (P₀ e) * S.fluxFree P₀ p.links :=
      (S.commute_linkEmb_fluxFree P₀ (P₀ e) he).symm.eq
    have hHU : S.electric C * S.U e i k * S.linkEmb e (P₀ e) =
        S.U e i k * S.electric C * S.linkEmb e (P₀ e) + c • (S.U e i k * S.linkEmb e (P₀ e)) :=
      S.electric_mul_linkEmb_mul_proj C P₀ c hCP₀ e (hCU e i k)
    rw [electric_step hHU hWP hQP (ih k j)]
    congr 2
    push_cast
    ring
  | _, _, .backward _ _, hp, _, _ => hp.elim

/-- **The electric term along a Wilson line that follows no link twice**, in either direction:
if also `C U'_{ab} P₀ = c U'_{ab} P₀` for the reverse link variable, then on a path whose links
are distinct, `H_E W(p)_{ij} Π = W(p)_{ij} H_E Π + c |p| W(p)_{ij} Π`, where `Π` projects every
link of the path onto the flux-free state. Source: arXiv:1503.02312v2, lines 1106–1157. -/
theorem electric_mul_wilsonLine_mul_proj_of_card
    (hCU : ∀ e a b, C e * (S.link e).U a b * P₀ e = c • ((S.link e).U a b * P₀ e))
    (hCUrev : ∀ e a b, C e * (S.link e).Urev a b * P₀ e = c • ((S.link e).Urev a b * P₀ e))
    (hCP₀ : ∀ e, C e * P₀ e = 0) :
    ∀ {x y : V} (p : Λ.Path x y), p.links.card = p.length → ∀ i j : n,
      S.electric C * S.wilsonLine p i j * S.fluxFree P₀ p.links =
        S.wilsonLine p i j * S.electric C * S.fluxFree P₀ p.links +
          (c * p.length) • (S.wilsonLine p i j * S.fluxFree P₀ p.links)
  | _, _, .nil _, _, i, j => by
    simp only [wilsonLine_nil, Matrix.one_apply, Lattice.Path.length, Nat.cast_zero, mul_zero,
      zero_smul, add_zero]
    split_ifs <;> simp
  | _, _, .forward e p, hp, i, j => by
    obtain ⟨he, hp⟩ := Lattice.Path.notMem_links_of_card p e hp
    have ih := electric_mul_wilsonLine_mul_proj_of_card hCU hCUrev hCP₀ p hp
    simp only [wilsonLine_forward, Matrix.mul_apply, Lattice.Path.links, Lattice.Path.length,
      S.fluxFree_insert P₀ he, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hHU : S.electric C * S.U e i k * S.linkEmb e (P₀ e) =
        S.U e i k * S.electric C * S.linkEmb e (P₀ e) + c • (S.U e i k * S.linkEmb e (P₀ e)) :=
      S.electric_mul_linkEmb_mul_proj C P₀ c hCP₀ e (hCU e i k)
    rw [electric_step hHU (S.commute_linkEmb_wilsonLine (P₀ e) p he k j).symm.eq
      (S.commute_linkEmb_fluxFree P₀ (P₀ e) he).symm.eq (ih k j)]
    congr 2
    push_cast
    ring
  | _, _, .backward e p, hp, i, j => by
    obtain ⟨he, hp⟩ := Lattice.Path.notMem_links_of_card p e hp
    have ih := electric_mul_wilsonLine_mul_proj_of_card hCU hCUrev hCP₀ p hp
    simp only [wilsonLine_backward, Matrix.mul_apply, Lattice.Path.links, Lattice.Path.length,
      S.fluxFree_insert P₀ he, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hHU : S.electric C * S.Urev e i k * S.linkEmb e (P₀ e) =
        S.Urev e i k * S.electric C * S.linkEmb e (P₀ e) +
          c • (S.Urev e i k * S.linkEmb e (P₀ e)) :=
      S.electric_mul_linkEmb_mul_proj C P₀ c hCP₀ e (hCUrev e i k)
    rw [electric_step hHU (S.commute_linkEmb_wilsonLine (P₀ e) p he k j).symm.eq
      (S.commute_linkEmb_fluxFree P₀ (P₀ e) he).symm.eq (ih k j)]
    congr 2
    push_cast
    ring

section Hopping

variable [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)

omit [DecidableEq E] [Fintype E] in
theorem commute_linkEmb_jwString {e : E} (a : AL e) (y : V) :
    Commute (S.linkEmb e a) (S.jwString τ y) := by
  unfold jwString jwStringOn
  exact Finset.noncommProd_commute _ _ _ _ fun _ _ ↦ S.link_matter_commute e _ a _

omit [DecidableEq E] in
theorem commute_electric_jwCreation (y : V) (b : n) :
    Commute (S.electric C) (S.jwCreation τ y b) :=
  Commute.sum_left _ _ _ fun e _ ↦
    (S.commute_linkEmb_jwString τ (C e) y).mul_right (S.link_matter_commute e y _ _)

omit [DecidableEq E] in
theorem commute_electric_jwAnnihilation (y : V) (b : n) :
    Commute (S.electric C) (S.jwAnnihilation τ y b) :=
  Commute.sum_left _ _ _ fun e _ ↦
    (S.commute_linkEmb_jwString τ (C e) y).mul_right (S.link_matter_commute e y _ _)

omit [DecidableEq E] [Fintype E] in
theorem commute_fluxFree_jwAnnihilation (s : Finset E) (y : V) (b : n) :
    Commute (S.fluxFree P₀ s) (S.jwAnnihilation τ y b) := by
  unfold fluxFree
  exact (Finset.noncommProd_commute _ _ _ _ fun e _ ↦
    ((S.commute_linkEmb_jwString τ (P₀ e) y).mul_right (S.link_matter_commute e y _ _)).symm).symm

/-- **The electric term along the string operator**: `H_E S Π = S H_E Π + c |p| S Π` for
`S = ψ†_x W(p) ψ_y` on a path following distinct links forwards. -/
theorem electric_mul_fermionHopping_mul_proj
    (hCU : ∀ e a b, C e * (S.link e).U a b * P₀ e = c • ((S.link e).U a b * P₀ e))
    (hCP₀ : ∀ e, C e * P₀ e = 0) (hCP : ∀ e, Commute (C e) (P₀ e)) {x y : V} (p : Λ.Path x y)
    (hp : p.IsForwardSimple) :
    S.electric C * S.fermionHopping τ p * S.fluxFree P₀ p.links =
      S.fermionHopping τ p * S.electric C * S.fluxFree P₀ p.links +
        (c * p.length) • (S.fermionHopping τ p * S.fluxFree P₀ p.links) := by
  unfold fermionHopping
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hW := S.electric_mul_wilsonLine_mul_proj C P₀ c hCU hCP₀ hCP p hp a b
  have h1 := (S.commute_electric_jwCreation C τ x a).eq
  have h2 := (S.commute_electric_jwAnnihilation C τ y b).eq
  have h3 := (S.commute_fluxFree_jwAnnihilation P₀ τ p.links y b).eq
  set H := S.electric C
  set ψd := S.jwCreation τ x a
  set ψ := S.jwAnnihilation τ y b
  set W := S.wilsonLine p a b
  set Q2 := S.fluxFree P₀ p.links
  calc H * (ψd * (W * ψ)) * Q2 = ψd * (H * W * Q2) * ψ := by
        rw [← mul_assoc H, h1]
        calc ψd * H * (W * ψ) * Q2 = ψd * (H * W) * (ψ * Q2) := by noncomm_ring
          _ = ψd * (H * W) * (Q2 * ψ) := by rw [h3]
          _ = ψd * (H * W * Q2) * ψ := by noncomm_ring
    _ = ψd * (W * H * Q2) * ψ + (c * p.length) • (ψd * (W * Q2) * ψ) := by
        rw [hW, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    _ = _ := by
        congr 1
        · calc ψd * (W * H * Q2) * ψ = ψd * W * H * (Q2 * ψ) := by noncomm_ring
            _ = ψd * W * H * (ψ * Q2) := by rw [h3]
            _ = ψd * W * (H * ψ) * Q2 := by noncomm_ring
            _ = ψd * (W * ψ) * H * Q2 := by rw [h2]; noncomm_ring
        · congr 1
          calc ψd * (W * Q2) * ψ = ψd * W * (Q2 * ψ) := by noncomm_ring
            _ = ψd * W * (ψ * Q2) := by rw [h3]
            _ = ψd * (W * ψ) * Q2 := by noncomm_ring

end Hopping

end Flux

section Vector

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M]
  (S' : GaugeSystem Λ D AL AM (Module.End 𝕜 M)) [LinearOrder V] [Fintype V] [DecidableEq E]
  [Fintype E] (τ N : ∀ v, AM v) (C P₀ : ∀ e, AL e) (c : 𝕜) (m : V → 𝕜)

/-- **The energy of a string state.** Let `ω` be an eigenvector of the strong-coupling
Hamiltonian `H₀ = Σ_v m_v N_v + Σ_e C_e` with energy `E₀`, without flux on the links of a path
`p` from `x` to `y` that follows distinct links forwards. Then `S ω = ψ†_x W(p) ψ_y ω` is an
eigenvector with energy `E₀ + m_x - m_y + c |p|`: the particle and the hole cost `m_x - m_y`,
and every link of the string the electric energy `c` of one flux quantum. Source:
arXiv:1505.04441, lines 79–83. -/
theorem strongCoupling_fermionHopping (hNτ : ∀ v, Commute (N v) (τ v))
    (hN₁ : ∀ v a, N v * (S'.matter v).ψdag a = (S'.matter v).ψdag a * (N v + 1))
    (hN₂ : ∀ v a, N v * (S'.matter v).ψ a = (S'.matter v).ψ a * (N v - 1))
    (hCU : ∀ e a b, C e * (S'.link e).U a b * P₀ e = c • ((S'.link e).U a b * P₀ e))
    (hCP₀ : ∀ e, C e * P₀ e = 0) (hCP : ∀ e, Commute (C e) (P₀ e)) {x y : V} (p : Λ.Path x y)
    (hp : p.IsForwardSimple) (ω : M) (E₀ : 𝕜)
    (hω : ((∑ v, m v • S'.matterEmb v (N v)) + S'.electric C) ω = E₀ • ω)
    (hQ : S'.fluxFree P₀ p.links ω = ω) :
    ((∑ v, m v • S'.matterEmb v (N v)) + S'.electric C) (S'.fermionHopping τ p ω) =
      (E₀ + (m x - m y) + c * p.length) • S'.fermionHopping τ p ω := by
  have hm := LinearMap.congr_fun (S'.matterNumber_mul_fermionHopping τ N hNτ hN₁ hN₂ m p) ω
  have he := LinearMap.congr_fun
    (S'.electric_mul_fermionHopping_mul_proj C P₀ c τ hCU hCP₀ hCP p hp) ω
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, hQ,
    Module.algebraMap_end_apply] at hm he
  have h0 : S'.fermionHopping τ p ((∑ v, m v • S'.matterEmb v (N v)) ω) +
      S'.fermionHopping τ p (S'.electric C ω) = E₀ • S'.fermionHopping τ p ω := by
    rw [← map_add, ← LinearMap.add_apply, hω, map_smul]
  rw [LinearMap.add_apply, hm, he, map_add, map_smul, add_smul, add_smul, ← h0]
  abel

end Vector

section LoopVector

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M]
  (S' : GaugeSystem Λ D AL AM (Module.End 𝕜 M)) [DecidableEq E] [Fintype E] (C P₀ : ∀ e, AL e)
  (c : 𝕜)

/-- **The energy of a flux tube.** Let `ω` be an eigenvector of the electric term `H_E` with
energy `E₀`, without flux on the links of a path `p` that follows no link twice. Then every entry
`W(p)_{ij} ω` of the Wilson line applied to `ω` is an eigenvector of `H_E` with energy
`E₀ + c |p|`: every link of the tube carries the electric energy `c` of one flux quantum.
Source: arXiv:1503.02312v2, lines 1131–1157, `E₀ |R₀⟩ = H_E |R₀⟩ = (g²/2) C₂ R |R₀⟩`. -/
theorem electric_wilsonLine_of_card
    (hCU : ∀ e a b, C e * (S'.link e).U a b * P₀ e = c • ((S'.link e).U a b * P₀ e))
    (hCUrev : ∀ e a b, C e * (S'.link e).Urev a b * P₀ e = c • ((S'.link e).Urev a b * P₀ e))
    (hCP₀ : ∀ e, C e * P₀ e = 0) {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length)
    (i j : n) (ω : M) (E₀ : 𝕜) (hω : S'.electric C ω = E₀ • ω)
    (hQ : S'.fluxFree P₀ p.links ω = ω) :
    S'.electric C (S'.wilsonLine p i j ω) = (E₀ + c * p.length) • S'.wilsonLine p i j ω := by
  have h := LinearMap.congr_fun
    (S'.electric_mul_wilsonLine_mul_proj_of_card C P₀ c hCU hCUrev hCP₀ p hp i j) ω
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, hQ, hω,
    map_smul] at h
  rw [h, add_smul]

/-- **The energy of a Wilson loop.** On a closed path that follows no link twice, the Wilson loop
applied to an eigenvector `ω` of `H_E` without flux on the path is an eigenvector of `H_E` with
energy `E₀ + c |p|`. Source: arXiv:1503.02312v2, lines 1106–1131 (`N` excited links cost
`N (g²/2) C₂`). -/
theorem electric_wilsonLoop_of_card
    (hCU : ∀ e a b, C e * (S'.link e).U a b * P₀ e = c • ((S'.link e).U a b * P₀ e))
    (hCUrev : ∀ e a b, C e * (S'.link e).Urev a b * P₀ e = c • ((S'.link e).Urev a b * P₀ e))
    (hCP₀ : ∀ e, C e * P₀ e = 0) {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length)
    (ω : M) (E₀ : 𝕜) (hω : S'.electric C ω = E₀ • ω) (hQ : S'.fluxFree P₀ p.links ω = ω) :
    S'.electric C (S'.wilsonLoop p ω) = (E₀ + c * p.length) • S'.wilsonLoop p ω := by
  simp only [wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    S'.electric_wilsonLine_of_card C P₀ c hCU hCUrev hCP₀ p hp i i ω E₀ hω hQ

end LoopVector

end GaugeSystem

end LGT
