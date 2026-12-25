/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Contraction
import LGTLean.Reduction.EnergyDensityProduct

/-!
# The energy density of a truncated lattice gauge theory in a representation basis

Let a gauge system with untruncated links and fermions act on a space with a basis of pairs `(y, z)`
of a configuration `y` of the matter and of a label `z e` for every link, such as the states
`|j, m, m'⟩` of the representation basis. Let every link carry the matrix units `|z⟩⟨z'|` of its
label, and let the entries of the link variable change a level `n(z)`, such as the spin `2 j`, by at
most one. The magnetic and hopping terms

`Σ_p (β_p tr W_p + h.c.) + Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`

are then a sum of bounded terms local in the links, one for every plaquette and every link
(`LGT.GaugeSystem.interactionOp`): if no plaquette follows a link twice, every term changes the
level of a link by at most one, and it commutes with the matrix units of the links it does not
contain (`LGT.GaugeSystem.isLocal_interactionOp`). The Jordan–Wigner strings act on the vertices and
do not matter.

Hence the truncation error of the ground state energy per link does not depend on the volume, for
every diagonal term `d` that decreases by at least `G ≥ 4 v` when a label of level larger than `L`
is replaced by the reference label (`LGT.GaugeSystem.groundEnergy_interactionOp_sub_le`), with

`v ≥ 2 r Σ_{p ∋ e} |β_p| + 2 r² |t_e|`

at every link, `r` the dimension of the representation of the link variable.

Sources of the terms: arXiv:1409.3085v2, `Hint`, `mag`; arXiv:1503.02312v2, lines 450–530. The bound
is the library's own.

## Main definitions

* `LGT.GaugeSystem.interactionOp` — the terms of the plaquettes and the links.
* `LGT.GaugeSystem.linkSupport` — the links on which a term acts.

## Main results

* `LGT.GaugeSystem.isBanded_wilsonLine` — a path that follows no link twice changes the level of a
  link by at most one.
* `LGT.GaugeSystem.isLocal_interactionOp` — the terms are local.
* `LGT.GaugeSystem.groundEnergy_interactionOp_sub_le` — **the truncation error of the ground state
  energy per link does not depend on the volume**.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace GaugeSystem

open FluxTail

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} [DecidableEq E]
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {Y Z M : Type*}
  [DecidableEq Z] [AddCommGroup M] [Module ℂ M] {b : Module.Basis (Y × (E → Z)) ℂ M}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) {lev : Z → ℕ}

/-! ### Wilson lines -/

section WilsonLine

variable (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z')

include hunit

/-- A Wilson line commutes with the matrix units of the links it does not follow. -/
theorem commute_wilsonLine_indexUnit {e : E} {x y : V} (p : Λ.Path x y) (he : e ∉ p.links) (i j : n)
    (z z' : Z) : Commute (S.wilsonLine p i j) (indexUnit b e z z') := by
  obtain ⟨a, ha⟩ := hunit e z z'
  exact ha ▸ (S.commute_linkEmb_wilsonLine a p he i j).symm

variable (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
  (hU : ∀ e i j, IsBanded b (fun x ↦ lev (x.2 e)) 1 (S.U e i j))

include hadj hU

/-- **A path that follows no link twice changes the level of a link by at most one.** -/
theorem isBanded_wilsonLine (e : E) : ∀ {x y : V} (p : Λ.Path x y), p.links.card = p.length →
    ∀ i j, IsBanded b (fun x ↦ lev (x.2 e)) 1 (S.wilsonLine p i j)
  | _, _, .nil v, _, i, j => by
    have h : e ∉ (.nil v : Λ.Path v v).links := by simp [Lattice.Path.links]
    exact (IsBanded.of_commute_indexUnit (S.commute_wilsonLine_indexUnit hunit _ h i j) lev).mono
      zero_le_one
  | _, _, .forward e' p, hp, i, j => by
    rw [Lattice.Path.links, Lattice.Path.length] at hp
    obtain ⟨he, hp⟩ := Lattice.Path.notMem_links_of_card p e' hp
    rw [wilsonLine_forward, mul_apply]
    refine IsBanded.sum _ fun k _ ↦ ?_
    by_cases hee : e = e'
    · subst hee
      exact (hU e i k).mul
        (IsBanded.of_commute_indexUnit (S.commute_wilsonLine_indexUnit hunit p he k j) lev)
    · refine IsBanded.mul (c := 0) (IsBanded.of_commute_indexUnit (fun z z' ↦ ?_) lev)
        (isBanded_wilsonLine e p hp k j)
      obtain ⟨a, ha⟩ := hunit e z z'
      exact ha ▸ (S.link_commute (Ne.symm hee) _ _)
  | _, _, .backward e' p, hp, i, j => by
    rw [Lattice.Path.links, Lattice.Path.length] at hp
    obtain ⟨he, hp⟩ := Lattice.Path.notMem_links_of_card p e' hp
    rw [wilsonLine_backward, mul_apply]
    refine IsBanded.sum _ fun k _ ↦ ?_
    by_cases hee : e = e'
    · subst hee
      exact ((hU e k i).of_isAdjoint (hadj e i k).symm).mul
        (IsBanded.of_commute_indexUnit (S.commute_wilsonLine_indexUnit hunit p he k j) lev)
    · refine IsBanded.mul (c := 0) (IsBanded.of_commute_indexUnit (fun z z' ↦ ?_) lev)
        (isBanded_wilsonLine e p hp k j)
      obtain ⟨a, ha⟩ := hunit e z z'
      exact ha ▸ (S.link_commute (Ne.symm hee) _ _)

end WilsonLine

/-! ### The magnetic and hopping terms -/

variable [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) {P : Type*} {plaq : P → Σ x : V, Λ.Path x x}
  {β : P → ℂ} {t : E → ℂ}

omit [DecidableEq E] in
variable (plaq β t) in
/-- **The magnetic and hopping terms**, `β_p tr W_p + h.c.` for every plaquette `p` and
`t_e ψ†_{src e} U_e ψ_{dst e} + h.c.` for every link `e`. -/
def interactionOp : P ⊕ E → Module.End ℂ M :=
  Sum.elim (fun p ↦ β p • S.wilsonLoop (plaq p).2 + star (β p) • S.wilsonLoop (plaq p).2.reverse)
    fun e ↦ t e • S.fermionHopping τ (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
      star (t e) • S.fermionHopping τ
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))

omit [DecidableEq E] in
/-- The sum of the terms, in the form of the Hamiltonian with both orientations. -/
theorem sum_interactionOp [Fintype E] [Fintype P] : ∑ k, S.interactionOp τ plaq β t k =
    ∑ p, (β p • S.wilsonLoop (plaq p).2 + star (β p) • S.wilsonLoop (plaq p).2.reverse) +
      (∑ e, t e • S.fermionHopping τ (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
        ∑ e, star (t e) • S.fermionHopping τ
          (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

omit [LinearOrder V] [Fintype V] in
variable (plaq) in
/-- **The links on which a term acts**: those of the plaquette, or the link itself. -/
def linkSupport : P ⊕ E → Finset E :=
  Sum.elim (fun p ↦ (plaq p).2.links) fun e ↦ {e}

variable {S τ} (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
  (hτ : ∀ v, IsAdjoint b (S.matterEmb v (τ v)) (S.matterEmb v (τ v)))
  (hψ : ∀ v a, IsAdjoint b (S.creation v a) (S.annihilation v a))

include hadj hτ hψ

/-- The hopping term of a link commutes with the matrix units of the other links. -/
theorem commute_interactionOp_indexUnit
    (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z') {k : P ⊕ E} {e : E}
    (he : e ∉ linkSupport plaq k) (z z' : Z) :
    Commute (S.interactionOp τ plaq β t k) (indexUnit b e z z') := by
  have key : ∀ {A B : Module.End ℂ M}, IsAdjoint b A B →
      (∀ z z', Commute A (indexUnit b e z z')) → ∀ c : ℂ,
        Commute (c • A + star c • B) (indexUnit b e z z') := fun hAB hA c ↦
    ((hA z z').smul_left c).add_left ((commute_indexUnit_of_isAdjoint hAB hA z z').smul_left _)
  cases k with
  | inl p =>
    exact key (S.isAdjoint_wilsonLoop hadj (plaq p).2) (fun z z' ↦ Commute.sum_left _ _ _ fun i _ ↦
      S.commute_wilsonLine_indexUnit hunit (plaq p).2 he i i z z') (β p)
  | inr e' =>
    refine key (S.isAdjoint_fermionHopping hτ hψ hadj _) (fun z z' ↦ ?_) (t e')
    obtain ⟨a, ha⟩ := hunit e z z'
    rw [← ha]
    refine Commute.symm (Commute.sum_right _ _ _ fun i _ ↦
      (S.commute_linkEmb_jwCreation e a _ i).mul_right (Commute.sum_right _ _ _ fun j _ ↦
        (S.commute_linkEmb_wilsonLine a _ ?_ i j).mul_right
          (S.commute_linkEmb_jwAnnihilation e a _ j)))
    simpa [Lattice.Path.links, linkSupport] using he

/-- **A term changes the level of a link by at most one**, if no plaquette follows a link twice. -/
theorem isBanded_interactionOp (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z')
    (hU : ∀ e i j, IsBanded b (fun x ↦ lev (x.2 e)) 1 (S.U e i j))
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (k : P ⊕ E) (e : E) :
    IsBanded b (fun x ↦ lev (x.2 e)) 1 (S.interactionOp τ plaq β t k) := by
  have key : ∀ {A B : Module.End ℂ M}, IsAdjoint b A B →
      IsBanded b (fun x ↦ lev (x.2 e)) 1 A → ∀ c : ℂ,
        IsBanded b (fun x ↦ lev (x.2 e)) 1 (c • A + star c • B) := fun hAB hA c ↦
    (hA.smul c).add ((hA.of_isAdjoint hAB).smul _)
  cases k with
  | inl p =>
    exact key (S.isAdjoint_wilsonLoop hadj (plaq p).2)
      (IsBanded.sum _ fun i _ ↦ S.isBanded_wilsonLine hunit hadj hU e (plaq p).2 (hp p) i i) (β p)
  | inr e' =>
    refine key (S.isAdjoint_fermionHopping hτ hψ hadj _) ?_ (t e')
    have h1 : ∀ i, IsBanded b (fun x ↦ lev (x.2 e)) 0 (S.jwCreation τ (Λ.src e') i) := fun i ↦
      IsBanded.of_commute_indexUnit (fun z z' ↦ by
        obtain ⟨a, ha⟩ := hunit e z z'
        exact ha ▸ (S.commute_linkEmb_jwCreation e a _ i).symm) lev
    have h2 : ∀ i, IsBanded b (fun x ↦ lev (x.2 e)) 0 (S.jwAnnihilation τ (Λ.dst e') i) := fun i ↦
      IsBanded.of_commute_indexUnit (fun z z' ↦ by
        obtain ⟨a, ha⟩ := hunit e z z'
        exact ha ▸ (S.commute_linkEmb_jwAnnihilation e a _ i).symm) lev
    exact IsBanded.sum _ fun i _ ↦ (h1 i).mul (c' := 1) (IsBanded.sum _ fun j _ ↦
      (S.isBanded_wilsonLine hunit hadj hU e _
        (by simp [Lattice.Path.links, Lattice.Path.length]) i j).mul (h2 j))

variable (hinv : ∀ e, (S.link e).IsInvertible) (hJ : ∀ v, (S.matter v).IsJWString (τ v))
  (hc : ∀ v, (S.matter v).IsCAR)

include hinv hJ hc

omit [DecidableEq E] [DecidableEq Z] in
/-- The norms of the terms: `2 r |β_p|` for a plaquette and `2 r² |t_e|` for a link, `r` the
dimension of the representation of the link variable. -/
theorem isBoundedBy_interactionOp (k : P ⊕ E) : IsBoundedBy b (S.interactionOp τ plaq β t k)
    (Sum.elim (fun p ↦ 2 * Fintype.card n * ‖β p‖) (fun e ↦ 2 * Fintype.card n ^ 2 * ‖t e‖) k) := by
  cases k with
  | inl p =>
    have h := ((S.isBoundedBy_wilsonLoop hadj hinv (plaq p).2).smul (β p)).add
      ((S.isBoundedBy_wilsonLoop hadj hinv (plaq p).2.reverse).smul (star (β p)))
    convert h using 1
    · rfl
    · rw [norm_star, Sum.elim_inl]
      ring
  | inr e =>
    have h := ((S.isBoundedBy_fermionHopping hτ hψ hJ hc hadj hinv
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))).smul (t e)).add
      ((S.isBoundedBy_fermionHopping hτ hψ hJ hc hadj hinv
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))).smul (star (t e)))
    convert h using 1
    · rfl
    · rw [norm_star, Sum.elim_inr]
      ring

variable [DecidableEq (Y × (E → Z))] {z₀ : Z}

/-- **The magnetic and hopping terms are local in the links**, seen from the operators `|0⟩⟨z|` of
the links. -/
theorem isLocal_interactionOp (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z')
    (hU : ∀ e i j, IsBanded b (fun x ↦ lev (x.2 e)) 1 (S.U e i j)) (h0 : lev z₀ = 0)
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) :
    (Resets.ofProd (Y := Y) z₀).IsLocal (fun k ↦ extend b (S.interactionOp τ plaq β t k))
      (linkSupport plaq) fun e x ↦ lev (x.2 e) :=
  isLocal_extend (isBoundedBy_interactionOp hadj hτ hψ hinv hJ hc) h0
    (isBanded_interactionOp hadj hτ hψ hunit hU hp)
    fun _ _ he ↦ commute_interactionOp_indexUnit hadj hτ hψ hunit he

omit [DecidableEq (Y × (E → Z))] in
/-- **The truncation error of the ground state energy per link does not depend on the volume**, for
a gauge theory with fermions in a representation basis. Let `d` decrease by at least `G` when a
label of level larger than `L` is replaced by the reference label, let no plaquette follow a link
twice, and let `2 r Σ_{p ∋ e} |β_p| + 2 r² |t_e| ≤ v` for every link, `4 v ≤ G`. The ground state
energy with the levels `≤ L + w` exceeds that without truncation by at most
`|E| 4 v (4 v / G)^w`. -/
theorem groundEnergy_interactionOp_sub_le [Fintype E] [Fintype P]
    (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z')
    (hU : ∀ e i j, IsBanded b (fun x ↦ lev (x.2 e)) 1 (S.U e i j)) (h0 : lev z₀ = 0)
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) {d : Y × (E → Z) → ℝ} {d₀ : ℝ}
    (hd0 : ∀ x, d₀ ≤ d x) {L w : ℕ} {γ v : ℝ} (hv0 : 0 < v)
    (hd : ∀ e x, L < lev (x.2 e) → d (x.1, Function.update x.2 e z₀) + γ ≤ d x)
    (hv : ∀ e, 2 * Fintype.card n * ∑ p with e ∈ (plaq p).2.links, ‖β p‖ +
      2 * Fintype.card n ^ 2 * ‖t e‖ ≤ v) (hG : 4 * v ≤ γ) [Nonempty Y] :
    groundEnergyOn b (diagOp b d + ∑ k, S.interactionOp τ plaq β t k) Set.univ ≤
        groundEnergyOn b (diagOp b d + ∑ k, S.interactionOp τ plaq β t k)
          {x | ∀ e, lev (x.2 e) ≤ L + w} ∧
      groundEnergyOn b (diagOp b d + ∑ k, S.interactionOp τ plaq β t k)
          {x | ∀ e, lev (x.2 e) ≤ L + w} ≤
        groundEnergyOn b (diagOp b d + ∑ k, S.interactionOp τ plaq β t k) Set.univ +
          Fintype.card E * (4 * v * (4 * v / γ) ^ w) := by
  classical
  have hb := isBoundedBy_interactionOp (plaq := plaq) (β := β) (t := t) hadj hτ hψ hinv hJ hc
  simp only [groundEnergyOn_eq (IsBoundedBy.sum Finset.univ fun k _ ↦ hb k)]
  rw [extend_sum _ fun k _ ↦ hb k]
  refine (isLocal_interactionOp hadj hτ hψ hinv hJ hc hunit hU h0 hp).groundEnergy_sub_le hd0 hv0 hd
    (fun e ↦ (Finset.sum_le_sum fun k _ ↦ norm_extend_le ?_ (hb k)).trans ?_) hG
    ⟨(Classical.arbitrary Y, fun _ ↦ z₀), fun e ↦ by simp [h0]⟩
  · cases k <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity
  · have h1 : (Finset.univ.filter fun k ↦ e ∈ linkSupport plaq k) =
        (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).disjSum {e} := by
      ext k
      rw [Finset.mem_filter]
      cases k <;> simp [linkSupport, eq_comm]
    rw [h1, Finset.sum_disjSum, Finset.sum_singleton]
    simpa only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum] using hv e

end GaugeSystem

end LGT
