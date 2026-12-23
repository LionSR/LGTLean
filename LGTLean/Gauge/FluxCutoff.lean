/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Net.Leakage.Comparison

/-!
# Lattice gauge theory with truncated link variables

`LGTLean/Gauge/FluxTruncation.lean` bounds the error of replacing the Hamiltonian `H` of a lattice
gauge theory by `P H P`, with `P` the projection onto fluxes at most `N` on all links. A simulation
truncates the *link variables* instead: `U_e` is replaced by `P_e U_e P_e`, with `P_e` the
projection onto flux at most `N` on the link `e`, and the Hamiltonian is built from the truncated
links (`LGT.GaugeSystem.IsCutoffOf`). The truncated links form again a gauge system, with the same
gauge symmetry, on the same space.

When a path uses no link twice, its Wilson line in the truncated links is `P_p W(p) P_p`, with
`P_p` the projection onto fluxes at most `N` on the links of `p`
(`LGT.GaugeSystem.IsCutoffOf.wilsonLine_eq`). The truncated Hamiltonian is therefore `H` with every
term truncated separately, and its evolution differs from that of `H` by at most the same
`(√|E| (χ|T|)^{m+1}/(m+1)! + |E| (χ|T|)^{m+2}/(m+2)!) ‖x‖`
(`LGT.GaugeSystem.IsUnitary.truncation_links`).

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`,
`thm:truncate_ham`, lines 954–971, for `P H P`; the truncation of the link variables is that of
Zohar and Burrello, arXiv:1409.3085v2, lines 569–573.
-/

open Matrix ManyBody
open scoped lp Nat

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL AL' : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ e, Ring (AL' e)] [∀ e, Algebra ℂ (AL' e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  (S' : GaugeSystem Λ D AL' AM (Module.End ℂ M)) (S : GaugeSystem Λ D AL AM (Module.End ℂ M))
  {τ : ∀ v, AM v} (b : Module.Basis κ ℂ M) (f : E → κ → ℕ) (N : ℕ)

/-- **`S'` is `S` with truncated links**: its link variables and their reverses are those of `S`
between states of flux at most `N` on the link, and its matter is that of `S`. -/
structure IsCutoffOf : Prop where
  /-- The link variables. -/
  link : ∀ e i j, S'.U e i j = cutoffEnd b (fun q ↦ f e q ≤ N) * S.U e i j *
    cutoffEnd b fun q ↦ f e q ≤ N
  /-- The reverse link variables. -/
  link_rev : ∀ e i j, S'.Urev e i j = cutoffEnd b (fun q ↦ f e q ≤ N) * S.Urev e i j *
    cutoffEnd b fun q ↦ f e q ≤ N
  /-- The matter operators. -/
  matterEmb : ∀ v a, S'.matterEmb v a = S.matterEmb v a
  /-- The matter multiplets. -/
  matter : ∀ v, S'.matter v = S.matter v

variable {S' S b f N}

namespace IsCutoffOf

variable (hc : S'.IsCutoffOf S b f N)

include hc

theorem jwStringOn_eq (s : Finset V) : S'.jwStringOn τ s = S.jwStringOn τ s := by
  simp only [jwStringOn, hc.matterEmb]

theorem jwAnnihilation_eq [LinearOrder V] [Fintype V] (y : V) (a : n) :
    S'.jwAnnihilation τ y a = S.jwAnnihilation τ y a := by
  simp only [jwAnnihilation, jwString, hc.jwStringOn_eq, annihilation, Function.comp_apply,
    hc.matterEmb, hc.matter]

theorem jwCreation_eq [LinearOrder V] [Fintype V] (y : V) (a : n) :
    S'.jwCreation τ y a = S.jwCreation τ y a := by
  simp only [jwCreation, jwString, hc.jwStringOn_eq, creation, Function.comp_apply,
    hc.matterEmb, hc.matter]

variable [DecidableEq E] (h : S.IsUnitary τ b) (hf : S.IsFluxHeight b f)

include h hf

omit hc in
/-- A Wilson line preserves the fluxes of the links that it does not use. -/
theorem commute_wilsonLine {x y : V} (p : Λ.Path x y) (i j : n) (l : List E)
    (hl : ∀ e ∈ l, e ∉ p.linkList) :
    Commute (cutoffEnd b fun q ↦ ∀ e ∈ l, f e q ≤ N) (S.wilsonLine p i j) := by
  have h0 : ∀ e ∈ l, p.linkList.count e = 0 := fun e he ↦ List.count_eq_zero.2 (hl e he)
  refine commute_cutoffEnd_of_raisesBy (h.isAdjoint_wilsonLine p i j) (fun e he ↦ ?_)
    (fun e he ↦ ?_) N
  · rw [← h0 e he]; exact hf.raisesBy_wilsonLine e p i j
  · rw [← h0 e he, ← List.count_reverse, ← Lattice.Path.linkList_reverse]
    exact hf.raisesBy_wilsonLine e p.reverse j i

omit hc h hf [DecidableEq E] in
/-- One step along a path: truncated operators of the link `e` and of the links `l` multiply to the
truncation of the product. -/
theorem mul_cutoff_cons {e : E} {l : List E} {A B : Module.End ℂ M}
    (hA : Commute (cutoffEnd b fun q ↦ ∀ e' ∈ l, f e' q ≤ N) A)
    (hB : Commute (cutoffEnd b fun q ↦ ∀ e' ∈ [e], f e' q ≤ N) B) :
    (cutoffEnd b (fun q ↦ f e q ≤ N) * A * cutoffEnd b fun q ↦ f e q ≤ N) *
      (cutoffEnd b (fun q ↦ ∀ e' ∈ l, f e' q ≤ N) * B *
        cutoffEnd b fun q ↦ ∀ e' ∈ l, f e' q ≤ N) =
      cutoffEnd b (fun q ↦ ∀ e' ∈ e :: l, f e' q ≤ N) * (A * B) *
        cutoffEnd b fun q ↦ ∀ e' ∈ e :: l, f e' q ≤ N := by
  have h1 : cutoffEnd b (fun q ↦ ∀ e' ∈ [e], f e' q ≤ N) = cutoffEnd b fun q ↦ f e q ≤ N := by
    simp only [List.mem_singleton, forall_eq]
  have h2 : cutoffEnd b (fun q ↦ ∀ e' ∈ e :: l, f e' q ≤ N) =
      cutoffEnd b (fun q ↦ f e q ≤ N) * cutoffEnd b fun q ↦ ∀ e' ∈ l, f e' q ≤ N := by
    rw [cutoffEnd_mul_cutoffEnd]
    simp only [List.forall_mem_cons]
  have h3 : Commute (cutoffEnd b fun q ↦ f e q ≤ N) (cutoffEnd b fun q ↦ ∀ e' ∈ l, f e' q ≤ N) :=
    commute_cutoffEnd _ _
  rw [h1] at hB
  rw [h2]
  generalize cutoffEnd b (fun q ↦ f e q ≤ N) = C at *
  generalize cutoffEnd b (fun q ↦ ∀ e' ∈ l, f e' q ≤ N) = C' at *
  calc C * A * C * (C' * B * C') = C * A * (C * C') * B * C' := by noncomm_ring
    _ = C * (A * C') * (C * B) * C' := by rw [h3.eq]; noncomm_ring
    _ = C * C' * (A * B) * (C * C') := by rw [← hA.eq, hB.eq]; noncomm_ring

/-- **The Wilson line of truncated links** is the truncation of the Wilson line to fluxes at most
`N` on its links, for a path that uses no link twice. -/
theorem wilsonLine_eq : ∀ {x y : V} (p : Λ.Path x y) (_ : p.linkList.Nodup) (i j : n),
    S'.wilsonLine p i j = cutoffEnd b (fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N) * S.wilsonLine p i j *
      cutoffEnd b fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N
  | x, _, .nil _, _, i, j => by
    have h1 : cutoffEnd b (fun q ↦ ∀ e ∈ (.nil x : Λ.Path x x).linkList, f e q ≤ N) = 1 :=
      b.ext fun q ↦ by rw [cutoffEnd_basis]; simp [Lattice.Path.linkList]
    rw [wilsonLine_nil, wilsonLine_nil, h1, one_mul, mul_one]
  | _, _, .forward e p, hp, i, j => by
    rw [Lattice.Path.linkList_forward, List.nodup_cons] at hp
    simp only [wilsonLine_forward, Matrix.mul_apply, Lattice.Path.linkList_forward, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc.link, wilsonLine_eq p hp.2 k j]
    refine mul_cutoff_cons (commute_cutoffEnd_of_raisesBy (h.link_adjoint e i k)
      (fun e' he' ↦ ?_) (fun e' he' ↦ ?_) N)
      (commute_wilsonLine h hf p k j [e] (by simpa using hp.1))
    · simpa [show e ≠ e' from fun h ↦ hp.1 (h ▸ he')] using hf.link e' e i k
    · simpa [show e ≠ e' from fun h ↦ hp.1 (h ▸ he')] using hf.link_rev e' e k i
  | _, _, .backward e p, hp, i, j => by
    rw [Lattice.Path.linkList_backward, List.nodup_cons] at hp
    simp only [wilsonLine_backward, Matrix.mul_apply, Lattice.Path.linkList_backward,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc.link_rev, wilsonLine_eq p hp.2 k j]
    refine mul_cutoff_cons (commute_cutoffEnd_of_raisesBy (h.link_adjoint e k i).symm
      (fun e' he' ↦ ?_) (fun e' he' ↦ ?_) N)
      (commute_wilsonLine h hf p k j [e] (by simpa using hp.1))
    · simpa [show e ≠ e' from fun h ↦ hp.1 (h ▸ he')] using hf.link_rev e' e i k
    · simpa [show e ≠ e' from fun h ↦ hp.1 (h ▸ he')] using hf.link e' e k i

/-- **The Wilson loop of truncated links** is the truncation of the Wilson loop. -/
theorem wilsonLoop_eq {x : V} (p : Λ.Path x x) (hp : p.linkList.Nodup) :
    S'.wilsonLoop p = cutoffEnd b (fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N) * S.wilsonLoop p *
      cutoffEnd b fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N := by
  simp only [wilsonLoop, Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul,
    hc.wilsonLine_eq h hf p hp]

/-- **The hopping term with truncated links** is the truncation of the hopping term. -/
theorem fermionHopping_eq [LinearOrder V] [Fintype V] {x y : V} (p : Λ.Path x y)
    (hp : p.linkList.Nodup) :
    S'.fermionHopping τ p = cutoffEnd b (fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N) *
      S.fermionHopping τ p * cutoffEnd b fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N := by
  have hr : ∀ (v : V) (a : n) (e : E), RaisesBy b (f e) 0 (S.jwCreation τ v a) ∧
      RaisesBy b (f e) 0 (S.jwAnnihilation τ v a) := fun v a e ↦
    ⟨(hf.raisesBy_jwStringOn e _).mul (hf.matter e v _),
      (hf.raisesBy_jwStringOn e _).mul (hf.matter e v _)⟩
  have h1 : ∀ v a, Commute (cutoffEnd b fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N)
      (S.jwCreation τ v a) := fun v a ↦
    commute_cutoffEnd_of_raisesBy (h.isAdjoint_jwAnnihilation v a).symm (fun e _ ↦ (hr v a e).1)
      (fun e _ ↦ (hr v a e).2) N
  have h2 : ∀ v a, Commute (cutoffEnd b fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N)
      (S.jwAnnihilation τ v a) := fun v a ↦
    commute_cutoffEnd_of_raisesBy (h.isAdjoint_jwAnnihilation v a) (fun e _ ↦ (hr v a e).2)
      (fun e _ ↦ (hr v a e).1) N
  simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul,
    hc.jwCreation_eq, hc.jwAnnihilation_eq, hc.wilsonLine_eq h hf p hp]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have e1 := (h1 x i).eq
  have e2 := (h2 y j).eq
  generalize cutoffEnd b (fun q ↦ ∀ e ∈ p.linkList, f e q ≤ N) = C at *
  calc S.jwCreation τ x i * (C * S.wilsonLine p i j * C * S.jwAnnihilation τ y j) =
        (S.jwCreation τ x i * C) * S.wilsonLine p i j * (C * S.jwAnnihilation τ y j) := by
        noncomm_ring
    _ = _ := by rw [← e1, e2]; noncomm_ring

variable [LinearOrder V] [Fintype V] {P H : Type*} (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ) [Fintype P] [Fintype H]
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)

include hplaq hhop

/-- **The terms of the Hamiltonian with truncated links** are the truncations of the terms. -/
theorem fluxTerms_eq (a : P ⊕ H) [DecidablePred fun q ↦ ∀ e, a ∈ fluxTermsAt plaq hop e →
      f e q ≤ N] :
    fluxTerms S' τ plaq β hop t a =
      cutoffEnd b (fun q ↦ ∀ e, a ∈ fluxTermsAt plaq hop e → f e q ≤ N) *
        fluxTerms S τ plaq β hop t a *
        cutoffEnd b fun q ↦ ∀ e, a ∈ fluxTermsAt plaq hop e → f e q ≤ N := by
  rcases a with p | p
  · have e1 : cutoffEnd b (fun q ↦ ∀ e, (Sum.inl p : P ⊕ H) ∈ fluxTermsAt plaq hop e →
        f e q ≤ N) = cutoffEnd b fun q ↦ ∀ e ∈ (plaq p).2.linkList, f e q ≤ N :=
      b.ext fun q ↦ by simp [cutoffEnd_basis, fluxTermsAt]
    have e2 : cutoffEnd b (fun q ↦ ∀ e ∈ (plaq p).2.reverse.linkList, f e q ≤ N) =
        cutoffEnd b fun q ↦ ∀ e ∈ (plaq p).2.linkList, f e q ≤ N :=
      b.ext fun q ↦ by simp [cutoffEnd_basis, Lattice.Path.linkList_reverse]
    rw [e1, fluxTerms, fluxTerms, Sum.elim_inl, Sum.elim_inl,
      hc.wilsonLoop_eq h hf _ (hplaq p), hc.wilsonLoop_eq h hf _
        (by rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 (hplaq p)), e2]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  · have e1 : cutoffEnd b (fun q ↦ ∀ e, (Sum.inr p : P ⊕ H) ∈ fluxTermsAt plaq hop e →
        f e q ≤ N) = cutoffEnd b fun q ↦ ∀ e ∈ (hop p).2.2.linkList, f e q ≤ N :=
      b.ext fun q ↦ by simp [cutoffEnd_basis, fluxTermsAt]
    have e2 : cutoffEnd b (fun q ↦ ∀ e ∈ (hop p).2.2.reverse.linkList, f e q ≤ N) =
        cutoffEnd b fun q ↦ ∀ e ∈ (hop p).2.2.linkList, f e q ≤ N :=
      b.ext fun q ↦ by simp [cutoffEnd_basis, Lattice.Path.linkList_reverse]
    rw [e1, fluxTerms, fluxTerms, Sum.elim_inr, Sum.elim_inr,
      hc.fermionHopping_eq h hf _ (hhop p), hc.fermionHopping_eq h hf _
        (by rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 (hhop p)), e2]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

variable {D₀ : Module.End ℂ M} {ω : κ → ℝ} (hD : ∀ k, D₀ (b k) = (ω k : ℂ) • b k)

include hD

/-- **The theory with truncated links generates exactly one unitary group.** -/
theorem existsUnique_isGeneratedBy :
    ∃! U, IsGeneratedBy b U (D₀ + ∑ a, fluxTerms S' τ plaq β hop t a) := by
  classical
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop]
  exact ((h.isDiagonalAddTerms_two_mul plaq β hop t hD).cutoffTerms hD
    fun a q ↦ ∀ e, a ∈ fluxTermsAt plaq hop e → f e q ≤ N).existsUnique_isGeneratedBy

end IsCutoffOf

/-- **The error of truncating the link variables.** Let `S` be a lattice gauge theory with unitary
links, any electric and mass energies `D₀`, closed paths `plaq` and hopping paths `hop` that use no
link twice, the latter between different vertices, and let `S'` have the link variables truncated at
flux `k + m`. Let `U`, `U'` be the unitary groups of the two Hamiltonians. If `χ_e ≤ χ` for every link and `x` has flux at most `k` on
every link, then for all times `T`
`‖U(T) x - U'(T) x‖ ≤ (√|E| (χ|T|)^{m+1} / (m+1)! + |E| (χ|T|)^{m+2} / (m+2)!) ‖x‖`. -/
theorem IsUnitary.truncation_links [DecidableEq E] [Fintype E] (h : S.IsUnitary τ b)
    (hf : S.IsFluxHeight b f) {k m : ℕ} (hc : S'.IsCutoffOf S b f (k + m)) [LinearOrder V]
    [Fintype V] {P H : Type*} [Fintype P] [Fintype H] (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
    (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) {D₀ : Module.End ℂ M} {ω : κ → ℝ}
    (hD : ∀ k, D₀ (b k) = (ω k : ℂ) • b k)
    {U U' : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (D₀ + ∑ a, fluxTerms S τ plaq β hop t a))
    (hU' : IsGeneratedBy b U' (D₀ + ∑ a, fluxTerms S' τ plaq β hop t a)) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : ∀ e, fluxConstant n plaq β hop t e ≤ χ) {x : ℓ²(κ, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ * |T|) ^ (m + 1) / (m + 1)!) +
      Fintype.card E * ((χ * |T|) ^ (m + 2) / (m + 2)!)) * ‖x‖ := by
  classical
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hU'
  exact hU.truncation_terms hD (h.isDiagonalAddTerms plaq β hop t hD hhop hne)
    (fun e ↦ isHeight plaq β hop t hf hplaq hhop e) hχ0
    (fun e ↦ (sum_fluxTermsAt plaq β hop t e).trans_le (hχ e)) hU' hx T

/-! ### Tensor products of link and matter spaces -/

section Tensor

open scoped TensorProduct

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n ℂ} {ML : E → Type*} {MM : V → Type*}
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] (Λ : Lattice V E) (link' link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) [Finite V] [Finite E]
  {XL : E → Type*} {XM : V → Type*} (bM : ∀ v, Module.Basis (XM v) ℂ (MM v))
  (bL : ∀ e, Module.Basis (XL e) ℂ (ML e)) {f : ∀ e, XL e → ℕ} {N : ℕ}

/-- The projection onto flux at most `N` on one link, as an operator of the lattice. -/
theorem linkEmb_cutoffEnd (e : E) :
    (GaugeSystem.tensor Λ link matter).linkEmb e (cutoffEnd (bL e) fun m ↦ f e m ≤ N) =
      cutoffEnd (productBasis bM bL) fun q ↦ f e (q.2 e) ≤ N :=
  (productBasis bM bL).ext fun q ↦ by
    rw [(isFactorAction_linkEmb Λ link matter bM bL e).apply_of_eigen
      (a := fun m ↦ if f e m ≤ N then 1 else 0)
      (fun m ↦ by rw [cutoffEnd_basis]; split_ifs <;> simp), cutoffEnd_basis]
    split_ifs <;> simp

/-- **Truncating the link variables on every link space** truncates those of the tensor product. -/
theorem isCutoffOf_tensor
    (hU : ∀ e i j, (link' e).U i j = cutoffEnd (bL e) (fun m ↦ f e m ≤ N) * (link e).U i j *
      cutoffEnd (bL e) fun m ↦ f e m ≤ N)
    (hU' : ∀ e i j, (link' e).Urev i j = cutoffEnd (bL e) (fun m ↦ f e m ≤ N) *
      (link e).Urev i j * cutoffEnd (bL e) fun m ↦ f e m ≤ N) :
    (GaugeSystem.tensor Λ link' matter).IsCutoffOf (GaugeSystem.tensor Λ link matter)
      (productBasis bM bL) (fun e q ↦ f e (q.2 e)) N where
  link e i j := by
    change (GaugeSystem.tensor Λ link matter).linkEmb e ((link' e).U i j) = _
    rw [hU, map_mul, map_mul, linkEmb_cutoffEnd Λ link matter bM bL e]
    rfl
  link_rev e i j := by
    change (GaugeSystem.tensor Λ link matter).linkEmb e ((link' e).Urev i j) = _
    rw [hU', map_mul, map_mul, linkEmb_cutoffEnd Λ link matter bM bL e]
    rfl
  matterEmb _ _ := rfl
  matter _ := rfl

end Tensor

end GaugeSystem

end LGT

end
