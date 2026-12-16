/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.MPOGauging.Fusion

/-!
# The local operators of a non-anomalous matrix product operator symmetry

Garre-Rubio and Kull gauge a non-anomalous symmetry of a chain by matrix product operators
`U_g = O_{T_g}` of a finite group `G` (arXiv:2209.07355v2, section `sec:Gaugnonano`). Every edge
of the chain carries the gauge field `⊕_x ℂ^{χ_x}`, the direct sum of the bond spaces of the
tensors `T_x` (lines 686–689); its basis is `LGT.MPOGauging.EdgeIndex F`, the pairs `(x, a)` of a
group element and an index of its bond space. On an edge, a site and the next edge, the local
operator of `eq:locsym` (lines 691–708) is

`û_g = Σ_{b, b'} L_g^b ⊗ T_g^{b b'} ⊗ R_g^{b'}`,

with `T_g^{b b'}` the physical matrix of the virtual indices `b, b'` of `T_g`
(`MPOTensor.physicalSlice`) and the operators on the two edges

* `L_g^b |x g, a⟩ = Σ_{a'} W⁻¹_{x,g}(a, (a', b)) |x, a'⟩`, mapping the block `h = x g` to
  `h g⁻¹` (`LGT.MPOGauging.leftEdge`),
* `R_g^{b'} |y, c⟩ = Σ_{c'} W_{g,y}((b', c), c') |g y, c'⟩`, mapping the block `k` to `g k`
  (`LGT.MPOGauging.rightEdge`).

For an on-site symmetry (`χ_g = 1`, trivial fusion tensors) these are the right and left
translations of the group-element basis and `û_g = R_g ⊗ u_g ⊗ L_g` (lines 1085–1116).

This file proves the two properties of `û_g` the source derives from the non-anomaly:

* the group law `û_{g₁} û_{g₂} = û_{g₁ g₂}` (lines 710–772), from exact fusion tensors
  (`eq:fusiontensors`) and the trivial associator in its two forms: for the trees of the tensors
  `W⁻¹`, `eq:trivial3ortho`, and for the trees of the tensors `W`, which the source does not state
  and which follows from injectivity (`LGT.MPOGauging.leftW_eq_rightW`);
* neighbouring local operators commute (`eq:commU`, lines 774–842): on the edge they share,
  `R_g^{b'} L_{g'}^d = L_{g'}^d R_g^{b'}` (`eq:commUsimp`), from the matrices `Z_g` of
  `eq:Zmatrix` and the trivial associator. The source then applies `Z_g⁻¹`; here `Z_g` appears as
  a common factor of the two sides, and no invertibility of `Z_g` is used.

The commutation is stated on a window of two sites and three edges, with `û^{[i]}_g` placed on the
first edge, the first site and the middle edge (`LGT.MPOGauging.windowLeft`) and `û^{[i+1]}_{g'}`
on the middle edge, the second site and the last edge (`LGT.MPOGauging.windowRight`).

The group is finite, as in the source (line 588), and every hypothesis is one of the source's
(lines 452, 476–503, 612–666). The local operators are placed on a window of the chain here;
their placement on the periodic chain and the global projector `𝒫 = Π_i 𝒫^{[i]}` are in
`LGTLean/States/MPOGauging/Chain.lean`, the gauging map `𝒢ψ = 𝒫(ψ ⊗ |v⟩)` and `𝒢 U_g = 𝒢`
(lines 852–988) in `LGTLean/States/MPOGauging/GaugingMap.lean`
(`docs/paper-gaps/gk22_onsite_scope.tex`).

Source: Garre-Rubio and Kull, arXiv:2209.07355v2, lines 682–842.

## Main definitions

* `LGT.MPOGauging.EdgeIndex` — the basis of the gauge field `⊕_x ℂ^{χ_x}` of an edge.
* `LGT.MPOGauging.leftEdge`, `LGT.MPOGauging.rightEdge` — the edge factors of `û_g`.
* `LGT.MPOGauging.localOp` — the local operator `û_g` of `eq:locsym`.
* `LGT.MPOGauging.windowLeft`, `LGT.MPOGauging.windowRight` — placements on a window of two sites.
* `LGT.MPOGauging.localProj` — the local projector `𝒫^{[i]}`.

## Main results

* `LGT.MPOGauging.localOp_mul` — `û_{g₁} û_{g₂} = û_{g₁ g₂}`.
* `LGT.MPOGauging.rightEdge_mul_leftEdge` — `eq:commUsimp`.
* `LGT.MPOGauging.commute_windowLeft_windowRight` — `eq:commU`.
* `LGT.MPOGauging.localProj_mul_self`,
  `LGT.MPOGauging.commute_windowLeft_windowRight_localProj` — the local projectors
  `𝒫^{[i]} = |G|⁻¹ Σ_g û^{[i]}_g` are idempotent and neighbouring ones commute (lines 844–850).
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {α : Type*} [Fintype α]
  {F : GroupFamily G α}

/-! ### The edge operators -/

variable (F) in
/-- **The basis of the gauge field on an edge** (arXiv:2209.07355, lines 686–689): the pairs
`(x, a)` of a group element and an index of the bond space `ℂ^{χ_x}` of `T_x`, a basis of
`⊕_x ℂ^{χ_x}`. -/
abbrev EdgeIndex := Σ x : G, Fin (F.bondDim x)

/-- **The left edge factor of `û_g`** (arXiv:2209.07355, `eq:locsym`, lines 691–708): for the
virtual index `b` of `T_g`, the operator `|x g, a⟩ ↦ Σ_{a'} W⁻¹_{x,g}(a, (a', b)) |x, a'⟩`,
which maps the block `h` to `h g⁻¹`. -/
def leftEdge (fd : F.FusionData) (g : G) (b : Fin (F.bondDim g)) :
    Matrix (EdgeIndex F) (EdgeIndex F) ℂ :=
  Matrix.of fun p q ↦ if h : p.1 * g = q.1 then
    fd.V p.1 g (Fin.cast (congrArg F.bondDim h.symm) q.2) (finProdFinEquiv (p.2, b)) else 0

/-- **The right edge factor of `û_g`** (arXiv:2209.07355, `eq:locsym`, lines 691–708): for the
virtual index `b` of `T_g`, the operator `|y, c⟩ ↦ Σ_{c'} W_{g,y}((b, c), c') |g y, c'⟩`, which
maps the block `k` to `g k`. -/
def rightEdge (fd : F.FusionData) (g : G) (b : Fin (F.bondDim g)) :
    Matrix (EdgeIndex F) (EdgeIndex F) ℂ :=
  Matrix.of fun p q ↦ if h : g * q.1 = p.1 then
    fd.W g q.1 (finProdFinEquiv (b, q.2)) (Fin.cast (congrArg F.bondDim h.symm) p.2) else 0

/-- **The local operator `û_g`** (arXiv:2209.07355, `eq:locsym`, lines 691–708) on an edge, a
site and the next edge: `Σ_{b, b'} L_g^b ⊗ T_g^{b b'} ⊗ R_g^{b'}`. -/
noncomputable def localOp (fd : F.FusionData) (g : G) :
    Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ :=
  ∑ b, ∑ b', leftEdge fd g b ⊗ₖ (physicalSlice (F.tensor g) b b' ⊗ₖ rightEdge fd g b')

/-! ### Products of edge operators -/

variable {fd : F.FusionData}

/-- The product `L_{g₁}^{b₁} L_{g₂}^{b₂}`, entrywise: it maps the block `x g₁ g₂` to `x`. -/
theorem leftEdge_mul_leftEdge_apply (g₁ g₂ : G) (b₁ : Fin (F.bondDim g₁))
    (b₂ : Fin (F.bondDim g₂)) (p q : EdgeIndex F) :
    (leftEdge fd g₁ b₁ * leftEdge fd g₂ b₂) p q =
      if h : p.1 * g₁ * g₂ = q.1 then
        ∑ e, fd.V p.1 g₁ e (finProdFinEquiv (p.2, b₁)) *
          fd.V (p.1 * g₁) g₂ (Fin.cast (congrArg F.bondDim h.symm) q.2) (finProdFinEquiv (e, b₂))
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (p.1 * g₁)]
  · split_ifs with h
    · simp [leftEdge, h]
    · simp [leftEdge, h]
  · intro z _ hz
    simp [leftEdge, Ne.symm hz]
  · simp

/-- The product `R_{g₁}^{b₁} R_{g₂}^{b₂}`, entrywise: it maps the block `y` to `g₁ g₂ y`. -/
theorem rightEdge_mul_rightEdge_apply (g₁ g₂ : G) (b₁ : Fin (F.bondDim g₁))
    (b₂ : Fin (F.bondDim g₂)) (p q : EdgeIndex F) :
    (rightEdge fd g₁ b₁ * rightEdge fd g₂ b₂) p q =
      if h : g₁ * (g₂ * q.1) = p.1 then
        ∑ e, fd.W g₁ (g₂ * q.1) (finProdFinEquiv (b₁, e))
            (Fin.cast (congrArg F.bondDim h.symm) p.2) *
          fd.W g₂ q.1 (finProdFinEquiv (b₂, q.2)) e
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (g₂ * q.1)]
  · split_ifs with h
    · simp [rightEdge, h]
    · simp [rightEdge, h]
  · intro z _ hz
    simp [rightEdge, Ne.symm hz]
  · simp

omit [Fintype G] [DecidableEq G] in
/-- `W⁻¹_{g,h} W_{g,h} = 1` (`orthoMPOG`), entrywise. -/
theorem sum_V_mul_W (g h : G) (e : Fin (F.bondDim (g * h))) (γ : Fin (F.bondDim (g * h))) :
    ∑ b₁, ∑ b₂, fd.V g h e (finProdFinEquiv (b₁, b₂)) * fd.W g h (finProdFinEquiv (b₁, b₂)) γ =
      (1 : Matrix (Fin (F.bondDim (g * h))) (Fin (F.bondDim (g * h))) ℂ) e γ := by
  rw [← (fd.isReduction g h).mul_eq_one, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]

/-- **The left edge factors under the group law** (arXiv:2209.07355, `eq:trivial3ortho`, lines
667–679, and the second equality of lines 712–772): contracting `L_{g₁}^{b₁} L_{g₂}^{b₂}` with
`W_{g₁,g₂}` gives `L_{g₁g₂}`. -/
theorem sum_W_smul_leftEdge_mul_leftEdge (htriv : IsTrivialAssociator fd) (g₁ g₂ : G)
    (γ : Fin (F.bondDim (g₁ * g₂))) :
    ∑ b₁, ∑ b₂, fd.W g₁ g₂ (finProdFinEquiv (b₁, b₂)) γ •
        (leftEdge fd g₁ b₁ * leftEdge fd g₂ b₂) = leftEdge fd (g₁ * g₂) γ := by
  ext ⟨x', a'⟩ ⟨x, a⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, leftEdge_mul_leftEdge_apply, smul_eq_mul]
  by_cases h : x' * g₁ * g₂ = x
  · subst h
    have hx : x' * (g₁ * g₂) = x' * g₁ * g₂ := (mul_assoc _ _ _).symm
    simp only [leftEdge, Matrix.of_apply, hx, reduceDIte]
    have key := fun b₁ b₂ ↦
      sum_V_mul_V htriv (g := x') (h := g₁) (k := g₂) rfl rfl rfl hx a a' b₁ b₂
    simp only [Fin.cast_eq_self] at key
    have key' : ∀ b₁ b₂, ∑ e, fd.V x' g₁ e (finProdFinEquiv (a', b₁)) *
        fd.V (x' * g₁) g₂ a (finProdFinEquiv (e, b₂)) =
        ∑ e, fd.V x' (g₁ * g₂) (Fin.cast (congrArg F.bondDim hx.symm) a) (finProdFinEquiv (a', e)) *
          fd.V g₁ g₂ e (finProdFinEquiv (b₁, b₂)) := fun b₁ b₂ ↦ by
      rw [← key]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [Fin.cast_eq_self, key', Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
    have hmul : ∀ (e : Fin (F.bondDim (g₁ * g₂))) b₁ b₂,
        fd.W g₁ g₂ (finProdFinEquiv (b₁, b₂)) γ *
          (fd.V x' (g₁ * g₂) (Fin.cast (congrArg F.bondDim hx.symm) a) (finProdFinEquiv (a', e)) *
            fd.V g₁ g₂ e (finProdFinEquiv (b₁, b₂))) =
        fd.V x' (g₁ * g₂) (Fin.cast (congrArg F.bondDim hx.symm) a) (finProdFinEquiv (a', e)) *
          (fd.V g₁ g₂ e (finProdFinEquiv (b₁, b₂)) * fd.W g₁ g₂ (finProdFinEquiv (b₁, b₂)) γ) :=
      fun _ _ _ ↦ by ring
    simp only [hmul, ← Finset.mul_sum, sum_V_mul_W, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hx : ¬ x' * (g₁ * g₂) = x := by rwa [← mul_assoc]
    simp [h, leftEdge, hx]

/-- **The right edge factors under the group law** (arXiv:2209.07355, lines 712–772, the
mirror image of `eq:trivial3ortho`): contracting `R_{g₁}^{b₁} R_{g₂}^{b₂}` with `W⁻¹_{g₁,g₂}`
gives `R_{g₁g₂}`, given that the fusion trees of the tensors `W` coincide. -/
theorem sum_V_smul_rightEdge_mul_rightEdge (hW : ∀ g h k, fd.leftW g h k = fd.rightW g h k)
    (g₁ g₂ : G) (γ : Fin (F.bondDim (g₁ * g₂))) :
    ∑ b₁, ∑ b₂, fd.V g₁ g₂ γ (finProdFinEquiv (b₁, b₂)) •
        (rightEdge fd g₁ b₁ * rightEdge fd g₂ b₂) = rightEdge fd (g₁ * g₂) γ := by
  ext ⟨y', c'⟩ ⟨y, c⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, rightEdge_mul_rightEdge_apply, smul_eq_mul]
  by_cases h : g₁ * g₂ * y = y'
  · subst h
    have hy : g₁ * (g₂ * y) = g₁ * g₂ * y := (mul_assoc _ _ _).symm
    simp only [rightEdge, Matrix.of_apply, hy, reduceDIte]
    have key := fun b₁ b₂ ↦
      sum_W_mul_W hW (g := g₁) (h := g₂) (k := y) rfl rfl rfl hy b₁ b₂ c c'
    simp only [Fin.cast_eq_self] at key
    have key' : ∀ b₁ b₂, ∑ e, fd.W g₁ (g₂ * y) (finProdFinEquiv (b₁, e))
        (Fin.cast (congrArg F.bondDim hy.symm) c') * fd.W g₂ y (finProdFinEquiv (b₂, c)) e =
        ∑ e, fd.W g₁ g₂ (finProdFinEquiv (b₁, b₂)) e *
          fd.W (g₁ * g₂) y (finProdFinEquiv (e, c)) c' := fun b₁ b₂ ↦ by
      rw [key]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [Fin.cast_eq_self, key', Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
    have hmul : ∀ (e : Fin (F.bondDim (g₁ * g₂))) b₁ b₂,
        fd.V g₁ g₂ γ (finProdFinEquiv (b₁, b₂)) *
          (fd.W g₁ g₂ (finProdFinEquiv (b₁, b₂)) e *
            fd.W (g₁ * g₂) y (finProdFinEquiv (e, c)) c') =
        fd.W (g₁ * g₂) y (finProdFinEquiv (e, c)) c' *
          (fd.V g₁ g₂ γ (finProdFinEquiv (b₁, b₂)) * fd.W g₁ g₂ (finProdFinEquiv (b₁, b₂)) e) :=
      fun _ _ _ ↦ by ring
    simp only [hmul, ← Finset.mul_sum, sum_V_mul_W, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · have hy : ¬ g₁ * (g₂ * y) = y' := by rwa [← mul_assoc]
    simp [h, rightEdge, hy]

/-! ### The group law -/

omit [Group G] [Fintype G] [DecidableEq G] in
/-- The product of the physical matrices of `T_{g₁}` and `T_{g₂}` is the physical matrix of their
stacked product. -/
theorem physicalSlice_mul_physicalSlice (g₁ g₂ : G) (b₁ b₁' : Fin (F.bondDim g₁))
    (b₂ b₂' : Fin (F.bondDim g₂)) :
    physicalSlice (F.tensor g₁) b₁ b₁' * physicalSlice (F.tensor g₂) b₂ b₂' =
      physicalSlice (mulTensor (F.tensor g₁) (F.tensor g₂)) (finProdFinEquiv (b₁, b₂))
        (finProdFinEquiv (b₁', b₂')) := by
  ext i k
  simp [physicalSlice, Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]

omit [Fintype G] [DecidableEq G] in
/-- **Exact fusion on physical matrices** (arXiv:2209.07355, `eq:fusiontensors`): the physical
matrix of the stacked product at `β, β'` is
`Σ_{γ,γ'} W_{g₁,g₂}(β, γ) W⁻¹_{g₁,g₂}(γ', β') T_{g₁g₂}^{γγ'}`. -/
theorem physicalSlice_mulTensor (hfus : IsExactFusion fd) (g₁ g₂ : G)
    (β β' : Fin (F.bondDim g₁ * F.bondDim g₂)) :
    physicalSlice (mulTensor (F.tensor g₁) (F.tensor g₂)) β β' =
      ∑ γ, ∑ γ', (fd.W g₁ g₂ β γ * fd.V g₁ g₂ γ' β') •
        physicalSlice (F.tensor (g₁ * g₂)) γ γ' := by
  ext i k
  simp only [physicalSlice, hfus g₁ g₂, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Group G] [Fintype G] [DecidableEq G] [Fintype α] in
/-- A change of the virtual indices of a three-factor operator `Σ_{β,β'} L_β ⊗ P_{ββ'} ⊗ R_{β'}`:
if `P_{ββ'} = Σ_{γ,γ'} A(β, γ) B(γ', β') Q_{γγ'}`, the operator is
`Σ_{γ,γ'} L'_γ ⊗ Q_{γγ'} ⊗ R'_{γ'}` with `L'_γ = Σ_β A(β, γ) L_β` and
`R'_{γ'} = Σ_{β'} B(γ', β') R_{β'}`. -/
theorem sum_kronecker_eq_of_eq_sum {ι κ μ ν : Type*} [Fintype ι] [Fintype κ]
    {L : ι → Matrix μ μ ℂ} {P : ι → ι → Matrix α α ℂ} {R : ι → Matrix ν ν ℂ}
    {L' : κ → Matrix μ μ ℂ} {Q : κ → κ → Matrix α α ℂ} {R' : κ → Matrix ν ν ℂ}
    {A : ι → κ → ℂ} {B : κ → ι → ℂ}
    (hP : ∀ β β', P β β' = ∑ γ, ∑ γ', (A β γ * B γ' β') • Q γ γ')
    (hL : ∀ γ, ∑ β, A β γ • L β = L' γ) (hR : ∀ γ', ∑ β', B γ' β' • R β' = R' γ') :
    ∑ β, ∑ β', L β ⊗ₖ (P β β' ⊗ₖ R β') = ∑ γ, ∑ γ', L' γ ⊗ₖ (Q γ γ' ⊗ₖ R' γ') := by
  ext ⟨x, s, y⟩ ⟨x', s', y'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, hP, ← hL, ← hR, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ β, ∑ γ, ∑ β', ∑ γ', L β x x' * ((A β γ * B γ' β') * Q γ γ' s s' * R β' y y') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ γ, ∑ β, ∑ β', ∑ γ', L β x x' * ((A β γ * B γ' β') * Q γ γ' s s' * R β' y y') :=
        Finset.sum_comm
    _ = ∑ γ, ∑ β, ∑ γ', ∑ β', L β x x' * ((A β γ * B γ' β') * Q γ γ' s s' * R β' y y') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ γ, ∑ γ', ∑ β, ∑ β', L β x x' * ((A β γ * B γ' β') * Q γ γ' s s' * R β' y y') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The group law of the local operators** (arXiv:2209.07355, lines 710–772):
`û_{g₁} û_{g₂} = û_{g₁ g₂}`, for exact fusion tensors (`eq:fusiontensors`), a trivial associator
(`3cocytriv`) and injective tensors `T_g` (line 452). -/
theorem localOp_mul (hfus : IsExactFusion fd) (htriv : IsTrivialAssociator fd)
    (hinj : ∀ g, Kraus.IsInjective (F.tensor g)) (g₁ g₂ : G) :
    localOp fd g₁ * localOp fd g₂ = localOp fd (g₁ * g₂) := by
  have hexp : localOp fd g₁ * localOp fd g₂ =
      ∑ β : Fin (F.bondDim g₁) × Fin (F.bondDim g₂), ∑ β' : Fin (F.bondDim g₁) × Fin (F.bondDim g₂),
        (leftEdge fd g₁ β.1 * leftEdge fd g₂ β.2) ⊗ₖ
          ((physicalSlice (F.tensor g₁) β.1 β'.1 * physicalSlice (F.tensor g₂) β.2 β'.2) ⊗ₖ
            (rightEdge fd g₁ β'.1 * rightEdge fd g₂ β'.2)) := by
    simp only [localOp, Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul,
      Fintype.sum_prod_type]
    conv_lhs => enter [2, b₂]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, b₁, 2, b₂]; rw [Finset.sum_comm]
  rw [hexp, localOp]
  refine sum_kronecker_eq_of_eq_sum (A := fun β γ ↦ fd.W g₁ g₂ (finProdFinEquiv β) γ)
    (B := fun γ' β' ↦ fd.V g₁ g₂ γ' (finProdFinEquiv β')) (fun β β' ↦ ?_) (fun γ ↦ ?_)
    (fun γ' ↦ ?_)
  · rw [physicalSlice_mul_physicalSlice, physicalSlice_mulTensor hfus]
  · rw [Fintype.sum_prod_type]
    exact sum_W_smul_leftEdge_mul_leftEdge htriv g₁ g₂ γ
  · rw [Fintype.sum_prod_type]
    exact sum_V_smul_rightEdge_mul_rightEdge (leftW_eq_rightW hfus htriv hinj) g₁ g₂ γ'

/-! ### Commutation of neighbouring local operators -/

/-- The product `R_g^b L_{g'}^d`, entrywise: it maps the block `x` to `g x g'⁻¹` through
`x g'⁻¹`. -/
theorem rightEdge_mul_leftEdge_apply (g g' : G) (b : Fin (F.bondDim g))
    (d : Fin (F.bondDim g')) (p q : EdgeIndex F) :
    (rightEdge fd g b * leftEdge fd g' d) p q =
      if h : g * q.1 = p.1 * g' then
        ∑ e, fd.W g (q.1 * g'⁻¹) (finProdFinEquiv (b, e))
            (Fin.cast (congrArg F.bondDim (by rw [← mul_assoc, h, mul_inv_cancel_right])) p.2) *
          fd.V (q.1 * g'⁻¹) g'
            (Fin.cast (congrArg F.bondDim (inv_mul_cancel_right q.1 g')).symm q.2)
            (finProdFinEquiv (e, d))
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (q.1 * g'⁻¹)]
  · split_ifs with h
    · have h₁ : g * (q.1 * g'⁻¹) = p.1 := by rw [← mul_assoc, h, mul_inv_cancel_right]
      simp [rightEdge, leftEdge, h₁]
    · have h₁ : ¬ g * (q.1 * g'⁻¹) = p.1 := fun h₁ ↦ h (by rw [← h₁]; group)
      simp [rightEdge, h₁]
  · intro z _ hz
    have h₁ : ¬ z * g' = q.1 := fun h₁ ↦ hz (by rw [← h₁]; group)
    simp [leftEdge, h₁]
  · simp

/-- The product `L_{g'}^d R_g^b`, entrywise: it maps the block `x` to `g x g'⁻¹` through
`g x`. -/
theorem leftEdge_mul_rightEdge_apply (g g' : G) (b : Fin (F.bondDim g))
    (d : Fin (F.bondDim g')) (p q : EdgeIndex F) :
    (leftEdge fd g' d * rightEdge fd g b) p q =
      if h : g * q.1 = p.1 * g' then
        ∑ e, fd.V p.1 g' e (finProdFinEquiv (p.2, d)) *
          fd.W g q.1 (finProdFinEquiv (b, q.2)) (Fin.cast (congrArg F.bondDim h.symm) e)
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (p.1 * g')]
  · split_ifs with h
    · simp [rightEdge, leftEdge, h]
    · simp [rightEdge, h]
  · intro z _ hz
    simp [leftEdge, Ne.symm hz]
  · simp

/-- **The edge factors of neighbouring local operators commute** (arXiv:2209.07355,
`eq:commUsimp`, lines 781–842): `R_g^b L_{g'}^d = L_{g'}^d R_g^b` on the shared edge, from the
matrices `Z_g` of `eq:Zmatrix` and the trivial associator `3cocytriv`. -/
theorem rightEdge_mul_leftEdge {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ}
    (hZ : IsZMatrix fd Z) (htriv : IsTrivialAssociator fd) (g g' : G) (b : Fin (F.bondDim g))
    (d : Fin (F.bondDim g')) :
    rightEdge fd g b * leftEdge fd g' d = leftEdge fd g' d * rightEdge fd g b := by
  ext ⟨y, c⟩ ⟨x, a⟩
  rw [rightEdge_mul_leftEdge_apply, leftEdge_mul_rightEdge_apply]
  by_cases h : g * x = y * g'
  · simp only [h, reduceDIte]
    have e₁ : g * (x * g'⁻¹) = y := by rw [← mul_assoc, h, mul_inv_cancel_right]
    have e₁' : g⁻¹ * y = x * g'⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left]
    have e₃ : x * g'⁻¹ * g' = x := inv_mul_cancel_right x g'
    have e₄ : g⁻¹ * (y * g') = x := by rw [← h, inv_mul_cancel_left]
    have key := fun f ↦ sum_V_mul_V htriv (g := g⁻¹) (h := y) (k := g') e₁' rfl e₃ e₄ a f c d
    simp only [W_apply_eq_sum_Z_mul_V hZ e₁ e₁', W_apply_eq_sum_Z_mul_V hZ h e₄, Fin.cast_cast,
      Fin.cast_eq_self, Finset.sum_mul, Finset.mul_sum] at key ⊢
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hf := key f
    calc _ = Z g f b * ∑ e, fd.V (x * g'⁻¹) g' (Fin.cast (congrArg F.bondDim e₃.symm) a)
            (finProdFinEquiv (e, d)) *
          fd.V g⁻¹ y (Fin.cast (congrArg F.bondDim e₁'.symm) e) (finProdFinEquiv (f, c)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = Z g f b * ∑ e, fd.V g⁻¹ (y * g') (Fin.cast (congrArg F.bondDim e₄.symm) a)
            (finProdFinEquiv (f, e)) * fd.V y g' e (finProdFinEquiv (c, d)) := by
          rw [hf]
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [h, reduceDIte]

/-! ### Neighbouring local operators on a window -/

section Window

variable [DecidableEq α]

variable (F) in
/-- The basis of a window of two sites and three edges, `[i]_l`, `i`, `[i]_r = [i+1]_l`, `i + 1`,
`[i+1]_r` (arXiv:2209.07355, lines 774–780). -/
abbrev WindowIndex := EdgeIndex F × α × EdgeIndex F × α × EdgeIndex F

/-- An operator on the first edge, the first site and the middle edge of the window, as the
operator `M ⊗ 1` on the window: the placement of `û^{[i]}_g` (arXiv:2209.07355, `eq:commU`). -/
def windowLeft (M : Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ) :
    Matrix (WindowIndex F) (WindowIndex F) ℂ :=
  Matrix.of fun p q ↦ M (p.1, p.2.1, p.2.2.1) (q.1, q.2.1, q.2.2.1) *
    (1 : Matrix (α × EdgeIndex F) (α × EdgeIndex F) ℂ) p.2.2.2 q.2.2.2

/-- An operator on the middle edge, the second site and the last edge of the window, as the
operator `1 ⊗ M` on the window: the placement of `û^{[i+1]}_g` (arXiv:2209.07355, `eq:commU`). -/
def windowRight (M : Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ) :
    Matrix (WindowIndex F) (WindowIndex F) ℂ :=
  Matrix.of fun p q ↦ (1 : Matrix (EdgeIndex F × α) (EdgeIndex F × α) ℂ) (p.1, p.2.1) (q.1, q.2.1) *
    M p.2.2 q.2.2

omit [Fintype G] in
/-- `û^{[i]}_g` on the window: `Σ_{b,b'} L_g^b ⊗ T_g^{bb'} ⊗ R_g^{b'} ⊗ 1`. -/
theorem windowLeft_localOp (g : G) :
    windowLeft (localOp fd g) = ∑ b, ∑ b', leftEdge fd g b ⊗ₖ
      (physicalSlice (F.tensor g) b b' ⊗ₖ
        (rightEdge fd g b' ⊗ₖ (1 : Matrix (α × EdgeIndex F) (α × EdgeIndex F) ℂ))) := by
  ext ⟨x, s, y, t, z⟩ ⟨x', s', y', t', z'⟩
  simp [windowLeft, localOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul,
    mul_assoc]

omit [Fintype G] in
/-- `û^{[i+1]}_g` on the window: `Σ_{d,d'} 1 ⊗ 1 ⊗ L_g^d ⊗ T_g^{dd'} ⊗ R_g^{d'}`. -/
theorem windowRight_localOp (g : G) :
    windowRight (localOp fd g) = ∑ d, ∑ d', (1 : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) ⊗ₖ
      ((1 : Matrix α α ℂ) ⊗ₖ
        (leftEdge fd g d ⊗ₖ (physicalSlice (F.tensor g) d d' ⊗ₖ rightEdge fd g d'))) := by
  ext ⟨x, s, y, t, z⟩ ⟨x', s', y', t', z'⟩
  rw [windowRight, Matrix.of_apply, ← Matrix.one_kronecker_one, Matrix.kroneckerMap_apply]
  simp [localOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum, mul_assoc]

/-- **Neighbouring local operators commute** (arXiv:2209.07355, `eq:commU`, lines 774–842):
`û^{[i]}_g` and `û^{[i+1]}_{g'}`, which share the edge `[i]_r = [i+1]_l`, commute, from the
matrices `Z_g` of `eq:Zmatrix` and the trivial associator `3cocytriv`. -/
theorem commute_windowLeft_windowRight
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) (g g' : G) :
    Commute (windowLeft (localOp fd g)) (windowRight (localOp fd g')) := by
  rw [Commute, SemiconjBy, windowLeft_localOp, windowRight_localOp]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, rightEdge_mul_leftEdge hZ htriv]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b, 2, d]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, d]; rw [Finset.sum_comm]

omit [Group G] [Fintype G] [Fintype α] in
/-- Placing on the window is additive and homogeneous: placing `c • Σ_i M_i` on the first three
factors gives `c • Σ_i` of the placed operators. -/
theorem windowLeft_smul_sum {ι : Type*} (c : ℂ) (t : Finset ι)
    (M : ι → Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ) :
    windowLeft (c • ∑ i ∈ t, M i) = c • ∑ i ∈ t, windowLeft (M i) := by
  ext p q
  simp [windowLeft, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]

omit [Group G] [Fintype G] [Fintype α] in
/-- Placing on the window is additive and homogeneous: placing `c • Σ_i M_i` on the last three
factors gives `c • Σ_i` of the placed operators. -/
theorem windowRight_smul_sum {ι : Type*} (c : ℂ) (t : Finset ι)
    (M : ι → Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ) :
    windowRight (c • ∑ i ∈ t, M i) = c • ∑ i ∈ t, windowRight (M i) := by
  ext p q
  simp [windowRight, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

end Window

/-! ### The local projectors -/

/-- **The local projector** `𝒫^{[i]} = |G|⁻¹ Σ_g û^{[i]}_g` (arXiv:2209.07355, lines 844–848). -/
noncomputable def localProj (fd : F.FusionData) :
    Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, localOp fd g

/-- **The local projector is idempotent** (arXiv:2209.07355, lines 844–848): `𝒫² = 𝒫`, from the
group law of the local operators. -/
theorem localProj_mul_self (hfus : IsExactFusion fd) (htriv : IsTrivialAssociator fd)
    (hinj : ∀ g, Kraus.IsInjective (F.tensor g)) : localProj fd * localProj fd = localProj fd := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : (∑ g, localOp fd g) * ∑ h, localOp fd h =
      (Fintype.card G : ℂ) • ∑ k, localOp fd k := by
    simp only [Finset.sum_mul, Finset.mul_sum, localOp_mul hfus htriv hinj]
    have hk : ∀ g, ∑ k, localOp fd (k * g) = ∑ k, localOp fd k := fun g ↦
      Equiv.sum_comp (Equiv.mulRight g) (fun k ↦ localOp fd k)
    simp [hk, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [localProj, Matrix.smul_mul, Matrix.mul_smul, hsum, smul_smul, smul_smul]
  congr 1
  field_simp

section Window

variable [DecidableEq α]

/-- **Neighbouring local projectors commute** (arXiv:2209.07355, lines 848–850): from `eq:commU`.
-/
theorem commute_windowLeft_windowRight_localProj
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) :
    Commute (windowLeft (localProj fd)) (windowRight (localProj fd)) := by
  rw [localProj, windowLeft_smul_sum, windowRight_smul_sum]
  refine (Commute.sum_left _ _ _ fun g _ ↦ ?_).smul_left _ |>.smul_right _
  exact Commute.sum_right _ _ _ fun g' _ ↦ commute_windowLeft_windowRight hZ htriv g g'

end Window

end MPOGauging

end LGT
