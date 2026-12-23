/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GaugeTensorBlocks
import LGTLean.States.TensorProductIrreducibles

/-!
# The physical space of a gauge field: Proposition `prop:HBsturct`

Let `B` be a gauge-field tensor with `Σ_j 𝓡(g)_{ij} B^j = B^i X(g)` and
`Σ_j 𝓛(g)_{ij} B^j = Y(g)⁻¹ B^i` (`eq:BRightGroupTransPre`), where `𝓡` and `𝓛` are projective
representations of a group `G` on the physical space `ℂ^d`. The vectors
`φ_{αβ} = Σ_i ⟨α|B^i|β⟩ |i⟩` span the subspace `ℋ` that occurs at a gauge-field site
(`LGT.MPS.trace_mul_mem_span`). `𝓡` and `𝓛` preserve `ℋ` and commute on it
(`LGT.MPS.mulVec_mem_physicalSubspace_of_right`,
`…_of_left`, `LGT.MPS.mulVec_comm_of_mem_physicalSubspace`), so
`(g, h) ↦ 𝓛(g) 𝓡(h)` is a projective representation of `G × G` on `ℋ`, and
`ProjectiveRepresentation.exists_tensor_decomposition_of_unitary` decomposes it when `𝓡` and `𝓛`
are unitary, for any group, and `ProjectiveRepresentation.exists_tensor_decomposition_of_continuous`
when `G` is compact and `𝓡`, `𝓛` are continuous, in particular when `G` is finite:

* `ℋ = ⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}`, with `𝓛 = ⊕_k D^{l_k} ⊗ 1` and `𝓡 = ⊕_k 1 ⊗ D^{r_k}`, each `D^{l_k}`
  and `D^{r_k}` an irreducible projective representation with the multiplier of `𝓛`, resp. `𝓡`.

The multipliers of `𝓡` and `𝓛` need not be inverse to each other, and the matrices `X(g)` and
`Y(g)⁻¹` (written `W(g)` here) need not be invertible or representations.

The representations of the source are unitary (lines 457–463), and for unitary `𝓡` and `𝓛`
complete reducibility holds by orthogonal complements, for any group
(`LGTLean.States.UnitaryReducibility`): `LGT.MPS.exists_physicalSpace_decomposition_of_unitary`
has the hypotheses of the source. For a finite or compact group, as in the source (line 1947),
complete reducibility of continuous representations is proved by the Haar average
(`LGTLean.States.CompactReducibility`). **Scope restriction (continuous representations):**
`LGT.MPS.exists_physicalSpace_decomposition_of_continuous` takes `𝓡` and `𝓛` continuous in place
of unitary; the source requires only the multipliers of a compact Lie group to be continuous
(line 456). See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

**Local fix (`ℋ` in place of `ℋ_B`):** the proposition decomposes the whole physical space
`ℋ_B`, but its proof decomposes `ℋ` after replacing `ℋ_B` by `ℋ` (line 1930), and the statement
for `ℋ_B` is false: outside `ℋ` the two actions need not commute. For `G = ℤ_2`, `d = 3`,
`B^1 = 1`, `B^2 = B^3 = 0` (bond dimension one), `X = Y = 1`, the transformation law holds for
`𝓡(1) = 1 ⊕ σ_x` and `𝓛(1) = 1 ⊕ σ_z`, which anticommute on the last two coordinates, so
`(g, h) ↦ 𝓛(g) 𝓡(h)` is no representation of `G × G` on `ℂ³`. The decomposition is stated for
`ℋ`, which contains every one-site Schmidt factor of the state, as in the source's proof.
See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `eq:BRightGroupTransPre`
(line 876), Proposition `prop:HBsturct` (line 900, proof at lines 1896–1950),
`rem:LLRRareTensorProducts` (line 922).

## Main results

* `LGT.MPS.exists_physicalSpace_decomposition_of_unitary` — Proposition `prop:HBsturct` for
  unitary representations of any group, on the span `ℋ` of the vectors `φ_{αβ}`.
* `LGT.MPS.exists_physicalSpace_decomposition_of_continuous` — the same for continuous
  representations of a compact group.
* `LGT.MPS.exists_physicalSpace_decomposition` — the same for a finite group.
-/

open Matrix

namespace LGT

namespace MPS

variable {G : Type} [Group G] {d : ℕ} {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
  {γ γ' : ScalarCocycle G}

/-- **Proposition `prop:HBsturct` for a compact group.** Let `𝓡` and `𝓛` be continuous
projective representations of a compact group on `ℂ^d`, and `B` a tensor with
`Σ_j 𝓡(g)_{ij} B^j = B^i X(g)` and `Σ_j 𝓛(g)_{ij} B^j = W(g) B^i` (`eq:BRightGroupTransPre`,
`W(g) = Y(g)⁻¹`). The span `ℋ` of the vectors `φ_{αβ} = Σ_i ⟨α|B^i|β⟩ |i⟩` decomposes as
`ℋ = ⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}`: it has a basis `b_{k,m,n}` with
`𝓛(g) b_{k,m,n} = Σ_{m'} D^{l_k}(g)_{m'm} b_{k,m',n}` and
`𝓡(g) b_{k,m,n} = Σ_{n'} D^{r_k}(g)_{n'n} b_{k,m,n'}`, where the `D^{l_k}` and `D^{r_k}` are
irreducible projective representations with the multipliers of `𝓛` and `𝓡`. Source:
arXiv:1708.00362v2, `prop:HBsturct` (line 900, proof at lines 1896–1950, "for finite or compact
groups", line 1947) and `rem:LLRRareTensorProducts` (line 922), for `ℋ` in place of `ℋ_B`. -/
theorem exists_physicalSpace_decomposition_of_continuous [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (R : ProjectiveRepresentation (D := d) γ)
    (L : ProjectiveRepresentation (D := d) γ') (hRc : Continuous R.X) (hLc : Continuous L.X)
    {B : Fin d → Matrix β₁ β₂ ℂ}
    {X : G → Matrix β₂ β₂ ℂ} {W : G → Matrix β₁ β₁ ℂ}
    (hR : ∀ g i, ∑ j, (R.X g : Matrix (Fin d) (Fin d) ℂ) i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, (L.X g : Matrix (Fin d) (Fin d) ℂ) i j • B j = W g * B i) :
    ∃ (K : ℕ) (l r : Fin K → ℕ) (Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ)
      (Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (b : (Σ k, Fin (l k) × Fin (r k)) → Fin d → ℂ),
      LinearIndependent ℂ b ∧
      Submodule.span ℂ (Set.range b) =
        Submodule.span ℂ (Set.range fun p : β₁ × β₂ ↦ fun i ↦ B i p.1 p.2) ∧
      (∀ k, IsIrreducibleAction (Dl k)) ∧ (∀ k, IsIrreducibleAction (Dr k)) ∧
      (∀ k, 0 < l k) ∧ (∀ k, 0 < r k) ∧
      (∀ k g h, Dl k g * Dl k h = (γ' (g, h) : ℂ) • Dl k (g * h)) ∧
      (∀ k g h, Dr k g * Dr k h = (γ (g, h) : ℂ) • Dr k (g * h)) ∧
      (∀ g k m n, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
        ∑ m', Dl k g m' m • b ⟨k, m', n⟩) ∧
      ∀ g k m n, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
        ∑ n', Dr k g n' n • b ⟨k, m, n'⟩ :=
  L.exists_tensor_decomposition_of_continuous R hLc hRc _
    (fun g _ hv ↦ mulVec_mem_physicalSubspace_of_left (hL g) hv)
    (fun g _ hv ↦ mulVec_mem_physicalSubspace_of_right (hR g) hv)
    (fun g h _ hv ↦ mulVec_comm_of_mem_physicalSubspace (hR h) (hL g) hv)

/-- **Proposition `prop:HBsturct` for unitary representations**, for any group and with no
topology: the conclusion of `LGT.MPS.exists_physicalSpace_decomposition_of_continuous` holds for
unitary `𝓡` and `𝓛`, the representations of the source (lines 457–463), by
`ProjectiveRepresentation.exists_tensor_decomposition_of_unitary`, whose complements are
orthogonal complements. Source: arXiv:1708.00362v2, `prop:HBsturct` (line 900, proof at
lines 1896–1950) and `rem:LLRRareTensorProducts` (line 922), for `ℋ` in place of `ℋ_B`. -/
theorem exists_physicalSpace_decomposition_of_unitary (R : ProjectiveRepresentation (D := d) γ)
    (L : ProjectiveRepresentation (D := d) γ')
    (hRu : ∀ g, (R.X g : Matrix (Fin d) (Fin d) ℂ) ∈ unitaryGroup (Fin d) ℂ)
    (hLu : ∀ g, (L.X g : Matrix (Fin d) (Fin d) ℂ) ∈ unitaryGroup (Fin d) ℂ)
    {B : Fin d → Matrix β₁ β₂ ℂ} {X : G → Matrix β₂ β₂ ℂ} {W : G → Matrix β₁ β₁ ℂ}
    (hR : ∀ g i, ∑ j, (R.X g : Matrix (Fin d) (Fin d) ℂ) i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, (L.X g : Matrix (Fin d) (Fin d) ℂ) i j • B j = W g * B i) :
    ∃ (K : ℕ) (l r : Fin K → ℕ) (Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ)
      (Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (b : (Σ k, Fin (l k) × Fin (r k)) → Fin d → ℂ),
      LinearIndependent ℂ b ∧
      Submodule.span ℂ (Set.range b) =
        Submodule.span ℂ (Set.range fun p : β₁ × β₂ ↦ fun i ↦ B i p.1 p.2) ∧
      (∀ k, IsIrreducibleAction (Dl k)) ∧ (∀ k, IsIrreducibleAction (Dr k)) ∧
      (∀ k, 0 < l k) ∧ (∀ k, 0 < r k) ∧
      (∀ k g h, Dl k g * Dl k h = (γ' (g, h) : ℂ) • Dl k (g * h)) ∧
      (∀ k g h, Dr k g * Dr k h = (γ (g, h) : ℂ) • Dr k (g * h)) ∧
      (∀ g k m n, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
        ∑ m', Dl k g m' m • b ⟨k, m', n⟩) ∧
      ∀ g k m n, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
        ∑ n', Dr k g n' n • b ⟨k, m, n'⟩ :=
  L.exists_tensor_decomposition_of_unitary R hLu hRu _
    (fun g _ hv ↦ mulVec_mem_physicalSubspace_of_left (hL g) hv)
    (fun g _ hv ↦ mulVec_mem_physicalSubspace_of_right (hR g) hv)
    (fun g h _ hv ↦ mulVec_comm_of_mem_physicalSubspace (hR h) (hL g) hv)

/-- **Proposition `prop:HBsturct` for a finite group**, the case of
`LGT.MPS.exists_physicalSpace_decomposition_of_continuous` for the discrete topology. Source:
arXiv:1708.00362v2, `prop:HBsturct` (line 900, proof at lines 1896–1950) and
`rem:LLRRareTensorProducts` (line 922), for `ℋ` in place of `ℋ_B`. -/
theorem exists_physicalSpace_decomposition [Finite G] (R : ProjectiveRepresentation (D := d) γ)
    (L : ProjectiveRepresentation (D := d) γ') {B : Fin d → Matrix β₁ β₂ ℂ}
    {X : G → Matrix β₂ β₂ ℂ} {W : G → Matrix β₁ β₁ ℂ}
    (hR : ∀ g i, ∑ j, (R.X g : Matrix (Fin d) (Fin d) ℂ) i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, (L.X g : Matrix (Fin d) (Fin d) ℂ) i j • B j = W g * B i) :
    ∃ (K : ℕ) (l r : Fin K → ℕ) (Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ)
      (Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (b : (Σ k, Fin (l k) × Fin (r k)) → Fin d → ℂ),
      LinearIndependent ℂ b ∧
      Submodule.span ℂ (Set.range b) =
        Submodule.span ℂ (Set.range fun p : β₁ × β₂ ↦ fun i ↦ B i p.1 p.2) ∧
      (∀ k, IsIrreducibleAction (Dl k)) ∧ (∀ k, IsIrreducibleAction (Dr k)) ∧
      (∀ k, 0 < l k) ∧ (∀ k, 0 < r k) ∧
      (∀ k g h, Dl k g * Dl k h = (γ' (g, h) : ℂ) • Dl k (g * h)) ∧
      (∀ k g h, Dr k g * Dr k h = (γ (g, h) : ℂ) • Dr k (g * h)) ∧
      (∀ g k m n, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
        ∑ m', Dl k g m' m • b ⟨k, m', n⟩) ∧
      ∀ g k m n, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
        ∑ n', Dr k g n' n • b ⟨k, m, n'⟩ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact exists_physicalSpace_decomposition_of_continuous R L continuous_of_discreteTopology
    continuous_of_discreteTopology hR hL

end MPS

end LGT
