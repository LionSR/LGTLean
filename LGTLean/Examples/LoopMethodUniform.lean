/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodSpectrum
import LGTLean.Net.SpectralSubspace
import LGTLean.Reduction.CommonEigenvector

/-!
# The loop method: bounds uniform in the size of the lattice

The bounds of `LGTLean.Examples.LoopMethodSpectrum` for one ancilla on each of several plaquettes
need `8 Σᵢ |εᵢ| ≤ Δ` and have errors in powers of `Σᵢ |εᵢ|`: they degrade with
the number of plaquettes. This file proves bounds whose hypotheses and errors are per plaquette.

## The plaquette Hamiltonians commute

On the lattice `LGT.LoopMethodLattice.Lattice`, the Hamiltonian of the plaquette `i`,
```
hᵢ = Δ (1 - p₀ⁱ) + εᵢ (Sᵢ + Sᵢ⁻¹),
```
is the Hamiltonian of one ancilla on one plaquette (`LGT.LoopMethodBound.Plaquette`) for the
ancilla `i`, acting on the whole space, and `H = H₀ + V = Σᵢ hᵢ`
(`penalty_add_hopping_eq_sum`). Under the commutation hypotheses of the lattice the `hᵢ` commute
pairwise and with every plaquette operator `Tⱼ = U_□ⱼ + U_□ⱼ† = Sⱼ⁴ + Sⱼ⁻⁴`, and the `Tⱼ`
commute. So every eigenvalue of `H` is a sum `Σᵢ eᵢ` of eigenvalues of the `hᵢ` along a common
eigenvector of all `hᵢ` and `Tⱼ` (`exists_forall_of_hasEigenvalue`, from
`LGT.exists_forall_apply_eq_smul_of_commute`).

## One plaquette at a time

Every subspace `W` invariant under the algebra of one ancilla carries the restricted plaquette
(`LGT.LoopMethodBound.Plaquette.restrict`), and the results of
`LGTLean.Examples.LoopMethodSpectrum` hold there. On an eigenspace of `T = S⁴ + S⁻⁴` the plaquette
operator is the scalar `t`; so, for `8 |ε| ≤ Δ`, a common eigenvector of `h` and `T` with
eigenvalues `e` and `t`, `2 |e| ≤ Δ`, satisfies
```
|e - (-2 ε² / Δ + 2 ε⁴ / Δ³ - (ε⁴ / Δ³) t)| ≤ 2048 ε⁶ / Δ⁵
```
(`LGT.LoopMethodBound.Plaquette.abs_sub_le_of_hasEigenvector`), and an eigenvalue outside the
window is at least `Δ - 2 |ε|` (`sub_le_of_not_window`). In any `W` the window space `Lᵢ` of `hᵢ`,
the span of its eigenvectors with eigenvalue in the window, satisfies
`dim (W ∩ Lᵢ) = dim (W ∩ ran p₀ⁱ)` (`LGT.LoopMethodBound.Plaquette.finrank_inf_windowSpace`).

## The lattice

The algebras of different ancillas commute, so the conditions `p₀ⁱ x = x` can be replaced by
`x ∈ Lᵢ` one plaquette after the other (`LGT.finrank_inf_iInf_eq_of_forall`): the joint window space
`L = ⋂ᵢ Lᵢ` satisfies `dim (G ∩ L) = dim (G ∩ K)` for every subspace `G` preserved by all
projections and hops (`finrank_inf_windowSpace`), in particular for `G = ⊤` and for every common
eigenspace `F_t` of the plaquette operators (`finrank_windowSpace_inf_plaquette`). So a tuple `t` is
a joint eigenvalue of the plaquette operators on `L` if and only if it is one on `K`.

## The result

Let `8 |εᵢ| ≤ Δ` for every plaquette. On `K ∩ F_t` the effective plaquette Hamiltonian
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` of
`LGT.LoopMethodLattice.Lattice.fourthOrderOn_eq` is the scalar
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - Σᵢ εᵢ⁴ tᵢ / Δ³`; `H` preserves `L ∩ F_t`, which has the same
dimension, and every eigenvalue of `H` there lies within `2048 Σᵢ εᵢ⁶ / Δ⁵` of that scalar
(`abs_sub_le_of_mem_windowSpace`). So the spectrum of `H` on `L` is, with multiplicities, the
spectrum of the effective plaquette Hamiltonian on `K` up to `2048 Σᵢ εᵢ⁶ / Δ⁵`. Every other
eigenvalue of `H` has an excited ancilla `j` and lies at least
`Δ - 2 |εⱼ| + 2 εⱼ² / Δ + 2048 εⱼ⁶ / Δ⁵` above `Σᵢ (-2 εᵢ² / Δ - 2048 εᵢ⁶ / Δ⁵)`, a lower bound
for every eigenvalue of `H` (`exists_sum_of_hasEigenvalue`, `hasEigenvalue_plaquette_or_le`).
The error is a sum of one term of order `εᵢ⁶ / Δ⁵` for each plaquette: for `N` plaquettes with
`|εᵢ| ≤ ε` it is `2048 N ε⁶ / Δ⁵`, extensive like the energy, while the global bound of
`LGTLean.Examples.LoopMethodSpectrum` is `2048 N⁶ ε⁶ / Δ⁵` and needs `8 N ε ≤ Δ`.

The low-energy space here is `L`, not the spectral subspace of `H` for the window `2 |λ| ≤ Δ`:
the low eigenvalues of `H` are near `-2 Σᵢ εᵢ² / Δ`, which leaves that window once there are
enough plaquettes, and they spread over an interval of length of order `Σᵢ εᵢ⁴ / Δ³`, so for
many plaquettes they can overlap the eigenvalues with one excited ancilla. The separation of the
low sector is plaquette by plaquette.

The effective Hamiltonian for the fermions of the source on the whole torus is
`LGT.LoopMethodSeries.loopMethod_torus` (`LGTLean.Examples.LoopMethodFock`); the source states no
error bound. In the bounds of this file the ancillas are those of `LGT.LoopMethodLattice.Lattice`,
one for each plaquette with commuting projections and hops, rather than the two fermion species of
[AngMom] on the special vertices; the low-energy sector is the joint window space `L` of the
plaquette Hamiltonians, not a spectral subspace of `H`. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

The electric term is not included: it does not commute with the plaquette operators, and the
plaquette Hamiltonians would not commute.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 (the loop method, "fourth
order processes", "the perturbative series … contains only even orders") and the figure
`loopfig` (lines 2403–2412). The source states no bound.

## Main definitions

* `LGT.LoopMethodBound.Plaquette.restrict`: a plaquette restricted to an invariant subspace.
* `LGT.LoopMethodBound.Plaquette.windowSpace`: the window space of one plaquette.
* `LGT.LoopMethodLattice.Lattice.localHam`: the plaquette Hamiltonian `hᵢ`.
* `LGT.LoopMethodLattice.Lattice.windowSpace`: the joint window space `L`.

## Main results

* `LGT.LoopMethodLattice.Lattice.commute_localHam`,
  `LGT.LoopMethodLattice.Lattice.commute_plaquetteOp_localHam`,
  `LGT.LoopMethodLattice.Lattice.penalty_add_hopping_eq_sum`: `H = Σᵢ hᵢ` with commuting terms.
* `LGT.LoopMethodBound.Plaquette.abs_sub_le_of_hasEigenvector`: one plaquette, eigenvector by
  eigenvector, with the error `2048 ε⁶ / Δ⁵`.
* `LGT.LoopMethodLattice.Lattice.exists_hasEigenvalue_plaquette_of_forall`: an eigenvalue of `H`
  on `L` is within `2048 Σᵢ εᵢ⁶ / Δ⁵` of the effective plaquette Hamiltonian on `K`.
* `LGT.LoopMethodLattice.Lattice.exists_hasEigenvalue_of_hasEigenvalue_plaquette`: the converse.
* `LGT.LoopMethodLattice.Lattice.finrank_windowSpace_inf_plaquette`,
  `LGT.LoopMethodLattice.Lattice.abs_sub_le_of_mem_windowSpace`: with multiplicities, sector by
  sector of the plaquette operators; `LGT.LoopMethodLattice.Lattice.finrank_inf_windowSpace`:
  the same in every invariant subspace.
* `LGT.LoopMethodLattice.Lattice.exists_sum_of_hasEigenvalue`: every eigenvalue of `H`,
  plaquette by plaquette, low or excited.
* `LGT.LoopMethodLattice.Lattice.hasEigenvalue_plaquette_or_le`: every eigenvalue of `H` is near
  the effective plaquette spectrum or carries the gap of an excited ancilla.
-/

namespace LGT

open Feshbach Module.End

open LoopMethodLattice (Lattice comm_apply)

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace LoopMethodBound

namespace Plaquette

variable (L : Plaquette E)

/-- An eigenvalue `t` of `U_□ + U_□†` satisfies `|t| ≤ 2`. -/
theorem abs_le_two_of_plaquetteOp {t : ℝ} {ψ : E} (hψ0 : ψ ≠ 0)
    (hT : L.plaquetteOp ψ = (t : ℂ) • ψ) : |t| ≤ 2 := by
  have h := L.norm_plaquetteOp_apply_le ψ
  rw [hT, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hψ0)

/-- **The Hamiltonian of one plaquette**, `h = Δ (1 - p₀) + ε (S + S⁻¹)`. Source: arXiv:1503.02312,
lines 2367–2372. -/
noncomputable def ham (Δ ε : ℝ) : Module.End ℂ E :=
  L.penalty Δ + L.hopping ε

theorem isSymmetric_ham (Δ ε : ℝ) : (L.ham Δ ε).IsSymmetric :=
  (L.isSymmetric_penalty Δ).add (L.isSymmetric_hopping ε)

theorem ham_mem (Δ ε : ℝ) : L.ham Δ ε ∈ L.algebra :=
  add_mem (L.penalty_mem Δ) (L.hopping_mem ε)

/-- **The window space** of one plaquette: the span of the eigenvectors of `H₀ + V` with an
eigenvalue in the window `2 |e| ≤ Δ`, the low-energy spectral subspace of the plaquette. -/
noncomputable def windowSpace (Δ ε : ℝ) : Submodule ℂ E :=
  spectralSubspace (L.ham Δ ε) {e | 2 * |e| ≤ Δ}

theorem ham_single (Δ ε : ℝ) :
    (Lattice.single L).penalty Δ + (Lattice.single L).hopping (fun _ ↦ ε) = L.ham Δ ε := by
  simp [Lattice.penalty, Lattice.hopping, Lattice.single, ham]

/-! ### Restriction to an invariant subspace -/

section Restrict

variable {W : Submodule ℂ E} (hW : ∀ X ∈ L.algebra, ∀ u ∈ W, X u ∈ W)

/-- **The restriction of a plaquette to an invariant subspace**: a subspace preserved by the
projections and the hops carries the restricted plaquette. -/
def restrict : Plaquette W where
  proj x := (L.proj x).restrict (hW _ (L.proj_mem x))
  hop := L.hop.restrict (hW _ L.hop_mem)
  hopInv := L.hopInv.restrict (hW _ L.hopInv_mem)
  isSymmetric_proj x := (L.isSymmetric_proj x).restrict_invariant _
  proj_mul_proj x y := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) (L.proj_mul_proj x y)
    split_ifs at h ⊢ <;> simpa [mul_apply_eq_comp] using h
  sum_proj := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) L.sum_proj
    simpa [LinearMap.coe_sum, Finset.sum_apply] using h
  inner_hop u w := L.inner_hop u w
  hop_mul_hopInv := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) L.hop_mul_hopInv
    simpa [mul_apply_eq_comp] using h
  hopInv_mul_hop := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) L.hopInv_mul_hop
    simpa [mul_apply_eq_comp] using h
  hop_mul_proj x := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) (L.hop_mul_proj x)
    simpa [mul_apply_eq_comp] using h

/-- The Hamiltonian of the restricted plaquette is the restriction of the Hamiltonian. -/
theorem ham_restrict (Δ ε : ℝ) :
    (L.restrict hW).ham Δ ε = (L.ham Δ ε).restrict (hW _ (L.ham_mem Δ ε)) := by
  ext u
  simp [restrict, ham, penalty, hopping, hops]

/-- The plaquette operator of the restricted plaquette is the restriction of the plaquette
operator. -/
theorem coe_restrict_plaquetteOp_apply (u : W) :
    (((L.restrict hW).plaquetteOp u : W) : E) = L.plaquetteOp u := by
  simp [plaquetteOp, restrict, pow_succ, mul_apply_eq_comp]

variable [FiniteDimensional ℂ E]

include hW in
/-- **The window space has the dimension of the low-energy space, in every invariant
subspace**: if `8 |ε| ≤ Δ` and `W` is preserved by the projections and the hops, then
`dim (W ∩ L) = dim (W ∩ K)`, where `L` is the window space and `K = ran p₀`. Source:
arXiv:1503.02312, lines 2367–2379. -/
theorem finrank_inf_windowSpace {Δ ε : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) :
    Module.finrank ℂ ↥(W ⊓ L.windowSpace Δ ε) = Module.finrank ℂ ↥(W ⊓ L.lowSpace) := by
  set M := Lattice.single (L.restrict hW)
  have hK : W ⊓ L.lowSpace = M.lowSpace.map W.subtype := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.coe_subtype, M.mem_lowSpace,
      L.mem_lowSpace]
    exact ⟨fun h ↦ ⟨⟨x, h.1⟩, fun _ ↦ Subtype.ext h.2, rfl⟩,
      fun ⟨y, hy, h⟩ ↦ h ▸ ⟨y.property, congrArg Subtype.val (hy ())⟩⟩
  have hH : ∀ i, (((L.isSymmetric_ham Δ ε).restrict_invariant (hW _ (L.ham_mem Δ ε))).eigenvalues
      rfl i) = ((M.isSymmetric_penalty Δ).add (M.isSymmetric_hopping fun _ ↦ ε)).eigenvalues
        rfl i := by
    simp only [M, ham_single, ham_restrict, implies_true]
  have hle := M.lowSpace.finrank_le
  rw [windowSpace, finrank_inf_spectralSubspace (L.isSymmetric_ham Δ ε) (hW _ (L.ham_mem Δ ε)) rfl,
    hK, Submodule.finrank_map_subtype_eq]
  simp only [hH, Set.mem_ofPred_eq, M.two_mul_abs_eigenvalues_le_iff hΔ (fun _ ↦ ε) (by simpa) rfl
    rfl]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_sub_le hle

end Restrict

/-! ### One plaquette, with the plaquette operator diagonal -/

variable [FiniteDimensional ℂ E]

/-- **Above the window**: if `8 |ε| ≤ Δ`, an eigenvalue `e` of `H₀ + V` outside the window
`2 |e| ≤ Δ` is at least `Δ - 2 |ε|`. Source: arXiv:1503.02312, lines 2367–2372 (the penalty
confines the ancilla). -/
theorem sub_le_of_not_window {Δ ε e : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) (he : ¬2 * |e| ≤ Δ)
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : L.ham Δ ε ψ = (e : ℂ) • ψ) : Δ - 2 * |ε| ≤ e := by
  set M := Lattice.single L
  rw [← L.ham_single] at hψ
  obtain ⟨i, hi⟩ := ((M.isSymmetric_penalty Δ).add
    (M.isSymmetric_hopping fun _ ↦ ε)).exists_eigenvalues_eq rfl
      (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hψ, hψ0⟩)
  obtain rfl := RCLike.ofReal_injective hi
  rw [M.two_mul_abs_eigenvalues_le_iff hΔ (fun _ ↦ ε) (by simpa) rfl rfl, not_le] at he
  simpa using Feshbach.sub_le_eigenvalues (M.isSymmetric_penalty Δ) (M.gap_penalty hΔ.le)
    (M.isSymmetric_hopping fun _ ↦ ε) (M.norm_hopping_apply_le fun _ ↦ ε) rfl rfl he

/-- **One plaquette, eigenvector by eigenvector.** If `8 |ε| ≤ Δ` and `ψ ≠ 0` is a common
eigenvector of `H₀ + V`, with eigenvalue `e` in the window `2 |e| ≤ Δ`, and of `U_□ + U_□†`, with
eigenvalue `t`, then `e` lies within `2048 ε⁶ / Δ⁵` of `-2 ε² / Δ + 2 ε⁴ / Δ³ - (ε⁴ / Δ³) t`.
The proof restricts the plaquette to the eigenspace of `U_□ + U_□†` for `t`, where the effective
plaquette operator is the scalar `t`. Source: arXiv:1503.02312, lines 2367–2379. -/
theorem abs_sub_le_of_hasEigenvector {Δ ε e t : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ)
    (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0) (hψ : L.ham Δ ε ψ = (e : ℂ) • ψ)
    (hT : L.plaquetteOp ψ = (t : ℂ) • ψ) :
    |e - (-(2 * ε ^ 2 / Δ) + 2 * ε ^ 4 / Δ ^ 3 - ε ^ 4 / Δ ^ 3 * t)| ≤
      2048 * ε ^ 6 / Δ ^ 5 := by
  have hW : ∀ X ∈ L.algebra, ∀ u ∈ eigenspace L.plaquetteOp (t : ℂ),
      X u ∈ eigenspace L.plaquetteOp (t : ℂ) := fun X hX u hu ↦
    apply_mem_eigenspace_of_commute (L.commute_plaquetteOp hX).symm hu
  set M := Lattice.single (L.restrict hW)
  have hev : HasEigenvalue (M.penalty Δ + M.hopping fun _ ↦ ε) (e : ℂ) := by
    refine hasEigenvalue_of_hasEigenvector (x := ⟨ψ, mem_eigenspace_iff.mpr hT⟩)
      ⟨mem_eigenspace_iff.mpr ?_, fun h ↦ hψ0 (congrArg Subtype.val h)⟩
    rw [ham_single, ham_restrict]
    exact Subtype.ext hψ
  obtain ⟨ν, hν, hle⟩ := M.exists_hasEigenvalue_plaquette hΔ (fun _ ↦ ε) (by simpa) he hev
  obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
  have h1 := congrArg (fun z : M.lowSpace ↦ ((z : eigenspace L.plaquetteOp (t : ℂ)) : E))
    (mem_eigenspace_iff.mp hx.1)
  have h2 : (((M.plaquette fun _ ↦ ε) x : eigenspace L.plaquetteOp (t : ℂ)) : E) =
      ((ε ^ 4 * t : ℝ) : ℂ) • ((x : eigenspace L.plaquetteOp (t : ℂ)) : E) := by
    rw [M.coe_plaquette_apply, Fintype.sum_unique, Submodule.coe_smul,
      show M.plaquetteOp default = (L.restrict hW).plaquetteOp from rfl,
      L.coe_restrict_plaquetteOp_apply hW, mem_eigenspace_iff.mp x.val.property, smul_smul]
    push_cast
    rfl
  have hν' : ν = ε ^ 4 * t := Complex.ofReal_injective (smul_left_injective ℂ
    (fun h ↦ hx.2 (Subtype.ext (Subtype.ext h))) (h1.symm.trans h2))
  simp only [Fintype.sum_unique] at hle
  rw [hν', (show Even 6 by decide).pow_abs] at hle
  convert hle using 3
  ring

/-- **The window, eigenvector by eigenvector**: under the hypotheses of
`abs_sub_le_of_hasEigenvector`, `e` lies between `-2 ε² / Δ - 2048 ε⁶ / Δ⁵` and
`-2 ε² / Δ + 4 ε⁴ / Δ³ + 2048 ε⁶ / Δ⁵`, since `|t| ≤ 2`. -/
theorem mem_Icc_of_hasEigenvector {Δ ε e t : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ)
    (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : L.ham Δ ε ψ = (e : ℂ) • ψ)
    (hT : L.plaquetteOp ψ = (t : ℂ) • ψ) :
    -(2 * ε ^ 2 / Δ) - 2048 * ε ^ 6 / Δ ^ 5 ≤ e ∧
      e ≤ -(2 * ε ^ 2 / Δ) + 4 * ε ^ 4 / Δ ^ 3 + 2048 * ε ^ 6 / Δ ^ 5 := by
  obtain ⟨h, h'⟩ := abs_le.mp (L.abs_sub_le_of_hasEigenvector hΔ h8 he hψ0 hψ hT)
  obtain ⟨ht, ht'⟩ := abs_le.mp (L.abs_le_two_of_plaquetteOp hψ0 hT)
  have hb : 0 ≤ ε ^ 4 / Δ ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_left ht' hb
  have h2 := mul_le_mul_of_nonneg_left ht hb
  have k2 : 2 * ε ^ 4 / Δ ^ 3 = 2 * (ε ^ 4 / Δ ^ 3) := by ring
  have k4 : 4 * ε ^ 4 / Δ ^ 3 = 4 * (ε ^ 4 / Δ ^ 3) := by ring
  rw [k2] at h h'
  rw [k4]
  constructor <;> linarith

end Plaquette

end LoopMethodBound

namespace LoopMethodLattice

open LoopMethodBound

namespace Lattice

variable (M : Lattice ι E)

/-! ### The Hamiltonian as a sum of commuting plaquette Hamiltonians -/

/-- The Hamiltonian `hᵢ = Δ (1 - p₀ⁱ) + εᵢ (Sᵢ + Sᵢ⁻¹)` of the plaquette `i`, the Hamiltonian of
one ancilla on one plaquette (`LGT.LoopMethodBound.Plaquette.ham`) for the ancilla `i`. Source:
arXiv:1503.02312, lines 2367–2372. -/
noncomputable abbrev localHam (Δ : ℝ) (ε : ι → ℝ) (i : ι) : Module.End ℂ E :=
  (M.plaq i).ham Δ (ε i)

/-- **The plaquette Hamiltonians commute**: `hᵢ hⱼ = hⱼ hᵢ`. -/
theorem commute_localHam (Δ : ℝ) (ε : ι → ℝ) (i j : ι) :
    Commute (M.localHam Δ ε i) (M.localHam Δ ε j) := by
  by_cases h : i = j
  · subst h
    exact Commute.refl _
  · exact M.commute_of_mem h ((M.plaq i).ham_mem _ _) ((M.plaq j).ham_mem _ _)

/-- **The plaquette operators commute with the plaquette Hamiltonians.** -/
theorem commute_plaquetteOp_localHam (Δ : ℝ) (ε : ι → ℝ) (j i : ι) :
    Commute (M.plaquetteOp j) (M.localHam Δ ε i) :=
  M.commute_plaquetteOp j ((M.plaq i).ham_mem _ _)

/-- The plaquette operators commute. -/
theorem commute_plaquetteOp_plaquetteOp (i j : ι) :
    Commute (M.plaquetteOp i) (M.plaquetteOp j) :=
  M.commute_plaquetteOp i (M.plaq j).plaquetteOp_mem

/-- `(Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)) φ = (Σᵢ εᵢ⁴ tᵢ) φ` for a common eigenvector `φ`. -/
theorem sum_smul_plaquetteOp_apply [Fintype ι] (ε t : ι → ℝ) {φ : E}
    (hφ : ∀ i, M.plaquetteOp i φ = (t i : ℂ) • φ) :
    (∑ i, ((ε i : ℂ) ^ 4) • M.plaquetteOp i) φ = ((∑ i, ε i ^ 4 * t i : ℝ) : ℂ) • φ := by
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, hφ, smul_smul,
    ← Finset.sum_smul]
  push_cast
  rfl

variable [Fintype ι]

/-- **`H = Σᵢ hᵢ`**: the Hamiltonian of the lattice is the sum of the plaquette Hamiltonians. -/
theorem penalty_add_hopping_eq_sum (Δ : ℝ) (ε : ι → ℝ) :
    M.penalty Δ + M.hopping ε = ∑ i, M.localHam Δ ε i := by
  simp only [penalty, hopping, Plaquette.ham, Finset.sum_add_distrib]

/-- The plaquette Hamiltonians commute with `H`. -/
theorem commute_localHam_penalty_add_hopping (Δ : ℝ) (ε : ι → ℝ) (i : ι) :
    Commute (M.localHam Δ ε i) (M.penalty Δ + M.hopping ε) := by
  rw [M.penalty_add_hopping_eq_sum]
  exact Commute.sum_right _ _ _ fun j _ ↦ M.commute_localHam Δ ε i j

/-- A common eigenvector of the `hᵢ` is an eigenvector of `H` with the sum of the eigenvalues. -/
theorem penalty_add_hopping_apply_of_forall (Δ : ℝ) (ε : ι → ℝ) {e : ι → ℝ} {ψ : E}
    (hψ : ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ) :
    (M.penalty Δ + M.hopping ε) ψ = ((∑ i, e i : ℝ) : ℂ) • ψ := by
  rw [M.penalty_add_hopping_eq_sum, LinearMap.coe_sum, Finset.sum_apply]
  simp only [hψ]
  rw [Complex.ofReal_sum, Finset.sum_smul]

/-- The sum of the single-plaquette values `-2 εᵢ² / Δ + 2 εᵢ⁴ / Δ³ - (εᵢ⁴ / Δ³) tᵢ`. -/
private theorem sum_plaquette_value (Δ : ℝ) (ε t : ι → ℝ) :
    ∑ i, (-(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i) =
      -(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 - (∑ i, ε i ^ 4 * t i) / Δ ^ 3 := by
  have h : ∀ i, -(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i =
      -(2 / Δ) * ε i ^ 2 + 2 / Δ ^ 3 * ε i ^ 4 - 1 / Δ ^ 3 * (ε i ^ 4 * t i) := fun i ↦ by ring
  rw [Finset.sum_congr rfl fun i _ ↦ h i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The errors of the plaquettes add up. -/
private theorem abs_sum_sub_le {Δ : ℝ} (ε t e : ι → ℝ)
    (h : ∀ i, |e i - (-(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i)| ≤
      2048 * ε i ^ 6 / Δ ^ 5) :
    |∑ i, e i - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 -
        (∑ i, ε i ^ 4 * t i) / Δ ^ 3)| ≤ 2048 * (∑ i, ε i ^ 6) / Δ ^ 5 := by
  rw [← sum_plaquette_value, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, |e i - (-(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2048 * ε i ^ 6 / Δ ^ 5 := Finset.sum_le_sum fun i _ ↦ h i
    _ = 2048 * (∑ i, ε i ^ 6) / Δ ^ 5 := by rw [Finset.mul_sum, Finset.sum_div]

variable [FiniteDimensional ℂ E]

/-! ### The joint window space, with multiplicities -/

/-- **The joint window space** `L = ⋂ᵢ Lᵢ`, with `Lᵢ` the window space of the plaquette
Hamiltonian `hᵢ`: the span of the common eigenvectors of the `hᵢ` with every eigenvalue in its
window. Source: arXiv:1503.02312, lines 2367–2379 (the low-energy sector of the ancillas). -/
noncomputable def windowSpace (Δ : ℝ) (ε : ι → ℝ) : Submodule ℂ E :=
  ⨅ i, (M.plaq i).windowSpace Δ (ε i)

omit [Fintype ι] [FiniteDimensional ℂ E] in
theorem mem_windowSpace {Δ : ℝ} {ε : ι → ℝ} {x : E} :
    x ∈ M.windowSpace Δ ε ↔ ∀ i, x ∈ (M.plaq i).windowSpace Δ (ε i) :=
  Submodule.mem_iInf _

omit [Fintype ι] in
/-- **The joint window space has the dimension of `K`, in every invariant subspace.** If
`8 |εᵢ| ≤ Δ` for every plaquette and `G` is preserved by the projections and the hops of every
ancilla, then `dim (G ∩ L) = dim (G ∩ K)`. Source: arXiv:1503.02312, lines 2367–2379. -/
theorem finrank_inf_windowSpace [Finite ι] {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {G : Submodule ℂ E}
    (hG : ∀ i, ∀ X ∈ (M.plaq i).algebra, ∀ u ∈ G, X u ∈ G) :
    Module.finrank ℂ ↥(G ⊓ M.windowSpace Δ ε) = Module.finrank ℂ ↥(G ⊓ M.lowSpace) :=
  finrank_inf_iInf_eq_of_forall (𝒜 := fun i ↦ ((M.plaq i).algebra : Set (Module.End ℂ E)))
    (fun i _ hW ↦ (M.plaq i).finrank_inf_windowSpace hW hΔ (h8 i))
    (fun i j h X hX u hu ↦ (M.plaq j).mem_lowSpace.mpr (by
      rw [← comm_apply (M.commute_of_mem h hX ((M.plaq j).proj_mem 0)),
        (M.plaq j).mem_lowSpace.mp hu]))
    (fun _ j h _ hX _ hu ↦ apply_mem_spectralSubspace
      (M.commute_of_mem h hX ((M.plaq j).ham_mem _ _)) hu) hG

/-- The common eigenspace `F_t` of the plaquette operators for the eigenvalues `tᵢ`. -/
def plaquetteSector (t : ι → ℝ) : Submodule ℂ E :=
  ⨅ j, eigenspace (M.plaquetteOp j) (t j : ℂ)

omit [Fintype ι] [FiniteDimensional ℂ E] in
theorem mem_plaquetteSector {t : ι → ℝ} {x : E} :
    x ∈ M.plaquetteSector t ↔ ∀ j, M.plaquetteOp j x = (t j : ℂ) • x := by
  simp only [plaquetteSector, Submodule.mem_iInf, mem_eigenspace_iff]

omit [Fintype ι] [FiniteDimensional ℂ E] in
/-- The algebra of every ancilla preserves the common eigenspaces of the plaquette operators. -/
theorem apply_mem_plaquetteSector {t : ι → ℝ} (i : ι) {X : Module.End ℂ E}
    (hX : X ∈ (M.plaq i).algebra) {u : E} (hu : u ∈ M.plaquetteSector t) :
    X u ∈ M.plaquetteSector t := by
  simp only [plaquetteSector, Submodule.mem_iInf] at hu ⊢
  exact fun j ↦ apply_mem_eigenspace_of_commute (M.commute_plaquetteOp j hX).symm (hu j)

omit [Fintype ι] in
/-- **Multiplicities, sector by sector.** If `8 |εᵢ| ≤ Δ` for every plaquette, for every tuple
`t` the common eigenspace of the plaquette operators `U_□ᵢ + U_□ᵢ†` for the eigenvalues `tᵢ` meets
the joint window space `L` and the low-energy space `K` in subspaces of the same dimension. On
`K` that subspace is an eigenspace of the effective Hamiltonian, for the eigenvalue
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - Σᵢ εᵢ⁴ tᵢ / Δ³`; on `L`, every eigenvalue of `H` is within
`2048 Σᵢ εᵢ⁶ / Δ⁵` of it (`abs_sub_le_of_mem_windowSpace`). Source: arXiv:1503.02312,
lines 2367–2379. -/
theorem finrank_windowSpace_inf_plaquette [Finite ι] {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) (t : ι → ℝ) :
    Module.finrank ℂ ↥(M.plaquetteSector t ⊓ M.windowSpace Δ ε) =
      Module.finrank ℂ ↥(M.plaquetteSector t ⊓ M.lowSpace) :=
  M.finrank_inf_windowSpace hΔ ε h8 fun i _ hX _ hu ↦ M.apply_mem_plaquetteSector i hX hu

omit [Fintype ι] in
/-- **The joint eigenvalues of the plaquette operators are the same on `L` and on `K`**: if
`8 |εᵢ| ≤ Δ` for every plaquette, a tuple `t` has a common eigenvector in the joint window space if
and only if it has one in the low-energy space. -/
theorem exists_mem_windowSpace_iff [Finite ι] {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) (t : ι → ℝ) :
    (∃ ψ ∈ M.windowSpace Δ ε, ψ ≠ 0 ∧ ∀ i, M.plaquetteOp i ψ = (t i : ℂ) • ψ) ↔
      ∃ φ ∈ M.lowSpace, φ ≠ 0 ∧ ∀ i, M.plaquetteOp i φ = (t i : ℂ) • φ := by
  have key : ∀ W : Submodule ℂ E,
      (∃ ψ ∈ W, ψ ≠ 0 ∧ ∀ i, M.plaquetteOp i ψ = (t i : ℂ) • ψ) ↔
        0 < Module.finrank ℂ ↥(M.plaquetteSector t ⊓ W) := fun W ↦ by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
    simp only [Submodule.mem_inf, mem_plaquetteSector]
    exact ⟨fun ⟨x, hx, h0, h⟩ ↦ ⟨x, ⟨h, hx⟩, h0⟩, fun ⟨x, ⟨h, hx⟩, h0⟩ ↦ ⟨x, hx, h0, h⟩⟩
  rw [key, key, M.finrank_windowSpace_inf_plaquette hΔ ε h8]

/-! ### From the eigenvectors of `H` to the plaquette operators on `K` -/

omit [Fintype ι] in
/-- **The plaquettes, eigenvector by eigenvector, uniformly in the size of the lattice.** Let
`8 |εᵢ| ≤ Δ` for every plaquette, and let `ψ ≠ 0` be a common eigenvector of the plaquette
Hamiltonians `hᵢ`, with eigenvalues `eᵢ` in the windows `2 |eᵢ| ≤ Δ`. Then there are joint
eigenvalues `tᵢ` of the plaquette operators `U_□ᵢ + U_□ᵢ†` on the low-energy space `K` (with a
common eigenvector in `K`) such that each `eᵢ` lies within `2048 εᵢ⁶ / Δ⁵` of
`-2 εᵢ² / Δ + 2 εᵢ⁴ / Δ³ - (εᵢ⁴ / Δ³) tᵢ`. The hypotheses and the errors are per plaquette.
Source: arXiv:1503.02312, lines 2367–2379. -/
theorem exists_plaquette_of_forall {Δ : ℝ} [Finite ι] (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {e : ι → ℝ} (he : ∀ i, 2 * |e i| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ) :
    ∃ t : ι → ℝ, (∃ φ ∈ M.lowSpace, φ ≠ 0 ∧ ∀ i, M.plaquetteOp i φ = (t i : ℂ) • φ) ∧
      ∀ i, |e i - (-(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i)| ≤
        2048 * ε i ^ 6 / Δ ^ 5 := by
  obtain ⟨y, hy, hy0, t, ht⟩ := exists_forall_apply_eq_smul_of_commute
    (W := ⨅ i, eigenspace (M.localHam Δ ε i) (e i : ℂ))
    (fun i ↦ (M.plaq i).isSymmetric_plaquetteOp) M.commute_plaquetteOp_plaquetteOp
    (fun j z hz ↦ Submodule.mem_iInf _ |>.mpr fun i ↦ apply_mem_eigenspace_of_commute
      (M.commute_plaquetteOp_localHam Δ ε j i) (Submodule.mem_iInf _ |>.mp hz i))
    (Submodule.mem_iInf _ |>.mpr fun i ↦ mem_eigenspace_iff.mpr (hψ i)) hψ0
  have hy' := Submodule.mem_iInf _ |>.mp hy
  exact ⟨t, (M.exists_mem_windowSpace_iff hΔ ε h8 t).mp ⟨y, M.mem_windowSpace.mpr fun i ↦
    eigenspace_le_spectralSubspace (he i) (hy' i), hy0, ht⟩, fun i ↦
    (M.plaq i).abs_sub_le_of_hasEigenvector hΔ (h8 i) (he i) hy0
      (mem_eigenspace_iff.mp (hy' i)) (ht i)⟩

/-- **The plaquettes at fourth order, uniformly in the size of the lattice.** If `8 |εᵢ| ≤ Δ`
for every plaquette and `ψ ≠ 0` is a common eigenvector of the `hᵢ` with eigenvalues `eᵢ` in the
windows `2 |eᵢ| ≤ Δ`, then `ψ` is an eigenvector of `H = H₀ + V` with eigenvalue `Σᵢ eᵢ`, and
`Σᵢ eᵢ` lies within `2048 Σᵢ εᵢ⁶ / Δ⁵` of `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν / Δ³` for an
eigenvalue `ν` of `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K`. The error is a sum of one term for each
plaquette, of order `ε⁶ / Δ⁵`. Source: arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`
(lines 2403–2412). -/
theorem exists_hasEigenvalue_plaquette_of_forall {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {e : ι → ℝ} (he : ∀ i, 2 * |e i| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ) :
    (M.penalty Δ + M.hopping ε) ψ = ((∑ i, e i : ℝ) : ℂ) • ψ ∧
      ∃ ν : ℝ, HasEigenvalue (M.plaquette ε) (ν : ℂ) ∧
        |∑ i, e i - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 - ν / Δ ^ 3)| ≤
          2048 * (∑ i, ε i ^ 6) / Δ ^ 5 := by
  obtain ⟨t, ⟨φ, hφK, hφ0, hφ⟩, hb⟩ := M.exists_plaquette_of_forall hΔ ε h8 he hψ0 hψ
  refine ⟨M.penalty_add_hopping_apply_of_forall Δ ε hψ, ∑ i, ε i ^ 4 * t i,
    hasEigenvalue_of_hasEigenvector (x := ⟨φ, hφK⟩) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩,
    abs_sum_sub_le ε t e hb⟩
  · refine Subtype.ext ?_
    rw [coe_plaquette_apply, Submodule.coe_smul, ← M.sum_smul_plaquetteOp_apply ε t hφ]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  · exact fun h ↦ hφ0 (congrArg Subtype.val h)

/-! ### From the plaquette operators on `K` to the eigenvectors of `H` -/

omit [Fintype ι] in
/-- **Every joint eigenvalue of the plaquette operators on `K` comes from the windows**: if
`8 |εᵢ| ≤ Δ` for every plaquette and `φ ∈ K`, `φ ≠ 0`, is a common eigenvector of the plaquette
operators with eigenvalues `tᵢ`, then there is a common eigenvector `ψ ≠ 0` of the `hᵢ` and of the
plaquette operators, with eigenvalues `eᵢ` in the windows `2 |eᵢ| ≤ Δ` and the same `tᵢ`, each
`eᵢ` within `2048 εᵢ⁶ / Δ⁵` of `-2 εᵢ² / Δ + 2 εᵢ⁴ / Δ³ - (εᵢ⁴ / Δ³) tᵢ`. Source:
arXiv:1503.02312, lines 2367–2379. -/
theorem exists_forall_of_plaquette {Δ : ℝ} [Finite ι] (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {t : ι → ℝ} {φ : E} (hφK : φ ∈ M.lowSpace) (hφ0 : φ ≠ 0)
    (hφ : ∀ i, M.plaquetteOp i φ = (t i : ℂ) • φ) :
    ∃ ψ : E, ψ ≠ 0 ∧ ∃ e : ι → ℝ, ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ ∧
      M.plaquetteOp i ψ = (t i : ℂ) • ψ ∧ 2 * |e i| ≤ Δ ∧
      |e i - (-(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i)| ≤
        2048 * ε i ^ 6 / Δ ^ 5 := by
  obtain ⟨x, hxL, hx0, hx⟩ := (M.exists_mem_windowSpace_iff hΔ ε h8 t).mpr ⟨φ, hφK, hφ0, hφ⟩
  obtain ⟨ψ, hψ, hψ0, e, he⟩ := exists_forall_apply_eq_smul_of_commute
    (fun i ↦ (M.plaq i).isSymmetric_ham Δ (ε i)) (M.commute_localHam Δ ε)
    (W := M.plaquetteSector t ⊓ M.windowSpace Δ ε)
    (fun i z hz ↦ ⟨M.apply_mem_plaquetteSector i ((M.plaq i).ham_mem _ _) hz.1,
      M.mem_windowSpace.mpr fun j ↦ apply_mem_spectralSubspace (M.commute_localHam Δ ε i j)
        (M.mem_windowSpace.mp hz.2 j)⟩)
    ⟨M.mem_plaquetteSector.mpr hx, hxL⟩ hx0
  have hT := M.mem_plaquetteSector.mp hψ.1
  have hw : ∀ i, 2 * |e i| ≤ Δ := fun i ↦ mem_of_mem_spectralSubspace
    ((M.plaq i).isSymmetric_ham Δ (ε i)) hψ0 (M.mem_windowSpace.mp hψ.2 i) (he i)
  exact ⟨ψ, hψ0, e, fun i ↦ ⟨he i, hT i, hw i,
    (M.plaq i).abs_sub_le_of_hasEigenvector hΔ (h8 i) (hw i) hψ0 (he i) (hT i)⟩⟩

/-- **The converse, uniformly in the size of the lattice.** If `8 |εᵢ| ≤ Δ` for every plaquette,
every eigenvalue `ν` of `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K` gives an eigenvalue `λ` of `H = H₀ + V`
within `2048 Σᵢ εᵢ⁶ / Δ⁵` of `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν / Δ³`, with an eigenvector that
is a common eigenvector of the `hᵢ` with eigenvalues in the windows `2 |eᵢ| ≤ Δ`. Source:
arXiv:1503.02312, lines 2367–2379. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_plaquette {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {ν : ℝ} (hν : HasEigenvalue (M.plaquette ε) (ν : ℂ)) :
    ∃ ψ : E, ψ ≠ 0 ∧ ∃ e : ι → ℝ, (∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ ∧ 2 * |e i| ≤ Δ) ∧
      (M.penalty Δ + M.hopping ε) ψ = ((∑ i, e i : ℝ) : ℂ) • ψ ∧
      |∑ i, e i - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 - ν / Δ ^ 3)| ≤
        2048 * (∑ i, ε i ^ 6) / Δ ^ 5 := by
  obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
  set Q : Module.End ℂ E := ∑ i, ((ε i : ℂ) ^ 4) • M.plaquetteOp i
  set W : Submodule ℂ E := M.lowSpace ⊓ eigenspace Q (ν : ℂ)
  have hmem : ∀ z, z ∈ W ↔ z ∈ M.lowSpace ∧ Q z = (ν : ℂ) • z := fun z ↦ by
    simp only [W, Submodule.mem_inf, mem_eigenspace_iff]
  have hxW : (x : E) ∈ W := by
    refine (hmem _).mpr ⟨x.property, ?_⟩
    have h := congrArg Subtype.val (mem_eigenspace_iff.mp hx.1)
    rw [coe_plaquette_apply] at h
    simpa only [Q, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Submodule.coe_smul] using h
  have hQ : ∀ j, Commute (M.plaquetteOp j) Q := fun j ↦
    Commute.sum_right _ _ _ fun i _ ↦ (M.commute_plaquetteOp_plaquetteOp j i).smul_right _
  obtain ⟨φ, hφW, hφ0, t, ht⟩ := exists_forall_apply_eq_smul_of_commute
    (fun i ↦ (M.plaq i).isSymmetric_plaquetteOp) M.commute_plaquetteOp_plaquetteOp
    (fun j z hz ↦ by
      rw [hmem] at hz ⊢
      have h := comm_apply (hQ j) z
      rw [hz.2, map_smul] at h
      exact ⟨M.plaquetteOp_apply_mem j hz.1, h.symm⟩)
    hxW (fun h ↦ hx.2 (Subtype.ext h))
  rw [hmem] at hφW
  have hνt : ν = ∑ i, ε i ^ 4 * t i := by
    have h := hφW.2
    rw [M.sum_smul_plaquetteOp_apply ε t ht] at h
    exact Complex.ofReal_injective (smul_left_injective ℂ hφ0 h).symm
  obtain ⟨ψ, hψ0, e, he⟩ := M.exists_forall_of_plaquette hΔ ε h8 hφW.1 hφ0 ht
  refine ⟨ψ, hψ0, e, fun i ↦ ⟨(he i).1, (he i).2.2.1⟩,
    M.penalty_add_hopping_apply_of_forall Δ ε fun i ↦ (he i).1, ?_⟩
  rw [hνt]
  exact abs_sum_sub_le ε t e fun i ↦ (he i).2.2.2

/-- **The plaquettes on the joint window space.** If `8 |εᵢ| ≤ Δ` for every plaquette and
`x ∈ L`, `x ≠ 0`, is an eigenvector of `H = H₀ + V` with eigenvalue `λ` and a common eigenvector
of the plaquette operators with eigenvalues `tᵢ`, then `λ` lies within `2048 Σᵢ εᵢ⁶ / Δ⁵` of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - Σᵢ εᵢ⁴ tᵢ / Δ³`. With `finrank_windowSpace_inf_plaquette`, the
spectrum of `H` on `L` is, with multiplicities, that of the effective plaquette Hamiltonian on
`K`, to `O(Σᵢ εᵢ⁶ / Δ⁵)`. Source: arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`
(lines 2403–2412). -/
theorem abs_sub_le_of_mem_windowSpace {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {t : ι → ℝ} {lam : ℝ} {x : E} (hxL : x ∈ M.windowSpace Δ ε)
    (hx0 : x ≠ 0) (hxT : ∀ i, M.plaquetteOp i x = (t i : ℂ) • x)
    (hx : (M.penalty Δ + M.hopping ε) x = (lam : ℂ) • x) :
    |lam - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 -
        (∑ i, ε i ^ 4 * t i) / Δ ^ 3)| ≤ 2048 * (∑ i, ε i ^ 6) / Δ ^ 5 := by
  obtain ⟨y, hy, hy0, e, he⟩ := exists_forall_apply_eq_smul_of_commute
    (fun i ↦ (M.plaq i).isSymmetric_ham Δ (ε i)) (M.commute_localHam Δ ε)
    (W := eigenspace (M.penalty Δ + M.hopping ε) (lam : ℂ) ⊓
      (M.plaquetteSector t ⊓ M.windowSpace Δ ε))
    (fun i z hz ↦ ⟨apply_mem_eigenspace_of_commute
      (M.commute_localHam_penalty_add_hopping Δ ε i) hz.1,
      M.apply_mem_plaquetteSector i ((M.plaq i).ham_mem _ _) hz.2.1,
      M.mem_windowSpace.mpr fun j ↦ apply_mem_spectralSubspace (M.commute_localHam Δ ε i j)
        (M.mem_windowSpace.mp hz.2.2 j)⟩)
    ⟨mem_eigenspace_iff.mpr hx, M.mem_plaquetteSector.mpr hxT, hxL⟩ hx0
  have hsum : lam = ∑ i, e i := by
    have h := mem_eigenspace_iff.mp hy.1
    rw [M.penalty_add_hopping_apply_of_forall Δ ε he] at h
    exact (Complex.ofReal_injective (smul_left_injective ℂ hy0 h)).symm
  rw [hsum]
  exact abs_sum_sub_le ε t e fun i ↦ (M.plaq i).abs_sub_le_of_hasEigenvector hΔ (h8 i)
    (mem_of_mem_spectralSubspace ((M.plaq i).isSymmetric_ham Δ (ε i)) hy0
      (M.mem_windowSpace.mp hy.2.2 i) (he i)) hy0 (he i) (M.mem_plaquetteSector.mp hy.2.1 i)

/-! ### The whole spectrum, and the gap above the windows -/

/-- **Every eigenvalue of `H` is a sum of eigenvalues of the plaquette Hamiltonians**: an
eigenvalue `λ` of `H = Σᵢ hᵢ` has an eigenvector that is a common eigenvector of the `hᵢ`, with
eigenvalues `eᵢ` summing to `λ`, and of the plaquette operators. -/
theorem exists_forall_of_hasEigenvalue (Δ : ℝ) (ε : ι → ℝ) {lam : ℝ}
    (hlam : HasEigenvalue (M.penalty Δ + M.hopping ε) (lam : ℂ)) :
    ∃ ψ : E, ψ ≠ 0 ∧ ∃ e t : ι → ℝ, lam = ∑ i, e i ∧
      ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ ∧ M.plaquetteOp i ψ = (t i : ℂ) • ψ := by
  obtain ⟨x, hx⟩ := hlam.exists_hasEigenvector
  have hC : ∀ j i, Commute (M.plaquetteOp j) (M.localHam Δ ε i) :=
    M.commute_plaquetteOp_localHam Δ ε
  obtain ⟨ψ, hψ, hψ0, u, hu⟩ := exists_forall_apply_eq_smul_of_commute
    (T := Sum.elim (M.localHam Δ ε) M.plaquetteOp)
    (W := eigenspace (M.penalty Δ + M.hopping ε) (lam : ℂ))
    (Sum.rec (fun i ↦ (M.plaq i).isSymmetric_ham Δ (ε i)) fun i ↦
      (M.plaq i).isSymmetric_plaquetteOp)
    (Sum.rec (fun i ↦ Sum.rec (M.commute_localHam Δ ε i) fun j ↦ (hC j i).symm) fun j ↦
      Sum.rec (hC j) (M.commute_plaquetteOp_plaquetteOp j))
    (Sum.rec (fun i _ hz ↦ apply_mem_eigenspace_of_commute
      (M.commute_localHam_penalty_add_hopping Δ ε i) hz) fun j _ hz ↦
      apply_mem_eigenspace_of_commute (by
        rw [M.penalty_add_hopping_eq_sum]
        exact Commute.sum_right _ _ _ fun i _ ↦ hC j i) hz) hx.1 hx.2
  have he : ∀ i, M.localHam Δ ε i ψ = (u (Sum.inl i) : ℂ) • ψ := fun i ↦ hu (Sum.inl i)
  refine ⟨ψ, hψ0, fun i ↦ u (Sum.inl i), fun i ↦ u (Sum.inr i), ?_,
    fun i ↦ ⟨he i, hu (Sum.inr i)⟩⟩
  have h := mem_eigenspace_iff.mp hψ
  rw [M.penalty_add_hopping_apply_of_forall Δ ε he] at h
  exact Complex.ofReal_injective (smul_left_injective ℂ hψ0 h).symm

/-- **The spectrum of `H`, plaquette by plaquette, uniformly in the size of the lattice.** If
`8 |εᵢ| ≤ Δ` for every plaquette, every eigenvalue `λ` of `H = H₀ + V` is a sum `Σᵢ eᵢ` of
eigenvalues of the plaquette Hamiltonians, with joint eigenvalues `tᵢ`, `|tᵢ| ≤ 2`, of the
plaquette operators, such that for each plaquette either `eᵢ` is in the window `2 |eᵢ| ≤ Δ` and
within `2048 εᵢ⁶ / Δ⁵` of `-2 εᵢ² / Δ + 2 εᵢ⁴ / Δ³ - (εᵢ⁴ / Δ³) tᵢ`, or the ancilla `i` is excited:
`2 |eᵢ| > Δ` and `eᵢ ≥ Δ - 2 |εᵢ|`. Source: arXiv:1503.02312, lines 2367–2379. -/
theorem exists_sum_of_hasEigenvalue {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {lam : ℝ}
    (hlam : HasEigenvalue (M.penalty Δ + M.hopping ε) (lam : ℂ)) :
    ∃ e t : ι → ℝ, lam = ∑ i, e i ∧ ∀ i, |t i| ≤ 2 ∧
      ((2 * |e i| ≤ Δ ∧
        |e i - (-(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i)| ≤
          2048 * ε i ^ 6 / Δ ^ 5) ∨
        (Δ < 2 * |e i| ∧ Δ - 2 * |ε i| ≤ e i)) := by
  obtain ⟨ψ, hψ0, e, t, hsum, h⟩ := M.exists_forall_of_hasEigenvalue Δ ε hlam
  refine ⟨e, t, hsum, fun i ↦ ⟨(M.plaq i).abs_le_two_of_plaquetteOp hψ0 (h i).2, ?_⟩⟩
  by_cases hw : 2 * |e i| ≤ Δ
  · exact Or.inl ⟨hw, (M.plaq i).abs_sub_le_of_hasEigenvector hΔ (h8 i) hw hψ0 (h i).1 (h i).2⟩
  · exact Or.inr ⟨not_le.mp hw, (M.plaq i).sub_le_of_not_window hΔ (h8 i) hw hψ0 (h i).1⟩

/-- **A gap for each excited ancilla, uniformly in the size of the lattice.** If `8 |εᵢ| ≤ Δ`
for every plaquette, every eigenvalue `λ` of `H = H₀ + V` either lies within `2048 Σᵢ εᵢ⁶ / Δ⁵`
of `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν / Δ³` for an eigenvalue `ν` of `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on
`K`, or some ancilla `j` is excited and `λ ≥ Σ_{i ≠ j} ℓᵢ + Δ - 2 |εⱼ|`, where
`ℓᵢ = -2 εᵢ² / Δ - 2048 εᵢ⁶ / Δ⁵` is a lower bound for every eigenvalue of `hᵢ`. Since `Σᵢ ℓᵢ`
is below every eigenvalue of `H`, an excited ancilla costs at least `Δ - 2 |εⱼ| - ℓⱼ` above it.
The low-energy eigenvalues themselves spread over an interval of length of order `Σᵢ εᵢ⁴ / Δ³`,
which grows with the number of plaquettes, so for many plaquettes they are not separated from the
excited ones by a gap of `H`; the separation is plaquette by plaquette. Source:
arXiv:1503.02312, lines 2367–2379. -/
theorem hasEigenvalue_plaquette_or_le {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {lam : ℝ}
    (hlam : HasEigenvalue (M.penalty Δ + M.hopping ε) (lam : ℂ)) :
    (∃ ν : ℝ, HasEigenvalue (M.plaquette ε) (ν : ℂ) ∧
      |lam - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 - ν / Δ ^ 3)| ≤
        2048 * (∑ i, ε i ^ 6) / Δ ^ 5) ∨
    ∃ j, ∑ i, (-(2 * ε i ^ 2 / Δ) - 2048 * ε i ^ 6 / Δ ^ 5) +
      (Δ - 2 * |ε j| - (-(2 * ε j ^ 2 / Δ) - 2048 * ε j ^ 6 / Δ ^ 5)) ≤ lam := by
  classical
  obtain ⟨ψ, hψ0, e, t, rfl, h⟩ := M.exists_forall_of_hasEigenvalue Δ ε hlam
  by_cases hall : ∀ i, 2 * |e i| ≤ Δ
  · obtain ⟨-, ν, hν, hb⟩ :=
      M.exists_hasEigenvalue_plaquette_of_forall hΔ ε h8 hall hψ0 fun i ↦ (h i).1
    exact Or.inl ⟨ν, hν, hb⟩
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    refine Or.inr ⟨j, ?_⟩
    have hlow : ∀ i, -(2 * ε i ^ 2 / Δ) - 2048 * ε i ^ 6 / Δ ^ 5 ≤ e i := fun i ↦ by
      by_cases hw : 2 * |e i| ≤ Δ
      · exact ((M.plaq i).mem_Icc_of_hasEigenvector hΔ (h8 i) hw hψ0 (h i).1 (h i).2).1
      · have h1 := (M.plaq i).sub_le_of_not_window hΔ (h8 i) hw hψ0 (h i).1
        have h2 : 0 ≤ 2 * ε i ^ 2 / Δ + 2048 * ε i ^ 6 / Δ ^ 5 := by positivity
        linarith [h8 i, abs_nonneg (ε i)]
    have hj' := (M.plaq j).sub_le_of_not_window hΔ (h8 j) (not_le.mpr hj) hψ0 (h j).1
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase j) ↦ hlow i
    rw [← Finset.add_sum_erase _ e (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i ↦ -(2 * ε i ^ 2 / Δ) - 2048 * ε i ^ 6 / Δ ^ 5)
        (Finset.mem_univ j)]
    linarith

end Lattice

end LoopMethodLattice

end LGT
