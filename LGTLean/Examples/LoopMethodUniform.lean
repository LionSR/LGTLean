/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodConverse
import LGTLean.Reduction.CommonEigenvector

/-!
# The loop method: bounds uniform in the size of the lattice

The bounds of `LGT.LoopMethodLattice` and `LGT.LoopMethodConverse` for one ancilla on each of
several plaquettes need `8 Σᵢ |εᵢ| ≤ Δ` and have errors in powers of `Σᵢ |εᵢ|`: they degrade with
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

Fix a plaquette. Its projections and hops commute with `T = S⁴ + S⁻⁴`, so they restrict to each
eigenspace of `T` (`LGT.LoopMethodBound.Plaquette.restrict`), where the plaquette operator on the
low-energy space is the scalar `t`. The converse bound of `LGT.LoopMethodConverse` on the
restriction gives, for `8 |ε| ≤ Δ`: a common eigenvector of `h` and `T` with eigenvalues `e` and
`t`, `2 |e| ≤ Δ`, satisfies
```
|e - (-2 ε² / Δ + 2 ε⁴ / Δ³ - (ε⁴ / Δ³) t)| ≤ 2048 ε⁶ / Δ⁵
```
(`LGT.LoopMethodBound.Plaquette.abs_sub_le_of_hasEigenvector`), and an eigenvalue outside the
window is at least `Δ - 2 |ε|` (`sub_le_of_not_window`).

## The lattice

An eigenvector of `h` in the window is not annihilated by `p₀`
(`LGT.LoopMethodBound.Plaquette.proj_apply_ne_zero`), and `p₀ⁱ` commutes with `hⱼ`, `j ≠ i`, and
with every `Tⱼ`. Applying the `p₀ⁱ` one plaquette after the other to a common eigenvector with
every `eᵢ` in its window gives a vector of `K = ⋂ᵢ ran p₀ⁱ` with the same eigenvalues `tᵢ` of the
plaquette operators (`exists_mem_lowSpace_of_forall`). Conversely, from a common eigenvector of
the `Tⱼ` in `K`, one plaquette after the other, the subspace cut out by the eigenvalues already
chosen, the projections `p₀ⁱ` not yet used, and the `tⱼ` is invariant under the next ancilla and
meets its `ran p₀`, so it contains an eigenvector of the next `hᵢ` in its window
(`LGT.LoopMethodBound.Plaquette.exists_hasEigenvector_window`, `exists_forall_of_plaquette`).

## Multiplicities

Let `Lᵢ` be the window space of `hᵢ`, the span of its eigenvectors with eigenvalue in the window
(`LGT.LoopMethodBound.Plaquette.windowSpace`), and `L = ⋂ᵢ Lᵢ` the joint window space
(`windowSpace`). In a subspace `W` preserved by the projections and hops of one ancilla, the
restricted plaquette has exactly `dim (W ∩ ran p₀)` eigenvalues in the window
(`LGT.LoopMethodBound.Plaquette.two_mul_abs_eigenvalues_le_iff`), and their eigenvectors span
`W ∩ Lᵢ`, since an eigenvector outside the window is orthogonal to `Lᵢ`; so
`dim (W ∩ Lᵢ) = dim (W ∩ ran p₀ⁱ)` (`LGT.LoopMethodBound.Plaquette.finrank_inf_windowSpace`).
Replacing the conditions `p₀ⁱ x = x` by `x ∈ Lᵢ` one plaquette after the other gives
`dim (L ∩ G) = dim (K ∩ G)` for every subspace `G` preserved by all projections and hops
(`finrank_windowSpace_inf`), in particular for `G = ⊤` and for every common eigenspace `F_t` of
the plaquette operators (`finrank_windowSpace_inf_plaquette`).

## The result

Let `8 |εᵢ| ≤ Δ` for every plaquette. On `K ∩ F_t` the effective plaquette Hamiltonian
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` of `LGT.LoopMethodLattice` is the scalar
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - Σᵢ εᵢ⁴ tᵢ / Δ³`; `H` preserves `L ∩ F_t`, which has the same
dimension, and every eigenvalue of `H` there lies within `2048 Σᵢ εᵢ⁶ / Δ⁵` of that scalar
(`abs_sub_le_of_mem_windowSpace`). So the spectrum of `H` on `L` is, with multiplicities, the
spectrum of the effective plaquette Hamiltonian on `K` up to `2048 Σᵢ εᵢ⁶ / Δ⁵`. Every other
eigenvalue of `H` has an excited ancilla `j` and lies at least
`Δ - 2 |εⱼ| + 2 εⱼ² / Δ + 2048 εⱼ⁶ / Δ⁵` above `Σᵢ (-2 εᵢ² / Δ - 2048 εᵢ⁶ / Δ⁵)`, a lower bound
for every eigenvalue of `H` (`exists_sum_of_hasEigenvalue`, `hasEigenvalue_plaquette_or_le`).
The error is a sum of one term of order `εᵢ⁶ / Δ⁵` for each plaquette: for `N` plaquettes with
`|εᵢ| ≤ ε` it is `2048 N ε⁶ / Δ⁵`, extensive like the energy, while the global bound of
`LGT.LoopMethodConverse` is `2048 N⁶ ε⁶ / Δ⁵` and needs `8 N ε ≤ Δ`.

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

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 (the loop method, "fourth
order processes", "the perturbative series … contains only even orders") and the figure
`loopfig` (lines 2403–2412); the fourth-order Schrieffer–Wolff effective Hamiltonian, Bravyi,
DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675. The source states no bound.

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
  sector of the plaquette operators; `LGT.LoopMethodLattice.Lattice.finrank_windowSpace`:
  `dim L = dim K`.
* `LGT.LoopMethodLattice.Lattice.exists_sum_of_hasEigenvalue`: every eigenvalue of `H`,
  plaquette by plaquette, low or excited.
* `LGT.LoopMethodLattice.Lattice.hasEigenvalue_plaquette_or_le`: every eigenvalue of `H` is near
  the effective plaquette spectrum or carries the gap of an excited ancilla.
-/

namespace LGT

open Feshbach Module.End

open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `A (B x) = B (A x)` for commuting operators. -/
private theorem comm_apply {A B : Module.End ℂ E} (h : Commute A B) (x : E) :
    A (B x) = B (A x) := by
  rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply]

/-- The span of a subfamily of an orthonormal basis has the dimension of the subfamily (the
private `finrank_span_image` of `LGT.FeshbachConverse`). -/
private theorem finrank_span_image {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ F) (S : Set (Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ (b '' S)) = Nat.card S := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (b.toBasis '' S) := ((Set.toFinite S).image b.toBasis).fintype
  rw [← b.coe_toBasis, Nat.card_eq_fintype_card,
    finrank_span_set_eq_card (b.toBasis.linearIndepOn S).id_image]
  simpa only [Set.toFinset_card] using
    (Fintype.card_congr (Equiv.Set.image b.toBasis S b.toBasis.injective)).symm

namespace LoopMethodBound

namespace Plaquette

variable (L : Plaquette E)

/-! ### The plaquette operator commutes with the model -/

theorem commute_hop_hopInv : Commute L.hop L.hopInv := by
  unfold Commute SemiconjBy
  rw [L.hop_mul_hopInv, L.hopInv_mul_hop]

/-- The hop commutes with `U_□ + U_□† = S⁴ + S⁻⁴`. -/
theorem commute_hop_plaquetteOp : Commute L.hop (L.hop ^ 4 + L.hopInv ^ 4) :=
  ((Commute.refl _).pow_right 4).add_right (L.commute_hop_hopInv.pow_right 4)

/-- The inverse hop commutes with `U_□ + U_□† = S⁴ + S⁻⁴`. -/
theorem commute_hopInv_plaquetteOp : Commute L.hopInv (L.hop ^ 4 + L.hopInv ^ 4) :=
  (L.commute_hop_hopInv.symm.pow_right 4).add_right ((Commute.refl _).pow_right 4)

/-- The projections commute with `U_□ + U_□† = S⁴ + S⁻⁴`: four hops return the ancilla to its
vertex. -/
theorem commute_proj_plaquetteOp (x : ZMod 4) :
    Commute (L.proj x) (L.hop ^ 4 + L.hopInv ^ 4) := by
  have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
  unfold Commute SemiconjBy
  rw [mul_add, add_mul, L.hop_pow_mul_proj, L.hopInv_pow_mul_proj, h4, add_zero, sub_zero]

theorem norm_hop_pow_apply (k : ℕ) (u : E) : ‖(L.hop ^ k) u‖ = ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, L.norm_hop_apply, ih]

theorem norm_hopInv_pow_apply (k : ℕ) (u : E) : ‖(L.hopInv ^ k) u‖ = ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, L.norm_hopInv_apply, ih]

/-- An eigenvalue `t` of `U_□ + U_□†` satisfies `|t| ≤ 2`. -/
theorem abs_le_two_of_plaquetteOp {t : ℝ} {ψ : E} (hψ0 : ψ ≠ 0)
    (hT : (L.hop ^ 4 + L.hopInv ^ 4) ψ = (t : ℂ) • ψ) : |t| ≤ 2 := by
  have h := norm_add_le ((L.hop ^ 4) ψ) ((L.hopInv ^ 4) ψ)
  rw [← LinearMap.add_apply, hT, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    L.norm_hop_pow_apply, L.norm_hopInv_pow_apply, ← two_mul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hψ0)

/-! ### The window space -/

/-- **The window space** of one plaquette: the span of the eigenvectors of `H₀ + V` with an
eigenvalue in the window `2 |e| ≤ Δ`, the low-energy spectral subspace of the plaquette. -/
noncomputable def windowSpace (Δ ε : ℝ) : Submodule ℂ E :=
  ⨆ (e : ℝ) (_ : 2 * |e| ≤ Δ), eigenspace (L.penalty Δ + L.hopping ε) (e : ℂ)

theorem eigenspace_le_windowSpace {Δ ε e : ℝ} (he : 2 * |e| ≤ Δ) :
    eigenspace (L.penalty Δ + L.hopping ε) (e : ℂ) ≤ L.windowSpace Δ ε :=
  le_iSup₂ (f := fun (e : ℝ) (_ : 2 * |e| ≤ Δ) ↦
    eigenspace (L.penalty Δ + L.hopping ε) (e : ℂ)) e he

/-- An operator commuting with `H₀ + V` preserves the window space. -/
theorem apply_mem_windowSpace {X : Module.End ℂ E} {Δ ε : ℝ}
    (hX : Commute X (L.penalty Δ + L.hopping ε)) {x : E} (hx : x ∈ L.windowSpace Δ ε) :
    X x ∈ L.windowSpace Δ ε := by
  have h : L.windowSpace Δ ε ≤ (L.windowSpace Δ ε).comap X :=
    iSup₂_le fun e he y hy ↦ L.eigenspace_le_windowSpace he (mem_eigenspace_iff.mpr (by
      rw [← comm_apply hX, mem_eigenspace_iff.mp hy, map_smul]))
  exact h hx

/-- An eigenvector of `H₀ + V` with an eigenvalue outside the window is orthogonal to the window
space. -/
theorem inner_eq_zero_of_mem_windowSpace {Δ ε μ : ℝ} (hμ : ¬2 * |μ| ≤ Δ) {b : E}
    (hb : (L.penalty Δ + L.hopping ε) b = (μ : ℂ) • b) {x : E}
    (hx : x ∈ L.windowSpace Δ ε) : ⟪b, x⟫_ℂ = 0 := by
  have h : L.windowSpace Δ ε ≤ (ℂ ∙ b)ᗮ := iSup₂_le fun e he y hy ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h1 := (L.isSymmetric_penalty Δ).add (L.isSymmetric_hopping ε) b y
    rw [hb, mem_eigenspace_iff.mp hy, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at h1
    have hne : (μ : ℂ) ≠ e := fun h ↦ hμ (by obtain rfl := Complex.ofReal_injective h; exact he)
    exact (mul_eq_mul_right_iff.mp h1).resolve_left hne
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h hx)

/-- An eigenvector of `H₀ + V` in the window space has its eigenvalue in the window. -/
theorem two_mul_abs_le_of_mem_windowSpace {Δ ε e : ℝ} {x : E} (hx0 : x ≠ 0)
    (hxW : x ∈ L.windowSpace Δ ε) (hx : (L.penalty Δ + L.hopping ε) x = (e : ℂ) • x) :
    2 * |e| ≤ Δ := by
  by_contra h
  exact hx0 (inner_self_eq_zero.mp (L.inner_eq_zero_of_mem_windowSpace h hx hxW))

/-! ### Restriction to an invariant subspace -/

section Restrict

variable {W : Submodule ℂ E} (hp : ∀ x, ∀ u ∈ W, L.proj x u ∈ W)
  (hs : ∀ u ∈ W, L.hop u ∈ W) (hs' : ∀ u ∈ W, L.hopInv u ∈ W)

/-- **The restriction of a plaquette to an invariant subspace**: a subspace preserved by the
projections and the hops carries the restricted plaquette. -/
def restrict : Plaquette W where
  proj x := (L.proj x).restrict (hp x)
  hop := L.hop.restrict hs
  hopInv := L.hopInv.restrict hs'
  isSymmetric_proj x := (L.isSymmetric_proj x).restrict_invariant (hp x)
  proj_mul_proj x y := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) (L.proj_mul_proj x y)
    split_ifs at h ⊢ <;> simpa [Module.End.mul_apply] using h
  sum_proj := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) L.sum_proj
    simpa [LinearMap.coe_sum, Finset.sum_apply] using h
  inner_hop u w := L.inner_hop u w
  hop_mul_hopInv := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) L.hop_mul_hopInv
    simpa [Module.End.mul_apply] using h
  hopInv_mul_hop := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) L.hopInv_mul_hop
    simpa [Module.End.mul_apply] using h
  hop_mul_proj x := by
    ext u
    have h := congrArg (fun X : Module.End ℂ E ↦ X u) (L.hop_mul_proj x)
    simpa [Module.End.mul_apply] using h

/-- The Hamiltonian of the restricted plaquette is the restriction of the Hamiltonian. -/
theorem coe_restrict_apply (Δ ε : ℝ) (u : W) :
    ((((L.restrict hp hs hs').penalty Δ + (L.restrict hp hs hs').hopping ε) u : W) : E) =
      (L.penalty Δ + L.hopping ε) u := by
  simp [restrict, penalty, hopping]

/-- The plaquette operator of the restricted plaquette is the restriction of the plaquette
operator. -/
theorem coe_restrict_plaquetteOp_apply (u : W) :
    ((((L.restrict hp hs hs').hop ^ 4 + (L.restrict hp hs hs').hopInv ^ 4) u : W) : E) =
      (L.hop ^ 4 + L.hopInv ^ 4) u := by
  change ((((L.hop.restrict hs) ^ 4 + (L.hopInv.restrict hs') ^ 4) u : W) : E) = _
  rw [Module.End.pow_restrict, Module.End.pow_restrict]
  rfl

theorem mem_restrict_lowSpace {u : W} :
    u ∈ (L.restrict hp hs hs').lowSpace ↔ L.proj 0 u = u := by
  rw [mem_lowSpace, ← Subtype.coe_inj]
  rfl

variable [FiniteDimensional ℂ E]

include hp hs hs' in
/-- **An eigenvector in the window inside an invariant subspace**: if `8 |ε| ≤ Δ` and an
invariant subspace `W` meets `K = ran p₀`, then `W` contains an eigenvector of `H₀ + V` with an
eigenvalue in the window `2 |e| ≤ Δ`. Source: arXiv:1503.02312, lines 2367–2379. -/
theorem exists_hasEigenvector_window {Δ ε : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) {φ : E}
    (hφW : φ ∈ W) (hφ0 : φ ≠ 0) (hφ : L.proj 0 φ = φ) :
    ∃ x ∈ W, x ≠ 0 ∧ ∃ e : ℝ, 2 * |e| ≤ Δ ∧ (L.penalty Δ + L.hopping ε) x = (e : ℂ) • x := by
  set L' := L.restrict hp hs hs'
  set hH := (L'.isSymmetric_penalty Δ).add (L'.isSymmetric_hopping ε)
  have hm : 0 < Module.finrank ℂ L'.lowSpace :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨⟨φ, hφW⟩, (L.mem_restrict_lowSpace hp hs hs').mpr hφ⟩,
        fun h ↦ hφ0 (congrArg (fun z : L'.lowSpace ↦ ((z : W) : E)) h)⟩
  have hmn : Module.finrank ℂ L'.lowSpace ≤ Module.finrank ℂ W := Submodule.finrank_le _
  set i : Fin (Module.finrank ℂ W) := ⟨Module.finrank ℂ W - 1, by omega⟩
  have hwin := (L'.two_mul_abs_eigenvalues_le_iff hΔ h8 rfl rfl i).mpr (by simp only [i]; omega)
  set b := hH.eigenvectorBasis rfl
  refine ⟨b i, (b i).property, fun h ↦ ?_, hH.eigenvalues rfl i, hwin, ?_⟩
  · have h1 := b.orthonormal.1 i
    rw [← Submodule.norm_coe, h, norm_zero] at h1
    exact zero_ne_one h1
  · rw [← L.coe_restrict_apply hp hs hs', hH.apply_eigenvectorBasis rfl i]
    rfl

include hp hs hs' in
/-- **The window space has the dimension of the low-energy space, in every invariant
subspace**: if `8 |ε| ≤ Δ` and `W` is preserved by the projections and the hops, then
`dim (W ∩ L) = dim (W ∩ K)`, where `L` is the window space and `K = ran p₀`. Source:
arXiv:1503.02312, lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem finrank_inf_windowSpace {Δ ε : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) :
    Module.finrank ℂ ↥(W ⊓ L.windowSpace Δ ε) = Module.finrank ℂ ↥(W ⊓ L.lowSpace) := by
  set L' := L.restrict hp hs hs'
  set hH := (L'.isSymmetric_penalty Δ).add (L'.isSymmetric_hopping ε)
  set b := hH.eigenvectorBasis rfl
  set lam := hH.eigenvalues rfl
  set S : Submodule ℂ W := Submodule.span ℂ (b '' {i | 2 * |lam i| ≤ Δ})
  have hb : ∀ i, (L.penalty Δ + L.hopping ε) (b i : E) = (lam i : ℂ) • (b i : E) := fun i ↦ by
    rw [← L.coe_restrict_apply hp hs hs', hH.apply_eigenvectorBasis rfl i]
    rfl
  have h1 : W ⊓ L.windowSpace Δ ε = S.map W.subtype := by
    refine le_antisymm (fun x hx ↦ ?_)
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    · obtain ⟨hxW, hxL⟩ := Submodule.mem_inf.mp hx
      refine ⟨⟨x, hxW⟩, ?_, rfl⟩
      rw [← b.sum_repr' ⟨x, hxW⟩]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : 2 * |lam i| ≤ Δ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have h0 : ⟪b i, (⟨x, hxW⟩ : W)⟫_ℂ = 0 :=
          L.inner_eq_zero_of_mem_windowSpace hi (hb i) hxL
        rw [h0, zero_smul]
        exact S.zero_mem
    · rintro _ ⟨i, hi, rfl⟩
      exact Submodule.mem_inf.mpr ⟨(b i).property,
        L.eigenspace_le_windowSpace hi (mem_eigenspace_iff.mpr (hb i))⟩
  have h2 : W ⊓ L.lowSpace = L'.lowSpace.map W.subtype := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.coe_subtype]
    constructor
    · rintro ⟨hxW, hx⟩
      exact ⟨⟨x, hxW⟩, (L.mem_restrict_lowSpace hp hs hs').mpr (L.mem_lowSpace.mp hx), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, L.mem_lowSpace.mpr ((L.mem_restrict_lowSpace hp hs hs').mp hy)⟩
  have h3 : Module.finrank ℂ S = (Finset.univ.filter fun i ↦ 2 * |lam i| ≤ Δ).card := by
    rw [finrank_span_image, Nat.card_eq_fintype_card, Fintype.card_ofFinset]
    simp only [Set.mem_ofPred_eq]
  rw [h1, h2, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq, h3]
  exact card_two_mul_abs_eigenvalues_le (L'.isSymmetric_penalty Δ)
    (fun x hx ↦ L'.penalty_apply_of_mem Δ hx) hΔ (L'.gap_penalty Δ) (L'.isSymmetric_hopping ε)
    (by positivity) (L'.norm_hopping_apply_le ε) (by linarith) (R := L'.resolvent Δ)
    (fun x hx ↦ ⟨(L'.resolvent_spec hΔ.ne' _).1, by
      rw [(L'.resolvent_spec hΔ.ne' _).2, L'.firstOrder_eq_zero ε x hx, sub_zero]⟩) rfl

end Restrict

/-! ### One plaquette, with the plaquette operator diagonal -/

/-- **An eigenvector in the window has a component at the special vertex**: if `8 |ε| ≤ Δ`, an
eigenvector of `H₀ + V` with eigenvalue `2 |e| ≤ Δ` is not annihilated by `p₀`. -/
theorem proj_apply_ne_zero {Δ ε e : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) (he : 2 * |e| ≤ Δ)
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (L.penalty Δ + L.hopping ε) ψ = (e : ℂ) • ψ) :
    L.proj 0 ψ ≠ 0 := by
  intro h0
  have hV : L.hopping ε ψ = ((e - Δ : ℝ) : ℂ) • ψ := by
    rw [LinearMap.add_apply, penalty, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.one_apply, h0, sub_zero] at hψ
    rw [Complex.ofReal_sub, sub_smul, ← hψ, add_sub_cancel_left]
  have h1 := L.norm_hopping_apply_le ε ψ
  rw [hV, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : |e - Δ| ≤ 2 * |ε| := le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hψ0)
  have h3 := le_abs_self e
  have h4 := neg_le_abs (e - Δ)
  linarith

variable [FiniteDimensional ℂ E]

/-- **Above the window**: if `8 |ε| ≤ Δ`, an eigenvalue `e` of `H₀ + V` outside the window
`2 |e| ≤ Δ` is at least `Δ - 2 |ε|`. Source: arXiv:1503.02312, lines 2367–2372 (the penalty
confines the ancilla). -/
theorem sub_le_of_not_window {Δ ε e : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) (he : ¬2 * |e| ≤ Δ)
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (L.penalty Δ + L.hopping ε) ψ = (e : ℂ) • ψ) :
    Δ - 2 * |ε| ≤ e := by
  set hH := (L.isSymmetric_penalty Δ).add (L.isSymmetric_hopping ε)
  obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq rfl
    (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hψ, hψ0⟩)
  have hi' : hH.eigenvalues rfl i = e := RCLike.ofReal_injective hi
  have hlt : (i : ℕ) < Module.finrank ℂ E - Module.finrank ℂ L.lowSpace := by
    by_contra h
    exact he (hi' ▸ (L.two_mul_abs_eigenvalues_le_iff hΔ h8 rfl rfl i).mpr (not_lt.mp h))
  have h := Feshbach.sub_le_eigenvalues (L.isSymmetric_penalty Δ) (L.gap_penalty Δ)
    (L.isSymmetric_hopping ε) (L.norm_hopping_apply_le ε) rfl rfl hlt
  rwa [hi'] at h

/-- **One plaquette, eigenvector by eigenvector.** If `8 |ε| ≤ Δ` and `ψ ≠ 0` is a common
eigenvector of `H₀ + V`, with eigenvalue `e` in the window `2 |e| ≤ Δ`, and of `U_□ + U_□†`, with
eigenvalue `t`, then `e` lies within `2048 ε⁶ / Δ⁵` of `-2 ε² / Δ + 2 ε⁴ / Δ³ - (ε⁴ / Δ³) t`.
The proof restricts the plaquette to the eigenspace of `U_□ + U_□†` for `t`, where the effective
plaquette operator is the scalar `t`, and applies `abs_eigenvalues_sub_plaquette_le` there.
Source: arXiv:1503.02312, lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_sub_le_of_hasEigenvector {Δ ε e t : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ)
    (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : (L.penalty Δ + L.hopping ε) ψ = (e : ℂ) • ψ)
    (hT : (L.hop ^ 4 + L.hopInv ^ 4) ψ = (t : ℂ) • ψ) :
    |e - (-(2 * ε ^ 2 / Δ) + 2 * ε ^ 4 / Δ ^ 3 - ε ^ 4 / Δ ^ 3 * t)| ≤
      2048 * ε ^ 6 / Δ ^ 5 := by
  set W := eigenspace (L.hop ^ 4 + L.hopInv ^ 4) (t : ℂ)
  have hmaps : ∀ X : Module.End ℂ E, Commute X (L.hop ^ 4 + L.hopInv ^ 4) → ∀ u ∈ W, X u ∈ W :=
    fun X hX u hu ↦ mem_eigenspace_iff.mpr <| by
      rw [← comm_apply hX, mem_eigenspace_iff.mp hu, map_smul]
  have hp := fun x ↦ hmaps _ (L.commute_proj_plaquetteOp x)
  have hs := hmaps _ L.commute_hop_plaquetteOp
  have hs' := hmaps _ L.commute_hopInv_plaquetteOp
  set L' := L.restrict hp hs hs'
  set hH := (L'.isSymmetric_penalty Δ).add (L'.isSymmetric_hopping ε)
  have hψW : ψ ∈ W := mem_eigenspace_iff.mpr hT
  have hev : HasEigenvalue (L'.penalty Δ + L'.hopping ε) (e : ℂ) := by
    refine hasEigenvalue_of_hasEigenvector (x := ⟨ψ, hψW⟩) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
    · exact Subtype.ext ((L.coe_restrict_apply hp hs hs' Δ ε _).trans hψ)
    · exact fun h ↦ hψ0 (congrArg Subtype.val h)
  obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq rfl hev
  have hi' : hH.eigenvalues rfl i = e := RCLike.ofReal_injective hi
  have hwin := (L'.two_mul_abs_eigenvalues_le_iff hΔ h8 rfl rfl i).mp (hi' ▸ he)
  have hin := i.isLt
  set k : Fin (Module.finrank ℂ L'.lowSpace) :=
    ⟨Module.finrank ℂ W - 1 - i, by omega⟩
  have h := L'.abs_eigenvalues_sub_plaquette_le hΔ h8 rfl rfl (i := i) (k := k)
    (by simp only [k]; omega)
  have hν : L'.isSymmetric_plaquette.eigenvalues rfl k = t := by
    obtain ⟨x, hx⟩ :=
      (L'.isSymmetric_plaquette.hasEigenvalue_eigenvalues rfl k).exists_hasEigenvector
    have h1 := congrArg (fun z : L'.lowSpace ↦ ((z : W) : E)) (mem_eigenspace_iff.mp hx.1)
    have h2 : ((x : W) : E) ∈ W := (x : W).property
    have hx0 : ((x : W) : E) ≠ 0 := fun h ↦ hx.2 (Subtype.ext (Subtype.ext h))
    change (((L'.hop ^ 4 + L'.hopInv ^ 4) (x : W) : W) : E) = _ at h1
    rw [L.coe_restrict_plaquetteOp_apply hp hs hs', mem_eigenspace_iff.mp h2] at h1
    exact Complex.ofReal_injective (smul_left_injective ℂ hx0 h1).symm
  rwa [hi', hν] at h

/-- **The window, eigenvector by eigenvector**: under the hypotheses of
`abs_sub_le_of_hasEigenvector`, `e` lies between `-2 ε² / Δ - 2048 ε⁶ / Δ⁵` and
`-2 ε² / Δ + 4 ε⁴ / Δ³ + 2048 ε⁶ / Δ⁵`, since `|t| ≤ 2`. -/
theorem mem_Icc_of_hasEigenvector {Δ ε e t : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ)
    (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : (L.penalty Δ + L.hopping ε) ψ = (e : ℂ) • ψ)
    (hT : (L.hop ^ 4 + L.hopInv ^ 4) ψ = (t : ℂ) • ψ) :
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
one ancilla on one plaquette (`LGT.LoopMethodBound.Plaquette`) for the ancilla `i`. Source:
arXiv:1503.02312, lines 2367–2372. -/
noncomputable def localHam (Δ : ℝ) (ε : ι → ℝ) (i : ι) : Module.End ℂ E :=
  (M.plaq i).penalty Δ + (M.plaq i).hopping (ε i)

theorem localHam_eq (Δ : ℝ) (ε : ι → ℝ) (i : ι) :
    M.localHam Δ ε i = (Δ : ℂ) • (1 - (M.plaq i).proj 0) + (ε i : ℂ) • M.hops i :=
  rfl

theorem isSymmetric_localHam (Δ : ℝ) (ε : ι → ℝ) (i : ι) : (M.localHam Δ ε i).IsSymmetric :=
  ((M.plaq i).isSymmetric_penalty Δ).add ((M.plaq i).isSymmetric_hopping (ε i))

variable {M} in
/-- An operator commuting with `p₀ⁱ` and with `Wᵢ` commutes with `hᵢ`. -/
theorem commute_localHam_of {X : Module.End ℂ E} {Δ : ℝ} {ε : ι → ℝ} {i : ι}
    (h1 : Commute X ((M.plaq i).proj 0)) (h2 : Commute X (M.hops i)) :
    Commute X (M.localHam Δ ε i) := by
  rw [localHam_eq]
  exact (((Commute.one_right X).sub_right h1).smul_right _).add_right (h2.smul_right _)

/-- The projections of the ancilla `a` commute with `hᵢ`, `i ≠ a`. -/
theorem commute_proj_localHam {a i : ι} (h : a ≠ i) (x : ZMod 4) (Δ : ℝ) (ε : ι → ℝ) :
    Commute ((M.plaq a).proj x) (M.localHam Δ ε i) :=
  commute_localHam_of (M.commute_proj a i h x 0) (M.commute_hops_proj (Ne.symm h) x).symm

/-- The hop of the ancilla `a` commutes with `hᵢ`, `i ≠ a`. -/
theorem commute_hop_localHam {a i : ι} (h : a ≠ i) (Δ : ℝ) (ε : ι → ℝ) :
    Commute (M.plaq a).hop (M.localHam Δ ε i) :=
  commute_localHam_of (M.commute_hop_proj a i h 0)
    ((M.commute_hop_hop a i h).add_right (M.commute_hopInv_hop (Ne.symm h)).symm)

/-- The inverse hop of the ancilla `a` commutes with `hᵢ`, `i ≠ a`. -/
theorem commute_hopInv_localHam {a i : ι} (h : a ≠ i) (Δ : ℝ) (ε : ι → ℝ) :
    Commute (M.plaq a).hopInv (M.localHam Δ ε i) :=
  commute_localHam_of (M.commute_hopInv_proj h 0)
    ((M.commute_hopInv_hop h).add_right (M.commute_hopInv_hopInv h))

/-- **The plaquette Hamiltonians commute**: `hᵢ hⱼ = hⱼ hᵢ`. -/
theorem commute_localHam (Δ : ℝ) (ε : ι → ℝ) (i j : ι) :
    Commute (M.localHam Δ ε i) (M.localHam Δ ε j) := by
  by_cases h : i = j
  · subst h
    exact Commute.refl _
  · refine commute_localHam_of ?_ ?_
    · exact (M.commute_proj_localHam (Ne.symm h) 0 Δ ε).symm
    · exact (commute_localHam_of (M.commute_hops_proj (Ne.symm h) 0)
        (M.commute_hops_hops (Ne.symm h))).symm

/-- The hop of every ancilla commutes with every plaquette operator. -/
theorem commute_hop_plaquetteOp (i j : ι) : Commute (M.plaq i).hop (M.plaquetteOp j) := by
  by_cases h : i = j
  · subst h
    exact (M.plaq i).commute_hop_plaquetteOp
  · exact ((M.commute_hop_hop i j h).pow_right 4).add_right
      ((M.commute_hopInv_hop (Ne.symm h)).symm.pow_right 4)

/-- The inverse hop of every ancilla commutes with every plaquette operator. -/
theorem commute_hopInv_plaquetteOp (i j : ι) :
    Commute (M.plaq i).hopInv (M.plaquetteOp j) := by
  by_cases h : i = j
  · subst h
    exact (M.plaq i).commute_hopInv_plaquetteOp
  · exact ((M.commute_hopInv_hop h).pow_right 4).add_right
      ((M.commute_hopInv_hopInv h).pow_right 4)

/-- The projections of every ancilla commute with every plaquette operator. -/
theorem commute_proj_plaquetteOp (i j : ι) (x : ZMod 4) :
    Commute ((M.plaq i).proj x) (M.plaquetteOp j) := by
  by_cases h : i = j
  · subst h
    exact (M.plaq i).commute_proj_plaquetteOp x
  · exact ((M.commute_hop_proj j i (Ne.symm h) x).symm.pow_right 4).add_right
      ((M.commute_hopInv_proj (Ne.symm h) x).symm.pow_right 4)

/-- The plaquette operators commute. -/
theorem commute_plaquetteOp_plaquetteOp (i j : ι) :
    Commute (M.plaquetteOp i) (M.plaquetteOp j) :=
  ((M.commute_hop_plaquetteOp i j).pow_left 4).add_left
    ((M.commute_hopInv_plaquetteOp i j).pow_left 4)

/-- **The plaquette operators commute with the plaquette Hamiltonians.** -/
theorem commute_plaquetteOp_localHam (Δ : ℝ) (ε : ι → ℝ) (j i : ι) :
    Commute (M.plaquetteOp j) (M.localHam Δ ε i) :=
  commute_localHam_of (M.commute_proj_plaquetteOp i j 0).symm
    ((M.commute_hop_plaquetteOp i j).add_left (M.commute_hopInv_plaquetteOp i j)).symm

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
  simp only [penalty, hopping, localHam, Finset.sum_add_distrib]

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

/-! ### From the eigenvectors of `H` to the plaquette operators on `K` -/

omit [Fintype ι] [FiniteDimensional ℂ E] in
/-- **A common eigenvector in the windows projects into `K`**: if `8 εᵢ ≤ Δ` and `ψ ≠ 0` is a
common eigenvector of the `hᵢ` with eigenvalues in the windows `2 |eᵢ| ≤ Δ` and of the plaquette
operators with eigenvalues `tᵢ`, then `K` contains a common eigenvector of the plaquette
operators with the same eigenvalues: `Πᵢ p₀ⁱ ψ ≠ 0`. -/
theorem exists_mem_lowSpace_of_forall {Δ : ℝ} [Finite ι] (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {e t : ι → ℝ} (he : ∀ i, 2 * |e i| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ)
    (hT : ∀ i, M.plaquetteOp i ψ = (t i : ℂ) • ψ) :
    ∃ φ ∈ M.lowSpace, φ ≠ 0 ∧ ∀ i, M.plaquetteOp i φ = (t i : ℂ) • φ := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ φ : E, φ ≠ 0 ∧ (∀ i ∈ s, (M.plaq i).proj 0 φ = φ) ∧
      (∀ i ∉ s, M.localHam Δ ε i φ = (e i : ℂ) • φ) ∧
      ∀ i, M.plaquetteOp i φ = (t i : ℂ) • φ by
    obtain ⟨φ, hφ0, hφ, -, hφT⟩ := h Finset.univ
    exact ⟨φ, M.mem_lowSpace.mpr fun i ↦ hφ i (Finset.mem_univ i), hφ0, hφT⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨ψ, hψ0, by simp, fun i _ ↦ hψ i, hT⟩
  | insert a s has ih =>
    obtain ⟨φ, hφ0, hφp, hφh, hφT⟩ := ih
    refine ⟨(M.plaq a).proj 0 φ,
      (M.plaq a).proj_apply_ne_zero hΔ (h8 a) (he a) hφ0 (hφh a has), fun i hi ↦ ?_,
      fun i hi ↦ ?_, fun i ↦ ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hs
      · exact (M.plaq i).proj_proj_apply 0 φ
      · rw [comm_apply (M.commute_proj i a (by rintro rfl; exact has hs) 0 0), hφp i hs]
    · have hia : a ≠ i := by rintro rfl; exact hi (Finset.mem_insert_self _ s)
      rw [← comm_apply (M.commute_proj_localHam hia 0 Δ ε),
        hφh i fun h ↦ hi (Finset.mem_insert_of_mem h), map_smul]
    · rw [comm_apply (M.commute_plaquetteOp_proj i a), hφT i, map_smul]

omit [Fintype ι] in
/-- **The plaquettes, eigenvector by eigenvector, uniformly in the size of the lattice.** Let
`8 |εᵢ| ≤ Δ` for every plaquette, and let `ψ ≠ 0` be a common eigenvector of the plaquette
Hamiltonians `hᵢ`, with eigenvalues `eᵢ` in the windows `2 |eᵢ| ≤ Δ`. Then there are joint
eigenvalues `tᵢ` of the plaquette operators `U_□ᵢ + U_□ᵢ†` on the low-energy space `K` (with a
common eigenvector in `K`) such that each `eᵢ` lies within `2048 εᵢ⁶ / Δ⁵` of
`-2 εᵢ² / Δ + 2 εᵢ⁴ / Δ³ - (εᵢ⁴ / Δ³) tᵢ`. The hypotheses and the errors are per plaquette.
Source: arXiv:1503.02312, lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_plaquette_of_forall {Δ : ℝ} [Finite ι] (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {e : ι → ℝ} (he : ∀ i, 2 * |e i| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ) :
    ∃ t : ι → ℝ, (∃ φ ∈ M.lowSpace, φ ≠ 0 ∧ ∀ i, M.plaquetteOp i φ = (t i : ℂ) • φ) ∧
      ∀ i, |e i - (-(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i)| ≤
        2048 * ε i ^ 6 / Δ ^ 5 := by
  set W : Submodule ℂ E := ⨅ i, eigenspace (M.localHam Δ ε i) (e i : ℂ)
  have hmem : ∀ z, z ∈ W ↔ ∀ i, M.localHam Δ ε i z = (e i : ℂ) • z := fun z ↦ by
    simp only [W, Submodule.mem_iInf, mem_eigenspace_iff]
  obtain ⟨y, hy, hy0, t, ht⟩ := exists_forall_apply_eq_smul_of_commute
    (fun i ↦ (M.plaq i).isSymmetric_plaquetteOp) M.commute_plaquetteOp_plaquetteOp
    (fun j z hz ↦ (hmem _).mpr fun i ↦ by
      have h := comm_apply (M.commute_plaquetteOp_localHam Δ ε j i) z
      rw [(hmem z).mp hz i, map_smul] at h
      exact h.symm)
    ((hmem ψ).mpr hψ) hψ0
  rw [hmem] at hy
  exact ⟨t, M.exists_mem_lowSpace_of_forall hΔ ε h8 he hy0 hy ht, fun i ↦
    (M.plaq i).abs_sub_le_of_hasEigenvector hΔ (h8 i) (he i) hy0 (hy i) (ht i)⟩

/-- **The plaquettes at fourth order, uniformly in the size of the lattice.** If `8 |εᵢ| ≤ Δ`
for every plaquette and `ψ ≠ 0` is a common eigenvector of the `hᵢ` with eigenvalues `eᵢ` in the
windows `2 |eᵢ| ≤ Δ`, then `ψ` is an eigenvector of `H = H₀ + V` with eigenvalue `Σᵢ eᵢ`, and
`Σᵢ eᵢ` lies within `2048 Σᵢ εᵢ⁶ / Δ⁵` of `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν / Δ³` for an
eigenvalue `ν` of `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K`. The error is a sum of one term for each
plaquette, of order `ε⁶ / Δ⁵`. Source: arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`
(lines 2403–2412); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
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
arXiv:1503.02312, lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_forall_of_plaquette {Δ : ℝ} [Finite ι] (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {t : ι → ℝ} {φ : E} (hφK : φ ∈ M.lowSpace) (hφ0 : φ ≠ 0)
    (hφ : ∀ i, M.plaquetteOp i φ = (t i : ℂ) • φ) :
    ∃ ψ : E, ψ ≠ 0 ∧ ∃ e : ι → ℝ, ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ ∧
      M.plaquetteOp i ψ = (t i : ℂ) • ψ ∧ 2 * |e i| ≤ Δ ∧
      |e i - (-(2 * ε i ^ 2 / Δ) + 2 * ε i ^ 4 / Δ ^ 3 - ε i ^ 4 / Δ ^ 3 * t i)| ≤
        2048 * ε i ^ 6 / Δ ^ 5 := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ ψ : E, ψ ≠ 0 ∧ ∃ e : ι → ℝ,
      (∀ i ∈ s, M.localHam Δ ε i ψ = (e i : ℂ) • ψ ∧ 2 * |e i| ≤ Δ) ∧
      (∀ i ∉ s, (M.plaq i).proj 0 ψ = ψ) ∧ ∀ i, M.plaquetteOp i ψ = (t i : ℂ) • ψ by
    obtain ⟨ψ, hψ0, e, he, -, hT⟩ := h Finset.univ
    refine ⟨ψ, hψ0, e, fun i ↦ ?_⟩
    obtain ⟨hei, hwi⟩ := he i (Finset.mem_univ i)
    exact ⟨hei, hT i, hwi,
      (M.plaq i).abs_sub_le_of_hasEigenvector hΔ (h8 i) hwi hψ0 hei (hT i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨φ, hφ0, 0, by simp, fun i _ ↦ M.mem_lowSpace.mp hφK i, hφ⟩
  | insert a s has ih =>
    obtain ⟨ψ, hψ0, e, he, hp, hT⟩ := ih
    set W : Submodule ℂ E := (⨅ i ∈ s, eigenspace (M.localHam Δ ε i) (e i : ℂ)) ⊓
      (⨅ i ∈ (insert a s)ᶜ, eigenspace ((M.plaq i).proj 0) 1) ⊓
      ⨅ j, eigenspace (M.plaquetteOp j) (t j : ℂ)
    have hmem : ∀ z, z ∈ W ↔ ((∀ i ∈ s, M.localHam Δ ε i z = (e i : ℂ) • z) ∧
        (∀ i ∉ insert a s, (M.plaq i).proj 0 z = z)) ∧
        ∀ j, M.plaquetteOp j z = (t j : ℂ) • z := fun z ↦ by
      simp only [W, Submodule.mem_inf, Submodule.mem_iInf, mem_eigenspace_iff, one_smul,
        Finset.mem_compl]
    have hinv : ∀ X : Module.End ℂ E, (∀ i, a ≠ i → Commute X (M.localHam Δ ε i)) →
        (∀ i, a ≠ i → Commute X ((M.plaq i).proj 0)) →
        (∀ j, Commute X (M.plaquetteOp j)) → ∀ z ∈ W, X z ∈ W := by
      intro X h1 h2 h3 z hz
      rw [hmem] at hz ⊢
      refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun j ↦ ?_⟩
      · rw [← comm_apply (h1 i (by rintro rfl; exact has hi)), hz.1.1 i hi, map_smul]
      · rw [← comm_apply (h2 i (by rintro rfl; exact hi (Finset.mem_insert_self _ s))),
          hz.1.2 i hi]
      · rw [← comm_apply (h3 j), hz.2 j, map_smul]
    have hψW : ψ ∈ W := (hmem ψ).mpr ⟨⟨fun i hi ↦ (he i hi).1,
      fun i hi ↦ hp i fun h ↦ hi (Finset.mem_insert_of_mem h)⟩, hT⟩
    obtain ⟨x, hxW, hx0, ea, hea, hx⟩ := (M.plaq a).exists_hasEigenvector_window
      (fun y ↦ hinv _ (fun i h ↦ M.commute_proj_localHam h y Δ ε)
        (fun i h ↦ M.commute_proj a i h y 0) (fun j ↦ M.commute_proj_plaquetteOp a j y))
      (hinv _ (fun i h ↦ M.commute_hop_localHam h Δ ε) (fun i h ↦ M.commute_hop_proj a i h 0)
        (M.commute_hop_plaquetteOp a))
      (hinv _ (fun i h ↦ M.commute_hopInv_localHam h Δ ε) (fun i h ↦ M.commute_hopInv_proj h 0)
        (M.commute_hopInv_plaquetteOp a))
      hΔ (h8 a) hψW hψ0 (hp a has)
    rw [hmem] at hxW
    refine ⟨x, hx0, Function.update e a ea, fun i hi ↦ ?_, hxW.1.2, hxW.2⟩
    rcases Finset.mem_insert.mp hi with rfl | hs
    · rw [Function.update_self]
      exact ⟨hx, hea⟩
    · rw [Function.update_of_ne (by rintro rfl; exact has hs)]
      exact ⟨hxW.1.1 i hs, (he i hs).2⟩

/-- **The converse, uniformly in the size of the lattice.** If `8 |εᵢ| ≤ Δ` for every plaquette,
every eigenvalue `ν` of `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K` gives an eigenvalue `λ` of `H = H₀ + V`
within `2048 Σᵢ εᵢ⁶ / Δ⁵` of `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν / Δ³`, with an eigenvector that
is a common eigenvector of the `hᵢ` with eigenvalues in the windows `2 |eᵢ| ≤ Δ`. Source:
arXiv:1503.02312, lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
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
ancilla, then `dim (L ∩ G) = dim (K ∩ G)`. The proof replaces, one plaquette after the other, the
condition `p₀ⁱ x = x` by `x ∈ Lᵢ`, in a subspace preserved by the ancilla `i`
(`LGT.LoopMethodBound.Plaquette.finrank_inf_windowSpace`). Source: arXiv:1503.02312,
lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem finrank_windowSpace_inf [Finite ι] {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {G : Submodule ℂ E}
    (hGp : ∀ i x, ∀ u ∈ G, (M.plaq i).proj x u ∈ G) (hGs : ∀ i, ∀ u ∈ G, (M.plaq i).hop u ∈ G)
    (hGs' : ∀ i, ∀ u ∈ G, (M.plaq i).hopInv u ∈ G) :
    Module.finrank ℂ ↥(M.windowSpace Δ ε ⊓ G) = Module.finrank ℂ ↥(M.lowSpace ⊓ G) := by
  classical
  have := Fintype.ofFinite ι
  set V : Finset ι → Finset ι → Submodule ℂ E := fun s r ↦
    G ⊓ (⨅ i ∈ s, (M.plaq i).windowSpace Δ (ε i)) ⊓ ⨅ i ∈ r, (M.plaq i).lowSpace
  have hV : ∀ s r z, z ∈ V s r ↔ (z ∈ G ∧ ∀ i ∈ s, z ∈ (M.plaq i).windowSpace Δ (ε i)) ∧
      ∀ i ∈ r, (M.plaq i).proj 0 z = z := fun s r z ↦ by
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf, Plaquette.mem_lowSpace]
  have key : ∀ s : Finset ι,
      Module.finrank ℂ ↥(V s sᶜ) = Module.finrank ℂ ↥(V ∅ Finset.univ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.compl_empty]
    | insert a s has ih =>
      have hinv : ∀ X : Module.End ℂ E, (∀ u ∈ G, X u ∈ G) →
          (∀ i, a ≠ i → Commute X (M.localHam Δ ε i)) →
          (∀ i, a ≠ i → Commute X ((M.plaq i).proj 0)) →
          ∀ z ∈ V s (insert a s)ᶜ, X z ∈ V s (insert a s)ᶜ := by
        intro X hX h1 h2 z hz
        rw [hV] at hz ⊢
        refine ⟨⟨hX z hz.1.1, fun i hi ↦ (M.plaq i).apply_mem_windowSpace
          (h1 i (by rintro rfl; exact has hi)) (hz.1.2 i hi)⟩, fun i hi ↦ ?_⟩
        have hne : a ≠ i := by
          rintro rfl
          exact Finset.mem_compl.mp hi (Finset.mem_insert_self _ s)
        rw [← comm_apply (h2 i hne), hz.2 i hi]
      have e1 : V (insert a s) (insert a s)ᶜ =
          V s (insert a s)ᶜ ⊓ (M.plaq a).windowSpace Δ (ε a) := by
        ext z
        rw [hV, Submodule.mem_inf, hV, Finset.forall_mem_insert]
        tauto
      have hc : sᶜ = insert a (insert a s)ᶜ := by
        ext i
        simp only [Finset.mem_compl, Finset.mem_insert]
        by_cases hi : i = a
        · subst hi
          tauto
        · tauto
      have e2 : V s sᶜ = V s (insert a s)ᶜ ⊓ (M.plaq a).lowSpace := by
        ext z
        rw [hc, hV, Submodule.mem_inf, hV, Finset.forall_mem_insert, Plaquette.mem_lowSpace]
        tauto
      rw [← ih, e1, e2]
      exact (M.plaq a).finrank_inf_windowSpace
        (fun x ↦ hinv _ (hGp a x) (fun i h ↦ M.commute_proj_localHam h x Δ ε)
          (fun i h ↦ M.commute_proj a i h x 0))
        (hinv _ (hGs a) (fun i h ↦ M.commute_hop_localHam h Δ ε)
          (fun i h ↦ M.commute_hop_proj a i h 0))
        (hinv _ (hGs' a) (fun i h ↦ M.commute_hopInv_localHam h Δ ε)
          (fun i h ↦ M.commute_hopInv_proj h 0)) hΔ (h8 a)
  have e3 : M.windowSpace Δ ε ⊓ G = V Finset.univ Finset.univᶜ := by
    ext z
    rw [hV, Submodule.mem_inf, mem_windowSpace]
    simp only [Finset.mem_univ, true_implies, Finset.compl_univ, Finset.notMem_empty,
      false_implies, implies_true, and_true]
    tauto
  have e4 : M.lowSpace ⊓ G = V ∅ Finset.univ := by
    ext z
    rw [hV, Submodule.mem_inf, M.mem_lowSpace]
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true, Finset.mem_univ,
      true_implies]
    tauto
  rw [e3, e4, key]

omit [Fintype ι] in
/-- **`dim L = dim K`**: the joint window space has the dimension of the low-energy space. -/
theorem finrank_windowSpace [Finite ι] {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) :
    Module.finrank ℂ (M.windowSpace Δ ε) = Module.finrank ℂ M.lowSpace := by
  have h := M.finrank_windowSpace_inf hΔ ε h8 (G := ⊤) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
  rwa [inf_top_eq, inf_top_eq] at h

omit [Fintype ι] in
/-- **Multiplicities, sector by sector.** If `8 |εᵢ| ≤ Δ` for every plaquette, for every tuple
`t` the common eigenspace of the plaquette operators `U_□ᵢ + U_□ᵢ†` for the eigenvalues `tᵢ` meets
the joint window space `L` and the low-energy space `K` in subspaces of the same dimension. On
`K` that subspace is an eigenspace of the effective Hamiltonian, for the eigenvalue
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - Σᵢ εᵢ⁴ tᵢ / Δ³`; on `L`, every eigenvalue of `H` is within
`2048 Σᵢ εᵢ⁶ / Δ⁵` of it (`abs_sub_le_of_mem_windowSpace`). Source: arXiv:1503.02312,
lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem finrank_windowSpace_inf_plaquette [Finite ι] {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) (t : ι → ℝ) :
    Module.finrank ℂ ↥(M.windowSpace Δ ε ⊓ ⨅ j, eigenspace (M.plaquetteOp j) (t j : ℂ)) =
      Module.finrank ℂ ↥(M.lowSpace ⊓ ⨅ j, eigenspace (M.plaquetteOp j) (t j : ℂ)) := by
  have hG : ∀ X : Module.End ℂ E, (∀ j, Commute X (M.plaquetteOp j)) →
      ∀ u ∈ ⨅ j, eigenspace (M.plaquetteOp j) (t j : ℂ),
        X u ∈ ⨅ j, eigenspace (M.plaquetteOp j) (t j : ℂ) := by
    intro X hX u hu
    simp only [Submodule.mem_iInf, mem_eigenspace_iff] at hu ⊢
    intro j
    have h := comm_apply (hX j) u
    rw [hu j, map_smul] at h
    exact h.symm
  exact M.finrank_windowSpace_inf hΔ ε h8
    (fun i x ↦ hG _ (M.commute_proj_plaquetteOp i · x))
    (fun i ↦ hG _ (M.commute_hop_plaquetteOp i)) (fun i ↦ hG _ (M.commute_hopInv_plaquetteOp i))

/-- **The plaquettes on the joint window space.** If `8 |εᵢ| ≤ Δ` for every plaquette and
`x ∈ L`, `x ≠ 0`, is an eigenvector of `H = H₀ + V` with eigenvalue `λ` and a common eigenvector
of the plaquette operators with eigenvalues `tᵢ`, then `λ` lies within `2048 Σᵢ εᵢ⁶ / Δ⁵` of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - Σᵢ εᵢ⁴ tᵢ / Δ³`. With `finrank_windowSpace_inf_plaquette`, the
spectrum of `H` on `L` is, with multiplicities, that of the effective plaquette Hamiltonian on
`K`, to `O(Σᵢ εᵢ⁶ / Δ⁵)`. Source: arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`
(lines 2403–2412); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_sub_le_of_mem_windowSpace {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : ∀ i, 8 * |ε i| ≤ Δ) {t : ι → ℝ} {lam : ℝ} {x : E} (hxL : x ∈ M.windowSpace Δ ε)
    (hx0 : x ≠ 0) (hxT : ∀ i, M.plaquetteOp i x = (t i : ℂ) • x)
    (hx : (M.penalty Δ + M.hopping ε) x = (lam : ℂ) • x) :
    |lam - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 -
        (∑ i, ε i ^ 4 * t i) / Δ ^ 3)| ≤ 2048 * (∑ i, ε i ^ 6) / Δ ^ 5 := by
  set W : Submodule ℂ E := eigenspace (M.penalty Δ + M.hopping ε) (lam : ℂ) ⊓
    M.windowSpace Δ ε ⊓ ⨅ j, eigenspace (M.plaquetteOp j) (t j : ℂ)
  have hmem : ∀ z, z ∈ W ↔ ((M.penalty Δ + M.hopping ε) z = (lam : ℂ) • z ∧
      z ∈ M.windowSpace Δ ε) ∧ ∀ j, M.plaquetteOp j z = (t j : ℂ) • z := fun z ↦ by
    simp only [W, Submodule.mem_inf, Submodule.mem_iInf, mem_eigenspace_iff]
  have hH : ∀ i, Commute (M.localHam Δ ε i) (M.penalty Δ + M.hopping ε) := fun i ↦ by
    rw [M.penalty_add_hopping_eq_sum]
    exact Commute.sum_right _ _ _ fun j _ ↦ M.commute_localHam Δ ε i j
  obtain ⟨y, hy, hy0, e, he⟩ := exists_forall_apply_eq_smul_of_commute
    (M.isSymmetric_localHam Δ ε) (M.commute_localHam Δ ε) (W := W)
    (fun i z hz ↦ by
      rw [hmem] at hz ⊢
      refine ⟨⟨?_, M.mem_windowSpace.mpr fun j ↦ (M.plaq j).apply_mem_windowSpace
        (M.commute_localHam Δ ε i j) (M.mem_windowSpace.mp hz.1.2 j)⟩, fun j ↦ ?_⟩
      · rw [← comm_apply (hH i), hz.1.1, map_smul]
      · have h := comm_apply (M.commute_plaquetteOp_localHam Δ ε j i) z
        rw [hz.2 j, map_smul] at h
        exact h)
    ((hmem x).mpr ⟨⟨hx, hxL⟩, hxT⟩) hx0
  rw [hmem] at hy
  have hw : ∀ i, 2 * |e i| ≤ Δ := fun i ↦ (M.plaq i).two_mul_abs_le_of_mem_windowSpace hy0
    (M.mem_windowSpace.mp hy.1.2 i) (he i)
  have hsum : lam = ∑ i, e i := by
    have h := hy.1.1
    rw [M.penalty_add_hopping_apply_of_forall Δ ε he] at h
    exact (Complex.ofReal_injective (smul_left_injective ℂ hy0 h)).symm
  rw [hsum]
  exact abs_sum_sub_le ε t e fun i ↦
    (M.plaq i).abs_sub_le_of_hasEigenvector hΔ (h8 i) (hw i) hy0 (he i) (hy.2 i)

/-! ### The whole spectrum, and the gap above the windows -/

/-- **Every eigenvalue of `H` is a sum of eigenvalues of the plaquette Hamiltonians**: an
eigenvalue `λ` of `H = Σᵢ hᵢ` has an eigenvector that is a common eigenvector of the `hᵢ`, with
eigenvalues `eᵢ` summing to `λ`, and of the plaquette operators. -/
theorem exists_forall_of_hasEigenvalue (Δ : ℝ) (ε : ι → ℝ) {lam : ℝ}
    (hlam : HasEigenvalue (M.penalty Δ + M.hopping ε) (lam : ℂ)) :
    ∃ ψ : E, ψ ≠ 0 ∧ ∃ e t : ι → ℝ, lam = ∑ i, e i ∧
      ∀ i, M.localHam Δ ε i ψ = (e i : ℂ) • ψ ∧ M.plaquetteOp i ψ = (t i : ℂ) • ψ := by
  obtain ⟨x, hx⟩ := hlam.exists_hasEigenvector
  set T : ι ⊕ ι → Module.End ℂ E := Sum.elim (M.localHam Δ ε) M.plaquetteOp
  have hT : ∀ k, (T k).IsSymmetric := by
    rintro (i | i)
    · exact M.isSymmetric_localHam Δ ε i
    · exact (M.plaq i).isSymmetric_plaquetteOp
  have hC : ∀ k l, Commute (T k) (T l) := by
    rintro (i | i) (j | j)
    · exact M.commute_localHam Δ ε i j
    · exact (M.commute_plaquetteOp_localHam Δ ε j i).symm
    · exact M.commute_plaquetteOp_localHam Δ ε i j
    · exact M.commute_plaquetteOp_plaquetteOp i j
  have hH : ∀ k, Commute (T k) (M.penalty Δ + M.hopping ε) := fun k ↦ by
    rw [M.penalty_add_hopping_eq_sum]
    exact Commute.sum_right _ _ _ fun i _ ↦ hC k (Sum.inl i)
  obtain ⟨ψ, hψ, hψ0, u, hu⟩ := exists_forall_apply_eq_smul_of_commute hT hC
    (W := eigenspace (M.penalty Δ + M.hopping ε) (lam : ℂ))
    (fun k z hz ↦ mem_eigenspace_iff.mpr <| by
      rw [← comm_apply (hH k), mem_eigenspace_iff.mp hz, map_smul])
    hx.1 hx.2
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
`2 |eᵢ| > Δ` and `eᵢ ≥ Δ - 2 |εᵢ|`. Source: arXiv:1503.02312, lines 2367–2379;
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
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
arXiv:1503.02312, lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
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
