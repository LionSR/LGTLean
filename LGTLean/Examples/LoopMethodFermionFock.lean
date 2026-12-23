/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionFockCAR
import LGTLean.Examples.LoopMethodFermion

/-!
# The loop method with fermionic ancillas on the Fock space

The fermionic ancillas of the loop method of [AngMom] (Zohar, Cirac and Reznik,
arXiv:1303.5040v3, lines 1031–1139) are treated abstractly in `LGT.LoopMethodFermion` through
the structure `LGT.LoopMethodFermion.FermionPlaquette`: modes with the canonical
anticommutation relations on some Hilbert space, and unitary commuting link operators. This file
gives the concrete model of the source on one plaquette and applies the fourth-order result to
it.

The Hilbert space is `ℓ²(2ⁿ × κ)`: the Fock space `Λ(ℂⁿ)` of the fermionic modes, with its
occupation basis orthonormal (`LGT.FermionFock.hilbertCAR`), tensored with a finite-dimensional
space `ℂ^κ` of the gauge field on the four links of the plaquette. The modes `c_{(s, x)}` of the
species `s` at the vertex `x` are the modes `c_{e(s, x)} ⊗ 1` of the Fock space along an
injective labelling `e : σ × ℤ₄ ↪ n`, and the link operator of the link from `x` to `x + 1` is
`1 ⊗ W_x` for unitary commuting matrices `W_x` (`LGT.LoopMethodFermion.fockPlaquette`). For two
species `ψ`, `χ` this is the system of [AngMom] on one plaquette, with the gauge field on
`ℂ^κ`, for instance the flux basis of a `ℤ_N` gauge field.

The low-energy space contains the states `|S₀⟩ ⊗ v`, where `S₀` is the set of the rest vertices
of the species, each occupied by one fermion of its species and the gauge field in any state
`v` (`LGT.LoopMethodFermion.occupiedLow`); on them `U_□ + U_□†` acts as the matrix
`W_□ + W_□†` with `W_□ = W₀ W₁ W₂ W₃` (`LGT.LoopMethodFermion.loopOn_occupiedLow`). Hence every
eigenvalue `ν` of `W_□ + W_□†` gives an eigenvalue of the fermionic Hamiltonian `H = H₀ + V` near
`-4 ε² / Δ + 4 ε⁴ / Δ³ - (2 ε⁴ / Δ³) ν` for the two species of the source
(`LGT.LoopMethodFermion.exists_eigenvalue_fockPlaquette_two`); for `W_□ v = e^{iθ} v` this is
the plaquette energy `-(4 ε⁴ / Δ³) cos θ` of `H_B` in [AngMom], lines 1129–1130. When the modes
are exactly those of the species on the plaquette, the low-energy space is `|S₀⟩ ⊗ ℂ^κ`
(`LGT.LoopMethodFermion.lowEquiv`), and the low-energy spectrum of `H`, with multiplicities, is
that of `-(2 ε⁴ / Δ³)(W_□ + W_□†)` shifted by `-4 ε² / Δ + 4 ε⁴ / Δ³`, to `O(ε⁶ / Δ⁵)`
(`LGT.LoopMethodFermion.abs_eigenvalues_fockPlaquette_two_sub_le`).

**Scope restriction (finite-dimensional links):** the gauge field lives on a finite-dimensional
space `ℂ^κ` with unitary commuting link matrices, such as `ℤ_N`; [AngMom] works with compact QED,
whose link operators are unitary only in the idealization `N₀ → ∞` (line 1043) on an
infinite-dimensional space. The restriction to one plaquette, the unitary abelian link
operators and the omitted electric term are those of `LGT.LoopMethodFermion`. See
`docs/paper-gaps/zcr13_loop_fermion_fock.tex` and `docs/paper-gaps/zcr16_penalty_second_order.tex`.

Sources: arXiv:1303.5040v3 (`Gauge.tex`), lines 1031–1139; arXiv:1503.02312, lines 2367–2412.

## Main definitions

* `LGT.LoopMethodFermion.fockPlaquette` — the fermionic ancillas and the links on `ℓ²(2ⁿ × κ)`.
* `LGT.LoopMethodFermion.occupied`, `LGT.LoopMethodFermion.occupiedLow` — the states
  `|S₀⟩ ⊗ v`.
* `LGT.LoopMethodFermion.lowEquiv` — the low-energy space as the space `ℂ^κ` of the gauge
  field.

## Main results

* `LGT.LoopMethodFermion.loopOn_occupiedLow` — `U_□ + U_□†` acts on `|S₀⟩ ⊗ v` as `W_□ + W_□†`.
* `LGT.LoopMethodFermion.exists_eigenvalue_fockPlaquette`,
  `LGT.LoopMethodFermion.exists_eigenvalue_fockPlaquette_two` — an eigenvalue of `W_□ + W_□†`
  gives an eigenvalue of `H` at fourth order, with error `O(ε⁶ / Δ⁵)`.
* `LGT.LoopMethodFermion.eq_occupied_of_mem_lowSpace`, `LGT.LoopMethodFermion.lowEquiv_conj` —
  when every mode belongs to a species, the low-energy space is `|S₀⟩ ⊗ ℂ^κ`, and `U_□ + U_□†`
  is `W_□ + W_□†` there.
* `LGT.LoopMethodFermion.abs_eigenvalues_fockPlaquette_sub_le`,
  `LGT.LoopMethodFermion.abs_eigenvalues_fockPlaquette_two_sub_le` — the low-energy spectrum of
  `H` is that of `-(Σ_s ε_s⁴ / Δ³)(W_□ + W_□†)` up to a constant, with multiplicities, to
  `O(ε⁶ / Δ⁵)`.
-/

noncomputable section

namespace LGT

namespace LoopMethodFermion

open FermionFock Matrix Module.End

variable {σ n κ : Type*} [LinearOrder n]

/-! ### The states with the rest vertices occupied -/

variable (κ) in
/-- The state `|S⟩ ⊗ v` of `ℓ²(2ⁿ × κ)`: the modes of `S` occupied, the other factor in the
state `v`. -/
def occupied (S : Finset n) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ (Finset n × κ) where
  toFun v := WithLp.toLp 2 fun p ↦ if p.1 = S then v p.2 else 0
  map_add' v w := by
    ext p
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' z v := by
    ext p
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem occupied_apply (S : Finset n) (v : EuclideanSpace ℂ κ) (p : Finset n × κ) :
    occupied κ S v p = if p.1 = S then v p.2 else 0 :=
  rfl

theorem occupied_injective (S : Finset n) : Function.Injective (occupied κ S) := by
  intro v w h
  ext k
  have := congrArg (fun u : EuclideanSpace ℂ (Finset n × κ) ↦ u (S, k)) h
  simpa [occupied_apply] using this

/-- The set `S₀` of the rest vertices of the species, as modes of the Fock space. -/
def restSet [Fintype σ] (e : σ × ZMod 4 ↪ n) (rest : σ → ZMod 4) : Finset n :=
  Finset.univ.image fun s ↦ e (s, rest s)

theorem mem_restSet [Fintype σ] (e : σ × ZMod 4 ↪ n) (rest : σ → ZMod 4) {s : σ}
    {x : ZMod 4} : e (s, x) ∈ restSet e rest ↔ x = rest s := by
  simp only [restSet, Finset.mem_image, Finset.mem_univ, true_and, e.injective.eq_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t, rfl, h⟩
    exact h.symm
  · rintro rfl
    exact ⟨s, rfl, rfl⟩

variable [Fintype n] [Fintype κ] [DecidableEq κ]

/-- The occupation `n_a` on `|S⟩ ⊗ v` is `1` if `a ∈ S` and `0` otherwise. -/
theorem hilbertCAR_number_occupied (a : n) (S : Finset n) (v : EuclideanSpace ℂ κ) :
    (hilbertCAR n κ).number a (occupied κ S v) = if a ∈ S then occupied κ S v else 0 := by
  ext ⟨S', k⟩
  rw [hilbertCAR_number_apply, occupied_apply]
  by_cases hS : S' = S
  · subst hS
    by_cases ha : a ∈ S' <;> simp [ha, occupied_apply]
  · by_cases ha : a ∈ S <;> simp [ha, hS, occupied_apply]

/-- `1 ⊗ W` acts on `|S⟩ ⊗ v` as `W` on `v`. -/
theorem oneKron_occupied (W : Matrix κ κ ℂ) (S : Finset n) (v : EuclideanSpace ℂ κ) :
    oneKron (Finset n) κ W (occupied κ S v) = occupied κ S (toEuclideanLin W v) := by
  ext ⟨S', k⟩
  rw [oneKron_apply_apply, occupied_apply]
  by_cases hS : S' = S
  · simp [hS, occupied_apply, toLpLin_apply, mulVec, dotProduct]
  · simp [hS, occupied_apply]

/-! ### The plaquette on the Fock space -/

variable [DecidableEq σ] (e : σ × ZMod 4 ↪ n) (rest : σ → ZMod 4) {W : ZMod 4 → Matrix κ κ ℂ}
  (hW : ∀ x, W x ∈ unitaryGroup κ ℂ) (hWW : ∀ x y, Commute (W x) (W y))

/-- **The fermionic ancillas of [AngMom] on the Fock space.** On `ℓ²(2ⁿ × κ)`, the Fock space of
the modes `n` tensored with the gauge field `ℂ^κ` of the four links, the mode of the species `s`
at the vertex `x` is `c_{e(s, x)} ⊗ 1`, and the link operator from `x` to `x + 1` is `1 ⊗ W_x`,
for unitary commuting matrices `W_x`. Source: arXiv:1303.5040v3, lines 1042–1056 (the species
`ψ`, `χ` with the hopping `ε ψ†_n U_{n,k} ψ_{n+k̂}` on unitary links, line 1043). -/
def fockPlaquette : FermionPlaquette σ (EuclideanSpace ℂ (Finset n × κ)) where
  car := (hilbertCAR n κ).reindex e e.injective
  rest := rest
  link x := oneKron (Finset n) κ (W x)
  linkInv x := oneKron (Finset n) κ (W x)ᴴ
  inner_link x := inner_oneKron (W x)
  link_mul_linkInv x := by
    change oneKron _ κ (W x) * oneKron _ κ (W x)ᴴ = 1
    rw [← map_mul, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem (hW x), map_one]
  linkInv_mul_link x := by
    change oneKron _ κ (W x)ᴴ * oneKron _ κ (W x) = 1
    rw [← map_mul, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem (hW x), map_one]
  commute_link_link x y := (hWW x y).map _
  commute_link_c x a := commute_oneKron_hilbertCAR_c (W x) (e a)
  commute_link_cdag x a := commute_oneKron_hilbertCAR_cdag (W x) (e a)

/-- The plaquette matrix `W_□ = W₀ W₁ W₂ W₃` of the link matrices. -/
def plaquetteMatrix (W : ZMod 4 → Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  W 0 * W 1 * W 2 * W 3

theorem fockPlaquette_loop :
    (fockPlaquette e rest hW hWW).loop = oneKron (Finset n) κ (plaquetteMatrix W) := by
  rw [plaquetteMatrix, map_mul, map_mul, map_mul]
  rfl

theorem fockPlaquette_loopInv :
    (fockPlaquette e rest hW hWW).loopInv = oneKron (Finset n) κ (plaquetteMatrix W)ᴴ := by
  rw [plaquetteMatrix, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, map_mul,
    map_mul, map_mul]
  rfl

variable [Fintype σ]

/-- `|S₀⟩ ⊗ v` has one fermion of each species. -/
theorem occupied_mem_sector (v : EuclideanSpace ℂ κ) :
    occupied κ (restSet e rest) v ∈ (fockPlaquette e rest hW hWW).sector := by
  rw [FermionPlaquette.mem_sector]
  intro s
  rw [CARFamily.count_apply]
  change ∑ x, (hilbertCAR n κ).number (e (s, x)) _ = _
  simp only [hilbertCAR_number_occupied, mem_restSet, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- The state `|S₀⟩ ⊗ v` in the sector. -/
def occupiedSector (v : EuclideanSpace ℂ κ) : (fockPlaquette e rest hW hWW).sector :=
  ⟨occupied κ (restSet e rest) v, occupied_mem_sector e rest hW hWW v⟩

theorem occupiedSector_mem_lowSpace (v : EuclideanSpace ℂ κ) :
    occupiedSector e rest hW hWW v ∈ (fockPlaquette e rest hW hWW).toLattice.lowSpace := by
  rw [FermionPlaquette.mem_lowSpace]
  intro s
  change (hilbertCAR n κ).number (e (s, rest s)) (occupied κ (restSet e rest) v) =
    occupied κ (restSet e rest) v
  simp only [hilbertCAR_number_occupied, (mem_restSet e rest).mpr rfl, ↓reduceIte]

/-- **The rest vertices occupied**: `|S₀⟩ ⊗ v`, every species at its rest vertex and the gauge
field in the state `v`, in the low-energy space. Source: arXiv:1303.5040v3, lines 1067–1069
(the ground sector `M₀` of `H_C`, "all the fermions occupy only even vertices"). -/
def occupiedLow (v : EuclideanSpace ℂ κ) : (fockPlaquette e rest hW hWW).toLattice.lowSpace :=
  ⟨occupiedSector e rest hW hWW v, occupiedSector_mem_lowSpace e rest hW hWW v⟩

theorem coe_occupiedLow (v : EuclideanSpace ℂ κ) :
    ((occupiedLow e rest hW hWW v : (fockPlaquette e rest hW hWW).sector) :
      EuclideanSpace ℂ (Finset n × κ)) = occupied κ (restSet e rest) v :=
  rfl

theorem occupiedLow_ne_zero {v : EuclideanSpace ℂ κ} (hv : v ≠ 0) :
    occupiedLow e rest hW hWW v ≠ 0 := by
  intro h
  have h' := congrArg (fun u : (fockPlaquette e rest hW hWW).toLattice.lowSpace ↦
    ((u : (fockPlaquette e rest hW hWW).sector) : EuclideanSpace ℂ (Finset n × κ))) h
  simp only [coe_occupiedLow, ZeroMemClass.coe_zero] at h'
  exact hv (occupied_injective _ (h'.trans (map_zero _).symm))

/-- **The plaquette term on the rest vertices is the link plaquette**: on `|S₀⟩ ⊗ v`,
`U_□ + U_□†` acts as `W_□ + W_□†` on `v`. Source: arXiv:1303.5040v3, lines 1124–1131. -/
theorem loopOn_occupiedLow (v : EuclideanSpace ℂ κ) :
    (fockPlaquette e rest hW hWW).loopOn (occupiedLow e rest hW hWW v) =
      occupiedLow e rest hW hWW
        (toEuclideanLin (plaquetteMatrix W + (plaquetteMatrix W)ᴴ) v) := by
  refine Subtype.ext (Subtype.ext ?_)
  change ((fockPlaquette e rest hW hWW).loop + (fockPlaquette e rest hW hWW).loopInv)
    (occupied κ (restSet e rest) v) = _
  rw [LinearMap.add_apply, fockPlaquette_loop, fockPlaquette_loopInv, oneKron_occupied,
    oneKron_occupied, coe_occupiedLow, map_add toEuclideanLin, LinearMap.add_apply, map_add]

/-- **An eigenvalue of the link plaquette gives an eigenvalue of the fermionic Hamiltonian.** On
the Fock space, if `8 Σ_s |ε_s| ≤ Δ` and `ν` is an eigenvalue of `W_□ + W_□†`, then
`H = H₀ + V` on the sector of one fermion of each species has an eigenvalue within
`2048 (Σ_s |ε_s|)⁶ / Δ⁵` of `-2 Σ_s ε_s² / Δ + 2 Σ_s ε_s⁴ / Δ³ - (Σ_s ε_s⁴ / Δ³) ν`. Source:
arXiv:1303.5040v3, lines 1114–1139; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_eigenvalue_fockPlaquette {Δ : ℝ} (hΔ : 0 < Δ) (ε : σ → ℝ)
    (h8 : 8 * ∑ s, |ε s| ≤ Δ) {ν : ℝ} {v : EuclideanSpace ℂ κ} (hv : v ≠ 0)
    (hν : toEuclideanLin (plaquetteMatrix W + (plaquetteMatrix W)ᴴ) v = (ν : ℂ) • v) :
    ∃ i, |(((fockPlaquette e rest hW hWW).toLattice.isSymmetric_penalty Δ).add
        ((fockPlaquette e rest hW hWW).toLattice.isSymmetric_hopping ε)).eigenvalues rfl i -
        (-(2 * ∑ s, ε s ^ 2) / Δ + 2 * (∑ s, ε s ^ 4) / Δ ^ 3 - (∑ s, ε s ^ 4) / Δ ^ 3 * ν)| ≤
      2048 * (∑ s, |ε s|) ^ 6 / Δ ^ 5 := by
  set P := fockPlaquette e rest hW hWW
  have hev : HasEigenvalue P.loopOn (ν : ℂ) := by
    refine hasEigenvalue_of_hasEigenvector (x := occupiedLow e rest hW hWW v)
      ⟨mem_eigenspace_iff.mpr ?_, occupiedLow_ne_zero e rest hW hWW hv⟩
    rw [loopOn_occupiedLow, hν]
    refine Subtype.ext (Subtype.ext ?_)
    simp only [coe_occupiedLow, SetLike.val_smul, map_smul]
  obtain ⟨k, hk⟩ := P.isSymmetric_loopOn.exists_eigenvalues_eq rfl hev
  have hk' : P.isSymmetric_loopOn.eigenvalues rfl k = ν := RCLike.ofReal_injective hk
  have hle : Module.finrank ℂ P.toLattice.lowSpace ≤ Module.finrank ℂ P.sector :=
    Submodule.finrank_le _
  have hkN : (k : ℕ) < Module.finrank ℂ P.sector := k.isLt.trans_le hle
  refine ⟨⟨Module.finrank ℂ P.sector - 1 - k, by omega⟩, ?_⟩
  have h := P.abs_eigenvalues_sub_loop_le hΔ ε h8 rfl rfl
    (i := ⟨Module.finrank ℂ P.sector - 1 - k, by omega⟩) (k := k) (by simp only; omega)
  rwa [hk'] at h

/-- **The two species `ψ` and `χ` of [AngMom] on the Fock space.** With one coupling `ε`,
`16 |ε| ≤ Δ`, every eigenvalue `ν` of the link plaquette `W_□ + W_□†` gives an eigenvalue of
`H = H₀ + V` within `131072 ε⁶ / Δ⁵` of `-4 ε² / Δ + 4 ε⁴ / Δ³ - (2 ε⁴ / Δ³) ν`. For
`W_□ v = e^{iθ} v`, `ν = 2 cos θ`, and the plaquette energy is `-(4 ε⁴ / Δ³) cos θ`, the term
`H_B = -(4 ε⁴ / λ³) cos(φ_□)` of the source with `λ = Δ`. Source: arXiv:1303.5040v3,
lines 1124–1131. -/
theorem exists_eigenvalue_fockPlaquette_two (e : Fin 2 × ZMod 4 ↪ n) (rest : Fin 2 → ZMod 4)
    {Δ : ℝ} (hΔ : 0 < Δ) {ε : ℝ} (h16 : 16 * |ε| ≤ Δ) {ν : ℝ} {v : EuclideanSpace ℂ κ}
    (hv : v ≠ 0)
    (hν : toEuclideanLin (plaquetteMatrix W + (plaquetteMatrix W)ᴴ) v = (ν : ℂ) • v) :
    ∃ i, |(((fockPlaquette e rest hW hWW).toLattice.isSymmetric_penalty Δ).add
        ((fockPlaquette e rest hW hWW).toLattice.isSymmetric_hopping fun _ ↦ ε)).eigenvalues
          rfl i -
        (-(4 * ε ^ 2) / Δ + 4 * ε ^ 4 / Δ ^ 3 - 2 * ε ^ 4 / Δ ^ 3 * ν)| ≤
      131072 * ε ^ 6 / Δ ^ 5 := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_fockPlaquette e rest hW hWW hΔ (fun _ ↦ ε)
    (by simp only [Fin.sum_univ_two]; linarith) hv hν
  refine ⟨i, ?_⟩
  have h6 : |ε| ^ 6 = ε ^ 6 := Even.pow_abs ⟨3, rfl⟩ ε
  simp only [Fin.sum_univ_two] at hi
  refine Eq.trans_le ?_ (hi.trans_eq ?_)
  · congr 2
    ring
  · rw [← two_mul, mul_pow, h6]
    ring

/-! ### The low-energy space is the gauge field -/

/-- The states `|S₀⟩ ⊗ v` as a linear map into the low-energy space. -/
def occupiedLowMap :
    EuclideanSpace ℂ κ →ₗ[ℂ] (fockPlaquette e rest hW hWW).toLattice.lowSpace where
  toFun := occupiedLow e rest hW hWW
  map_add' v w := Subtype.ext (Subtype.ext (map_add (occupied κ (restSet e rest)) v w))
  map_smul' z v := Subtype.ext (Subtype.ext (map_smul (occupied κ (restSet e rest)) z v))

/-- **Every low-energy state has the rest vertices occupied**: when every mode of the Fock space
is a mode of some species at some vertex (`e` surjective), a vector of the sector with every
species at its rest vertex is `|S₀⟩ ⊗ v`. A configuration `S ≠ S₀` with one fermion of each
species contains a mode `e(s, x)` with `x ≠ rest s` besides `e(s, rest s)`, so it has two
fermions of the species `s`. Source: arXiv:1303.5040v3, lines 1067–1069. -/
theorem eq_occupied_of_mem_lowSpace (he : Function.Surjective e)
    (u : (fockPlaquette e rest hW hWW).toLattice.lowSpace) :
    ((u : (fockPlaquette e rest hW hWW).sector) : EuclideanSpace ℂ (Finset n × κ)) =
      occupied κ (restSet e rest)
        (WithLp.toLp 2 fun k ↦
          ((u : (fockPlaquette e rest hW hWW).sector) : EuclideanSpace ℂ (Finset n × κ))
            (restSet e rest, k)) := by
  set w : EuclideanSpace ℂ (Finset n × κ) :=
    ((u : (fockPlaquette e rest hW hWW).sector) : EuclideanSpace ℂ (Finset n × κ))
  have hl : ∀ s, (hilbertCAR n κ).number (e (s, rest s)) w = w :=
    (FermionPlaquette.mem_lowSpace _).mp u.property
  have hc : ∀ s, ∑ x, (hilbertCAR n κ).number (e (s, x)) w = w := fun s ↦
    ((CARFamily.count_apply _ _ _).symm.trans
      ((fockPlaquette e rest hW hWW).count_apply_of_mem
        (u : (fockPlaquette e rest hW hWW).sector).property s))
  ext ⟨S, k⟩
  rw [occupied_apply]
  by_cases hS : S = restSet e rest
  · subst hS
    simp
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS]
  by_contra hne
  have hrest : ∀ s, e (s, rest s) ∈ S := fun s ↦ by
    have h := congrArg (fun y : EuclideanSpace ℂ (Finset n × κ) ↦ y (S, k)) (hl s)
    simp only [hilbertCAR_number_apply] at h
    by_contra ha
    simp [ha] at h
    exact hne h.symm
  have hsub : restSet e rest ⊆ S := by
    intro a ha
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ha
    exact hrest s
  obtain ⟨a, haS, ha⟩ := Finset.not_subset.mp fun h ↦ hS (Finset.Subset.antisymm h hsub)
  obtain ⟨⟨s, x⟩, rfl⟩ := he a
  have hx : x ≠ rest s := fun h ↦ ha ((mem_restSet e rest).mpr h)
  have h := congrArg (fun y : EuclideanSpace ℂ (Finset n × κ) ↦ y (S, k)) (hc s)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, hilbertCAR_number_apply, ← Finset.sum_mul,
    Finset.sum_boole] at h
  have h1 : ((Finset.univ.filter fun y ↦ e (s, y) ∈ S).card : ℂ) = 1 :=
    mul_right_cancel₀ hne (h.trans (one_mul _).symm)
  have h2 : ({x, rest s} : Finset (ZMod 4)) ⊆ Finset.univ.filter fun y ↦ e (s, y) ∈ S := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa using haS
    · rw [Finset.mem_singleton.mp hy]
      simpa using hrest s
  have h3 := Finset.card_le_card h2
  rw [Finset.card_pair hx] at h3
  have h4 : (Finset.univ.filter fun y ↦ e (s, y) ∈ S).card = 1 := by exact_mod_cast h1
  omega

/-- **The low-energy space is the space of the gauge field**: `v ↦ |S₀⟩ ⊗ v` is a linear
equivalence of `ℂ^κ` with the low-energy space when every mode is a mode of some species at some
vertex. -/
def lowEquiv (he : Function.Surjective e) :
    EuclideanSpace ℂ κ ≃ₗ[ℂ] (fockPlaquette e rest hW hWW).toLattice.lowSpace :=
  LinearEquiv.ofBijective (occupiedLowMap e rest hW hWW)
    ⟨fun _ _ h ↦ occupied_injective (restSet e rest)
      (congrArg (fun u : (fockPlaquette e rest hW hWW).toLattice.lowSpace ↦
        ((u : (fockPlaquette e rest hW hWW).sector) : EuclideanSpace ℂ (Finset n × κ))) h),
      fun u ↦ ⟨_, Subtype.ext (Subtype.ext (eq_occupied_of_mem_lowSpace e rest hW hWW he u).symm)⟩⟩

/-- `U_□ + U_□†` on the low-energy space is `W_□ + W_□†` on `ℂ^κ`. -/
theorem lowEquiv_conj (he : Function.Surjective e) :
    (lowEquiv e rest hW hWW he).conj
        (toEuclideanLin (plaquetteMatrix W + (plaquetteMatrix W)ᴴ)) =
      (fockPlaquette e rest hW hWW).loopOn := by
  ext1 u
  obtain ⟨v, rfl⟩ := (lowEquiv e rest hW hWW he).surjective u
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (loopOn_occupiedLow e rest hW hWW v).symm

omit [DecidableEq κ] in
theorem isHermitian_plaquetteMatrix_add (W : ZMod 4 → Matrix κ κ ℂ) :
    (plaquetteMatrix W + (plaquetteMatrix W)ᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

/-- **The plaquette from fermionic ancillas on the Fock space, with multiplicities.** When every
mode of the Fock space is a mode of some species at some vertex and `8 Σ_s |ε_s| ≤ Δ`, sort the
eigenvalues of `H = H₀ + V` on the sector decreasingly, `λ₀ ≥ ⋯ ≥ λ_{N-1}`, and those of the link
plaquette `W_□ + W_□†` on `ℂ^κ` decreasingly, `ν₀ ≥ ⋯ ≥ ν_{|κ|-1}`. Then the `k`-th lowest
eigenvalue `λ_{N-1-k}` of `H` lies within `2048 (Σ_s |ε_s|)⁶ / Δ⁵` of
`-2 Σ_s ε_s² / Δ + 2 Σ_s ε_s⁴ / Δ³ - (Σ_s ε_s⁴ / Δ³) ν_k`. Source: arXiv:1303.5040v3,
lines 1114–1139; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_fockPlaquette_sub_le (he : Function.Surjective e) {Δ : ℝ} (hΔ : 0 < Δ)
    (ε : σ → ℝ) (h8 : 8 * ∑ s, |ε s| ≤ Δ) {N : ℕ}
    (hN : Module.finrank ℂ (fockPlaquette e rest hW hWW).sector = N) {i : Fin N}
    {k : Fin (Fintype.card κ)} (hik : (i : ℕ) + k + 1 = N) :
    |(((fockPlaquette e rest hW hWW).toLattice.isSymmetric_penalty Δ).add
        ((fockPlaquette e rest hW hWW).toLattice.isSymmetric_hopping ε)).eigenvalues hN i -
        (-(2 * ∑ s, ε s ^ 2) / Δ + 2 * (∑ s, ε s ^ 4) / Δ ^ 3 - (∑ s, ε s ^ 4) / Δ ^ 3 *
          (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_plaquetteMatrix_add W)).eigenvalues
            (finrank_euclideanSpace) k)| ≤
      2048 * (∑ s, |ε s|) ^ 6 / Δ ^ 5 := by
  set P := fockPlaquette e rest hW hWW
  have hm : Module.finrank ℂ P.toLattice.lowSpace = Fintype.card κ :=
    (lowEquiv e rest hW hWW he).finrank_eq.symm.trans finrank_euclideanSpace
  have h := P.abs_eigenvalues_sub_loop_le hΔ ε h8 hN hm hik
  have heq := (P.isSymmetric_loopOn.eigenvalues_eq_eigenvalues_iff hm
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_plaquetteMatrix_add W))
    finrank_euclideanSpace).mpr (by rw [← lowEquiv_conj e rest hW hWW he,
      LinearEquiv.charpoly_conj])
  rwa [heq] at h

/-- **The two species `ψ` and `χ` of [AngMom] on the Fock space, with multiplicities.** For the
eight modes of `ψ` and `χ` on the plaquette (`e` a bijection), one coupling `ε` and
`16 |ε| ≤ Δ`, the `k`-th lowest eigenvalue of `H = H₀ + V` on the sector lies within
`131072 ε⁶ / Δ⁵` of `-4 ε² / Δ + 4 ε⁴ / Δ³ - (2 ε⁴ / Δ³) ν_k`, with `ν_k` the `k`-th largest
eigenvalue of the link plaquette `W_□ + W_□†`: the low-energy spectrum is that of
`-(2 ε⁴ / Δ³)(U_□ + U_□†)`, the term `H_B` of the source with `λ = Δ`, up to a constant.
Source: arXiv:1303.5040v3, lines 1114–1139. -/
theorem abs_eigenvalues_fockPlaquette_two_sub_le (e : Fin 2 × ZMod 4 ↪ n)
    (rest : Fin 2 → ZMod 4) (he : Function.Surjective e) {Δ : ℝ} (hΔ : 0 < Δ) {ε : ℝ}
    (h16 : 16 * |ε| ≤ Δ) {N : ℕ}
    (hN : Module.finrank ℂ (fockPlaquette e rest hW hWW).sector = N) {i : Fin N}
    {k : Fin (Fintype.card κ)} (hik : (i : ℕ) + k + 1 = N) :
    |(((fockPlaquette e rest hW hWW).toLattice.isSymmetric_penalty Δ).add
        ((fockPlaquette e rest hW hWW).toLattice.isSymmetric_hopping fun _ ↦ ε)).eigenvalues
          hN i -
        (-(4 * ε ^ 2) / Δ + 4 * ε ^ 4 / Δ ^ 3 - 2 * ε ^ 4 / Δ ^ 3 *
          (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_plaquetteMatrix_add W)).eigenvalues
            (finrank_euclideanSpace) k)| ≤
      131072 * ε ^ 6 / Δ ^ 5 := by
  have h := abs_eigenvalues_fockPlaquette_sub_le e rest hW hWW he hΔ (fun _ ↦ ε)
    (by simp only [Fin.sum_univ_two]; linarith) hN hik
  have h6 : |ε| ^ 6 = ε ^ 6 := Even.pow_abs ⟨3, rfl⟩ ε
  simp only [Fin.sum_univ_two] at h
  refine Eq.trans_le ?_ (h.trans_eq ?_)
  · congr 2
    ring
  · rw [← two_mul, mul_pow, h6]
    ring

end LoopMethodFermion

end LGT

end
