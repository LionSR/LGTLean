/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AncillaFermions
import LGTLean.Net.CovariantShift
import LGTLean.Net.FermionModes

/-!
# Plaquettes from virtual loops of heavy fermions

Let `W` be a finite abelian group of sites, `σ` a finite set of species of fermions with `|c|`
components, and `U^t_x`, `U'^t_x` unitary matrices of commuting operators on the hops of the species
`t` along two directions `e_t`, `e'_t`. The species `t` hops in the plane of its two directions,
```
ε_t Σ_x (ψ†_{x, t} U^t_x ψ_{x + e_t, t} + ψ†_{x, t} U'^t_x ψ_{x + e'_t, t} + h.c.),
```
and is held by a penalty `λ` at a quarter of the sites, the points at which two parities have given
values, one changed by `e_t` and the other by `e'_t`. In the states in which these sites are
occupied by all the components of the species, and no others, the Hamiltonian with further terms `F`
is unitarily equivalent to
```
F - |W| |c| Σ_t (ε_t² / λ - 3 ε_t⁴ / λ³) - Σ_t (ε_t⁴ / λ³) Σ_x (Tr W^t_x + h.c.),
W^t_x = U^t_x U'^t_{x + e} (U^t_{x + e'})† (U'^t_x)†
```
with an error per site
`2^{-n} · 2 (J₀ + J₁) + (1 / 10) n² (λ₁ / λ)⁴ J₁ + (1 / 10) (λ₁ / λ)² J₀`,
`J₁ = 4 e^{2 κ₀} |c| Σ_t |ε_t|`, independent of the number of sites
(`ManyBody.IsFermionModes.exists_loop_effective`). Every plaquette of the plane of `e_t` and `e'_t`
occurs, although each of the fermions starts from a quarter of the sites. The virtual loops of
different fermions share sites and links; the Pauli principle is taken into account exactly.

This file mentions no gauge theory and belongs in QICLean. The mechanism is that of the loop method,
arXiv:1303.5040v3, lines 1031–1139 of `Gauge.tex`; the theorem with an error is ours.

## Main definitions

* `ManyBody.linkMatrix` — the hop from one site to another as a matrix of all the modes.
* `ManyBody.linkHop` — the hopping term of one species on one link, with its adjoint.

## Main results

* `ManyBody.IsFermionModes.norm_linkHop_le` — it has norm at most `|c|`.
* `ManyBody.IsFermionModes.exists_loop_effective` — the effective Hamiltonian.
-/

open Finset Matrix LGT ManyBody.Potential

namespace ManyBody

/-! ### Block-diagonal hops -/

section Block

variable {R σ I : Type*} [CommRing R] [Algebra ℂ R] [Fintype I] [DecidableEq I] [DecidableEq σ]
  [Fintype σ]

/-- The matrix of the orders two to four of a direct sum. -/
theorem hopFourth_blockDiagonal (lam : ℝ) (p K : σ → Matrix I I R) :
    hopFourth lam (blockDiagonal p) (blockDiagonal K) =
      blockDiagonal fun t ↦ hopFourth lam (p t) (K t) := by
  have h1 : (fun t ↦ hopFourth lam (p t) (K t)) = hopFourth lam p K := rfl
  rw [h1]
  simp only [hopFourth, blockDiagonal_add, blockDiagonal_neg, blockDiagonal_sub,
    blockDiagonal_smul, Pi.mul_def, blockDiagonal_mul]

end Block

variable {𝒞 W c σ : Type*} [AddCommGroup W] [DecidableEq W] [DecidableEq c] [DecidableEq σ]

/-- **The hop of the species `t` from `x` to `x + v`** with the matrix `M`, as a matrix of all the
modes `((x, a), t)`. -/
def linkMatrix [Zero 𝒞] (v : W) (M : Matrix c c 𝒞) (t : σ) (x : W) :
    Matrix ((W × c) × σ) ((W × c) × σ) 𝒞 :=
  Matrix.of fun i j ↦ if i.1.1 = x ∧ i.2 = t ∧ j.1.1 = x + v ∧ j.2 = t then M i.1.2 j.1.2 else 0

variable [Fintype W] [Fintype c] [Fintype σ]

omit [Fintype W] [DecidableEq c] [Fintype c] [DecidableEq σ] [Fintype σ] in
/-- No hop connects two points of `E ∩ E'`. -/
private theorem smul_planeHop_apply_eq_zero [CommRing 𝒞] [Algebra ℂ 𝒞] {e e' : W}
    {U V U' V' : W → Matrix c c 𝒞} {E E' : Finset W} (h1 : ∀ x, x + e ∈ E ↔ x ∉ E)
    (h4 : ∀ x, x + e' ∈ E' ↔ x ∉ E') {i j : W × c} (hi : i.1 ∈ E ∧ i.1 ∈ E')
    (hj : j.1 ∈ E ∧ j.1 ∈ E') {ε : ℂ} : (ε • planeHop e e' U V U' V') i j = 0 := by
  have a1 : j.1 ≠ i.1 + e := fun h ↦ (h1 i.1).mp (h ▸ hj.1) hi.1
  have a2 : j.1 ≠ i.1 + -e := fun h ↦ (h1 j.1).mp (by rw [h, neg_add_cancel_right]; exact hi.1) hj.1
  have a3 : j.1 ≠ i.1 + e' := fun h ↦ (h4 i.1).mp (h ▸ hj.2) hi.2
  have a4 : j.1 ≠ i.1 + -e' := fun h ↦
    (h4 j.1).mp (by rw [h, neg_add_cancel_right]; exact hi.2) hj.2
  simp [planeHop, covShift_apply, a1, a2, a3, a4]

omit [DecidableEq c] [Fintype c] in
/-- The hops of all the species in their planes. -/
theorem sum_linkMatrix [CommRing 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (e e' : σ → W)
    (U U' : σ → W → Matrix c c 𝒞) (ε : σ → ℂ) :
    ∑ t, ∑ x, ε t • ((linkMatrix (e t) (U t x) t x + (linkMatrix (e t) (U t x) t x)ᴴ) +
        (linkMatrix (e' t) (U' t x) t x + (linkMatrix (e' t) (U' t x) t x)ᴴ)) =
      blockDiagonal fun t ↦ ε t • planeHop (e t) (e' t) (U t) (fun x ↦ (U t x)ᴴ) (U' t)
        fun x ↦ (U' t x)ᴴ := by
  have h1 : ∀ (v : W) (A : W → Matrix c c 𝒞) (t : σ) (i j : (W × c) × σ),
      ∑ x, linkMatrix v (A x) t x i j =
        if i.2 = t ∧ j.2 = t then covShift v A i.1 j.1 else 0 := fun v A t i j ↦ by
    rw [Fintype.sum_eq_single i.1.1 fun x hx ↦ by simp [linkMatrix, Ne.symm hx]]
    by_cases ha : i.2 = t <;> by_cases hb : j.2 = t <;> simp [linkMatrix, covShift_apply, ha, hb]
  have h2 : ∀ (v : W) (A : W → Matrix c c 𝒞) (t : σ) (i j : (W × c) × σ),
      ∑ x, (linkMatrix v (A x) t x)ᴴ i j =
        if i.2 = t ∧ j.2 = t then covShift (-v) (fun x ↦ (A (x - v))ᴴ) i.1 j.1 else 0 :=
    fun v A t i j ↦ by
    simp only [conjTranspose_apply]
    rw [← star_sum, h1, covShift_apply, covShift_apply]
    by_cases ha : i.2 = t <;> by_cases hb : j.2 = t <;> simp only [ha, hb, and_self, and_false,
      false_and, ite_true, ite_false, star_zero]
    by_cases hx : i.1.1 = j.1.1 + v
    · have hx' : j.1.1 = i.1.1 + -v := by rw [hx, add_neg_cancel_right]
      rw [ite_eq_left hx, ite_eq_left hx', conjTranspose_apply, hx', sub_eq_add_neg]
    · have hx' : j.1.1 ≠ i.1.1 + -v := fun h ↦ hx (by rw [h, neg_add_cancel_right])
      rw [ite_eq_right hx, ite_eq_right hx', star_zero]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, ← smul_sum, sum_add_distrib, h1,
    h2]
  rw [Fintype.sum_eq_single i.2 fun t ht ↦ by simp [Ne.symm ht], blockDiagonal_apply]
  by_cases hij : i.2 = j.2
  · simp [hij, planeHop]
  · simp [hij, Ne.symm hij]

omit [DecidableEq W] [Fintype W] [DecidableEq c] in
/-- **The trace around a plaquette**, `Tr (U_x U'_{x + e} (U_{x + e'})† (U'_x)†)`. -/
def squareTrace [CommRing 𝒞] [StarRing 𝒞] (e e' : W) (U U' : W → Matrix c c 𝒞) (x : W) : 𝒞 :=
  (squareLoop e e' U (fun x ↦ (U x)ᴴ) U' (fun x ↦ (U' x)ᴴ) x).trace

variable {A : Type*} [CStarAlgebra A] [CommRing 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞]
  (φ : 𝒞 →⋆ₐ[ℂ] A) (ψ : (W × c) × σ → A)

omit [DecidableEq W] [DecidableEq c] [DecidableEq σ] [AddCommGroup W] [Fintype W] [Fintype c]
  [Fintype σ] in
/-- The adjoint of a bilinear. -/
theorem star_oneBody {X : Type*} [Fintype X] (ψ : X → A) (M : Matrix X X 𝒞) :
    star (oneBody φ.toAlgHom (fun x ↦ star (ψ x)) ψ M) =
      oneBody φ.toAlgHom (fun x ↦ star (ψ x)) ψ Mᴴ := by
  simp only [oneBody, star_sum, star_mul, star_star]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [conjTranspose_apply, mul_assoc]
  exact congrArg (fun z ↦ star (ψ x) * (z * ψ y)) (map_star φ (M y x)).symm

/-- **The hopping term of the species `t` from `x` to `x + v` with its adjoint**,
`ψ†_{x, t} M ψ_{x + v, t} + h.c.` -/
def linkHop (v : W) (M : Matrix c c 𝒞) (t : σ) (x : W) : A :=
  oneBody φ.toAlgHom (fun i ↦ star (ψ i)) ψ (linkMatrix v M t x + (linkMatrix v M t x)ᴴ)

omit [DecidableEq c] in
theorem oneBody_linkMatrix (v : W) (M : Matrix c c 𝒞) (t : σ) (x : W) :
    oneBody φ.toAlgHom (fun i ↦ star (ψ i)) ψ (linkMatrix v M t x) =
      (fun a ↦ star (ψ ((x, a), t))) ⬝ᵥ (M.map φ *ᵥ fun b ↦ ψ ((x + v, b), t)) := by
  have h1 : ∀ i j : (W × c) × σ, star (ψ i) * φ.toAlgHom (linkMatrix v M t x i j) * ψ j =
      if i.1.1 = x then if i.2 = t then if j.1.1 = x + v then if j.2 = t then
        star (ψ i) * φ (M i.1.2 j.1.2) * ψ j else 0 else 0 else 0 else 0 := fun i j ↦ by
    rw [linkMatrix, of_apply]
    split_ifs <;> simp_all
  have h2 : ∀ (i : (W × c) × σ), (∑ j : (W × c) × σ, if j.1.1 = x + v then if j.2 = t then
      star (ψ i) * φ (M i.1.2 j.1.2) * ψ j else 0 else 0) =
        ∑ b, star (ψ i) * φ (M i.1.2 b) * ψ ((x + v, b), t) := fun i ↦ by
    simp only [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (x + v) fun y hy ↦ by simp [hy]]
    exact sum_congr rfl fun b _ ↦ by simp
  have h3 : ∀ i : (W × c) × σ, (∑ j, if i.1.1 = x then if i.2 = t then if j.1.1 = x + v then
      if j.2 = t then star (ψ i) * φ (M i.1.2 j.1.2) * ψ j else 0 else 0 else 0 else 0) =
        if i.1.1 = x then if i.2 = t then
          ∑ b, star (ψ i) * φ (M i.1.2 b) * ψ ((x + v, b), t) else 0 else 0 := fun i ↦ by
    split_ifs
    exacts [h2 i, sum_const_zero, sum_const_zero]
  simp only [oneBody, h1, h3, dotProduct, mulVec, map_apply, mul_sum, ← mul_assoc]
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x fun y hy ↦ by simp [hy]]
  exact sum_congr rfl fun a _ ↦ by simp

namespace IsFermionModes

variable {φ ψ} (h : IsFermionModes φ.toAlgHom (fun x ↦ star (ψ x)) ψ)
include h

/-- **The hopping term of a link with its adjoint has norm at most the number of components**, for
a unitary matrix. -/
theorem norm_linkHop_le {v : W} (hv : v ≠ 0) {M : Matrix c c 𝒞} (hM : Mᴴ * M = 1) (t : σ)
    (x : W) : ‖linkHop φ ψ v M t x‖ ≤ Fintype.card c := by
  have hx : x ≠ x + v := fun hx ↦ hv (left_eq_add.mp hx)
  rw [linkHop, oneBody_add, ← star_oneBody, oneBody_linkMatrix]
  refine (norm_star_dotProduct_mulVec_sub_star_le (A := φ.range) ?_ ?_ ?_ (fun a b ↦ h.c_c _ _) ?_
    (fun a b ↦ h.c_c _ _) ?_ (fun a b ↦ h.c_c _ _) ?_ (fun a b ↦ ⟨_, rfl⟩) ?_).2
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (Commute.all a b).map φ
  · rintro _ ⟨a, rfl⟩ i
    exact h.commute_c a _
  · rintro _ ⟨a, rfl⟩ i
    exact h.commute_c a _
  · exact fun a b ↦ by simpa using h.c_cd ((x, a), t) ((x, b), t)
  · exact fun a b ↦ by simpa using h.c_cd ((x + v, a), t) ((x + v, b), t)
  · exact fun a b ↦ by simpa [hx] using h.c_cd ((x, a), t) ((x + v, b), t)
  · have h1 := congrArg (·.map φ) hM
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at h1
    rw [← h1]
    congr 1
    ext a b
    exact (map_star φ _).symm

/-- The hopping term conserves the number of fermions. -/
theorem commute_sum_occupation_linkHop (v : W) (M : Matrix c c 𝒞) (t : σ) (x : W) :
    Commute (∑ i, occupation ψ i) (linkHop φ ψ v M t x) := by
  have h1 : ∑ i, occupation ψ i = oneBody φ.toAlgHom (fun i ↦ star (ψ i)) ψ 1 := by
    simp [oneBody, Matrix.one_apply, occupation, apply_ite]
  refine (h1 ▸ (h.hasCharge_oneBody (.of_commute (Commute.one_left _))).commute)

/-- **The plaquettes from virtual loops of heavy fermions, with an error per site.** The species
`t ∈ σ` hops along `e_t` and `e'_t` with the amplitude `ε_t` and the unitary matrices `U^t_x`,
`U'^t_x`, and the penalty `λ` counts the fermions at the modes outside `E_t ∩ E'_t`, where `e_t`
exchanges `E_t` with its complement and preserves `E'_t`, and `e'_t` the other way round. No
combination `m e_t + n e'_t` with `0 < |m| + |n| ≤ 4` vanishes. The `f_i` are local terms that
commute with the occupation numbers of the fermions. For `λ ≥ n λ₁`, `n ≥ 2`, the Hamiltonian is
unitarily equivalent on the states in which exactly the modes of `E_t ∩ E'_t` are occupied to
`Σ_i f_i - |W| |c| Σ_t (ε_t² / λ - 3 ε_t⁴ / λ³) - Σ_t (ε_t⁴ / λ³) Σ_x (Tr W^t_x + h.c.)`. -/
theorem exists_loop_effective {𝔄 : LocalNet ℂ W A} {ι : Type*} [Fintype ι] {T : ι → Finset W}
    {f : ι → A} {κ₀ κ' lam J₀ : ℝ} {n : ℕ} {e e' : σ → W} {U U' : σ → W → Matrix c c 𝒞} {ε : σ → ℝ}
    {E E' : σ → Finset W}
    (hW : ∀ t, ∀ m n : ℤ, m.natAbs + n.natAbs ≤ 4 → m • e t + n • e' t = 0 → m = 0 ∧ n = 0)
    (hU : ∀ t x, U t x ∈ unitaryGroup c 𝒞) (hU' : ∀ t x, U' t x ∈ unitaryGroup c 𝒞)
    (h1 : ∀ t x, x + e t ∈ E t ↔ x ∉ E t) (h2 : ∀ t x, x + e' t ∈ E t ↔ x ∈ E t)
    (h3 : ∀ t x, x + e t ∈ E' t ↔ x ∈ E' t) (h4 : ∀ t x, x + e' t ∈ E' t ↔ x ∉ E' t)
    (hocc : ∀ i, occupation ψ i ∈ 𝔄.region {i.1.1})
    (hloc : ∀ t x, linkHop φ ψ (e t) (U t x) t x ∈ 𝔄.region {x, x + e t})
    (hloc' : ∀ t x, linkHop φ ψ (e' t) (U' t x) t x ∈ 𝔄.region {x, x + e' t})
    (hfs : star (gather T f) = gather T f) (hfc : ∀ i j, Commute (occupation ψ j) (f i))
    (hl : 0 < lam) (hf : ∀ i, f i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ')
    (hκ : κ' < κ₀) (hn : 2 ≤ n) (hJ₀ : 0 ≤ J₀)
    (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀) {J₁ : ℝ}
    (hJ₁ : J₁ = 4 * Real.exp (2 * κ₀) * Fintype.card c * ∑ t, |ε t|)
    (hlam : n * energyScale (J₀ + J₁) κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary A, ‖Y * (lam • ∑ i with ¬(i.1.1 ∈ E i.2 ∧ i.1.1 ∈ E' i.2), occupation ψ i +
        (∑ i, f i + ∑ t, ∑ x, ε t • (linkHop φ ψ (e t) (U t x) t x +
          linkHop φ ψ (e' t) (U' t x) t x))) * star Y *
            filledProj ψ {i | i.1.1 ∈ E i.2 ∧ i.1.1 ∈ E' i.2} -
        (∑ i, f i - (((Fintype.card W * Fintype.card c : ℕ) : ℝ) *
          ∑ t, (ε t ^ 2 / lam - 3 * ε t ^ 4 / lam ^ 3)) • (1 : A) - ∑ t, (ε t ^ 4 / lam ^ 3) • ∑ x,
            (φ (squareTrace (e t) (e' t) (U t) (U' t) x) +
            star (φ (squareTrace (e t) (e' t) (U t) (U' t) x)))) *
            filledProj ψ {i | i.1.1 ∈ E i.2 ∧ i.1.1 ∈ E' i.2}‖ ≤
      Fintype.card W * ((1 / 2) ^ n * (2 * (J₀ + J₁)) +
        (1 / 10 * n ^ 2 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 4 * J₁ +
          1 / 10 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 2 * J₀)) := by
  set s : Finset ((W × c) × σ) := {i | i.1.1 ∈ E i.2 ∧ i.1.1 ∈ E' i.2} with hs
  set v : σ × Bool → W := fun j ↦ if j.2 then e' j.1 else e j.1 with hv
  set M : σ × Bool → W → Matrix c c 𝒞 := fun j ↦ if j.2 then U' j.1 else U j.1 with hM
  set T' : (σ × Bool) × W → Finset W := fun j ↦ {j.2, j.2 + v j.1} with hT'
  set g : (σ × Bool) × W → A := fun j ↦ ε j.1.1 • linkHop φ ψ (v j.1) (M j.1 j.2) j.1.1 j.2 with hg
  set K : Matrix ((W × c) × σ) ((W × c) × σ) 𝒞 := blockDiagonal fun t ↦ (ε t : ℂ) •
    planeHop (e t) (e' t) (U t) (fun x ↦ (U t x)ᴴ) (U' t) fun x ↦ (U' t x)ᴴ with hKdef
  have hv0 : ∀ j, v j ≠ 0 := by
    rintro ⟨t, b⟩ h0
    cases b
    · have := (hW t 1 0 (by decide) (by simpa [hv] using h0)).1
      exact one_ne_zero this
    · have := (hW t 0 1 (by decide) (by simpa [hv] using h0)).2
      exact one_ne_zero this
  have hMu : ∀ j x, (M j x)ᴴ * M j x = 1 := by
    rintro ⟨t, b⟩ x
    cases b
    exacts [mem_unitaryGroup_iff'.mp (hU t x), mem_unitaryGroup_iff'.mp (hU' t x)]
  have hsa : ∀ j, star (g j) = g j := fun j ↦ by
    simp only [hg, star_smul, star_trivial, linkHop]
    rw [star_oneBody, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hgsum : ∑ j, g j = ∑ t, ∑ x, ε t • (linkHop φ ψ (e t) (U t x) t x +
      linkHop φ ψ (e' t) (U' t x) t x) := by
    simp only [hg, Fintype.sum_prod_type, Fintype.sum_bool, hv, hM]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by simp [add_comm]
  have hsum : ∑ j, g j = oneBody φ.toAlgHom (fun i ↦ star (ψ i)) ψ K := by
    rw [hgsum, hKdef, ← sum_linkMatrix, oneBody_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [oneBody_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [oneBody_smul, oneBody_add, Complex.coe_smul]
    rfl
  have hK : ∀ i ∈ s, ∀ j ∈ s, K i j = 0 := fun i hi j hj ↦ by
    simp only [hs, mem_filter, mem_univ, true_and] at hi hj
    rw [hKdef, blockDiagonal_apply]
    split_ifs with hij
    · rw [← hij] at hj
      exact smul_planeHop_apply_eq_zero (h1 i.2) (h4 i.2) hi hj
    · rfl
  have hJ₁0 : 0 ≤ J₁ := by rw [hJ₁]; positivity
  have hκ₀ : 0 ≤ κ₀ := hκ'.trans hκ.le
  have hgJ : ∀ x, ∑ j with x ∈ T' j, Real.exp (κ₀ * #(T' j)) * ‖g j‖ ≤ J₁ := fun x ↦ by
    set B : σ → ℝ := fun t ↦ Real.exp (2 * κ₀) * (|ε t| * Fintype.card c) with hB
    have hB0 : ∀ t, 0 ≤ B t := fun t ↦ by positivity
    have e1 : ∀ j, Real.exp (κ₀ * #(T' j)) * ‖g j‖ ≤ B j.1.1 := fun j ↦ by
      have e2 : (#(T' j) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      have e3 : ‖g j‖ ≤ |ε j.1.1| * Fintype.card c := by
        rw [hg]
        dsimp only
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact h.norm_linkHop_le (hv0 j.1) (hMu j.1 j.2) _ _
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) e3 (norm_nonneg _) (Real.exp_pos _).le
    calc _ ≤ ∑ j : (σ × Bool) × W, ((if j.2 = x then B j.1.1 else 0) +
          if j.2 = x - v j.1 then B j.1.1 else 0) := by
          rw [sum_filter]
          refine sum_le_sum fun j _ ↦ ?_
          have e4 := e1 j
          have e5 := hB0 j.1.1
          by_cases a1 : j.2 = x
          · rw [ite_eq_left a1]
            split_ifs <;> linarith
          · by_cases a2 : j.2 = x - v j.1
            · rw [ite_eq_left a2]
              split_ifs <;> linarith
            · rw [ite_eq_right, ite_eq_right a1, ite_eq_right a2, add_zero]
              simp only [hT', mem_insert, mem_singleton, not_or]
              exact ⟨Ne.symm a1, fun a3 ↦ a2 (by rw [a3, add_sub_cancel_right])⟩
      _ = J₁ := by
          simp only [sum_add_distrib, Fintype.sum_prod_type, sum_ite_eq', mem_univ, ite_true,
            Fintype.sum_bool, hJ₁, hB, mul_sum]
          rw [← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun t _ ↦ by ring
  have hgr : ∀ j, g j ∈ 𝔄.region (T' j) := by
    rintro ⟨⟨t, b⟩, x⟩
    refine Subalgebra.smul_mem _ ?_ (ε t : ℂ)
    cases b
    exacts [hloc t x, hloc' t x]
  have hgc : ∀ j, Commute (∑ i, occupation ψ i) (g j) := fun j ↦
    (h.commute_sum_occupation_linkHop _ _ _ _).smul_right _
  have hstar : star (gather (Sum.elim T T') (Sum.elim f g)) =
      gather (Sum.elim T T') (Sum.elim f g) := by
    rw [gather_sumElim, star_add, hfs,
      star_gather (Equiv.refl _) (fun _ ↦ rfl) fun j ↦ (hsa j).symm]
  obtain ⟨Y, D', V', K₄, hE, hY⟩ := h.exists_ancilla_effective hocc hK hsum hfc hgc hstar hl hf hgr
    hT (fun _ ↦ insert_nonempty _ _) hκ' hκ hn hJ₀ hJ₁0 hfJ hgJ hlam
  refine ⟨Y, hE.mem_unitary, ?_⟩
  -- The trace.
  have hsp : setProj 𝒞 s = blockDiagonal fun t ↦ setProj 𝒞 ((E t ∩ E' t) ×ˢ (univ : Finset c)) := by
    ext i j
    rw [blockDiagonal_apply, setProj, diagonal_apply]
    simp only [setProj, diagonal_apply, hs, mem_filter, mem_univ, true_and, mem_product, mem_inter,
      and_true]
    by_cases hij : i = j
    · subst hij
      simp
    · by_cases hij' : i.2 = j.2
      · have : i.1 ≠ j.1 := fun hh ↦ hij (Prod.ext hh hij')
        simp [hij, this]
      · simp [hij, hij']
  have htr : φ (hopFourth lam (setProj 𝒞 s) K).trace =
      -((((Fintype.card W * Fintype.card c : ℕ) : ℝ) *
        ∑ t, (ε t ^ 2 / lam - 3 * ε t ^ 4 / lam ^ 3)) • (1 : A)) - ∑ t, (ε t ^ 4 / lam ^ 3) • ∑ x,
          (φ (squareTrace (e t) (e' t) (U t) (U' t) x) +
            star (φ (squareTrace (e t) (e' t) (U t) (U' t) x))) := by
    rw [hsp, hKdef, hopFourth_blockDiagonal, trace_blockDiagonal, map_sum, mul_sum, sum_smul,
      ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [trace_hopFourth_planeHop (V := fun x ↦ (U t x)ᴴ) (V' := fun x ↦ (U' t x)ᴴ) (hW t)
      (fun x ↦ mem_unitaryGroup_iff.mp (hU t x))
      (fun x ↦ mem_unitaryGroup_iff'.mp (hU t x)) (fun x ↦ mem_unitaryGroup_iff.mp (hU' t x))
      (fun x ↦ mem_unitaryGroup_iff'.mp (hU' t x)) (h1 t) (h2 t) (h3 t) (h4 t), map_sub, map_smul,
      map_smul, map_natCast, map_sum]
    have b1 : ((Fintype.card c * #(E t ∩ E' t) : ℕ) : A) =
        ((Fintype.card c * #(E t ∩ E' t) : ℕ) : ℂ) • (1 : A) := by
      rw [← nsmul_one, Nat.cast_smul_eq_nsmul]
    have b2 : (Fintype.card W : ℂ) = 4 * #(E t ∩ E' t) := by
      exact_mod_cast (four_mul_card_inter (h1 t) (h3 t) (h4 t)).symm
    have b3 : ∀ x, (squareLoop (e' t) (e t) (U' t) (fun x ↦ (U' t x)ᴴ) (U t)
        (fun x ↦ (U t x)ᴴ) x).trace = star (squareTrace (e t) (e' t) (U t) (U' t) x) := fun x ↦ by
      rw [squareTrace, ← trace_conjTranspose]
      simp only [squareLoop, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    rw [b1, smul_smul, ← Complex.coe_smul (_ * _) (1 : A), ← Complex.coe_smul (_ / _), ← neg_smul]
    congr 1
    · congr 1
      push_cast
      rw [b2]
      ring
    · congr 1
      · push_cast
        ring
      · exact sum_congr rfl fun x _ ↦ by rw [map_add, b3, map_star, squareTrace]
  have hN : (sᶜ : Finset ((W × c) × σ)) = ({i | ¬(i.1.1 ∈ E i.2 ∧ i.1.1 ∈ E' i.2)} : Finset _) := by
    ext i
    simp [hs]
  have key : ∑ i, f i + φ (hopFourth lam (setProj 𝒞 s) K).trace = _ := congrArg _ htr
  rw [← hgsum, ← hN]
  refine le_of_eq_of_le ?_ hY
  rw [show ∑ i, f i + φ.toAlgHom (hopFourth lam (setProj 𝒞 s) K).trace = _ from key]
  congr 3
  abel

end IsFermionModes

end ManyBody
