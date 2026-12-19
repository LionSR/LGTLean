/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Fermionic
import LGTLean.Models.FluxMatter.InvariantOperators

/-!
# Gauge-invariant operators of the `U(1)` theory with fermionic matter

For the `U(1)` theory with integer flux and fermionic matter on a finite lattice, the matter of
`LGT.FluxMatter` made fermionic by Jordan–Wigner strings of the site parities for an ordering of
the vertices (`LGTLean.Models.FluxMatter.Fermionic`), this file proves that **an operator with
finitely many flux transfers commutes with the Gauss law at every vertex if and only if it is a
linear combination of products of Wilson loops and fermionic strings `ψ†_x U(p) ψ_y` after
diagonal operators**, where `ψ†_x = (Π_{w < x} (-1)^{n_w}) ψ†^{loc}_x` are the global fermions.

The Jordan–Wigner strings are diagonal in the product basis, with eigenvalues `±1`: the fermionic
string is `J_x (ψ†^{loc}_x U(p) ψ^{loc}_y) J_y` with the parity strings `J` of the two ends
(`LGT.FluxMatter.fermionHopping_eq`). So a product of fermionic strings and Wilson loops sends a
product basis state to `±1` times the state to which the corresponding product of hard-core
strings sends it, and the spanning argument of the hard-core case goes through with these signs
(`LGT.FluxMatter.mem_span_closureDiagSet_of_commute_gaussOp`).

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 807–812: "the
only two possibilities of contracting gauge invariant operators are traces of products of group
elements along closed loops, or along open loops, bounded by two fermionic operators on the
edges", for staggered fermions with the Gauss law of lines 749–760 and 774–806.

**Scope restriction (abelian flux basis, `U(1)`, finitely many flux transfers):** the statement
is proved for the untruncated `U(1)` theory in the flux basis on a finite lattice, with one
fermionic mode per vertex, for operators with finitely many flux transfers. The source speaks of
general gauge groups and does not restrict the operators. Documented in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.FluxMatter.paritySign` — the eigenvalue `Π_{w ∈ S} (-1)^{n_w}` of a parity string.
* `LGT.FluxMatter.fermionLoopStringSet` — Wilson loops and fermionic strings, for any flux group.
* `LGT.FluxMatter.fermionStringDiagSet` — their products after diagonal operators.

## Main results

* `LGT.FluxMatter.jwStringOn_tensorBasis` — a parity string is diagonal in the product basis.
* `LGT.FluxMatter.fermionHopping_eq` — a fermionic string is a hard-core string between the
  parity strings of its ends.
* `LGT.FluxMatter.exists_mem_closure_apply_tensorBasis_of_signed` — for generators realizing
  every string up to a sign, a flux transfer whose divergence is the change of the occupations is
  made by a product of generators up to a sign.
* `LGT.FluxMatter.commute_gaussOp_iff_mem_span_fermion` — **the gauge-invariant operators with
  finitely many flux transfers are the linear combinations of products of Wilson loops and
  fermionic strings after diagonal operators**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

section Parity

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

variable (𝕜) in
/-- The eigenvalue `Π_{w ∈ S} (-1)^{n_w}` of the parity string over the vertices `S` on the
product basis state with occupations `occ`. -/
def paritySign (S : Finset V) (occ : V → Bool) : 𝕜 :=
  ∏ w ∈ S, if occ w then -1 else 1

omit [DecidableEq V] in
theorem paritySign_mul_self (S : Finset V) (occ : V → Bool) :
    paritySign 𝕜 S occ * paritySign 𝕜 S occ = 1 := by
  rw [paritySign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun w _ ↦ by split_ifs <;> simp

/-- **A parity string is diagonal in the product basis**, with eigenvalue `Π_{w ∈ S} (-1)^{n_w}`. -/
theorem jwStringOn_tensorBasis (S : Finset V) (occ : V → Bool) (l : E → F) :
    (system χ u hc Λ s).jwStringOn (τ (𝕜 := 𝕜)) S (tensorBasis 𝕜 occ l) =
      paritySign 𝕜 S occ • tensorBasis 𝕜 occ l := by
  induction S using Finset.induction_on with
  | empty => simp [GaugeSystem.jwStringOn_empty, paritySign]
  | insert a S ha ih =>
    rw [Finset.insert_eq, GaugeSystem.jwStringOn_union _ _ (Finset.disjoint_singleton_left.mpr ha),
      Module.End.mul_apply, ih, map_smul, GaugeSystem.jwStringOn_singleton,
      matterEmb_tensorBasis χ u hc Λ s a _ occ l (occ a) _ (parity_single _ _),
      Function.update_eq_self, smul_smul, paritySign, paritySign,
      Finset.prod_union (Finset.disjoint_singleton_left.mpr ha), Finset.prod_singleton, mul_comm]

variable [LinearOrder V] [Fintype V]

/-- **A fermionic string is a hard-core string between the parity strings of its ends**:
`ψ†_x U(p) ψ_y = J_x (ψ†^{loc}_x U(p) ψ^{loc}_y) J_y`, with `J_v` the parity string over the
vertices before `v`. -/
theorem fermionHopping_eq {x y : V} (p : Λ.Path x y) :
    (system χ u hc Λ s).fermionHopping (τ (𝕜 := 𝕜)) p =
      (system χ u hc Λ s).jwString τ x * (system χ u hc Λ s).hopping p *
        (system χ u hc Λ s).jwString τ y := by
  have h := ((system χ u hc Λ s).commute_jwString_matterEmb (τ (𝕜 := 𝕜)) (le_refl y)
    (annihilate 𝕜)).eq
  simp only [GaugeSystem.fermionHopping, GaugeSystem.jwCreation, GaugeSystem.jwAnnihilation,
    hopping_eq, dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton]
  change _ * _ * (_ * (_ * (system χ u hc Λ s).matterEmb y (annihilate 𝕜))) = _
  rw [h]
  simp only [mul_assoc]
  rfl

/-- A fermionic string on a product basis state: the hard-core string, times the parity signs of
its ends. -/
theorem fermionHopping_tensorBasis {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) (occ : V → Bool)
    (l : E → F) :
    (system χ u hc Λ s).fermionHopping (τ (𝕜 := 𝕜)) p (tensorBasis 𝕜 occ l) =
      (paritySign 𝕜 (Finset.univ.filter (· < x)) (hopCfg x y occ) *
        paritySign 𝕜 (Finset.univ.filter (· < y)) occ) •
        (system χ u hc Λ s).hopping p (tensorBasis 𝕜 occ l) := by
  rw [fermionHopping_eq, Module.End.mul_apply, Module.End.mul_apply]
  simp only [GaugeSystem.jwString]
  rw [jwStringOn_tensorBasis, map_smul, hopping_tensorBasis _ _ _ _ _ hxy, map_smul, map_smul,
    jwStringOn_tensorBasis, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- The Wilson loops of closed paths and the fermionic strings `ψ†_x U(p) ψ_y` along open paths
`p` from `x` to `y`, with the global fermions of the Jordan–Wigner strings, for any flux group:
integer flux for `U(1)`, fluxes in `ZMod N` for `ℤ_N`. -/
def fermionLoopStringSet : Set (Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  {W | ∃ (x : V) (p : Λ.Path x x), W = (system χ u hc Λ s).wilsonLoop p} ∪
    {W | ∃ (x y : V) (p : Λ.Path x y), x ≠ y ∧ W = (system χ u hc Λ s).fermionHopping τ p}

end Parity

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) {V E : Type*}
  [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

/-- **A flux transfer whose divergence is the change of the charges is made, up to a sign, by
generators realizing the Wilson loops and, up to signs, the strings.** If the generators `S`
contain, for every closed path, an operator acting on the product basis as its Wilson loop, and
for every open path `p` from `x` to `y`, an operator acting as the hard-core string along `p`
times a sign `σ(occ)` with `σ² = 1`, then for a flux `u` of divergence `a` a product of
generators sends `|occ, l⟩` to `ε(occ) |occ', l + u⟩` with `ε² = 1`, whenever the occupations
change by `occ' - occ = a`. -/
theorem exists_mem_closure_apply_tensorBasis_of_signed [Finite V]
    (S : Set (Module.End 𝕜 (StateSpace 𝕜 ℤ V E)))
    (hloop : ∀ (x : V) (p : Λ.Path x x), ∃ W ∈ S, ∀ (occ : V → Bool) (l : E → ℤ),
      W (tensorBasis 𝕜 occ l) = tensorBasis 𝕜 occ (l + p.flow))
    (hstring : ∀ (x y : V) (p : Λ.Path x y), x ≠ y → ∃ W ∈ S, ∃ σ : (V → Bool) → 𝕜,
      ∀ (occ : V → Bool) (l : E → ℤ), σ occ * σ occ = 1 ∧
        W (tensorBasis 𝕜 occ l) =
          (σ occ * hopAmp 𝕜 x y occ) • tensorBasis 𝕜 (hopCfg x y occ) (l + p.flow))
    (u : E → ℤ) (a : V → ℤ) (ha : ∀ v, Λ.divergence u v = a v) :
    ∃ W ∈ Submonoid.closure S, ∃ ε : (V → Bool) → 𝕜, ∀ (occ occ' : V → Bool) (l : E → ℤ),
      (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
      ε occ * ε occ = 1 ∧ W (tensorBasis 𝕜 occ l) = ε occ • tensorBasis 𝕜 occ' (l + u) := by
  refine Lattice.flow_induction (Λ := Λ) (P := fun u ↦ ∀ a : V → ℤ,
      (∀ v, Λ.divergence u v = a v) →
      ∃ W ∈ Submonoid.closure S, ∃ ε : (V → Bool) → 𝕜, ∀ (occ occ' : V → Bool) (l : E → ℤ),
        (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
        ε occ * ε occ = 1 ∧ W (tensorBasis 𝕜 occ l) = ε occ • tensorBasis 𝕜 occ' (l + u))
    ?_ ?_ ?_ u a ha
  · intro a ha
    refine ⟨1, Submonoid.one_mem _, 1, fun occ occ' l h ↦ ⟨mul_one 1, ?_⟩⟩
    have : occ' = occ := funext fun v ↦ by
      have hv := h v
      rw [← ha v, Lattice.divergence_zero] at hv
      revert hv
      cases occ v <;> cases occ' v <;> simp
    rw [this, add_zero, Module.End.one_apply, Pi.one_apply, one_smul]
  · intro u x p hp hF ih a ha
    obtain ⟨W, hW, ε, hWs⟩ := ih a fun v ↦ by
      rw [Lattice.divergence_sub, p.divergence_flow, ha v]
      simp
    obtain ⟨L, hLS, hL⟩ := hloop x p
    refine ⟨W * L, Submonoid.mul_mem _ hW (Submonoid.subset_closure hLS), ε,
      fun occ occ' l h ↦ ⟨(hWs occ occ' (l + p.flow) h).1, ?_⟩⟩
    rw [Module.End.mul_apply, hL, (hWs occ occ' _ h).2]
    congr 2
    abel
  · intro u x y p hp hF hx hy ih a ha
    have hxy : x ≠ y := by
      rintro rfl
      omega
    obtain ⟨W, hW, ε, hWs⟩ := ih (fun v ↦ a v - ((if x = v then 1 else 0) - if y = v then 1 else 0))
      fun v ↦ by rw [Lattice.divergence_sub, p.divergence_flow, ha v]
    obtain ⟨L, hLS, σ, hL⟩ := hstring x y p hxy
    refine ⟨W * L, Submonoid.mul_mem _ hW (Submonoid.subset_closure hLS),
      fun occ ↦ σ occ * ε (hopCfg x y occ), fun occ occ' l h ↦ ?_⟩
    have hx' := h x
    have hy' := h y
    have hax := ha x
    have hay := ha y
    have hox : occ x = false ∧ occ' x = true ∧ a x = 1 := by
      revert hx'
      cases occ x <;> cases occ' x <;> simp <;> omega
    have hoy : occ y = true ∧ occ' y = false ∧ a y = -1 := by
      revert hy'
      cases occ y <;> cases occ' y <;> simp <;> omega
    have hh : ∀ v, ((if occ' v then 1 else 0 : ℤ) - if hopCfg x y occ v then 1 else 0) =
        a v - ((if x = v then 1 else 0) - if y = v then 1 else 0) := fun v ↦ by
      have hv := h v
      by_cases hvx : v = x
      · rw [hvx]
        simp [hopCfg, hxy.symm, hox.2.1, hox.2.2]
      · by_cases hvy : v = y
        · rw [hvy]
          simp [hopCfg, Function.update_of_ne (Ne.symm hxy), hxy, hoy.2.1, hoy.2.2]
        · simp only [hopCfg, Function.update_of_ne hvx, Function.update_of_ne hvy, Ne.symm hvx,
            Ne.symm hvy, ↓reduceIte]
          omega
    obtain ⟨hε, hWo⟩ := hWs (hopCfg x y occ) occ' (l + p.flow) hh
    have hamp : hopAmp 𝕜 x y occ = 1 := by
      simp [hopAmp, hox.1, hoy.1]
    refine ⟨?_, ?_⟩
    · rw [mul_mul_mul_comm, (hL occ l).1, hε, one_mul]
    · rw [Module.End.mul_apply, (hL occ l).2, hamp, mul_one, map_smul, hWo, smul_smul]
      congr 2
      abel

/-- The products of Wilson loops and fermionic strings after diagonal operators, in the `U(1)`
theory with fermionic matter. -/
def fermionStringDiagSet [LinearOrder V] [Fintype V] : Set (Module.End 𝕜 (StateSpace 𝕜 ℤ V E)) :=
  closureDiagSet (fermionLoopStringSet (integerPairing c) 1 (integerPairing_one c) Λ s)

variable [LinearOrder V] [Fintype V]

/-- A parity string commutes with every Gauss law: both are diagonal in the product basis. -/
theorem commute_jwString_gaussOp (x v : V) :
    Commute ((system (integerPairing c) 1 (integerPairing_one c) Λ s).jwString (τ (𝕜 := 𝕜)) x)
      (gaussOp c Λ s v) :=
  commute_gaussOp_of_apply_tensorBasis c Λ s id
    (fun q ↦ paritySign 𝕜 (Finset.univ.filter (· < x)) q.1)
    (fun q ↦ jwStringOn_tensorBasis _ _ _ Λ s _ q.1 q.2) v fun _ _ ↦ rfl

/-- The generators commute with every Gauss law. -/
theorem commute_gaussOp_of_mem_closure_fermion {W : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)}
    (hW : W ∈ Submonoid.closure
      (fermionLoopStringSet (integerPairing c) 1 (integerPairing_one c) Λ s)) (v : V) :
    Commute W (gaussOp c Λ s v) := by
  induction hW using Submonoid.closure_induction with
  | mem W hW =>
    rcases hW with ⟨x, p, rfl⟩ | ⟨x, y, p, hxy, rfl⟩
    · exact commute_gaussOp_of_mem_closure c Λ s
        (Submonoid.subset_closure (Or.inl ⟨x, p, rfl⟩)) v
    · rw [fermionHopping_eq]
      exact ((commute_jwString_gaussOp c Λ s x v).mul_left (commute_gaussOp_of_mem_closure c Λ s
        (Submonoid.subset_closure (Or.inr ⟨x, y, p, hxy, rfl⟩)) v)).mul_left
        (commute_jwString_gaussOp c Λ s y v)
  | one => exact Commute.one_left _
  | mul W W' _ _ h h' => exact h.mul_left h'

/-- **Linear combinations of products of Wilson loops and fermionic strings after diagonal
operators commute with every Gauss law.** -/
theorem commute_gaussOp_of_mem_span_fermion {T : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)}
    (hT : T ∈ Submodule.span 𝕜 (fermionStringDiagSet c Λ s)) (v : V) :
    Commute T (gaussOp c Λ s v) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨W, hW, D, hD, rfl⟩ := hT
    refine (commute_gaussOp_of_mem_closure_fermion c Λ s hW v).mul_left ?_
    choose a ha using hD
    exact commute_gaussOp_of_apply_tensorBasis c Λ s id (fun q ↦ a q.1 q.2)
      (fun q ↦ ha q.1 q.2) v fun _ _ ↦ rfl
  | zero => exact Commute.zero_left _
  | add T T' _ _ h h' => exact h.add_left h'
  | smul a T _ h => exact h.smul_left a

/-- **Gauge-invariant operators of the `U(1)` theory with fermionic matter are spanned by Wilson
loops and fermionic strings after diagonal operators.** On a finite lattice, an operator with
finitely many flux transfers that commutes with the Gauss law at every vertex is a linear
combination of products of Wilson loops of closed paths and fermionic strings `ψ†_x U(p) ψ_y`
along open paths, after operators diagonal in the product basis. Source: arXiv:1503.02312v2,
lines 807–812. -/
theorem mem_span_of_commute_gaussOp_fermion [IsDomain 𝕜] [CharZero 𝕜]
    (T : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)) (U : Finset (E → ℤ))
    (hU : ∀ p q : (V → Bool) × (E → ℤ),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 → q.2 - p.2 ∈ U)
    (hT : ∀ v, Commute T (gaussOp c Λ s v)) :
    T ∈ Submodule.span 𝕜 (fermionStringDiagSet c Λ s) := by
  refine mem_span_closureDiagSet_of_commute_gaussOp c Λ s _ (fun u a ha ↦ ?_) T U hU hT
  refine exists_mem_closure_apply_tensorBasis_of_signed Λ _ (fun x p ↦ ?_)
    (fun x y p hxy ↦ ?_) u a ha
  · refine ⟨_, Or.inl ⟨x, p, rfl⟩, fun occ l ↦ ?_⟩
    rw [wilsonLoop_tensorBasis]
    congr 1
    funext e
    simp
  · refine ⟨_, Or.inr ⟨x, y, p, hxy, rfl⟩,
      fun occ ↦ paritySign 𝕜 (Finset.univ.filter (· < x)) (hopCfg x y occ) *
        paritySign 𝕜 (Finset.univ.filter (· < y)) occ, fun occ l ↦ ⟨?_, ?_⟩⟩
    · rw [mul_mul_mul_comm, paritySign_mul_self, paritySign_mul_self, one_mul]
    · rw [fermionHopping_tensorBasis _ _ _ _ _ hxy, hopping_tensorBasis _ _ _ _ _ hxy, smul_smul]
      congr 2
      funext e
      simp

/-- **An operator with finitely many flux transfers commutes with every Gauss law of the `U(1)`
theory with fermionic matter if and only if it is a linear combination of products of Wilson
loops and fermionic strings `ψ†_x U(p) ψ_y` after diagonal operators.** -/
theorem commute_gaussOp_iff_mem_span_fermion [IsDomain 𝕜] [CharZero 𝕜]
    (T : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)) (U : Finset (E → ℤ))
    (hU : ∀ p q : (V → Bool) × (E → ℤ),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 → q.2 - p.2 ∈ U) :
    (∀ v, Commute T (gaussOp c Λ s v)) ↔ T ∈ Submodule.span 𝕜 (fermionStringDiagSet c Λ s) :=
  ⟨mem_span_of_commute_gaussOp_fermion c Λ s T U hU,
    fun h v ↦ commute_gaussOp_of_mem_span_fermion c Λ s h v⟩

end FluxMatter

end LGT
