/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauging
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The low spectrum of a gauged Hamiltonian

Let `H_m = Σ_i h_i` be a matter Hamiltonian with nonnegative local terms, symmetric under a finite
group `G`. Gauging gives `H_full = H_m^𝒢 + Δ_B Σ_p (1 - B_p) + Δ_P Σ_v (1 - P_v)` on matter and
links, with the projections `B_p` onto the link labels without flux through the plaquette `p` and
`P_v` of the Gauss law at `v`. The gauged Hamiltonian `H_m^𝒢` is diagonal in the link labels `φ`;
where these are flat it is the matter Hamiltonian `H_m^φ` *twisted* by the connection `φ`, with
every term `h_i` conjugated by the gauge transformation that trivializes `φ` on its region.

* Below `Δ_B` and `Δ_P` the eigenvalues of `H_full` are those of the `H_m^φ`, for the flat
  connections `φ`, on the matter states invariant under the gauge transformations that fix `φ`
  (`LGT.GaugedGap.hasEigenvalue_full_iff`).
* So the gap of `H_full` is at least `min(Δ, Δ_B, Δ_P)` if no `H_m^φ` has an eigenvalue strictly
  between `0` and `Δ` on these states (`LGT.GaugedGap.gap_full`).
* If all flat connections are gauge transforms of the trivial one, as on a simply connected surface,
  the gap `Δ_m` of `H_m` can be taken for `Δ` (`LGT.GaugedGap.gap_full_of_simplyConnected`).

The source states the bound with `Δ_m` on every oriented surface. This is false on the torus:
`LGTLean/Examples/GaugedGapTorus.lean`. It also uses `H_m^𝒢 ≥ 0` for `H_m ≥ 0`; here nonnegativity
is assumed of every term. See `docs/paper-gaps/wbmshv14_gauged_gap.tex`.

The plaquettes are any finite family of closed paths in a finite lattice; no surface is needed. A
region is a set of vertices connected by some of its links, on which the flatness is not assumed:
where the labels have flux inside the region of a term, the gauged term vanishes, as in the source.

## Conventions

As everywhere in the library, `φ_e ↦ k(src e) φ_e k(dst e)⁻¹` under a gauge transformation, the
form of the source with every link reversed. The gauged term is normalized by `|G|⁻¹` in place of
the unspecified normalization of the source, so that it is the twisted term where the labels are
flat; the measure and basis of the source would give a factor depending on the region.

**Scope restriction (finite gauge group):** the source allows compact groups in the definitions.
Recorded in `docs/paper-gaps/wbmshv14_gauged_gap.tex`.

Source: arXiv:1412.5604v3, lines 377–385 (`H_full`), 387–431 (simply connected surfaces),
1441–1446 (the twisted terms), 1505–1550 (the gauged Hamiltonian does not depend on the twist),
1553–1585 (oriented surfaces).

## Main definitions

* `LGT.GaugedGap.LocalTerm` — a nonnegative symmetric local term.
* `LGT.GaugedGap.LocalTerm.gauged` — the gauged term `𝒢[h]` at given link labels.
* `LGT.GaugedGap.twisted` — the twisted Hamiltonian `H_m^φ`.
* `LGT.GaugedGap.fullHamiltonian` — `H_full`.
-/

open scoped InnerProductSpace

namespace LGT

namespace GaugedGap

/-! ### Penalty terms -/

/-- Let `A ≥ 0` and let `Q_i` be orthogonal projections, all commuting. For an eigenvector `Ψ` of
`A + Σ_i c_i (1 - Q_i)` with `c_i ≥ 0`, every `i` with `c_i` above the eigenvalue has
`Q_i Ψ = Ψ`. -/
theorem fixed_of_eigenvalue_lt {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] {A : Module.End ℂ H} {Q : ι → Module.End ℂ H} {c : ι → ℝ}
    (hA : ∀ x, 0 ≤ (⟪x, A x⟫_ℂ).re) (hQs : ∀ i x y, ⟪Q i x, y⟫_ℂ = ⟪x, Q i y⟫_ℂ)
    (hQQ : ∀ i x, Q i (Q i x) = Q i x) (hQ : ∀ i j x, Q i (Q j x) = Q j (Q i x))
    (hQA : ∀ i x, Q i (A x) = A (Q i x)) (hc : ∀ i, 0 ≤ c i) {Ψ : H} {μ : ℝ}
    (h : A Ψ + ∑ i, (c i : ℂ) • (Ψ - Q i Ψ) = (μ : ℂ) • Ψ) (i : ι) (hi : μ < c i) :
    Q i Ψ = Ψ := by
  classical
  set x := Ψ - Q i Ψ with hx
  have hQx : Q i x = 0 := by rw [hx, map_sub, hQQ, sub_self]
  have h1 : A x + ∑ j, (c j : ℂ) • (x - Q j x) = (μ : ℂ) • x := by
    have h2 := congrArg (Q i) h
    simp only [map_add, map_sum, map_smul, map_sub, hQA, hQ i] at h2
    rw [hx, smul_sub, ← h, ← h2, map_sub]
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
    abel
  have hn : ∀ j, (⟪x, x - Q j x⟫_ℂ).re = ‖x - Q j x‖ ^ 2 := by
    intro j
    have h3 : ⟪Q j x, x - Q j x⟫_ℂ = 0 := by rw [hQs, map_sub, hQQ, sub_self, inner_zero_right]
    have h4 : ⟪x - Q j x, x - Q j x⟫_ℂ = ⟪x, x - Q j x⟫_ℂ := by
      rw [inner_sub_left, h3, sub_zero]
    rw [← h4, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h5 := congrArg (fun y ↦ (⟪x, y⟫_ℂ).re) h1
  simp only [inner_add_right, inner_sum, inner_smul_right, Complex.add_re, Complex.re_sum,
    Complex.re_ofReal_mul, hn] at h5
  have h6 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h6] at h5
  have h7 : c i * ‖x - Q i x‖ ^ 2 ≤ ∑ j, c j * ‖x - Q j x‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ c j * ‖x - Q j x‖ ^ 2)
      (fun j _ ↦ mul_nonneg (hc j) (sq_nonneg _)) (Finset.mem_univ i)
  rw [hQx, sub_zero] at h7
  have h8 : (c i - μ) * ‖x‖ ^ 2 ≤ 0 := by linarith [hA x]
  have h9 : ‖x‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h8 (sub_pos.mpr hi))
    (sq_nonneg _)
  have h10 : x = 0 := by simpa using h9
  exact (sub_eq_zero.mp h10).symm

/-! ### Local terms and their gauging -/

variable {V E G M : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Group G] [Fintype G] [DecidableEq G] [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- A nonnegative local term of a symmetric matter Hamiltonian: an operator `op` on the matter
that acts in the vertices `S`, with links `L` between vertices of `S` that connect `S`. The
gauge group acts on the matter by `U`. -/
structure LocalTerm (Λ : Lattice V E) (U : (V → G) →* (M ≃ₗᵢ[ℂ] M)) where
  /-- The vertices. -/
  S : Finset V
  /-- The links. -/
  L : Finset E
  /-- The links join vertices of `S`. -/
  ends : ∀ e ∈ L, Λ.src e ∈ S ∧ Λ.dst e ∈ S
  /-- The links connect `S`. -/
  conn : ∀ s : Set V, (∀ e ∈ L, Λ.src e ∈ s ↔ Λ.dst e ∈ s) → ∀ x ∈ S, ∀ y ∈ S, x ∈ s → y ∈ s
  /-- There is a vertex. -/
  nonempty : S.Nonempty
  /-- The operator. -/
  op : Module.End ℂ M
  /-- It is symmetric. -/
  symm : ∀ m m', ⟪op m, m'⟫_ℂ = ⟪m, op m'⟫_ℂ
  /-- It is nonnegative. -/
  nonneg : ∀ m, 0 ≤ (⟪m, op m⟫_ℂ).re
  /-- It commutes with the gauge transformations outside `S`. -/
  supp : ∀ k : V → G, (∀ v ∈ S, k v = 1) → ∀ m, U k (op m) = op (U k m)
  /-- It commutes with the global symmetry. -/
  inv : ∀ (g : G) (m : M), U (fun _ ↦ g) (op m) = op (U (fun _ ↦ g) m)

variable {Λ : Lattice V E} {U : (V → G) →* (M ≃ₗᵢ[ℂ] M)}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem U_mul (k k' : V → G) (m : M) : U (k * k') m = U k (U k' m) := by
  rw [map_mul]; rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem U_inv_apply (k : V → G) (m : M) : U k⁻¹ (U k m) = m := by
  rw [← U_mul, inv_mul_cancel, map_one]; rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem U_apply_inv (k : V → G) (m : M) : U k (U k⁻¹ m) = m := by
  rw [← U_mul, mul_inv_cancel, map_one]; rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem inner_U_left (k : V → G) (m m' : M) : ⟪U k m, m'⟫_ℂ = ⟪m, U k⁻¹ m'⟫_ℂ := by
  rw [← (U k).inner_map_map m (U k⁻¹ m'), U_apply_inv]

namespace LocalTerm

variable (t : LocalTerm Λ U)

/-- The conjugate `U(k) O U(k)⁻¹` of the term. -/
def conj (k : V → G) : Module.End ℂ M :=
  (U k).toLinearEquiv.toLinearMap ∘ₗ t.op ∘ₗ (U k⁻¹).toLinearEquiv.toLinearMap

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [DecidableEq V] in
theorem conj_apply (k : V → G) (m : M) : t.conj k m = U k (t.op (U k⁻¹ m)) := rfl

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [DecidableEq V] in
/-- The conjugate depends on the labels in `S` up to a common right factor. -/
theorem conj_congr {k k' : V → G} {c : G} (h : ∀ v ∈ t.S, k' v = k v * c) :
    t.conj k' = t.conj k := by
  refine LinearMap.ext fun m ↦ ?_
  set r : V → G := fun v ↦ c⁻¹ * (k v)⁻¹ * k' v
  have hr : ∀ v ∈ t.S, r v = 1 := fun v hv ↦ by simp [r, h v hv, mul_assoc]
  have hk : k' = k * (fun _ ↦ c) * r := by
    funext v
    simp [r, mul_assoc]
  have hr' := t.supp r hr
  rw [conj_apply, conj_apply, hk, U_mul, hr', U_mul, t.inv, ← U_mul, ← U_mul]
  congr 3
  group

/-- A labelling of `S`, extended by `1`. -/
def ext (g : {v // v ∈ t.S} → G) (v : V) : G := if h : v ∈ t.S then g ⟨v, h⟩ else 1

/-- **The gauged term** `𝒢_S[O]` at the link labels `φ`:
`|G|⁻¹ Σ_{g : S → G} [φ_e = g(src e) g(dst e)⁻¹ ∀ e ∈ L] U(g) O U(g)⁻¹`. -/
noncomputable def gauged (φ : E → G) : Module.End ℂ M :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : {v // v ∈ t.S} → G,
    if ∀ e ∈ t.L, φ e = t.ext g (Λ.src e) * (t.ext g (Λ.dst e))⁻¹ then t.conj (t.ext g) else 0

omit [Fintype V] in
/-- **The gauged term is the twisted term**: at link labels that are `k(src e) k(dst e)⁻¹` on the
links of the term it is `U(k) O U(k)⁻¹`. -/
theorem gauged_eq {φ : E → G} {k : V → G}
    (hk : ∀ e ∈ t.L, φ e = k (Λ.src e) * (k (Λ.dst e))⁻¹) : t.gauged φ = t.conj k := by
  have hiff : ∀ g : {v // v ∈ t.S} → G,
      (∀ e ∈ t.L, φ e = t.ext g (Λ.src e) * (t.ext g (Λ.dst e))⁻¹) ↔
        ∃ c : G, (fun v ↦ k v.val * c) = g := by
    intro g
    constructor
    · intro h
      obtain ⟨x, hx⟩ := t.nonempty
      refine ⟨(k x)⁻¹ * t.ext g x, funext fun v ↦ ?_⟩
      have := t.conn {v | (k v)⁻¹ * t.ext g v = (k x)⁻¹ * t.ext g x} (fun e he ↦ by
        have h1 := (hk e he).symm.trans (h e he)
        have h2 : (k (Λ.src e))⁻¹ * t.ext g (Λ.src e) = (k (Λ.dst e))⁻¹ * t.ext g (Λ.dst e) := by
          rw [mul_inv_eq_iff_eq_mul] at h1
          rw [h1]
          group
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h2]) x hx v.val v.property rfl
      have h' : (k v.val)⁻¹ * t.ext g v.val = (k x)⁻¹ * t.ext g x := this
      rw [← h']
      simp [ext, v.property]
    · rintro ⟨c, rfl⟩ e he
      obtain ⟨hs, hd⟩ := t.ends e he
      rw [hk e he]
      simp [ext, hs, hd]
  have hinj : Function.Injective fun (c : G) (v : {v // v ∈ t.S}) ↦ k v.val * c := by
    intro c c' h
    obtain ⟨x, hx⟩ := t.nonempty
    exact mul_left_cancel (congrFun h ⟨x, hx⟩)
  rw [gauged]
  simp only [hiff]
  rw [← Finset.sum_filter]
  have hs : (Finset.univ.filter fun g : {v // v ∈ t.S} → G ↦
      ∃ c : G, (fun v ↦ k v.val * c) = g) =
      Finset.univ.image fun (c : G) (v : {v // v ∈ t.S}) ↦ k v.val * c := by
    ext g; simp
  rw [hs, Finset.sum_image hinj.injOn, Finset.sum_congr rfl fun c _ ↦
    t.conj_congr (k := k) (c := c) fun v hv ↦ by simp [ext, hv], Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

omit [Fintype V] in
/-- Where the link labels have flux inside the term, the gauged term vanishes. -/
theorem gauged_eq_zero {φ : E → G}
    (h : ¬ ∃ k : V → G, ∀ e ∈ t.L, φ e = k (Λ.src e) * (k (Λ.dst e))⁻¹) : t.gauged φ = 0 := by
  rw [gauged, Finset.sum_eq_zero, smul_zero]
  exact fun g _ ↦ ite_eq_right fun hg ↦ h ⟨_, hg⟩

omit [Fintype V] in
/-- The gauged term is gauge covariant. -/
theorem gauged_gaugeAct (k : V → G) (φ : E → G) (m : M) :
    t.gauged (GroupElement.gaugeAct (Λ := Λ) k φ) (U k m) = U k (t.gauged φ m) := by
  by_cases h : ∃ k : V → G, ∀ e ∈ t.L, φ e = k (Λ.src e) * (k (Λ.dst e))⁻¹
  · obtain ⟨k₀, h₀⟩ := h
    rw [t.gauged_eq h₀, t.gauged_eq (k := k * k₀) fun e he ↦ by
      simp [GroupElement.gaugeAct, h₀ e he, mul_assoc], conj_apply, conj_apply, U_mul, mul_inv_rev,
      U_mul, U_inv_apply]
  · rw [t.gauged_eq_zero h, t.gauged_eq_zero]
    · simp
    · rintro ⟨k₀, h₀⟩
      refine h ⟨k⁻¹ * k₀, fun e he ↦ ?_⟩
      have := h₀ e he
      simp only [GroupElement.gaugeAct] at this
      simp only [Pi.mul_apply, Pi.inv_apply, mul_inv_rev, inv_inv]
      calc φ e = (k (Λ.src e))⁻¹ * (k (Λ.src e) * φ e * (k (Λ.dst e))⁻¹) * k (Λ.dst e) := by group
        _ = _ := by rw [this]; group

omit [Fintype V] in
theorem gauged_nonneg (φ : E → G) (m : M) : 0 ≤ (⟪m, t.gauged φ m⟫_ℂ).re := by
  by_cases h : ∃ k : V → G, ∀ e ∈ t.L, φ e = k (Λ.src e) * (k (Λ.dst e))⁻¹
  · obtain ⟨k₀, h₀⟩ := h
    rw [t.gauged_eq h₀, conj_apply, ← inv_inv k₀, ← inner_U_left, inv_inv]
    exact t.nonneg _
  · rw [t.gauged_eq_zero h]
    simp

end LocalTerm

/-! ### The gauged Hamiltonian -/

section Full

variable {I Pl : Type*} [Fintype I] [Fintype Pl] (t : I → LocalTerm Λ U)
  (base : Pl → V) (bd : (p : Pl) → Λ.Path (base p) (base p)) (ΔB ΔP : ℝ)

variable (E G M) in
/-- The states of matter and links, as functions of the link labels. -/
abbrev States := PiLp 2 fun _ : E → G ↦ M

/-- **The matter Hamiltonian twisted by the connection `φ`**, `Σ_i 𝒢[h_i](φ)`. -/
noncomputable def twisted (φ : E → G) : Module.End ℂ M := ∑ i, (t i).gauged φ

/-- The gauged matter Hamiltonian `H_m^𝒢`, diagonal in the link labels. -/
noncomputable def gaugedMatter : Module.End ℂ (States E G M) where
  toFun Ψ := WithLp.toLp 2 fun φ ↦ twisted t φ (Ψ φ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The projection `B_p` onto the link labels without flux through the plaquette `p`. -/
noncomputable def fluxProj (p : Pl) : Module.End ℂ (States E G M) where
  toFun Ψ := WithLp.toLp 2 fun φ ↦ if (bd p).holonomy φ = 1 then Ψ φ else 0
  map_add' _ _ := by ext φ; by_cases h : (bd p).holonomy φ = 1 <;> simp [h]
  map_smul' _ _ := by ext φ; by_cases h : (bd p).holonomy φ = 1 <;> simp [h]

variable (U Λ) in
/-- The gauge transformation `k` of matter and links. -/
noncomputable def gaugeOp (k : V → G) : Module.End ℂ (States E G M) where
  toFun Ψ := WithLp.toLp 2 fun φ ↦ U k (Ψ (GroupElement.gaugeAct (Λ := Λ) k⁻¹ φ))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (U Λ) in
/-- The projection `P_v = |G|⁻¹ Σ_g U_v(g) ⊗ a_v^g` of the Gauss law at `v`. -/
noncomputable def gaussProj (v : V) : Module.End ℂ (States E G M) :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, gaugeOp Λ U (Pi.mulSingle v g)

/-- **The full gauged Hamiltonian** `H_m^𝒢 + Δ_B Σ_p (1 - B_p) + Δ_P Σ_v (1 - P_v)`. -/
noncomputable def fullHamiltonian : Module.End ℂ (States E G M) :=
  gaugedMatter t + (ΔB : ℂ) • ∑ p, (1 - fluxProj base bd p) +
    (ΔP : ℂ) • ∑ v, (1 - gaussProj Λ U v)

omit [Fintype V] in
@[simp] theorem gaugedMatter_apply (Ψ : States E G M) (φ : E → G) :
    gaugedMatter t Ψ φ = twisted t φ (Ψ φ) := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [Fintype Pl] in
@[simp] theorem fluxProj_apply (p : Pl) (Ψ : States E G M) (φ : E → G) :
    fluxProj base bd p Ψ φ = if (bd p).holonomy φ = 1 then Ψ φ else 0 := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
@[simp] theorem gaugeOp_apply (k : V → G) (Ψ : States E G M) (φ : E → G) :
    gaugeOp Λ U k Ψ φ = U k (Ψ (GroupElement.gaugeAct (Λ := Λ) k⁻¹ φ)) := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem gaugeOp_mul (k k' : V → G) (Ψ : States E G M) :
    gaugeOp Λ U (k * k') Ψ = gaugeOp Λ U k (gaugeOp Λ U k' Ψ) := by
  ext φ
  simp only [gaugeOp_apply, U_mul, mul_inv_rev, GroupElement.gaugeAct_gaugeAct]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem gaugeAct_one (φ : E → G) : GroupElement.gaugeAct (Λ := Λ) (1 : V → G) φ = φ := by
  funext e; simp [GroupElement.gaugeAct]

omit [Fintype V] in
theorem twisted_gaugeAct (k : V → G) (φ : E → G) (m : M) :
    twisted t (GroupElement.gaugeAct (Λ := Λ) k φ) (U k m) = U k (twisted t φ m) := by
  simp only [twisted, LinearMap.sum_apply, LocalTerm.gauged_gaugeAct, map_sum]

omit [Fintype V] in
theorem gaugeOp_gaugedMatter (k : V → G) (Ψ : States E G M) :
    gaugeOp Λ U k (gaugedMatter t Ψ) = gaugedMatter t (gaugeOp Λ U k Ψ) := by
  ext φ
  simp only [gaugeOp_apply, gaugedMatter_apply]
  rw [← twisted_gaugeAct, GroupElement.gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype Pl] in
theorem holonomy_gaugeAct_eq_one_iff (p : Pl) (k : V → G) (φ : E → G) :
    (bd p).holonomy (GroupElement.gaugeAct (Λ := Λ) k φ) = 1 ↔ (bd p).holonomy φ = 1 := by
  rw [GroupElement.holonomy_gaugeAct, mul_inv_eq_one, mul_eq_left]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [Fintype Pl] in
theorem gaugeOp_fluxProj (k : V → G) (p : Pl) (Ψ : States E G M) :
    gaugeOp Λ U k (fluxProj base bd p Ψ) = fluxProj base bd p (gaugeOp Λ U k Ψ) := by
  ext φ
  simp only [gaugeOp_apply, fluxProj_apply, holonomy_gaugeAct_eq_one_iff]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] [DecidableEq G] in
theorem inner_gaugeOp_left (k : V → G) (Ψ Φ : States E G M) :
    ⟪gaugeOp Λ U k Ψ, Φ⟫_ℂ = ⟪Ψ, gaugeOp Λ U k⁻¹ Φ⟫_ℂ := by
  simp only [PiLp.inner_apply, gaugeOp_apply, inner_U_left, inv_inv]
  refine Fintype.sum_equiv ⟨GroupElement.gaugeAct (Λ := Λ) k⁻¹, GroupElement.gaugeAct (Λ := Λ) k,
    fun φ ↦ ?_, fun φ ↦ ?_⟩ _ _ fun φ ↦ ?_
  · rw [GroupElement.gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]
  · rw [GroupElement.gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  · simp only [Equiv.coe_fn_mk]
    rw [GroupElement.gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq G] in
theorem gaussProj_apply (v : V) (Ψ : States E G M) :
    gaussProj Λ U v Ψ = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, gaugeOp Λ U (Pi.mulSingle v g) Ψ := by
  simp [gaussProj, LinearMap.sum_apply]

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq G] in
theorem gaugeOp_gaussProj (v : V) (g : G) (Ψ : States E G M) :
    gaugeOp Λ U (Pi.mulSingle v g) (gaussProj Λ U v Ψ) = gaussProj Λ U v Ψ := by
  simp only [gaussProj_apply, map_smul, map_sum, ← gaugeOp_mul, ← Pi.mulSingle_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq G] in
theorem gaussProj_of_fixed {v : V} {Ψ : States E G M}
    (h : ∀ g, gaugeOp Λ U (Pi.mulSingle v g) Ψ = Ψ) : gaussProj Λ U v Ψ = Ψ := by
  rw [gaussProj_apply, Finset.sum_congr rfl fun g _ ↦ h g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

omit [Fintype E] [DecidableEq E] [DecidableEq G] in
/-- A state fixed by all `P_v` is gauge invariant. -/
theorem gaugeOp_of_gaussProj {Ψ : States E G M} (h : ∀ v, gaussProj Λ U v Ψ = Ψ) (k : V → G) :
    gaugeOp Λ U k Ψ = Ψ := by
  let s : Subgroup (V → G) :=
    { carrier := {k | gaugeOp Λ U k Ψ = Ψ}
      one_mem' := by
        ext φ
        simp only [gaugeOp_apply, inv_one, gaugeAct_one, map_one]
        rfl
      mul_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq] at *
        rw [gaugeOp_mul, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        rw [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← gaugeOp_mul, inv_mul_cancel]
        ext φ
        simp only [gaugeOp_apply, inv_one, gaugeAct_one, map_one]
        rfl }
  have hs : ∀ v g, Pi.mulSingle v g ∈ s := fun v g ↦ by
    change gaugeOp Λ U (Pi.mulSingle v g) Ψ = Ψ
    conv_lhs => rw [← h v]
    rw [gaugeOp_gaussProj, h v]
  have : k ∈ s := by
    rw [← Finset.noncommProd_mulSingle k]
    exact Subgroup.noncommProd_mem _ _ fun v _ ↦ hs v (k v)
  exact this

/-- The projections `B_p` and `P_v` together. -/
noncomputable def penalty : Pl ⊕ V → Module.End ℂ (States E G M) :=
  Sum.elim (fluxProj base bd) (gaussProj Λ U)

theorem fullHamiltonian_apply (Ψ : States E G M) :
    fullHamiltonian t base bd ΔB ΔP Ψ = gaugedMatter t Ψ +
      ∑ i, ((Sum.elim (fun _ ↦ ΔB) (fun _ ↦ ΔP) i : ℝ) : ℂ) •
        (Ψ - penalty (U := U) base bd i Ψ) := by
  simp only [fullHamiltonian, penalty, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Finset.smul_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, one_apply_eq_self, add_assoc]

/-- **Low states of the full Hamiltonian**: an eigenvector below `Δ_B` and `Δ_P` has no flux, is
gauge invariant, and is an eigenvector of the gauged matter Hamiltonian. -/
theorem low_eigenvector (hB : 0 ≤ ΔB) (hP : 0 ≤ ΔP) {Ψ : States E G M} {μ : ℝ}
    (h : fullHamiltonian t base bd ΔB ΔP Ψ = (μ : ℂ) • Ψ) (hμB : μ < ΔB) (hμP : μ < ΔP) :
    (∀ p, fluxProj base bd p Ψ = Ψ) ∧ (∀ k, gaugeOp Λ U k Ψ = Ψ) ∧
      gaugedMatter t Ψ = (μ : ℂ) • Ψ := by
  classical
  have hfix : ∀ i, penalty (U := U) base bd i Ψ = Ψ := by
    refine fun i ↦ fixed_of_eigenvalue_lt (A := gaugedMatter t) (Q := penalty base bd)
      (c := Sum.elim (fun _ ↦ ΔB) (fun _ ↦ ΔP)) ?_ ?_ ?_ ?_ ?_ ?_
      ((fullHamiltonian_apply t base bd ΔB ΔP Ψ).symm.trans h) i ?_
    · intro x
      simp only [PiLp.inner_apply, gaugedMatter_apply, Complex.re_sum, twisted,
        LinearMap.sum_apply, inner_sum]
      exact Finset.sum_nonneg fun φ _ ↦ Finset.sum_nonneg fun i _ ↦ (t i).gauged_nonneg φ _
    · rintro (p | v) x y
      · simp only [penalty, Sum.elim_inl, PiLp.inner_apply, fluxProj_apply]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        split_ifs <;> simp
      · simp only [penalty, Sum.elim_inr, gaussProj_apply, inner_smul_left, inner_smul_right,
          sum_inner, inner_sum, inner_gaugeOp_left, ← Pi.mulSingle_inv]
        congr 1
        · simp
        · exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl
    · rintro (p | v) x
      · ext φ
        simp only [penalty, Sum.elim_inl, fluxProj_apply]
        split_ifs <;> rfl
      · exact gaussProj_of_fixed fun g ↦ gaugeOp_gaussProj v g x
    · rintro (p | v) (q | w) x
      · ext φ
        simp only [penalty, Sum.elim_inl, fluxProj_apply]
        split_ifs <;> rfl
      · simp only [penalty, Sum.elim_inl, Sum.elim_inr, gaussProj_apply, map_smul, map_sum,
          gaugeOp_fluxProj]
      · simp only [penalty, Sum.elim_inl, Sum.elim_inr, gaussProj_apply, map_smul, map_sum,
          gaugeOp_fluxProj]
      · by_cases hvw : v = w
        · rw [hvw]
        · simp only [penalty, Sum.elim_inr, gaussProj_apply, map_smul, map_sum, ← gaugeOp_mul]
          simp only [← Finset.smul_sum]
          rw [Finset.sum_comm]
          refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun g _ ↦
            Finset.sum_congr rfl fun g' _ ↦ ?_))
          rw [(Pi.mulSingle_commute (f := fun _ : V ↦ G) hvw g g').eq]
    · rintro (p | v) x
      · ext φ
        simp only [penalty, Sum.elim_inl, fluxProj_apply, gaugedMatter_apply]
        split_ifs <;> simp
      · simp only [penalty, Sum.elim_inr, gaussProj_apply, map_smul, map_sum,
          gaugeOp_gaugedMatter]
    · rintro (p | v)
      exacts [hB, hP]
    · rcases i with p | v
      exacts [hμB, hμP]
  refine ⟨fun p ↦ hfix (.inl p), gaugeOp_of_gaussProj fun v ↦ hfix (.inr v), ?_⟩
  rw [fullHamiltonian_apply] at h
  simpa [hfix] using h

variable (M) in
/-- The connections without flux through any plaquette. -/
def IsFlat (φ : E → G) : Prop := ∀ p, (bd p).holonomy φ = 1

/-- **The spectrum of the gauged Hamiltonian below the penalties**: a number `μ < Δ_B, Δ_P` is an
eigenvalue of the full Hamiltonian if and only if it is an eigenvalue of the matter Hamiltonian
twisted by some flat connection `φ`, with an eigenvector invariant under the gauge transformations
that fix `φ`. -/
theorem hasEigenvalue_full_iff (hB : 0 ≤ ΔB) (hP : 0 ≤ ΔP) {μ : ℝ} (hμB : μ < ΔB)
    (hμP : μ < ΔP) :
    (∃ Ψ : States E G M, Ψ ≠ 0 ∧ fullHamiltonian t base bd ΔB ΔP Ψ = (μ : ℂ) • Ψ) ↔
      ∃ φ : E → G, IsFlat base bd φ ∧ ∃ m : M, m ≠ 0 ∧ twisted t φ m = (μ : ℂ) • m ∧
        ∀ k : V → G, GroupElement.gaugeAct (Λ := Λ) k φ = φ → U k m = m := by
  constructor
  · rintro ⟨Ψ, hΨ, h⟩
    obtain ⟨h1, h2, h3⟩ := low_eigenvector t base bd ΔB ΔP hB hP h hμB hμP
    obtain ⟨φ, hφ⟩ : ∃ φ, Ψ φ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hΨ (PiLp.ext hcon)
    refine ⟨φ, fun p ↦ ?_, Ψ φ, hφ, ?_, fun k hk ↦ ?_⟩
    · by_contra hcon
      have := congrArg (fun Φ : States E G M ↦ Φ φ) (h1 p)
      simp only [fluxProj_apply, hcon, ite_false] at this
      exact hφ this.symm
    · exact congrArg (fun Φ : States E G M ↦ Φ φ) h3
    · have := congrArg (fun Φ : States E G M ↦ Φ φ) (h2 k)
      have hk' : GroupElement.gaugeAct (Λ := Λ) k⁻¹ φ = φ := by
        conv_lhs => rw [← hk]
        rw [GroupElement.gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
      simpa only [gaugeOp_apply, hk'] using this
  · rintro ⟨φ, hφ, m, hm, h, hinv⟩
    -- The gauged state `P(m ⊗ φ)`.
    let Ψ : States E G M := WithLp.toLp 2 fun ψ ↦
      ∑ k : V → G, if GroupElement.gaugeAct (Λ := Λ) k φ = ψ then U k m else 0
    have hΨ : ∀ ψ, Ψ ψ =
      ∑ k : V → G, if GroupElement.gaugeAct (Λ := Λ) k φ = ψ then U k m else 0 := fun _ ↦ rfl
    have h1 : ∀ p, fluxProj base bd p Ψ = Ψ := by
      intro p
      ext ψ
      rw [fluxProj_apply]
      split_ifs with hp
      · rfl
      · rw [hΨ, Finset.sum_eq_zero]
        intro k _
        refine ite_eq_right ?_
        rintro rfl
        exact hp ((holonomy_gaugeAct_eq_one_iff base bd p k φ).mpr (hφ p))
    have h2 : ∀ k, gaugeOp Λ U k Ψ = Ψ := by
      intro k
      ext ψ
      rw [gaugeOp_apply, hΨ, hΨ, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun k' ↦ ?_
      have : GroupElement.gaugeAct (Λ := Λ) k' φ = GroupElement.gaugeAct (Λ := Λ) k⁻¹ ψ ↔
          GroupElement.gaugeAct (Λ := Λ) (k * k') φ = ψ := by
        rw [← GroupElement.gaugeAct_gaugeAct]
        constructor
        · intro h
          rw [h, GroupElement.gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]
        · rintro rfl
          rw [GroupElement.gaugeAct_gaugeAct k⁻¹ k, inv_mul_cancel, gaugeAct_one]
      simp only [Equiv.coe_mulLeft, this, U_mul]
      split_ifs <;> simp
    have h3 : gaugedMatter t Ψ = (μ : ℂ) • Ψ := by
      ext ψ
      rw [gaugedMatter_apply, PiLp.smul_apply, hΨ, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [← hk, twisted_gaugeAct, h, map_smul]
      · simp
    refine ⟨Ψ, fun h0 ↦ ?_, ?_⟩
    · have h4 := congrArg (fun Φ : States E G M ↦ Φ φ) h0
      simp only [hΨ] at h4
      rw [← Finset.sum_filter, Finset.sum_congr rfl fun k hk ↦
        hinv k (Finset.mem_filter.mp hk).2, Finset.sum_const] at h4
      have hcard : (Finset.univ.filter fun k : V → G ↦
          GroupElement.gaugeAct (Λ := Λ) k φ = φ).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨1, by simp [gaugeAct_one]⟩
      rw [← Nat.cast_smul_eq_nsmul ℂ] at h4
      exact (smul_ne_zero (Nat.cast_ne_zero.mpr hcard) hm) h4
    · rw [fullHamiltonian_apply, h3]
      have h5 : ∀ v, gaussProj Λ U v Ψ = Ψ := fun v ↦ gaussProj_of_fixed fun g ↦ h2 _
      simp [penalty, Fintype.sum_sum_type, h1, h5]

/-- **Gauging preserves the gap, with the gaps of the twisted Hamiltonians**. If no matter
Hamiltonian twisted by a flat connection has an eigenvalue strictly between `0` and `Δ`, then the
full gauged Hamiltonian has none strictly between `0` and `min(Δ, Δ_B, Δ_P)`. -/
theorem gap_full (hB : 0 ≤ ΔB) (hP : 0 ≤ ΔP) {Δ : ℝ}
    (hΔ : ∀ φ : E → G, IsFlat base bd φ → ∀ m : M, m ≠ 0 → ∀ μ : ℝ,
      twisted t φ m = (μ : ℂ) • m →
        (∀ k : V → G, GroupElement.gaugeAct (Λ := Λ) k φ = φ → U k m = m) → μ ≤ 0 ∨ Δ ≤ μ)
    {Ψ : States E G M} (hΨ : Ψ ≠ 0) {μ : ℝ}
    (h : fullHamiltonian t base bd ΔB ΔP Ψ = (μ : ℂ) • Ψ) :
    μ ≤ 0 ∨ min Δ (min ΔB ΔP) ≤ μ := by
  by_cases h' : μ < ΔB ∧ μ < ΔP
  · obtain ⟨φ, hφ, m, hm, hμ, hinv⟩ :=
      (hasEigenvalue_full_iff t base bd ΔB ΔP hB hP h'.1 h'.2).mp ⟨Ψ, hΨ, h⟩
    exact (hΔ φ hφ m hm μ hμ hinv).imp_right fun h ↦ (min_le_left _ _).trans h
  · right
    rw [not_and_or, not_lt, not_lt] at h'
    rcases h' with h' | h'
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans h')
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans h')

omit [Fintype V] in
/-- The Hamiltonian twisted by the trivial connection is the matter Hamiltonian `Σ_i h_i`. -/
theorem twisted_one : twisted t (1 : E → G) = ∑ i, (t i).op := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(t i).gauged_eq (k := 1) fun e _ ↦ by simp]
  refine LinearMap.ext fun m ↦ ?_
  rw [LocalTerm.conj_apply, inv_one, map_one]
  rfl

/-- **Without noncontractible loops the gap of the matter Hamiltonian suffices**: if every flat
connection is a gauge transform of the trivial one, the full gauged Hamiltonian has no eigenvalue
strictly between `0` and `min(Δ_m, Δ_B, Δ_P)`. The terms are assumed nonnegative. -/
theorem gap_full_of_simplyConnected (hB : 0 ≤ ΔB) (hP : 0 ≤ ΔP)
    (hsc : ∀ φ : E → G, IsFlat base bd φ → ∃ k : V → G, GroupElement.gaugeAct (Λ := Λ) k 1 = φ)
    {Δ : ℝ} (hΔ : ∀ m : M, m ≠ 0 → ∀ μ : ℝ, (∑ i, (t i).op) m = (μ : ℂ) • m → μ ≤ 0 ∨ Δ ≤ μ)
    {Ψ : States E G M} (hΨ : Ψ ≠ 0) {μ : ℝ}
    (h : fullHamiltonian t base bd ΔB ΔP Ψ = (μ : ℂ) • Ψ) :
    μ ≤ 0 ∨ min Δ (min ΔB ΔP) ≤ μ := by
  refine gap_full t base bd ΔB ΔP hB hP (fun φ hφ m hm ν hν _ ↦ ?_) hΨ h
  obtain ⟨k, rfl⟩ := hsc φ hφ
  refine hΔ (U k⁻¹ m) (fun h0 ↦ hm ?_) ν ?_
  · rw [← U_apply_inv k m, h0, map_zero]
  · rw [← twisted_one, ← U_inv_apply k (twisted t 1 (U k⁻¹ m)), ← twisted_gaugeAct,
      U_apply_inv, hν, map_smul]

end Full

end GaugedGap

end LGT
