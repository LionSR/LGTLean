/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2GaugeHiggs
import LGTLean.States.PEPS.CopyTensor

/-!
# The `ℤ₂` gauge–Higgs states as projected entangled pair states

The states of Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete for the `ℤ₂` gauge theory with
Higgs matter, written as projected entangled pair states on an arbitrary lattice.

* **The toric code, bond dimension 2.** Every vertex copies a label `r_v ∈ ℤ₂` to its virtual
  legs, and the link tensor at the link state `t` is `f_e(t) [t = r_{source} - r_{target}]`. The
  state is `Π_e f_e(t_e) Ψ_TC(t)`; with `f = 1` it is the toric code state, and with
  `f_e(t) = e^{β_z (-1)^t / 4}` it is the state filtered by `Π_e e^{β_z τ^z_e / 4}`. Any further
  filtering of the links, such as `Π_e e^{β_x τ^x_e / 4}`, changes only the link tensors: the
  bond dimension stays 2.
* **The gauged Ising state, bond dimension 4.** Every vertex copies a pair `(r_v, r_v + s_v)` to
  its virtual legs, where `s_v` is the matter configuration, and the link tensor at `t` is
  `f_e(u_{source} - u_{target}) [t = r_{source} - r_{target}]` in the second labels `u`. The
  state is `Π_v P_v Π_e f_e(σ^z_{e⁻} σ^z_{e⁺}) (|+⟩^{⊗V} ⊗ |1⟩^{⊗E})`, up to the factor
  `2^{|V|}`; with `f_e(x) = e^{β_z (-1)^x / 4}` and a further filtering of the links by
  `Π_e e^{β_x τ^x_e / 4}` this is `Ψ_{β_z, β_x}`.

Source: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete, arXiv:1407.1025v2, lines 249–261
(`Ψ_{β_z, β_x}` "can be written as a PEPS with bond dimension 4") and line 283 (the toric code
PEPS has bond dimension 2, "not increased by the local filtering").

## Main definitions

* `LGT.Z2GaugeHiggs.toricLink`, `LGT.Z2GaugeHiggs.higgsVertex`, `LGT.Z2GaugeHiggs.higgsLink`
  — the tensors.

## Main results

* `LGT.Z2GaugeHiggs.gpeps_toricCode` — the toric code state with bond dimension 2.
* `LGT.Z2GaugeHiggs.applyProduct_toricCode` — filtering the links keeps the bond dimension.
* `LGT.Z2GaugeHiggs.gpeps_higgs` — the gauged filtered Ising state with bond dimension 4.
* `LGT.Z2GaugeHiggs.applyProduct_higgs` — filtering the links keeps the bond dimension.
-/

namespace LGT

namespace Z2GaugeHiggs

open PEPS TNLean.Network.DependentBondNetwork

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- The link tensor of the toric code, filtered by `f`: at the link state `t`, the matrix with
entry `f_e(t)` at `(a, b)` when `t = b - a`, the row `a` at the target. -/
def toricLink (f : E → ZMod 2 → ℂ) (e : E) (t : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if t = b - a then f e t else 0

omit [DecidableEq E] in
/-- **The toric code is a PEPS of bond dimension 2**: with copy tensors at the vertices and the
link tensors `toricLink f`, the state is `Π_e f_e(t_e) Ψ_TC(t)`. Source: arXiv:1407.1025v2,
line 283. -/
theorem gpeps_toricCode (f : E → ZMod 2 → ℂ) (t : E → ZMod 2) :
    gpeps Λ (fun _ ↦ ZMod 2) (copyTensor Λ fun _ _ (_ : Unit) ↦ (1 : ℂ)) (toricLink f)
        (fun _ ↦ ()) t = (∏ e, f e (t e)) * toricCode Λ t := by
  classical
  rw [gpeps_eq_network, network_copy, toricCode, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [toricLink, Matrix.of_apply, Finset.prod_ite_zero, Finset.prod_const_one, mul_one,
    mul_ite, mul_zero]
  congr 1
  simp only [Finset.mem_univ, true_implies, funext_iff, grad_apply]
  exact propext (forall_congr' fun e ↦ eq_comm)

omit [DecidableEq E] in
/-- **Filtering the links keeps the bond dimension**: any operators `W_e` on the links applied
to the toric code PEPS give the PEPS with the same copy tensors and the link tensors
`Σ_t' W_e(t, t') toricLink f e t'`, of bond dimension 2. Source: arXiv:1407.1025v2, line 283. -/
theorem applyProduct_toricCode (f : E → ZMod 2 → ℂ) (W : E → Matrix (ZMod 2) (ZMod 2) ℂ) :
    applyProduct (fun _ ↦ 1) W
        (gpeps Λ (fun _ ↦ ZMod 2) (copyTensor Λ fun _ _ (_ : Unit) ↦ (1 : ℂ)) (toricLink f)) =
      gpeps Λ (fun _ ↦ ZMod 2) (copyTensor Λ fun _ _ (_ : Unit) ↦ (1 : ℂ))
        (fun e t ↦ ∑ t', W e t t' • toricLink f e t') := by
  rw [applyProduct_gpeps_eq]
  congr 1
  funext v η s
  simp

/-- The vertex tensor of the gauged Ising state: it copies a pair `(r, u)` with `u = s + r`,
`s` the matter configuration, to all virtual legs. -/
def higgsVertex : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ ZMod 2 × ZMod 2) v →
    ZMod 2 → ℂ :=
  copyTensor Λ fun _ x s ↦ if x.2 = s + x.1 then 1 else 0

/-- The link tensor of the gauged Ising state, filtered by `f`: at the link state `t`, entry
`f_e(u_t - u_h)` at `((r_h, u_h), (r_t, u_t))` when `t = r_t - r_h`, the row at the target. -/
def higgsLink (f : E → ZMod 2 → ℂ) (e : E) (t : ZMod 2) :
    Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  Matrix.of fun h tl ↦ if t = tl.1 - h.1 then f e (tl.2 - h.2) else 0

/-- **The gauged filtered Ising state is a PEPS of bond dimension 4**:
`Π_v P_v Π_e f_e(σ^z_{e⁻} σ^z_{e⁺}) (|+⟩^{⊗V} ⊗ |1⟩^{⊗E})`, up to the factor `2^{|V|}`, is the
PEPS of the tensors `higgsVertex` and `higgsLink f`. Source: arXiv:1407.1025v2, lines 253–261. -/
theorem gpeps_higgs (f : E → ZMod 2 → ℂ) (s : V → ZMod 2) (t : E → ZMod 2) :
    gpeps Λ (fun _ ↦ ZMod 2 × ZMod 2) (higgsVertex Λ) (higgsLink f) s t =
      (2 : ℂ) ^ Fintype.card V *
        gaugeAverage Λ (diag (fun x ↦ ∏ e, f e (grad Λ x.1 e)) (vacuum V E)) (s, t) := by
  rw [gpeps_eq_network]
  unfold higgsVertex
  rw [network_copy, gaugeAverage_apply, ← mul_assoc, mul_inv_cancel₀ (by simp), one_mul,
    ← (Equiv.arrowProdEquivProdArrow V (fun _ ↦ ZMod 2) (fun _ ↦ ZMod 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_eq_single (s + r) fun y hy ↦ by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right_iff.mpr fun h ↦ absurd h hv),
      mul_zero]]
  simp only [Pi.add_apply, ite_true, Finset.prod_const_one, mul_one, higgsLink, Matrix.of_apply,
    Finset.prod_ite_zero, Finset.mem_univ, true_implies, diag_apply, vacuum, add_eq_zero_iff,
    mul_ite, mul_zero]
  refine if_congr ?_ ?_ rfl
  · simp only [funext_iff, grad_apply]
    exact forall_congr' fun e ↦ eq_comm
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [grad_apply, Pi.add_apply, Pi.add_apply]

omit [DecidableEq E] in
/-- **Filtering the links keeps the bond dimension 4**: operators `W_e` on the links, such as
`e^{β_x τ^x_e / 4}`, applied to the PEPS of `gpeps_higgs` give the PEPS with the same vertex
tensors and the link tensors `Σ_t' W_e(t, t') higgsLink f e t'`. Together with `gpeps_higgs`,
`Ψ_{β_z, β_x}` is a PEPS of bond dimension 4. Source: arXiv:1407.1025v2, lines 253–261. -/
theorem applyProduct_higgs (f : E → ZMod 2 → ℂ) (W : E → Matrix (ZMod 2) (ZMod 2) ℂ) :
    applyProduct (fun _ ↦ 1) W (gpeps Λ (fun _ ↦ ZMod 2 × ZMod 2) (higgsVertex Λ) (higgsLink f)) =
      gpeps Λ (fun _ ↦ ZMod 2 × ZMod 2) (higgsVertex Λ)
        (fun e t ↦ ∑ t', W e t t' • higgsLink f e t') := by
  rw [applyProduct_gpeps_eq]
  congr 1
  funext v η s
  simp [Matrix.one_apply]

end Z2GaugeHiggs

end LGT
