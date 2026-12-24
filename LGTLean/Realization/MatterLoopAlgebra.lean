/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.MatterFieldAlgebra

/-!
# Loops, strings and junctions generate the gauge-invariant functions of links and matter

For a compact group `G` with a continuous representation `D` of dimension `N` whose image is
`SU(N)`, in particular for `SU(N)` in the fundamental representation, on a connected lattice, a
polynomial in the links and in the creation and annihilation multiplets of the matter is gauge
invariant if and only if it is a polynomial in

* the Wilson loops `tr D(hol_p g)`,
* the strings `ψ†_x D(hol_p g) ψ_y`,
* the junctions of `N` creation multiplets, or of `N` annihilation multiplets, transported to one
  vertex and contracted there with the determinant tensor

(`LGT.MatterFields.mem_stringAlgebra_iff`). The matter is bosonic or fermionic, the lattice may be
infinite and the links are not truncated. Zohar, Cirac and Reznik, arXiv:1503.02312v2,
lines 807–812, name the loops and the strings only; for `SU(2)` the junctions are not
polynomials in them (`LGTLean/Models/SU2Lattice/Baryon.lean`). Recorded in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Proof

By induction on the number of matter fields. The gauge transformation by the holonomies from a
root `r` turns an invariant polynomial into a polynomial in the entries of closed strands at `r`
and in fields transported to `r`. The polynomial equals its average over the constant gauge
transformations, in which every monomial is contracted with an intertwiner between tensor powers
of `D`. By the first fundamental theorem for `SU(N)` (`Matrix.exists_mem_span_junction`) the
intertwiner is a combination of matchings with determinant tensors. The closed strands are
absorbed (`LGT.exists_contract_chains`), and the contraction of the fields is a product of
strings and junctions up to terms with fewer fields (`LGT.MatterFields.contraction_mem`). These
terms are again invariant.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

open LinkFunction GroupElement

/-- The contraction of a tensor with a junction. -/
theorem sum_junction_smul {Ω I J 𝓜 : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [AddCommGroup 𝓜] [Module ℂ 𝓜] {k : ℕ}
    (σ : I ≃ J ⊕ (Fin k × Ω)) (t : (I → Ω) → (J → Ω) → 𝓜) :
    ∑ x : J → Ω, ∑ y : I → Ω, junction σ y x • t y x =
      ∑ x : J → Ω, ∑ e : Fin k × Ω → Ω, detTensors e • t (Sum.elim x e ∘ σ) x := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [junction, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have : ∀ y : I → Ω, (∀ i, y i = Sum.elim x e (σ i)) ↔ y = Sum.elim x e ∘ σ := fun y ↦
    funext_iff.symm
  simp [this]

/-- A multilinear map on sums with coefficients, over a disjoint union of factors. -/
theorem multilinear_sumElim_sum {A C n 𝓜 : Type*} [Fintype A] [Fintype C] [DecidableEq A]
    [DecidableEq C] [Fintype n] [AddCommGroup 𝓜] [Module ℂ 𝓜]
    (W : MultilinearMap ℂ (fun _ : A ⊕ C ↦ 𝓜) 𝓜) (p : A → n → ℂ) (q : C → n → ℂ)
    (u : A → n → 𝓜) (v : C → n → 𝓜) :
    W (Sum.elim (fun α ↦ ∑ x, p α x • u α x) fun β ↦ ∑ y, q β y • v β y) =
      ∑ x : A → n, ∑ y : C → n, ((∏ α, p α (x α)) * ∏ β, q β (y β)) •
        W (Sum.elim (fun α ↦ u α (x α)) fun β ↦ v β (y β)) := by
  have h : (Sum.elim (fun α ↦ ∑ x, p α x • u α x) fun β ↦ ∑ y, q β y • v β y) =
      fun i ↦ ∑ z, Sum.elim p q i z • Sum.elim u v i z := by
    funext i
    cases i <;> rfl
  rw [h, W.map_sum, ← (Equiv.sumArrowEquivProdArrow A C n).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [W.map_smul_univ, Fintype.prod_sum_type]
  congr 2
  funext i
  cases i <;> rfl

namespace MatterFields

variable {G : Type*} [Group G] {N : ℕ} {D : G →* Matrix (Fin N) (Fin N) ℂ}
  {V E : Type*} {Λ : Lattice V E} {F 𝓜 : Type*} [Ring 𝓜] [Algebra ℂ 𝓜]
  (m : MatterFields D V F 𝓜)

/-! ### Fields transported to a vertex -/

variable (Λ) in
/-- A creation multiplet transported to the vertex `r`. -/
def IsCreationAt (r : V) (u : (E → G) → Fin N → 𝓜) : Prop :=
  ∃ (f : F) (M : (E → G) → Matrix (Fin N) (Fin N) ℂ), IsTransport D Λ (m.loc f) r M ∧
    ∀ g a, u g a = ∑ b, M g b a • m.ψdag f b

variable (Λ) in
/-- An annihilation multiplet transported to the vertex `r`. -/
def IsAnnihilationAt (r : V) (u : (E → G) → Fin N → 𝓜) : Prop :=
  ∃ (f : F) (M : (E → G) → Matrix (Fin N) (Fin N) ℂ), IsTransport D Λ r (m.loc f) M ∧
    ∀ g a, u g a = ∑ b, M g a b • m.ψ f b

theorem _root_.LGT.LinkFunction.IsTransport.entry_mem {x y : V}
    {M : (E → G) → Matrix (Fin N) (Fin N) ℂ} (hM : IsTransport D Λ x y M) (a b : Fin N) :
    (fun g ↦ M g a b) ∈ polynomialAlgebra D E := by
  obtain ⟨p, hp⟩ := hM
  simp only [hp]
  exact holonomy_mem_polynomialAlgebra p a b

variable {m}

theorem IsCreationAt.isDressed {r : V} {u : (E → G) → Fin N → 𝓜} (hu : m.IsCreationAt Λ r u)
    (a : Fin N) : m.IsDressed E fun g ↦ u g a := by
  obtain ⟨f, M, hM, h⟩ := hu
  exact ⟨fun b g ↦ M g b a, m.ψdag f, fun b ↦ hM.entry_mem b a, m.ψdag_mem_components f,
    funext fun g ↦ h g a⟩

theorem IsAnnihilationAt.isDressed {r : V} {u : (E → G) → Fin N → 𝓜}
    (hu : m.IsAnnihilationAt Λ r u) (a : Fin N) : m.IsDressed E fun g ↦ u g a := by
  obtain ⟨f, M, hM, h⟩ := hu
  exact ⟨fun b g ↦ M g a b, m.ψ f, fun b ↦ hM.entry_mem a b, m.ψ_mem_components f,
    funext fun g ↦ h g a⟩

theorem IsCreationAt.dress {r : V} {u : (E → G) → Fin N → 𝓜} (hu : m.IsCreationAt Λ r u)
    {M : (E → G) → Matrix (Fin N) (Fin N) ℂ} (hM : IsTransport D Λ r r M) :
    m.IsCreationAt Λ r fun g z ↦ ∑ x, M g x z • u g x := by
  obtain ⟨f, T, hT, h⟩ := hu
  refine ⟨f, _, hT.mul hM, fun g z ↦ ?_⟩
  simp only [h, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem IsAnnihilationAt.dress {r : V} {u : (E → G) → Fin N → 𝓜}
    (hu : m.IsAnnihilationAt Λ r u) {M : (E → G) → Matrix (Fin N) (Fin N) ℂ}
    (hM : IsTransport D Λ r r M) :
    m.IsAnnihilationAt Λ r fun g z ↦ ∑ x, M g z x • u g x := by
  obtain ⟨f, T, hT, h⟩ := hu
  refine ⟨f, _, hM.mul hT, fun g z ↦ ?_⟩
  simp only [h, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem IsCreationAt.pair_mem {r : V} {u v : (E → G) → Fin N → 𝓜} (hu : m.IsCreationAt Λ r u)
    (hv : m.IsAnnihilationAt Λ r v) : (fun g ↦ ∑ a, u g a * v g a) ∈ m.stringAlgebra Λ := by
  obtain ⟨f, M, ⟨p, hp⟩, h⟩ := hu
  obtain ⟨f', M', ⟨p', hp'⟩, h'⟩ := hv
  refine Algebra.subset_adjoin (.inl (.inl (.inr ⟨f, f', p.append p', ?_⟩)))
  funext g
  simp only [h, h', string, Lattice.Path.holonomy_append, map_mul, ← hp, ← hp', Matrix.mul_apply,
    Finset.sum_mul_sum, smul_mul_smul_comm, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

theorem creation_junction_mem {r : V} {u : Fin N → (E → G) → Fin N → 𝓜}
    (hu : ∀ i, m.IsCreationAt Λ r (u i)) :
    (fun g ↦ ∑ e : Fin N → Fin N, detTensor e • (List.ofFn fun i ↦ u i g (e i)).prod) ∈
      m.stringAlgebra Λ := by
  choose f M hM h using hu
  choose p hp using hM
  refine Algebra.subset_adjoin (.inl (.inr ⟨r, f, p, ?_⟩))
  funext g
  simp only [h, hp, creationJunction]

theorem annihilation_junction_mem {r : V} {u : Fin N → (E → G) → Fin N → 𝓜}
    (hu : ∀ i, m.IsAnnihilationAt Λ r (u i)) :
    (fun g ↦ ∑ e : Fin N → Fin N, detTensor e • (List.ofFn fun i ↦ u i g (e i)).prod) ∈
      m.stringAlgebra Λ := by
  choose f M hM h using hu
  choose p hp using hM
  refine Algebra.subset_adjoin (.inr ⟨r, f, p, ?_⟩)
  funext g
  simp only [h, hp, annihilationJunction]

/-! ### Contraction of a monomial with a junction -/

/-- **The contraction of closed strands and transported fields along a matching with determinant
tensors** is a polynomial in the loops, strings and junctions, up to terms with fewer fields. The
fields `u_α` and the row indices of the strands are free, the fields `u_β` and the column indices
are matched with them and with the determinant tensors. -/
theorem strand_contraction_mem (m : MatterFields D V F 𝓜) (swap : Bool)
    {Cl : Set ((E → G) → Matrix (Fin N) (Fin N) ℂ)}
    (hmul : ∀ M ∈ Cl, ∀ M' ∈ Cl, (fun g ↦ M g * M' g) ∈ Cl)
    (htr : ∀ M ∈ Cl, (fun g ↦ (M g).trace) ∈ loopAlgebra D Λ)
    {P Q : ((E → G) → Fin N → 𝓜) → Prop}
    (hP : ∀ u, P u → ∀ a, m.IsDressed E fun g ↦ u g a)
    (hQ : ∀ u, Q u → ∀ a, m.IsDressed E fun g ↦ u g a)
    (hQdress : ∀ u, Q u → ∀ M ∈ Cl, Q fun g z ↦ ∑ x, M g x z • u g x)
    (hpair : ∀ u v, P u → Q v →
      (fun g ↦ ∑ a, if swap then v g a * u g a else u g a * v g a) ∈ m.stringAlgebra Λ)
    (hjunc : ∀ u : Fin N → (E → G) → Fin N → 𝓜, (∀ i, Q (u i)) →
      (fun g ↦ ∑ e : Fin N → Fin N, detTensor e • (List.ofFn fun i ↦ u i g (e i)).prod) ∈
        m.stringAlgebra Λ)
    {L A C : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A] {k d : ℕ}
    (σ : L ⊕ C ≃ (L ⊕ A) ⊕ (Fin k × Fin N)) {M : L → (E → G) → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ l, M l ∈ Cl) {uA : A → (E → G) → Fin N → 𝓜} (hA : ∀ α, P (uA α))
    {uC : C → (E → G) → Fin N → 𝓜} (hC : ∀ β, Q (uC β)) (pos : A ⊕ C ≃ Fin d) :
    (fun g ↦ ∑ x : L ⊕ A → Fin N, ∑ e : Fin k × Fin N → Fin N, detTensors e •
      (∏ l, M l g (x (.inl l)) (Sum.elim x e (σ (.inl l)))) •
      (List.ofFn fun j ↦ Sum.elim (fun α ↦ uA α g (x (.inr α)))
        (fun β ↦ uC β g (Sum.elim x e (σ (.inr β)))) (pos.symm j)).prod) ∈
      Subalgebra.toSubmodule (m.stringAlgebra Λ) ⊔ m.filt E d := by
  let σ₁ : L ⊕ C ≃ L ⊕ (A ⊕ (Fin k × Fin N)) := σ.trans (Equiv.sumAssoc L A _)
  obtain ⟨w, hw, σ', u', hu', h⟩ := exists_contract_chains (𝓝 := 𝓜) hmul htr hQdress L σ₁
    M hM uC hC
  have hmain := m.contraction_mem (Λ := Λ) swap (uA := uA) (uC := u') (fun α ↦ hP _ (hA α))
    (fun β ↦ hQ _ (hu' β)) σ' pos (fun α β ↦ hpair _ _ (hA α) (hu' β))
    fun β ↦ hjunc _ fun i ↦ hu' (β i)
  let W : MultilinearMap ℂ (fun _ : A ⊕ C ↦ 𝓜) 𝓜 :=
    (MultilinearMap.mkPiAlgebraFin ℂ d 𝓜).domDomCongr pos.symm
  have hW : ∀ v : A ⊕ C → 𝓜, W v = (List.ofFn fun j ↦ v (pos.symm j)).prod := fun v ↦ rfl
  have hsplit : ∀ f : (A ⊕ (Fin k × Fin N) → Fin N) → 𝓜,
      ∑ c, f c = ∑ a : A → Fin N, ∑ e : Fin k × Fin N → Fin N, f (Sum.elim a e) := fun f ↦ by
    rw [← (Equiv.sumArrowEquivProdArrow A (Fin k × Fin N) (Fin N)).symm.sum_comp,
      Fintype.sum_prod_type]
    rfl
  have heq : (fun g ↦ ∑ x : L ⊕ A → Fin N, ∑ e : Fin k × Fin N → Fin N, detTensors e •
      (∏ l, M l g (x (.inl l)) (Sum.elim x e (σ (.inl l)))) •
      (List.ofFn fun j ↦ Sum.elim (fun α ↦ uA α g (x (.inr α)))
        (fun β ↦ uC β g (Sum.elim x e (σ (.inr β)))) (pos.symm j)).prod) =
      (fun g ↦ algebraMap ℂ 𝓜 (w g)) * fun g ↦ ∑ a : A → Fin N, ∑ e : Fin k × Fin N → Fin N,
        detTensors e • (List.ofFn fun j ↦ Sum.elim (fun α ↦ uA α g (a α))
        (fun β ↦ u' β g (Sum.elim a e (σ' β))) (pos.symm j)).prod := by
    funext g
    let q : (A ⊕ (Fin k × Fin N) → Fin N) → MultilinearMap ℂ (fun _ : C ↦ 𝓜) 𝓜 := fun c ↦
      detTensors (c ∘ Sum.inr) • W.currySum fun α ↦ uA α g (c (.inl α))
    have hq : ∀ c v, q c v = detTensors (c ∘ Sum.inr) •
        W (Sum.elim (fun α ↦ uA α g (c (.inl α))) v) := fun c v ↦ by
      change detTensors (c ∘ Sum.inr) • W _ = _
      congr 2
    have h' := h g q
    simp only [hq, hW] at h'
    rw [Pi.mul_apply, ← Algebra.smul_def]
    refine Eq.trans ?_ (h'.trans ?_)
    · rw [← (Equiv.sumArrowEquivProdArrow L A (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun x _ ↦ ?_
      refine Eq.trans ?_ ((hsplit _).symm.trans
        (Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun c _ ↦ rfl))
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      have hx : ∀ j, Sum.elim ((Equiv.sumArrowEquivProdArrow L A (Fin N)).symm (x, a)) e (σ j) =
          Sum.elim x (Sum.elim a e) (σ₁ j) := fun j ↦ by
        simp only [σ₁, Equiv.trans_apply]
        rcases σ j with (l | α) | i <;> rfl
      simp only [hx, Sum.elim_comp_inr]
      rw [smul_comm]
      rfl
    · congr 1
      refine Eq.trans (Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun c _ ↦ rfl)
        ((hsplit _).trans ?_)
      simp only [Sum.elim_comp_inr, Sum.elim_inl]
  rw [heq]
  obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp hmain
  rw [← hYZ, mul_add]
  exact Submodule.add_mem_sup ((m.stringAlgebra Λ).mul_mem (m.loop_mem_stringAlgebra hw) hY)
    (m.mul_mem_filt (by omega) (m.mem_filt_one (loopAlgebra_le_polynomialAlgebra hw)) hZ)

/-! ### Monomials and their transformation under constant gauge transformations -/

section Monomial

variable {L A C : Type} [Fintype L] [Fintype A] [Fintype C] [DecidableEq L] [DecidableEq A]
  [DecidableEq C] {d : ℕ}

/-- A monomial: the entries `(x_l, y_l)` of the strands `M_l`, times the product of the components
`x_α` of the fields `u_α` and `y_β` of the fields `u_β` in the order `pos`. -/
def monomial (M : L → (E → G) → Matrix (Fin N) (Fin N) ℂ) (uA : A → (E → G) → Fin N → 𝓜)
    (uC : C → (E → G) → Fin N → 𝓜) (pos : A ⊕ C ≃ Fin d) (x : L ⊕ A → Fin N) (y : L ⊕ C → Fin N)
    (g : E → G) : 𝓜 :=
  (∏ l, M l g (x (.inl l)) (y (.inl l))) •
    (List.ofFn fun j ↦ Sum.elim (fun α ↦ uA α g (x (.inr α)))
      (fun β ↦ uC β g (y (.inr β))) (pos.symm j)).prod

variable (Λ) in
/-- The constant gauge transformation `k` of a function of links and matter. -/
def twist (m : MatterFields D V F 𝓜) (k : G) (X : (E → G) → 𝓜) (g : E → G) : 𝓜 :=
  m.act (fun _ ↦ k) (X (gaugeAct (Λ := Λ) (fun _ ↦ k⁻¹) g))

theorem IsCreationAt.twist {r : V} {u : (E → G) → Fin N → 𝓜} (hu : m.IsCreationAt Λ r u) (k : G)
    (g : E → G) (a : Fin N) :
    m.act (fun _ ↦ k) (u (gaugeAct (Λ := Λ) (fun _ ↦ k⁻¹) g) a) = ∑ y, D k y a • u g y := by
  obtain ⟨f, M, hM, h⟩ := hu
  have h1 : D k * (D k⁻¹ * M g * D k) = M g * D k := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have h2 : ∀ c, ∑ b, (D k⁻¹ * M g * D k) b a * D k c b = ∑ y, D k y a * M g c y := fun c ↦ by
    have := congrFun (congrFun h1 c) a
    rw [Matrix.mul_apply, Matrix.mul_apply] at this
    simpa only [mul_comm] using this
  simp only [h, map_sum, map_smul, m.act_ψdag, hM.gaugeAct, inv_inv, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.sum_smul, ← Finset.sum_smul, h2]

theorem IsAnnihilationAt.twist {r : V} {u : (E → G) → Fin N → 𝓜} (hu : m.IsAnnihilationAt Λ r u)
    (k : G) (g : E → G) (a : Fin N) :
    m.act (fun _ ↦ k) (u (gaugeAct (Λ := Λ) (fun _ ↦ k⁻¹) g) a) = ∑ x, D k⁻¹ a x • u g x := by
  obtain ⟨f, M, hM, h⟩ := hu
  have h1 : D k⁻¹ * M g * D k * D k⁻¹ = D k⁻¹ * M g := by
    rw [mul_assoc _ (D k), ← map_mul, mul_inv_cancel, map_one, mul_one]
  have h2 : ∀ c, ∑ b, (D k⁻¹ * M g * D k) a b * D k⁻¹ b c = ∑ x, D k⁻¹ a x * M g x c :=
    fun c ↦ by
      have := congrFun (congrFun h1 a) c
      rwa [Matrix.mul_apply, Matrix.mul_apply] at this
  simp only [h, map_sum, map_smul, m.act_ψ, hM.gaugeAct, inv_inv, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.sum_smul, ← Finset.sum_smul, h2]

/-- A constant gauge transformation acts on the indices of a monomial by tensor powers of `D`. -/
theorem twist_monomial {r : V} {M : L → (E → G) → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ l, IsTransport D Λ r r (M l)) {uA : A → (E → G) → Fin N → 𝓜}
    (hA : ∀ α, m.IsAnnihilationAt Λ r (uA α)) {uC : C → (E → G) → Fin N → 𝓜}
    (hC : ∀ β, m.IsCreationAt Λ r (uC β)) (pos : A ⊕ C ≃ Fin d) (a : L ⊕ A → Fin N)
    (b : L ⊕ C → Fin N) (k : G) (g : E → G) :
    m.twist Λ k (monomial M uA uC pos a b) g = ∑ x, ∑ y,
      (piKronecker (fun _ : L ⊕ C ↦ D k) y b * piKronecker (fun _ : L ⊕ A ↦ D k⁻¹) a x) •
        monomial M uA uC pos x y g := by
  let W : MultilinearMap ℂ (fun _ : A ⊕ C ↦ 𝓜) 𝓜 :=
    (MultilinearMap.mkPiAlgebraFin ℂ d 𝓜).domDomCongr pos.symm
  have hW : ∀ v : A ⊕ C → 𝓜, W v = (List.ofFn fun j ↦ v (pos.symm j)).prod := fun v ↦ rfl
  have hstr : ∏ l, M l (gaugeAct (Λ := Λ) (fun _ ↦ k⁻¹) g) (a (.inl l)) (b (.inl l)) =
      ∑ x : L → Fin N, ∑ y : L → Fin N, (∏ l, D k⁻¹ (a (.inl l)) (x l)) *
        (∏ l, M l g (x l) (y l)) * ∏ l, D k (y l) (b (.inl l)) := by
    have h : (piKronecker fun l ↦ M l (gaugeAct (Λ := Λ) (fun _ ↦ k⁻¹) g)) =
        (piKronecker fun _ : L ↦ D k⁻¹) * (piKronecker fun l ↦ M l g) *
          piKronecker fun _ : L ↦ D k := by
      simp only [(hM _).gaugeAct, inv_inv, piKronecker_mul]
    have h' := congrFun (congrFun h (a ∘ .inl)) (b ∘ .inl)
    rw [piKronecker_apply, Matrix.mul_apply] at h'
    simp only [Matrix.mul_apply, piKronecker_apply, Finset.sum_mul] at h'
    rw [Finset.sum_comm]
    exact h'
  have hfield : m.act (fun _ ↦ k) (List.ofFn fun j ↦
        Sum.elim (fun α ↦ uA α (gaugeAct (Λ := Λ) (fun _ ↦ k⁻¹) g) (a (.inr α)))
          (fun β ↦ uC β (gaugeAct (Λ := Λ) (fun _ ↦ k⁻¹) g) (b (.inr β))) (pos.symm j)).prod =
      ∑ x : A → Fin N, ∑ y : C → Fin N,
        ((∏ α, D k⁻¹ (a (.inr α)) (x α)) * ∏ β, D k (y β) (b (.inr β))) •
          W (Sum.elim (fun α ↦ uA α g (x α)) fun β ↦ uC β g (y β)) := by
    rw [← multilinear_sumElim_sum W (fun α x ↦ D k⁻¹ (a (.inr α)) x)
      (fun β y ↦ D k y (b (.inr β))), hW, map_list_prod, List.map_ofFn]
    congr 2
    funext j
    simp only [Function.comp_apply]
    rcases pos.symm j with α | β
    · exact (hA α).twist k g _
    · exact (hC β).twist k g _
  have hsum : ∀ {T : Type} [Fintype T] [DecidableEq T] (f : (L ⊕ T → Fin N) → 𝓜),
      ∑ x, f x = ∑ x : L → Fin N, ∑ x' : T → Fin N, f (Sum.elim x x') := fun {T} _ _ f ↦ by
    rw [← (Equiv.sumArrowEquivProdArrow L T (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [MatterFields.twist, monomial, map_smul, hstr, hfield, hsum]
  simp only [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
  simp only [monomial, hW, piKronecker_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    smul_smul]
  congr 1
  ring

/-- **The contraction of a monomial with an intertwiner of tensor powers of `SU(N)`** is a
polynomial in the loops, strings and junctions, up to terms with fewer fields. -/
theorem sum_intertwiner_smul_monomial_mem
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) {r : V}
    {M : L → (E → G) → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ l, IsTransport D Λ r r (M l)) {uA : A → (E → G) → Fin N → 𝓜}
    (hA : ∀ α, m.IsAnnihilationAt Λ r (uA α)) {uC : C → (E → G) → Fin N → 𝓜}
    (hC : ∀ β, m.IsCreationAt Λ r (uC β)) (pos : A ⊕ C ≃ Fin d)
    {T : Matrix (L ⊕ C → Fin N) (L ⊕ A → Fin N) ℂ}
    (hT : ∀ h : G, piKronecker (fun _ : L ⊕ C ↦ D h) * T =
      T * piKronecker fun _ : L ⊕ A ↦ D h) :
    (fun g ↦ ∑ x, ∑ y, T y x • monomial M uA uC pos x y g) ∈
      Subalgebra.toSubmodule (m.stringAlgebra Λ) ⊔ m.filt E d := by
  let Ψ : Matrix (L ⊕ C → Fin N) (L ⊕ A → Fin N) ℂ →ₗ[ℂ] ((E → G) → 𝓜) :=
    { toFun := fun T g ↦ ∑ x, ∑ y, T y x • monomial M uA uC pos x y g
      map_add' := fun T T' ↦ by
        funext g
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c T ↦ by
        funext g
        simp [mul_smul, Finset.smul_sum] }
  have hT' : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, piKronecker (fun _ : L ⊕ C ↦ U) * T =
      T * piKronecker fun _ : L ⊕ A ↦ U := fun U hU ↦ by
    obtain ⟨g, rfl⟩ := hSU U hU
    exact hT g
  change Ψ T ∈ Subalgebra.toSubmodule (m.stringAlgebra Λ) ⊔ m.filt E d
  rcases le_total (Fintype.card (L ⊕ A)) (Fintype.card (L ⊕ C)) with hle | hle
  · obtain ⟨k, hk⟩ := exists_mem_span_junction hle hT'
    change T ∈ (Subalgebra.toSubmodule (m.stringAlgebra Λ) ⊔ m.filt E d).comap Ψ
    refine Submodule.span_le.mpr ?_ hk
    rintro _ ⟨σ, rfl⟩
    have h := m.strand_contraction_mem true (Cl := {M | IsTransport D Λ r r M})
      (P := m.IsAnnihilationAt Λ r) (Q := m.IsCreationAt Λ r)
      (fun M hM M' hM' ↦ hM.mul hM') (fun M hM ↦ hM.trace_mem) (fun u hu ↦ hu.isDressed)
      (fun u hu ↦ hu.isDressed) (fun u hu M hM ↦ hu.dress hM)
      (fun u v hu hv ↦ by simpa using hv.pair_mem hu) (fun u hu ↦ creation_junction_mem hu)
      σ hM hA hC pos
    change (fun g ↦ ∑ x, ∑ y, junction σ y x • monomial M uA uC pos x y g) ∈
      Subalgebra.toSubmodule (m.stringAlgebra Λ) ⊔ m.filt E d
    convert h using 2 with g
    exact sum_junction_smul σ fun y x ↦ monomial M uA uC pos x y g
  · obtain ⟨k, hk⟩ := exists_transpose_mem_span_junction hle hT'
    let Ψ' : Matrix (L ⊕ A → Fin N) (L ⊕ C → Fin N) ℂ →ₗ[ℂ] ((E → G) → 𝓜) :=
      Ψ ∘ₗ (Matrix.transposeLinearEquiv _ _ ℂ ℂ).toLinearMap
    change Tᵀ ∈ (Subalgebra.toSubmodule (m.stringAlgebra Λ) ⊔ m.filt E d).comap Ψ'
    refine Submodule.span_le.mpr ?_ hk
    rintro _ ⟨σ, rfl⟩
    have h := m.strand_contraction_mem false (Cl := {M | IsTransport D Λ r r fun g ↦ (M g)ᵀ})
      (P := m.IsCreationAt Λ r) (Q := m.IsAnnihilationAt Λ r)
      (fun M hM M' hM' ↦ by
        change IsTransport D Λ r r fun g ↦ (M g * M' g)ᵀ
        simp only [transpose_mul]
        exact IsTransport.mul hM' hM)
      (fun M hM ↦ by
        have := IsTransport.trace_mem hM
        simpa only [trace_transpose] using this)
      (fun u hu ↦ hu.isDressed) (fun u hu ↦ hu.isDressed)
      (fun u hu M hM ↦ hu.dress hM)
      (fun u v hu hv ↦ by simpa using hu.pair_mem hv) (fun u hu ↦ annihilation_junction_mem hu)
      σ (M := fun l g ↦ (M l g)ᵀ) (fun l ↦ hM l) hC hA ((Equiv.sumComm C A).trans pos)
    change (fun g ↦ ∑ x, ∑ y, junction σ x y • monomial M uA uC pos x y g) ∈
      Subalgebra.toSubmodule (m.stringAlgebra Λ) ⊔ m.filt E d
    convert h using 2 with g
    rw [Finset.sum_comm]
    refine (sum_junction_smul σ fun x y ↦ monomial M uA uC pos x y g).trans ?_
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [monomial, Matrix.transpose_apply, Function.comp_apply]
    congr 4
    funext j
    simp only [Equiv.symm_trans_apply, Equiv.sumComm_symm, Equiv.sumComm_apply]
    cases pos.symm j <;> rfl

end Monomial

/-! ### The average over the constant gauge transformations -/

section Average

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- `X` has an average over the constant gauge transformations, tested on linear functionals,
that is a polynomial in the loops, strings and junctions up to terms with fewer than `k`
fields. -/
def HasAverage (m : MatterFields D V F 𝓜) (Λ : Lattice V E) (μ : Measure G) (k : ℕ)
    (X : (E → G) → 𝓜) : Prop :=
  ∃ Y ∈ Subalgebra.toSubmodule (m.stringAlgebra Λ) ⊔ m.filt E k, ∀ (ℓ : 𝓜 →ₗ[ℂ] ℂ) (g : E → G),
    Integrable (fun h ↦ ℓ (m.twist Λ h X g)) μ ∧ ∫ h, ℓ (m.twist Λ h X g) ∂μ = ℓ (Y g)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem HasAverage.add {μ : Measure G} {k : ℕ} {X X' : (E → G) → 𝓜}
    (h : m.HasAverage Λ μ k X) (h' : m.HasAverage Λ μ k X') : m.HasAverage Λ μ k (X + X') := by
  obtain ⟨Y, hY, h⟩ := h
  obtain ⟨Y', hY', h'⟩ := h'
  refine ⟨Y + Y', add_mem hY hY', fun ℓ g ↦ ?_⟩
  have ht : ∀ a, ℓ (m.twist Λ a (X + X') g) = ℓ (m.twist Λ a X g) + ℓ (m.twist Λ a X' g) :=
    fun a ↦ by simp [twist]
  simp only [ht, Pi.add_apply, map_add]
  exact ⟨(h ℓ g).1.add (h' ℓ g).1,
    (integral_add (h ℓ g).1 (h' ℓ g).1).trans (by rw [(h ℓ g).2, (h' ℓ g).2])⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem HasAverage.smul {μ : Measure G} {k : ℕ} {X : (E → G) → 𝓜} (c : ℂ)
    (h : m.HasAverage Λ μ k X) : m.HasAverage Λ μ k (c • X) := by
  obtain ⟨Y, hY, h⟩ := h
  refine ⟨c • Y, Submodule.smul_mem _ c hY, fun ℓ g ↦ ?_⟩
  have ht : ∀ a, ℓ (m.twist Λ a (c • X) g) = c * ℓ (m.twist Λ a X g) := fun a ↦ by simp [twist]
  simp only [ht, Pi.smul_apply, map_smul, smul_eq_mul]
  exact ⟨(h ℓ g).1.const_mul c, (integral_const_mul _ _).trans (by rw [(h ℓ g).2])⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem hasAverage_zero (m : MatterFields D V F 𝓜) (Λ : Lattice V E) (μ : Measure G) (k : ℕ) :
    m.HasAverage Λ μ k 0 :=
  ⟨0, zero_mem _, fun ℓ g ↦ by simp [twist]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem HasAverage.mono {μ : Measure G} {j k : ℕ} (hjk : j ≤ k) {X : (E → G) → 𝓜}
    (h : m.HasAverage Λ μ j X) : m.HasAverage Λ μ k X := by
  obtain ⟨Y, hY, h⟩ := h
  exact ⟨Y, sup_le_sup_left (m.filt_mono hjk) _ hY, h⟩

/-- **The average of a monomial.** -/
theorem hasAverage_monomial (hD : Continuous D)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) (μ : Measure G)
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {L A C : Type} [Fintype L] [Fintype A] [Fintype C]
    [DecidableEq L] [DecidableEq A] [DecidableEq C] {d : ℕ} {r : V}
    {M : L → (E → G) → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ l, IsTransport D Λ r r (M l)) {uA : A → (E → G) → Fin N → 𝓜}
    (hA : ∀ α, m.IsAnnihilationAt Λ r (uA α)) {uC : C → (E → G) → Fin N → 𝓜}
    (hC : ∀ β, m.IsCreationAt Λ r (uC β)) (pos : A ⊕ C ≃ Fin d) (a : L ⊕ A → Fin N)
    (b : L ⊕ C → Fin N) : m.HasAverage Λ μ d (monomial M uA uC pos a b) := by
  let Q : (T : Type) → [Fintype T] → G → Matrix (T → Fin N) (T → Fin N) ℂ :=
    fun T _ k ↦ piKronecker fun _ : T ↦ D k
  have hQc : ∀ (T : Type) [Fintype T] (x y), Continuous fun k ↦ Q T k x y := fun T _ x y ↦ by
    simp only [Q, piKronecker_apply]
    exact continuous_finsetProd _ fun i _ ↦ hD.matrix_elem (x i) (y i)
  have hQm : ∀ (T : Type) [Fintype T] [DecidableEq T] (h k), Q T (h * k) = Q T h * Q T k :=
    fun T _ _ h k ↦ by
      simp only [Q, map_mul]
      exact (piKronecker_mul _ _).symm
  let T : Matrix (L ⊕ C → Fin N) (L ⊕ A → Fin N) ℂ :=
    Matrix.of fun y x ↦ ∫ k, Q (L ⊕ C) k y b * Q (L ⊕ A) k⁻¹ a x ∂μ
  have hint : ∀ y x, Integrable (fun k ↦ Q (L ⊕ C) k y b * Q (L ⊕ A) k⁻¹ a x) μ := fun y x ↦
    ((hQc (L ⊕ C) y b).mul ((hQc (L ⊕ A) a x).comp continuous_inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hT : ∀ h : G, piKronecker (fun _ : L ⊕ C ↦ D h) * T =
      T * piKronecker fun _ : L ⊕ A ↦ D h := by
    intro h
    ext y x
    have h1 : (Q (L ⊕ C) h * T) y x = ∫ k, Q (L ⊕ C) (h * k) y b * Q (L ⊕ A) k⁻¹ a x ∂μ := by
      simp only [Matrix.mul_apply, T, Matrix.of_apply, ← integral_const_mul]
      rw [← integral_finsetSum _ fun y' _ ↦ (hint y' x).const_mul _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      simp only [hQm, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    have h2 : (T * Q (L ⊕ A) h) y x =
        ∫ k, Q (L ⊕ C) k y b * Q (L ⊕ A) (k⁻¹ * h) a x ∂μ := by
      simp only [Matrix.mul_apply, T, Matrix.of_apply, ← integral_mul_const]
      rw [← integral_finsetSum _ fun x' _ ↦ (hint y x').mul_const _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      simp only [hQm, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    change (Q (L ⊕ C) h * T) y x = (T * Q (L ⊕ A) h) y x
    rw [h1, h2, ← integral_mul_left_eq_self
      (fun k ↦ Q (L ⊕ C) k y b * Q (L ⊕ A) (k⁻¹ * h) a x) h]
    simp [_root_.mul_inv_rev]
  refine ⟨_, sum_intertwiner_smul_monomial_mem hSU hM hA hC pos hT, fun ℓ g ↦ ?_⟩
  have ht : ∀ k, ℓ (m.twist Λ k (monomial M uA uC pos a b) g) = ∑ x, ∑ y,
      Q (L ⊕ C) k y b * Q (L ⊕ A) k⁻¹ a x * ℓ (monomial M uA uC pos x y g) := fun k ↦ by
    rw [twist_monomial hM hA hC]
    simp [Q]
  simp only [ht]
  refine ⟨integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
    (hint y x).mul_const _, ?_⟩
  rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ (hint y x).mul_const _,
    map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun y _ ↦ (hint y x).mul_const _, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_mul_const, map_smul]
  rfl

end Average

/-! ### Gauge fixing on a connected lattice -/

section GaugeFixing

variable {r : V} (q : ∀ x, Λ.Path r x)

/-- The gauge transformation by the holonomies of the paths `q` from the root. -/
def rootGauge (g : E → G) : V → G := fun x ↦ (q x).holonomy g

/-- A function of links and matter transformed so that the holonomies along the paths `q` are
removed. -/
def fixGauge (m : MatterFields D V F 𝓜) (X : (E → G) → 𝓜) (g : E → G) : 𝓜 :=
  m.act (rootGauge q g)⁻¹ (X (gaugeAct (Λ := Λ) (rootGauge q g) g))

/-- The links of the gauge-fixed configuration are holonomies of closed paths at the root. -/
theorem polynomial_fixGauge_mem {f : (E → G) → ℂ} (hf : f ∈ polynomialAlgebra D E) :
    (fun g ↦ f (gaugeAct (Λ := Λ) (rootGauge q g) g)) ∈
      Algebra.adjoin ℂ {f | ∃ (M : (E → G) → Matrix (Fin N) (Fin N) ℂ) (a b : Fin N),
        IsTransport D Λ r r M ∧ f = fun g ↦ M g a b} := by
  have hp : ∀ e : E, ∃ p : Λ.Path r r, ∀ g : E → G,
      gaugeAct (Λ := Λ) (rootGauge q g) g e = p.holonomy g := fun e ↦
    ⟨((q (Λ.src e)).append (.forward e (.nil _))).append (q (Λ.dst e)).reverse, fun g ↦ by
      simp [gaugeAct, rootGauge, Lattice.Path.holonomy_append, Lattice.Path.holonomy_reverse,
        Lattice.Path.holonomy]⟩
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨e, a, b, hf⟩ := hf
    obtain ⟨p, hp⟩ := hp e
    refine Algebra.subset_adjoin ?_
    rcases hf with rfl | rfl
    · exact ⟨fun g ↦ D (p.holonomy g), a, b, ⟨p, fun _ ↦ rfl⟩, funext fun g ↦
        congrArg (fun h ↦ D h a b) (hp g)⟩
    · exact ⟨fun g ↦ D (p.reverse.holonomy g), a, b, ⟨p.reverse, fun _ ↦ rfl⟩, funext fun g ↦
        congrArg (fun h ↦ D h a b) (by rw [hp, Lattice.Path.holonomy_reverse])⟩
  | algebraMap c => exact algebraMap_mem _ c
  | add f f' _ _ h h' => exact add_mem h h'
  | mul f f' _ _ h h' => exact mul_mem h h'

/-- A component of a field in the gauge-fixed configuration is a component of a field transported
to the root. -/
theorem exists_act_rootGauge_eq (m : MatterFields D V F 𝓜) {w : 𝓜} (hw : w ∈ m.components) :
    ∃ (u : (E → G) → Fin N → 𝓜) (c : Fin N),
      (m.IsAnnihilationAt Λ r u ∨ m.IsCreationAt Λ r u) ∧
        ∀ g : E → G, m.act (rootGauge q g)⁻¹ w = u g c := by
  rcases hw with ⟨⟨f, c⟩, rfl⟩ | ⟨⟨f, c⟩, rfl⟩
  · refine ⟨fun g a ↦ ∑ b, D ((q (m.loc f)).holonomy g) a b • m.ψ f b, c,
      .inl ⟨f, _, ⟨q (m.loc f), fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun g ↦ ?_⟩
    simp [Function.uncurry, m.act_ψ, rootGauge]
  · refine ⟨fun g a ↦ ∑ b, D ((q (m.loc f)).reverse.holonomy g) b a • m.ψdag f b, c,
      .inr ⟨f, _, ⟨(q (m.loc f)).reverse, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun g ↦ ?_⟩
    simp [Function.uncurry, m.act_ψdag, rootGauge, Lattice.Path.holonomy_reverse]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- A polynomial with at most `k` fields has, after gauge fixing, an average that is a polynomial
in the loops, strings and junctions up to terms with fewer than `k` fields. -/
theorem hasAverage_fixGauge (hD : Continuous D)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) (μ : Measure G)
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {k : ℕ} {X : (E → G) → 𝓜}
    (hX : X ∈ m.filt E (k + 1)) : m.HasAverage Λ μ k (m.fixGauge q X) := by
  classical
  induction hX using Submodule.span_induction with
  | zero =>
    convert hasAverage_zero m Λ μ k using 1
    funext g
    simp [fixGauge]
  | add X X' _ _ h h' =>
    convert h.add h' using 1
    funext g
    simp [fixGauge]
  | smul c X _ h =>
    convert h.smul c using 1
    funext g
    simp [fixGauge]
  | mem X hX =>
    obtain ⟨f, hf, l, hl, hlt, rfl⟩ := hX
    have hfix : m.fixGauge q (fun g ↦ f g • l.prod) = fun g ↦
        f (gaugeAct (Λ := Λ) (rootGauge q g) g) • m.act (rootGauge q g)⁻¹ l.prod := by
      funext g
      simp [fixGauge]
    rw [hfix]
    have key : ∀ f' ∈ Algebra.adjoin ℂ {f | ∃ (M : (E → G) → Matrix (Fin N) (Fin N) ℂ)
        (a b : Fin N), IsTransport D Λ r r M ∧ f = fun g ↦ M g a b},
        m.HasAverage Λ μ k fun g ↦ f' g • m.act (rootGauge q g)⁻¹ l.prod := by
      intro f' hf'
      rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hf'
      induction hf' using Submodule.span_induction with
      | zero =>
        convert hasAverage_zero m Λ μ k using 1
        funext g
        simp
      | add f₁ f₂ _ _ h h' =>
        convert h.add h' using 1
        funext g
        simp [add_smul]
      | smul c f₁ _ h =>
        convert h.smul c using 1
        funext g
        simp [mul_smul]
      | mem f₁ hf₁ =>
        obtain ⟨lf, hlf, rfl⟩ := Submonoid.exists_list_of_mem_closure hf₁
        choose M a b hM hlM using fun i : Fin lf.length ↦ hlf _ (lf.get_mem i)
        choose u c hu hlu using fun j : Fin l.length ↦
          exists_act_rootGauge_eq q m (hl _ (l.get_mem j))
        let p : Fin l.length → Prop := fun j ↦ m.IsAnnihilationAt Λ r (u j)
        have hav := hasAverage_monomial (m := m) (L := Fin lf.length) (A := {j // p j})
          (C := {j // ¬ p j}) hD hSU μ hM (uA := fun j ↦ u j) (fun j ↦ j.2) (uC := fun j ↦ u j)
          (fun j ↦ (hu j).resolve_left j.2) (Equiv.sumCompl p) (Sum.elim a fun j ↦ c j)
          (Sum.elim b fun j ↦ c j)
        convert hav.mono (Nat.lt_succ_iff.mp hlt) using 1
        funext g
        have h1 : lf.prod g = ∏ i, M i g (a i) (b i) := by
          have h : lf.prod = ∏ i : Fin lf.length, lf.get i := by
            rw [← List.prod_ofFn, List.ofFn_get]
          rw [h, Finset.prod_apply]
          exact Finset.prod_congr rfl fun i _ ↦ congrFun (hlM i) g
        have h2 : m.act (rootGauge q g)⁻¹ l.prod = (List.ofFn fun j ↦ u j g (c j)).prod := by
          conv_lhs => rw [← List.ofFn_get l]
          rw [map_list_prod, List.map_ofFn]
          congr 2
          funext j
          exact hlu j g
        rw [h1, h2, monomial]
        congr 3
        funext j
        obtain ⟨i, rfl⟩ := (Equiv.sumCompl p).surjective j
        rw [Equiv.symm_apply_apply]
        cases i <;> rfl
    exact key _ (polynomial_fixGauge_mem q hf)

end GaugeFixing

/-! ### Gauge invariance of the loops, strings and junctions -/

/-- A function of links and matter is gauge invariant: transforming the matter is the same as
transforming the links. -/
def IsGaugeInvariant (m : MatterFields D V F 𝓜) (Λ : Lattice V E) (X : (E → G) → 𝓜) : Prop :=
  ∀ (k : V → G) (g : E → G), m.act k (X g) = X (gaugeAct (Λ := Λ) k g)

/-- The determinant tensor contracts multiplets to an invariant of `SU(N)`. -/
theorem sum_detTensor_smul_prod {U : Matrix (Fin N) (Fin N) ℂ} (hU : U.det = 1)
    {v w : Fin N → Fin N → 𝓜} (h : ∀ i a, v i a = ∑ b, U b a • w i b) :
    ∑ e : Fin N → Fin N, detTensor e • (List.ofFn fun i ↦ v i (e i)).prod =
      ∑ e : Fin N → Fin N, detTensor e • (List.ofFn fun i ↦ w i (e i)).prod := by
  have h1 : ∀ e : Fin N → Fin N, (List.ofFn fun i ↦ v i (e i)).prod =
      ∑ e' : Fin N → Fin N, (∏ i, U (e' i) (e i)) • (List.ofFn fun i ↦ w i (e' i)).prod := by
    intro e
    simp only [h]
    refine ((MultilinearMap.mkPiAlgebraFin ℂ N 𝓜).map_sum fun i b ↦ U b (e i) • w i b).trans ?_
    exact Finset.sum_congr rfl fun e' _ ↦ (MultilinearMap.mkPiAlgebraFin ℂ N 𝓜).map_smul_univ _ _
  simp only [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [mul_comm (detTensor _)]
  rw [sum_prod_mul_detTensor, hU, one_mul]

theorem isGaugeInvariant_string {f f' : F} (p : Λ.Path (m.loc f) (m.loc f')) :
    m.IsGaugeInvariant Λ (m.string Λ p) := by
  intro k g
  simp only [string, map_sum, map_smul, map_mul, m.act_ψ, m.act_ψdag, holonomy_gaugeAct,
    Finset.sum_mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  have h : ∀ t : Fin N → Fin N → Fin N → Fin N → 𝓜,
      ∑ a, ∑ b, ∑ c, ∑ d, t a b c d = ∑ c, ∑ d, ∑ b, ∑ a, t a b c d := fun t ↦ by
    calc _ = ∑ a, ∑ c, ∑ b, ∑ d, t a b c d := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ d, t a b c d := Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ d, ∑ b, t a b c d := Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ d, ∑ a, ∑ b, t a b c d := Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
  rw [h]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

theorem isGaugeInvariant_creationJunction (hdet : ∀ g, (D g).det = 1) {r : V} (f : Fin N → F)
    (p : ∀ i, Λ.Path (m.loc (f i)) r) : m.IsGaugeInvariant Λ (m.creationJunction Λ f p) := by
  intro k g
  simp only [creationJunction, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def,
    m.act_ψdag]
  refine sum_detTensor_smul_prod (hdet (k r)) (v := fun i a ↦ ∑ b, D ((p i).holonomy g) b a •
    ∑ c, D (k (m.loc (f i))) c b • m.ψdag (f i) c)
    (w := fun i a ↦ ∑ b, D ((p i).holonomy (gaugeAct (Λ := Λ) k g)) b a • m.ψdag (f i) b)
    fun i a ↦ ?_
  have h : D (k (m.loc (f i))) * D ((p i).holonomy g) =
      D ((p i).holonomy (gaugeAct (Λ := Λ) k g)) * D (k r) := by
    simp only [holonomy_gaugeAct, ← map_mul, inv_mul_cancel_right]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  have := congrFun (congrFun h c) a
  rw [Matrix.mul_apply, Matrix.mul_apply] at this
  simp only [mul_comm] at this ⊢
  rw [this]

theorem isGaugeInvariant_annihilationJunction (hdet : ∀ g, (D g).det = 1) {r : V}
    (f : Fin N → F) (p : ∀ i, Λ.Path r (m.loc (f i))) :
    m.IsGaugeInvariant Λ (m.annihilationJunction Λ f p) := by
  intro k g
  simp only [annihilationJunction, map_sum, map_smul, map_list_prod, List.map_ofFn,
    Function.comp_def, m.act_ψ]
  refine sum_detTensor_smul_prod (U := (D (k r)⁻¹)ᵀ) (by rw [det_transpose, hdet])
    (v := fun i a ↦ ∑ b, D ((p i).holonomy g) a b •
      ∑ c, D (k (m.loc (f i)))⁻¹ b c • m.ψ (f i) c)
    (w := fun i a ↦ ∑ b, D ((p i).holonomy (gaugeAct (Λ := Λ) k g)) a b • m.ψ (f i) b)
    fun i a ↦ ?_
  have h : D ((p i).holonomy g) * D (k (m.loc (f i)))⁻¹ =
      D (k r)⁻¹ * D ((p i).holonomy (gaugeAct (Λ := Λ) k g)) := by
    simp only [holonomy_gaugeAct, ← map_mul, mul_assoc, inv_mul_cancel_left]
  simp only [Finset.smul_sum, smul_smul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  have := congrFun (congrFun h a) c
  rw [Matrix.mul_apply, Matrix.mul_apply] at this
  rw [this]

/-- The polynomials in the loops, strings and junctions are gauge invariant. -/
theorem isGaugeInvariant_of_mem_stringAlgebra (hdet : ∀ g, (D g).det = 1) {X : (E → G) → 𝓜}
    (hX : X ∈ m.stringAlgebra Λ) : m.IsGaugeInvariant Λ X := by
  induction hX using Algebra.adjoin_induction with
  | mem X hX =>
    rcases hX with ((⟨x, p, rfl⟩ | ⟨f, f', p, rfl⟩) | ⟨r, f, p, rfl⟩) | ⟨r, f, p, rfl⟩
    · intro k g
      rw [AlgHom.commutes]
      exact congrArg _ (apply_gaugeAct_of_mem_loopAlgebra
        (Algebra.subset_adjoin ⟨x, p, rfl⟩ : _ ∈ loopAlgebra D Λ) k g).symm
    · exact isGaugeInvariant_string p
    · exact isGaugeInvariant_creationJunction hdet f p
    · exact isGaugeInvariant_annihilationJunction hdet f p
  | algebraMap c => exact fun k g ↦ (m.act k).commutes c
  | add X Y _ _ h h' => exact fun k g ↦ by rw [Pi.add_apply, map_add, h, h', Pi.add_apply]
  | mul X Y _ _ h h' => exact fun k g ↦ by rw [Pi.mul_apply, map_mul, h, h', Pi.mul_apply]

/-- The loops, strings and junctions are polynomials in the links and the fields. -/
theorem stringAlgebra_le_fieldAlgebra : m.stringAlgebra Λ ≤ m.fieldAlgebra E := by
  have hlink : ∀ {w : (E → G) → ℂ}, w ∈ polynomialAlgebra D E → ∀ {X : (E → G) → 𝓜},
      X ∈ m.fieldAlgebra E → (fun g ↦ w g • X g) ∈ m.fieldAlgebra E := fun {w} hw {X} hX ↦ by
    have h1 : (fun g ↦ algebraMap ℂ 𝓜 (w g)) ∈ m.fieldAlgebra E :=
      Algebra.subset_adjoin (.inl ⟨w, hw, rfl⟩)
    convert (m.fieldAlgebra E).mul_mem h1 hX using 1
    funext g
    simp [Algebra.smul_def]
  have hfield : ∀ {u : 𝓜}, u ∈ m.components → (fun _ : E → G ↦ u) ∈ m.fieldAlgebra E :=
    fun hu ↦ Algebra.subset_adjoin (.inr ⟨_, hu, rfl⟩)
  have hsum : ∀ {ι : Type} [Fintype ι] (X : ι → (E → G) → 𝓜), (∀ i, X i ∈ m.fieldAlgebra E) →
      (fun g ↦ ∑ i, X i g) ∈ m.fieldAlgebra E := fun X hX ↦ by
    convert sum_mem fun i (_ : i ∈ Finset.univ) ↦ hX i using 1
    funext g
    simp
  have hjunc : ∀ X : Fin N → Fin N → (E → G) → 𝓜, (∀ i a, X i a ∈ m.fieldAlgebra E) →
      (fun g ↦ ∑ e : Fin N → Fin N, detTensor e • (List.ofFn fun i ↦ X i (e i) g).prod) ∈
        m.fieldAlgebra E := fun X hX ↦ by
    refine hsum (fun e g ↦ detTensor e • (List.ofFn fun i ↦ X i (e i) g).prod) fun e ↦ ?_
    convert Subalgebra.smul_mem _ (list_prod_mem (l := List.ofFn fun i ↦ X i (e i)) fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hX _ _) (detTensor e) using 1
    funext g
    rw [Pi.smul_apply, list_prod_apply, List.map_ofFn]
    rfl
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨x, p, rfl⟩ | ⟨f, f', p, rfl⟩) | ⟨r, f, p, rfl⟩) | ⟨r, f, p, rfl⟩)
  · exact Algebra.subset_adjoin (.inl ⟨_, loopAlgebra_le_polynomialAlgebra
      (Algebra.subset_adjoin ⟨x, p, rfl⟩), rfl⟩)
  · exact hsum _ fun a ↦ hsum _ fun b ↦ hlink (holonomy_mem_polynomialAlgebra p a b)
      ((m.fieldAlgebra E).mul_mem (hfield (m.ψdag_mem_components f a))
        (hfield (m.ψ_mem_components f' b)))
  · exact hjunc (fun i a g ↦ ∑ b, D ((p i).holonomy g) b a • m.ψdag (f i) b) fun i a ↦
      hsum _ fun b ↦ hlink (holonomy_mem_polynomialAlgebra (p i) b a)
        (hfield (m.ψdag_mem_components _ b))
  · exact hjunc (fun i a g ↦ ∑ b, D ((p i).holonomy g) a b • m.ψ (f i) b) fun i a ↦
      hsum _ fun b ↦ hlink (holonomy_mem_polynomialAlgebra (p i) a b)
        (hfield (m.ψ_mem_components _ b))

/-! ### The generation theorem -/

section Generation

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem mem_stringAlgebra_of_mem_filt (hD : Continuous D) (hdet : ∀ g, (D g).det = 1)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) {r : V}
    (q : ∀ x, Λ.Path r x) (k : ℕ) : ∀ {X : (E → G) → 𝓜}, X ∈ m.filt E k →
      m.IsGaugeInvariant Λ X → X ∈ m.stringAlgebra Λ := by
  induction k with
  | zero =>
    intro X hX _
    have : m.filt E 0 = ⊥ := by
      refine (Submodule.span_eq_bot).mpr ?_
      rintro _ ⟨_, _, _, _, h, _⟩
      exact absurd h (Nat.not_lt_zero _)
    rw [this, Submodule.mem_bot] at hX
    rw [hX]
    exact zero_mem _
  | succ k ih =>
    intro X hX hinv
    let _ : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    let μ : Measure G := Measure.haarMeasure ⊤
    have hμ : IsProbabilityMeasure μ := ⟨by
      have h := Measure.haarMeasure_self (G := G) (K₀ := ⊤)
      rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩
    obtain ⟨Y, hY, hav⟩ := hasAverage_fixGauge q hD hSU μ hX
    have hfix : m.fixGauge q X = X := by
      funext g
      rw [fixGauge, hinv, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
    have htw : ∀ h g, m.twist Λ h X g = X g := fun h g ↦ by
      rw [twist, hinv, gaugeAct_gaugeAct]
      have : (fun _ : V ↦ h) * (fun _ ↦ h⁻¹) = 1 := by
        funext x
        simp
      rw [this, gaugeAct_one]
    have hXY : X = Y := by
      funext g
      refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ ↦ ?_)
      have h := (hav ℓ g).2
      rw [hfix] at h
      simp only [htw, integral_const, probReal_univ, one_smul] at h
      rw [map_sub, h, sub_self]
    rw [← hXY] at hY
    obtain ⟨S, hS, Z, hZ, hSZ⟩ := Submodule.mem_sup.mp hY
    have hZ' : m.IsGaugeInvariant Λ Z := fun a g ↦ by
      have h1 := hinv a g
      have h2 := isGaugeInvariant_of_mem_stringAlgebra hdet hS a g
      rw [← hSZ, Pi.add_apply, map_add, h2, Pi.add_apply] at h1
      exact add_left_cancel h1
    rw [← hSZ]
    exact add_mem hS (ih hZ hZ')

/-- **The Wilson loops, the strings and the junctions of `N` strings generate the gauge-invariant
polynomials in the links and the matter fields** (the corrected form of arXiv:1503.02312,
lines 807–812, which omits the junctions). For a compact group with a continuous representation
`D` onto `SU(N)`, on a connected lattice, finite or infinite, with bosonic or fermionic matter: a
function of the links with values in the matter operators that is a polynomial in the matrix
elements of the `D(g_e)` and `D(g_e)⁻¹` and in the creation and annihilation multiplets is gauge
invariant if and only if it is a polynomial in the traces `tr D(hol_p g)`, the strings
`ψ†_x D(hol_p g) ψ_y` and the junctions. -/
theorem mem_stringAlgebra_iff (hD : Continuous D) (hdet : ∀ g, (D g).det = 1)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U)
    (hconn : ∀ x y, Nonempty (Λ.Path x y)) [hV : Nonempty V] (X : (E → G) → 𝓜) :
    X ∈ m.stringAlgebra Λ ↔ X ∈ m.fieldAlgebra E ∧ m.IsGaugeInvariant Λ X := by
  refine ⟨fun h ↦ ⟨stringAlgebra_le_fieldAlgebra h,
    isGaugeInvariant_of_mem_stringAlgebra hdet h⟩, fun ⟨h, hinv⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := m.exists_mem_filt h
  exact mem_stringAlgebra_of_mem_filt hD hdet hSU
    (fun x ↦ Classical.choice (hconn hV.some x)) k hk hinv

/-- **`SU(N)`**: the case of the fundamental representation. -/
theorem mem_stringAlgebra_specialUnitaryGroup_iff
    (m : MatterFields (specialUnitaryGroup (Fin N) ℂ).subtype V F 𝓜)
    (hconn : ∀ x y, Nonempty (Λ.Path x y)) [Nonempty V]
    (X : (E → specialUnitaryGroup (Fin N) ℂ) → 𝓜) :
    X ∈ m.stringAlgebra Λ ↔ X ∈ m.fieldAlgebra E ∧ m.IsGaugeInvariant Λ X :=
  mem_stringAlgebra_iff continuous_subtype_val
    (fun g ↦ (mem_specialUnitaryGroup_iff.mp g.2).2) (fun U hU ↦ ⟨⟨U, hU⟩, rfl⟩) hconn X

end Generation

end MatterFields

end LGT
