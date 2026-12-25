/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterLattice
import LGTLean.Models.YangMills.MatterSitesGauss

/-!
# The electric energy of a link in a translation-invariant gauge theory with a gap

Let `H` be the Hamiltonian of a compact matrix group with matter on a finite lattice
(`LGTLean/Models/YangMills/MatterLattice.lean`), and let `Ω` be a gauge-invariant ground state with
a gap `Δ > 0` **on the gauge-invariant states**. Let the lattice, the couplings and the matter have
a symmetry for every vertex `w`, for example the translation by `w`, such that the images of the
link `e` are different. Let there be at most `c` plaquettes and links for every vertex.

**The theorem** (`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter.mean_electric_energy_le`). If
the matter at every vertex has a gauge-invariant vector `χ_v ≠ 0`, then the mean electric energy of
the link `e` is at most

`2 (M₁ + 2 N B c) / a₀`,

with `M₁` the bound of the mass, `B` that of the other couplings, `a₀ > 0` the least electric
coupling, and `N` the dimension of the representation of the link variables. **The bound does not
depend on the size of the lattice or on `Δ`.**

*Proof.* The gap makes `Ω` invariant under the symmetries, up to a phase
(`LGT.FluxTail.IsGappedGroundStateOn.exists_map_eq_smul`), so all images of `e` have the same mean
energy, and it is at most the total electric energy divided by `a₀ |V|`. The state without flux on
the links and with `χ_v` at the vertices is gauge invariant, so the ground state energy is at most
`(M₁ + 2 N B c) |V|`; and the bounded terms and the mass contribute at least `-(M₁ + 2 N B c) |V|`
to the energy of `Ω`.

**Any interaction** (`LGT.YangMills.MatterLattice.mean_electric_energy_le_of_norm_comp`). The proof
uses only the norm of the interaction and the invariance of the probabilities `|Ω(k)|²`, which holds
for every symmetry that is a permutation of the sites times a phase
(`LGT.YangMills.MatterLattice.norm_comp_eq_of_symmetry`). So it covers fermions, see
`LGTLean/Models/YangMills/FermionTranslation.lean`.

**A larger unit cell**
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter.mean_electric_energy_le_of_cells`). If there is
only one symmetry for `q` vertices, as for couplings with a period, the bound has the additional
factor `q`. The theorem above is the case `q = 1`.

**The hypothesis on the matter.** It holds for the theory without matter and if a vertex may be
empty. It cannot be dropped in this argument: for `SU(2)` with one spin `1/2` at every vertex no
state without flux is gauge invariant, and on a lattice with an odd number of vertices there is no
gauge-invariant state at all, as the element `-1` of the centre shows.
-/

open ManyBody LGT.LocalCutoff LGT.FluxTail
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype Pq] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ}
  {a₀ a₁ B M₁ : ℝ} {ev : κ → ℝ} {o : κ} {μ₀ : m} {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}

/-- The sets of the configurations with electric energies of at most `j` at every site. -/
def energyBox (E V : Type*) (m : Type*) (ev : κ → ℝ) (j : ℕ) : Set (E ⊕ V → κ × m) :=
  {k | ∀ s, ev (k s).1 ≤ j}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem finite_energyBox [Finite V] [Finite E] [Finite m] (hfin : ∀ r, {k | ev k ≤ r}.Finite)
    (j : ℕ) :
    (energyBox E V m ev j).Finite := by
  refine Set.Finite.pi' (t := fun _ : E ⊕ V ↦ {x : κ × m | ev x.1 ≤ j}) fun _ ↦ ?_
  exact ((hfin j).prod Set.finite_univ).subset fun x hx ↦ ⟨hx, Set.mem_univ _⟩

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem monotone_energyBox : Monotone (energyBox E V m ev) := fun _ _ h _ hk s ↦
  (hk s).trans (Nat.cast_le.2 h)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem exists_mem_energyBox [Finite V] [Finite E] (hev : ∀ k, 0 ≤ ev k) (k : E ⊕ V → κ × m) :
    ∃ j, k ∈ energyBox E V m ev j := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  obtain ⟨j, hj⟩ := exists_nat_ge (∑ s, ev (k s).1)
  exact ⟨j, fun s ↦ (Finset.single_le_sum (f := fun s ↦ ev (k s).1) (fun s _ ↦ hev _)
    (Finset.mem_univ s)).trans hj⟩

/-- **The restriction of a physical state to the configurations with bounded electric energies is
physical.** -/
theorem cut_energyBox_mem_physicalSubspace (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (j : ℕ) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    cut (energyBox E V m ev j) ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨fun g ↦ ?_, fun k s hk ↦ ?_⟩
  · rw [← cut_box_gaugeL2 hl hr hM hT hev g (fun k k' h ↦ forall_congr' fun s ↦ by rw [h]) ψ,
      hψ.1]
  · by_cases h : k ∈ energyBox E V m ev j
    · rw [cut_apply_of_mem h, hψ.2 k s hk]
    · rw [cut_apply_of_notMem h]

/-! ### The trial state -/

/-- The factors of the trial state: `o` and the idle state on a link, the idle state and `χ_v` at a
vertex. -/
def trialFactor (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (o : κ) (μ₀ : m)
    (χ : V → Mm) : E ⊕ V → Space D ⊗[ℂ] Mm :=
  Sum.elim (fun _ ↦ b o ⊗ₜ[ℂ] bm μ₀) fun v ↦ b o ⊗ₜ[ℂ] χ v

/-- **The trial state** without flux on the links and with the matter in the states `χ_v`. -/
def trialState (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (o : κ) (μ₀ : m)
    (χ : V → Mm) : ConfigL2 (E ⊕ V) (κ × m) :=
  productState (b.tensorProduct bm) (trialFactor b bm o μ₀ χ)

omit [DecidableEq V] [DecidableEq E] in
theorem trialState_ne_zero {χ : V → Mm} (hχ : ∀ v, χ v ≠ 0) :
    (trialState b bm o μ₀ χ : ConfigL2 (E ⊕ V) (κ × m)) ≠ 0 := by
  refine productState_ne_zero _ fun s h0 ↦ ?_
  have key : ∀ y : Mm, y ≠ 0 → b o ⊗ₜ[ℂ] y ≠ 0 := fun y hy h0 ↦ by
    obtain ⟨μ, hμ⟩ : ∃ μ, bm.repr y μ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy (bm.repr.injective (by rw [map_zero]; exact Finsupp.ext hcon))
    have h1 := Module.Basis.tensorProduct_repr_tmul_apply b bm (b o) y o μ
    rw [h0, LinearEquiv.map_zero, b.repr_self, Finsupp.single_eq_same] at h1
    exact hμ (by simpa using h1.symm)
  rcases s with e | v
  exacts [key _ (bm.ne_zero μ₀) h0, key _ (hχ v) h0]

omit [DecidableEq V] [DecidableEq E] in
theorem finite_support_trialState (χ : V → Mm) :
    (Function.support (trialState b bm o μ₀ χ : ConfigL2 (E ⊕ V) (κ × m))).Finite := by
  rw [trialState]
  exact finite_support_coe_productState _ _

omit [DecidableEq V] [DecidableEq E] in
/-- The configurations of the trial state. -/
theorem eq_of_trialState_ne_zero {χ : V → Mm} {k : E ⊕ V → κ × m}
    (hk : (trialState b bm o μ₀ χ : ConfigL2 (E ⊕ V) (κ × m)) k ≠ 0) :
    (∀ s, (k s).1 = o) ∧ ∀ e, (k (.inl e)).2 = μ₀ := by
  have h1 (s) := Finset.prod_ne_zero_iff.1 hk s (Finset.mem_univ s)
  constructor
  · intro s
    by_contra h0
    refine h1 s ?_
    have h2 (y : Mm) : (b.tensorProduct bm).repr (b o ⊗ₜ[ℂ] y) (k s) = 0 := by
      rw [← Prod.mk.eta (p := k s), Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self,
        Finsupp.single_eq_of_ne h0]
      simp
    rcases s with e | v
    exacts [h2 _, h2 _]
  · intro e
    by_contra h0
    refine h1 (.inl e) ?_
    change (b.tensorProduct bm).repr (b o ⊗ₜ[ℂ] bm μ₀) (k (.inl e)) = 0
    rw [← Prod.mk.eta (p := k (.inl e)), Module.Basis.tensorProduct_repr_tmul_apply, bm.repr_self,
      Finsupp.single_eq_of_ne h0]
    simp

/-- **The trial state is physical**, if the `χ_v` are gauge invariant. -/
theorem trialState_mem_physicalSubspace (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v))
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r) {χ : V → Mm}
    (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v) :
    trialState b bm o μ₀ χ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨fun g ↦ ?_, fun k s hk ↦ ?_⟩
  · have h1 (g h : V → G) (hgh : g * h = 1) (s : E ⊕ V) :
        gaugeFactor Λ matter g s * gaugeFactor Λ matter h s = 1 := by
      rw [← Pi.mul_apply, ← gaugeFactor_mul, hgh, gaugeFactor_one, Pi.one_apply]
    refine (isSiteProduct_gauge g).extendL2_productState (isSiteProduct_gauge g⁻¹)
      (isAdjoint_gaugeFactor hl hr hM g) (h1 _ _ (inv_mul_cancel g)) (h1 _ _ (mul_inv_cancel g))
      fun s ↦ ?_
    rcases s with e | v
    · obtain ⟨r, hr⟩ := ho
      change (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b o) ⊗ₜ[ℂ] bm μ₀ =
        b o ⊗ₜ[ℂ] bm μ₀
      congr 1
      rw [hr]
      exact RepFunctions.ext fun x ↦ rfl
    · change b o ⊗ₜ[ℂ] ((matter v).charge (g v)).val (χ v) = b o ⊗ₜ[ℂ] χ v
      rw [hχ]
  · by_contra h0
    obtain ⟨h1, h2⟩ := eq_of_trialState_ne_zero h0
    refine hk ?_
    rcases s with e | v
    · simp only [idleValue, Sum.elim_inl, ite_eq_left (h2 e)]
    · simp only [idleValue, Sum.elim_inr, ite_eq_left (h1 (.inr v))]

/-! ### The mean energy -/

/-- **The mean electric energy of a link from the invariance of the probabilities.** Let `Ω` be a
ground state of `Σ_e a_e E_e² + Σ_v M_v + S` with a gap on the physical states, where `S` is any
self-adjoint operator of norm at most `s |V|`. Let the probabilities `|Ω(k)|²` be invariant under
a family `w ∈ W` of permutations of the vertices and links, with `|V| ≤ q |W|` and such that the
images of the link `e` are different. If there are gauge-invariant vectors `χ_v ≠ 0`, the mean
electric energy of `e` is at most `2 q (M₁ + s) / a₀`. The matter may be fermions: their strings
are in `S` only. -/
theorem mean_electric_energy_le_of_norm_comp [Finite m] {W : Type*} [Fintype W]
    (hae : ∀ e, a₀ ≤ a e) (hMb : ∀ v μ, |M v μ| ≤ M₁) (hM : ∀ v, IsUnitaryMatter bm (matter v))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r) (hev0 : ev o = 0) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (ha₀ : 0 < a₀) (hΔ : 0 ≤ Δ)
    {χ : V → Mm} (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    {S : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} (hSs : IsSelfAdjoint S) {s : ℝ}
    (hSn : ‖S‖ ≤ s * Fintype.card V)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M) S
      Ω E₀ Δ) {σV : W → Equiv.Perm V} {σE : W → Equiv.Perm E}
    (hσ : ∀ w k, ‖Ω (k ∘ siteEquiv (σV w) (σE w))‖ = ‖Ω k‖) {q : ℝ}
    (hq : (Fintype.card V : ℝ) ≤ q * Fintype.card W)
    (e : E) (he : Function.Injective fun w ↦ σE w e) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤ 2 * q * (M₁ + s) / a₀ := by
  classical
  set K := physicalSubspace b bm Λ matter o μ₀ with hK
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨Λ.src e⟩)
  have hmass (k : E ⊕ V → κ × m) : |∑ v, M v (k (.inr v)).2| ≤ M₁ * N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun v _ ↦ hMb v _).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  -- the restrictions to finitely many configurations
  have hbox := finite_energyBox (E := E) (V := V) (m := m) hfin
  have hmono := monotone_energyBox (E := E) (V := V) (m := m) (ev := ev)
  have hex := exists_mem_energyBox (E := E) (V := V) (m := m) hevn
  have hcut (j) : cut (energyBox E V m ev j) Ω ∈ K :=
    cut_energyBox_mem_physicalSubspace hl hr hM hT hev j hΩ.mem
  -- the energy of the trial state
  have hE₀ : E₀ ≤ M₁ * N + ‖S‖ := by
    set y : ConfigL2 (E ⊕ V) (κ × m) := trialState b bm o μ₀ χ with hy
    have hy0 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 (trialState_ne_zero hχ0)) 2
    have hyf : (Function.support y).Finite := finite_support_trialState χ
    have h1 := hΩ.le_energyForm hbox hmono hex hSs hcut hΔ
      (trialState_mem_physicalSubspace hl hr hM ho hχ) hyf
    have h2 : ∑' k, latticeEnergy ev a M k * ‖y k‖ ^ 2 ≤ M₁ * N * ‖y‖ ^ 2 := by
      rw [← tsum_norm_sq, ← tsum_mul_left]
      refine (summable_diag hyf _).tsum_le_tsum (fun k ↦ ?_) ((summable_norm_sq y).mul_left _)
      by_cases hk : y k = 0
      · simp [hk]
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h3 := (eq_of_trialState_ne_zero hk).1
        simp only [latticeEnergy, h3, hev0, mul_zero, Finset.sum_const_zero, zero_add]
        exact (le_abs_self _).trans (hmass k)
    have h4 : (⟪y, S y⟫_ℂ).re ≤ ‖S‖ * ‖y‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      calc ‖y‖ * ‖S y‖ ≤ ‖y‖ * (‖S‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (S.le_opNorm y) (norm_nonneg _)
        _ = _ := by ring
    rw [energyForm] at h1
    refine le_of_mul_le_mul_right ?_ hy0
    linarith
  -- the electric energies are summable
  have hdiag := hΩ.hasSum_diag
  have helec (k : E ⊕ V → κ × m) :
      ∑ e, a e * ev (k (.inl e)).1 ≤ latticeEnergy ev a M k + M₁ * N := by
    have := neg_abs_le (∑ v, M v (k (.inr v)).2)
    have := hmass k
    rw [latticeEnergy]
    linarith
  have hnonneg (e : E) (k : E ⊕ V → κ × m) : 0 ≤ a e * ev (k (.inl e)).1 :=
    mul_nonneg (ha₀.le.trans (hae e)) (hevn _)
  have hsum' : Summable fun k ↦ (latticeEnergy ev a M k + M₁ * N) * ‖Ω k‖ ^ 2 := by
    simp only [add_mul]
    exact hdiag.summable.add ((summable_norm_sq Ω).mul_left _)
  have hsum (e : E) : Summable fun k ↦ a e * ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hnonneg e k) (sq_nonneg _)) (fun k ↦ ?_)
      hsum'
    exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun e _ ↦ hnonneg e k)
      (Finset.mem_univ e)).trans (helec k)) (sq_nonneg _)
  set w : E → ℝ := fun e ↦ ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 with hw
  have hw' (e : E) : ∑' k, a e * ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 = a e * w e := by
    rw [hw, ← tsum_mul_left]
    exact tsum_congr fun k ↦ mul_assoc _ _ _
  have hw0 (e : E) : 0 ≤ w e := tsum_nonneg fun k ↦ mul_nonneg (hevn _) (sq_nonneg _)
  -- the total electric energy
  have htotal : ∑ e, a e * w e ≤ 2 * (M₁ * N + ‖S‖) := by
    have h1 : ∑ e, a e * w e ≤ ∑' k, (latticeEnergy ev a M k + M₁ * N) * ‖Ω k‖ ^ 2 := by
      simp only [← hw']
      rw [← Summable.tsum_finsetSum fun e _ ↦ hsum e]
      refine (summable_sum fun e _ ↦ hsum e).tsum_le_tsum (fun k ↦ ?_) hsum'
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (helec k) (sq_nonneg _)
    have h2 : ∑' k, (latticeEnergy ev a M k + M₁ * N) * ‖Ω k‖ ^ 2 =
        E₀ - (⟪Ω, S Ω⟫_ℂ).re + M₁ * N := by
      simp only [add_mul]
      rw [hdiag.summable.tsum_add ((summable_norm_sq Ω).mul_left _), hdiag.tsum_eq, tsum_mul_left,
        tsum_norm_sq, hΩ.norm_eq_one, one_pow, mul_one]
    have h3 : -(⟪Ω, S Ω⟫_ℂ).re ≤ ‖S‖ := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans ?_))
      rw [hΩ.norm_eq_one, one_mul]
      simpa [hΩ.norm_eq_one] using S.le_opNorm Ω
    linarith
  -- all images of `e` have the same mean energy
  have hinv (v : W) : w (σE v e) = w e := by
    have h3 := tsum_mul_norm_sq_relabelL2 (siteEquiv (σV v) (σE v))
      (fun k ↦ ev (k (.inl e)).1) Ω
    simp only [relabelL2_apply, hσ] at h3
    exact h3
  have h1 : a₀ * w e * Fintype.card W ≤ ∑ e, a e * w e := by
    calc a₀ * w e * Fintype.card W = ∑ v : W, a₀ * w (σE v e) := by
          simp only [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = ∑ e' ∈ Finset.univ.map ⟨fun v ↦ σE v e, he⟩, a₀ * w e' := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ e', a₀ * w e' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun e' _ _ ↦ mul_nonneg ha₀.le (hw0 e')
      _ ≤ _ := Finset.sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_right (hae e') (hw0 e')
  refine ⟨?_, ?_⟩
  · have h2 := (hsum e).mul_left (a e)⁻¹
    refine h2.congr fun k ↦ ?_
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ha₀.trans_le (hae e)).ne', one_mul]
  · have hW : (0 : ℝ) < Fintype.card W := by
      refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 ↦ ?_
      rw [← h0, mul_zero] at hq
      exact hq.not_gt hN0
    have hS : 0 ≤ M₁ + s := by
      have h2 : 0 ≤ M₁ * N + s * N :=
        add_nonneg ((abs_nonneg _).trans (hmass (fun _ ↦ (o, μ₀)))) ((norm_nonneg S).trans hSn)
      rw [← add_mul] at h2
      exact nonneg_of_mul_nonneg_left h2 hN0
    rw [le_div_iff₀ ha₀]
    refine le_of_mul_le_mul_right ?_ hW
    calc w e * a₀ * Fintype.card W = a₀ * w e * Fintype.card W := by ring
      _ ≤ 2 * (M₁ * N + ‖S‖) := h1.trans htotal
      _ ≤ 2 * (M₁ * N + s * N) := by gcongr
      _ = 2 * (M₁ + s) * N := by ring
      _ ≤ 2 * (M₁ + s) * (q * Fintype.card W) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by ring

/-- **The probabilities of the ground state are invariant under a symmetry.** Let `U` be an isometry
that preserves the physical states and commutes with the self-adjoint operator `S`, and let
`|(U ψ)(k)| = |ψ(k ∘ π)|` for a permutation `π` of the sites that preserves the energies: `U` is the
permutation times a phase that depends on the configuration. Then `|Ω(k ∘ π)| = |Ω(k)|` for a ground
state `Ω` with a gap on the physical states. -/
theorem norm_comp_eq_of_symmetry [Finite m]
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (hΔ : 0 < Δ)
    {S U : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} (hSs : IsSelfAdjoint S)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M) S
      Ω E₀ Δ) (hU : ∀ ψ, ‖U ψ‖ = ‖ψ‖)
    (hUK : ∀ ψ ∈ physicalSubspace b bm Λ matter o μ₀, U ψ ∈ physicalSubspace b bm Λ matter o μ₀)
    {π : Equiv.Perm (E ⊕ V)} (hUπ : ∀ ψ k, ‖U ψ k‖ = ‖ψ (k ∘ π)‖)
    (hπ : ∀ k, latticeEnergy ev a M (k ∘ π) = latticeEnergy ev a M k)
    (hUS : ∀ ψ, U (S ψ) = S (U ψ)) (k : E ⊕ V → κ × m) : ‖Ω (k ∘ π)‖ = ‖Ω k‖ := by
  classical
  have hin (ψ φ : ConfigL2 (E ⊕ V) (κ × m)) : ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
    (⟨U.toLinearMap, hU⟩ : ConfigL2 (E ⊕ V) (κ × m) →ₗᵢ[ℂ] ConfigL2 (E ⊕ V) (κ × m)).inner_map_map
      ψ φ
  have hUs (y : ConfigL2 (E ⊕ V) (κ × m)) (hy : (Function.support y).Finite) :
      (Function.support (U y)).Finite := by
    refine (finite_support_relabelL2 π hy).subset fun k hk ↦ ?_
    rw [Function.mem_support, relabelL2_apply, ← norm_ne_zero_iff, ← hUπ, norm_ne_zero_iff]
    exact hk
  have hUe (y : ConfigL2 (E ⊕ V) (κ × m)) :
      energyForm (latticeEnergy ev a M) S (U y) = energyForm (latticeEnergy ev a M) S y := by
    have h2 := tsum_mul_norm_sq_relabelL2 π (latticeEnergy ev a M) y
    simp only [hπ, relabelL2_apply] at h2
    simp only [energyForm, hUπ, h2, ← hUS, hin]
  obtain ⟨z, hz, h1⟩ := hΩ.exists_map_eq_smul (U := U) (finite_energyBox (E := E) (V := V) hfin)
    monotone_energyBox (exists_mem_energyBox hevn) hSs
    (fun j ↦ cut_energyBox_mem_physicalSubspace hl hr hM hT hev j hΩ.mem) hΔ hU hUK hUs
    fun y _ ↦ hUe y
  rw [← hUπ, h1, lp.coeFn_smul, Pi.smul_apply, norm_smul, hz, one_mul]

/-- **The mean electric energy of a link in a gauge theory with a larger unit cell.** Let the
lattice, the couplings and the matter have a finite family of symmetries `w ∈ W`, for example the
translations by the multiples of a period, with `|V| ≤ q |W|` and such that the images of the link
`e` are different. Then the mean electric energy of `e` is finite, and at most
`2 q (M₁ + 2 N B c) / a₀`. The number `q` is the number of vertices of a unit cell. -/
theorem IsBoundedLatticeMatter.mean_electric_energy_le_of_cells [Finite m] {W : Type*} [Fintype W]
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) (hΛ : IsSquareLattice Λ pl)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r) (hev0 : ev o = 0) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    {χ : V → Mm} (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    {σV : W → Equiv.Perm V} {σE : W → Equiv.Perm E} {σP : W → Equiv.Perm Pq}
    (hσ : ∀ w, IsLatticeSymmetry Λ pl (σV w) (σE w) (σP w))
    (hm : ∀ w v, matter (σV w v) = matter v) (ha : ∀ w e, a (σE w e) = a e)
    (hβ : ∀ w p, β (σP w p) = β p) (ht : ∀ w e, t (σE w e) = t e)
    (hMσ : ∀ w v, M (σV w v) = M v) {q c : ℝ} (hq : (Fintype.card V : ℝ) ≤ q * Fintype.card W)
    (hc : (Fintype.card (Pq ⊕ E) : ℝ) ≤ c * Fintype.card V)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ p, latticeTerm b bm Λ pl matter β t p) Ω E₀ Δ)
    (e : E) (he : Function.Injective fun w ↦ σE w e) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤ 2 * q * (M₁ + 2 * Fintype.card n * B * c) / a₀ := by
  have hM := h.unitary
  have hX := isSiteTerm_loopEnd (bm := bm) (matter := matter) hΛ hf hM
  set S := ∑ p, latticeTerm b bm Λ pl matter β t p with hS
  have hSs : IsSelfAdjoint S := isSelfAdjoint_sum
    (R := ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) _ fun p _ ↦
      (hX p).isSelfAdjoint _
  have hSn : ‖S‖ ≤ 2 * Fintype.card n * B * c * Fintype.card V := by
    have h1 (p : Pq ⊕ E) : ‖latticeTerm b bm Λ pl matter β t p‖ ≤ 2 * Fintype.card n * B := by
      refine ((hX p).norm_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases p with p | e
      exacts [h.plaquette_le p, h.hopping_le e]
    refine (norm_sum_le_of_le _ fun p _ ↦ h1 p).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_assoc _ c]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  refine mean_electric_energy_le_of_norm_comp h.le_electric h.mass_le hM hl hr hT hev ho hev0 hevn
    hfin ha₀ hΔ.le hχ0 hχ hSs hSn hΩ (σV := σV) (fun v k ↦ ?_) hq e he
  refine norm_comp_eq_of_symmetry hl hr hM hT hev hevn hfin hΔ hSs hΩ
    (U := relabelL2 (siteEquiv (σV v) (σE v))) (norm_relabelL2 _)
    (fun ψ hψ ↦ (hσ v).relabelL2_mem_physicalSubspace (hm v) hl hr hM hψ)
    (fun ψ k ↦ by rw [relabelL2_apply])
    (fun k ↦ IsLatticeSymmetry.latticeEnergy_comp (ha v) (hMσ v) k)
    (fun ψ ↦ (hσ v).relabelL2_sum_latticeTerm (hm v) hM hΛ hf (hβ v) (ht v) ψ) k

/-- **The mean electric energy of a link in a gauge theory with a symmetry for every vertex.** See
the introduction of the file. The mean is finite, and at most `2 (M₁ + 2 N B c) / a₀`. -/
theorem IsBoundedLatticeMatter.mean_electric_energy_le [Finite m]
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) (hΛ : IsSquareLattice Λ pl)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r) (hev0 : ev o = 0) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    {χ : V → Mm} (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    {σV : V → Equiv.Perm V} {σE : V → Equiv.Perm E} {σP : V → Equiv.Perm Pq}
    (hσ : ∀ w, IsLatticeSymmetry Λ pl (σV w) (σE w) (σP w))
    (hm : ∀ w v, matter (σV w v) = matter v) (ha : ∀ w e, a (σE w e) = a e)
    (hβ : ∀ w p, β (σP w p) = β p) (ht : ∀ w e, t (σE w e) = t e)
    (hMσ : ∀ w v, M (σV w v) = M v) {c : ℝ}
    (hc : (Fintype.card (Pq ⊕ E) : ℝ) ≤ c * Fintype.card V)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ p, latticeTerm b bm Λ pl matter β t p) Ω E₀ Δ)
    (e : E) (he : Function.Injective fun w ↦ σE w e) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤ 2 * (M₁ + 2 * Fintype.card n * B * c) / a₀ := by
  have h1 := h.mean_electric_energy_le_of_cells hΛ hl hr hT hev hf ho hev0 hevn hfin ha₀ hB hΔ hχ0
    hχ hσ hm ha hβ ht hMσ (q := 1) (one_mul _).ge hc hΩ e he
  rwa [mul_one] at h1

end MatterLattice

end YangMills

end LGT

end
