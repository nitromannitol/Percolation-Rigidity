/- Adapted from Lattice-Probability (https://github.com/nitromannitol/Lattice-Probability),
   `LatticeProb/Bonanno/QuantumZipper/Proofs/Complex/RMTStep2.lean` at
   08f3048b1df641ec7ca237049e975628ebcfd7f8. -/
/- The Lattice-Probability source credits Leonardo Bonanno's lean-formalizations
   (https://github.com/leobon12/lean-formalizations), module QuantumZipper.Proofs.Complex.RMTStep2
   at commit 31e7483. Rigidity uses a bounded affine map to initialize the extremal family. -/
/-
Copyright (c) 2026 The quantum-zipper authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: quantum-zipper (EXT-CA node M2)
-/
import Rigidity.External.RiemannMap.Montel
import Rigidity.External.RiemannMap.Hurwitz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The extremal conformal map from a bounded domain into the unit disk.

The affine map from the bounded domain to the disk makes the family nonempty. Cauchy's estimate
bounds the derivatives at the chosen point. Montel's theorem and the univalent form of Hurwitz's
theorem give an injective, locally uniform limit attaining the derivative supremum.
-/

noncomputable section

open Set Metric Filter Topology Function

namespace Rigidity.External.RiemannMap

/-- An affine injection of a bounded plane set into the unit disk can send any specified point
    to the origin and has nonzero derivative there. -/
private theorem exists_affine_disk_candidate_of_isBounded {U : Set ℂ} (hU : Bornology.IsBounded U) (z₀ : ℂ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Injective f ∧ MapsTo f U (ball 0 1) ∧
      f z₀ = 0 ∧ deriv f z₀ ≠ 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z₀).1 hU
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right R 0]
  have hRM : R < M := by dsimp [M]; linarith [le_max_left R 0]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let f : ℂ → ℂ := fun z => (z - z₀) / (M : ℂ)
  refine ⟨f, (differentiable_id.sub_const z₀).div_const _, ?_, ?_, by simp [f], ?_⟩
  · intro a b hab
    have h := congrArg (fun z : ℂ => z * (M : ℂ)) hab
    simp only [f, div_mul_cancel₀ _ hM0] at h
    simpa only [sub_add_cancel] using congrArg (fun z : ℂ => z + z₀) h
  · intro z hz
    have h : ‖z - z₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hR hz
    rw [mem_ball, dist_zero_right, show f z = (z - z₀) / (M : ℂ) from rfl, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    exact (div_lt_iff₀ hM).2 (by linarith)
  · have hz : HasDerivAt (fun z : ℂ => z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
    have h : HasDerivAt f (1 / (M : ℂ)) z₀ := hz.div_const (M : ℂ)
    rw [h.deriv]
    exact div_ne_zero one_ne_zero hM0


/-- The family `𝓕` of candidate maps in the extremal problem of the Riemann mapping theorem: an
injective holomorphic map of `U` into the unit disk taking `z₀` to `0`. (Ahlfors, Ch. 6 §1.1,
p. 230, with the normalization `g'(z₀) > 0` omitted since we maximize `‖g'(z₀)‖.) -/
def IsCandidate (U : Set ℂ) (z₀ : ℂ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g U ∧ InjOn g U ∧ MapsTo g U (ball 0 1) ∧ g z₀ = 0

/-- **Cauchy's estimate** for the extremal problem: a holomorphic map of `U` into the unit disk has
derivative at `z₀` bounded by `1 / r` whenever `closedBall z₀ r ⊆ U` (Ahlfors, Ch. 6 §1.1, p. 231:
the derivatives `g'(z₀)`, `g ∈ 𝓕`, have a finite least upper bound). -/
lemma norm_deriv_le_of_closedBall_subset {U : Set ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hrU : closedBall z₀ r ⊆ U) {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g U)
    (hgM : MapsTo g U (ball 0 1)) : ‖deriv g z₀‖ ≤ 1 / r := by
  have hd : DiffContOnCl ℂ g (ball z₀ r) :=
    ⟨hgd.mono (ball_subset_closedBall.trans hrU),
      hgd.continuousOn.mono (by rw [closure_ball z₀ hr.ne']; exact hrU)⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z₀) (C := 1) hr hd
    fun z hz => (mem_ball_zero_iff.1 (hgM (hrU (sphere_subset_closedBall hz)))).le
  simpa using h

/-- In the extremal problem of the Riemann mapping theorem, a bounded domain has an injective
holomorphic map into the disk that maximizes the derivative norm at the specified zero.
See Ahlfors, *Complex Analysis*, 3rd ed., Chapter 6 §1.1. -/
theorem exists_extremal_of_isBounded {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUb : Bornology.IsBounded U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ Set.InjOn f U ∧ Set.MapsTo f U (Metric.ball 0 1) ∧
      f z₀ = 0 ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → Set.InjOn g U →
        Set.MapsTo g U (Metric.ball 0 1) → g z₀ = 0 → ‖deriv g z₀‖ ≤ ‖deriv f z₀‖ := by
  classical
  -- A radius `r > 0` with `ball z₀ r ⊆ U`, and a closed disk around `z₀` inside `U`.
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.1 hUo z₀ hz₀
  have hr2 : 0 < r / 2 := by linarith
  have hcbU : closedBall z₀ (r / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hrU
  obtain ⟨g₀, hg₀diff, hg₀inj, hg₀map, hg₀zero, hg₀d⟩ :=
    exists_affine_disk_candidate_of_isBounded hUb z₀
  have hg₀C : IsCandidate U z₀ g₀ := ⟨hg₀diff.differentiableOn, hg₀inj.injOn, hg₀map, hg₀zero⟩
  -- ### Step 2: the supremum of `‖deriv g z₀‖` over `𝓕` and a maximizing sequence.
  set S : Set ℝ := {c | ∃ g : ℂ → ℂ, IsCandidate U z₀ g ∧ c = ‖deriv g z₀‖} with hS
  have hScand : ∀ g, IsCandidate U z₀ g → ‖deriv g z₀‖ ∈ S := by
    intro g hg
    simp only [hS, mem_setOf_eq]
    exact ⟨g, hg, rfl⟩
  have hSne : S.Nonempty := ⟨_, hScand g₀ hg₀C⟩
  have hSbd : BddAbove S := by
    refine ⟨1 / (r / 2), fun c hc => ?_⟩
    simp only [hS, mem_setOf_eq] at hc
    obtain ⟨g, hg, rfl⟩ := hc
    exact norm_deriv_le_of_closedBall_subset hr2 hcbU hg.1 hg.2.2.1
  set s := sSup S with hs
  have hs_ub : ∀ g, IsCandidate U z₀ g → ‖deriv g z₀‖ ≤ s := by
    intro g hg
    rw [hs]
    exact le_csSup hSbd (hScand g hg)
  have hs_pos : 0 < s := lt_of_lt_of_le (norm_pos_iff.2 hg₀d) (hs_ub g₀ hg₀C)
  have happrox : ∀ n : ℕ, ∃ g : ℂ → ℂ, IsCandidate U z₀ g ∧
      s - 1 / ((n : ℝ) + 1) < ‖deriv g z₀‖ := by
    intro n
    have hlt : s - 1 / ((n : ℝ) + 1) < s := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hs] at hlt
    obtain ⟨c, hcS, hc⟩ := exists_lt_of_lt_csSup hSne hlt
    simp only [hS, mem_setOf_eq] at hcS
    obtain ⟨g, hg, hgc⟩ := hcS
    exact ⟨g, hg, hgc ▸ hc⟩
  choose g hgC hgclose using happrox
  have hg_tendsto : Tendsto (fun n : ℕ => ‖deriv (g n) z₀‖) atTop (𝓝 s) := by
    have hlow : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s - 0)) :=
        tendsto_const_nhds.sub h1
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hgclose n).le) fun n => hs_ub (g n) (hgC n)
  -- ### Step 3: Montel's theorem gives a locally uniform limit `f` of a subsequence.
  have hbdd : ∀ K ⊆ U, IsCompact K → ∃ M, ∀ n, ∀ z ∈ K, ‖g n z‖ ≤ M :=
    fun K hKU _ => ⟨1, fun n z hz => (mem_ball_zero_iff.1 ((hgC n).2.2.1 (hKU hz))).le⟩
  obtain ⟨φ, f, hφ, hfd, hlim⟩ :=
    montel hUo (fun n => (hgC n).1) hbdd
  -- The limit takes the value `0` at `z₀` and has derivative of norm `s` there.
  have hfz₀ : f z₀ = 0 := by
    have h0 : Tendsto (fun k => g (φ k) z₀) atTop (𝓝 0) := by
      have hconst : (fun k => g (φ k) z₀) = fun _ => (0 : ℂ) :=
        funext fun k => (hgC (φ k)).2.2.2
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hlim.tendsto_at hz₀) h0
  have hderiv_tendsto : Tendsto (fun k => deriv (g (φ k)) z₀) atTop (𝓝 (deriv f z₀)) := by
    simpa only [Function.comp_apply] using
      (hlim.deriv (Eventually.of_forall fun k => (hgC (φ k)).1) hUo).tendsto_at hz₀
  have hnorm_deriv : ‖deriv f z₀‖ = s :=
    tendsto_nhds_unique hderiv_tendsto.norm (hg_tendsto.comp hφ.tendsto_atTop)
  have hdf_ne : deriv f z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_deriv
    linarith
  -- Hence `f` is not constant on `U`.
  have hf_nc : ¬ ∃ c, EqOn f (fun _ => c) U := by
    rintro ⟨c, hc⟩
    have hfe : f =ᶠ[𝓝 z₀] fun _ => c := by
      filter_upwards [hUo.mem_nhds hz₀] with z hz
      exact hc hz
    have h0 : deriv f z₀ = 0 :=
      ((hasDerivAt_const (c := c) (x := z₀)).congr_of_eventuallyEq hfe).deriv
    exact hdf_ne h0
  -- ### Step 4: Hurwitz's theorem makes `f` injective on `U`.
  have hf_inj : InjOn f U :=
    hurwitz_injOn hUo hUc (fun k => (hgC (φ k)).1)
      (fun k => (hgC (φ k)).2.1) hlim hf_nc
  -- ### Step 5: `f` maps `U` into the open unit disk.
  have hf_le : ∀ z ∈ U, ‖f z‖ ≤ 1 := by
    intro z hz
    refine le_of_tendsto ((hlim.tendsto_at hz).norm) (Eventually.of_forall fun k => ?_)
    exact (mem_ball_zero_iff.1 ((hgC (φ k)).2.2.1 hz)).le
  have hf_lt : ∀ z ∈ U, ‖f z‖ < 1 := by
    intro z hz
    refine lt_of_le_of_ne (hf_le z hz) fun hEq => ?_
    have hmax : IsMaxOn (norm ∘ f) U z := fun y hy => by
      change ‖f y‖ ≤ ‖f z‖
      rw [hEq]
      exact hf_le y hy
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hUo hfd hz hmax
    exact hf_nc ⟨f z, fun y hy => hconst hy⟩
  -- ### Conclusion.
  refine ⟨f, hfd, hf_inj, fun z hz => mem_ball_zero_iff.2 (hf_lt z hz), hfz₀, ?_⟩
  intro g hgd hginj hgM hg0
  rw [hnorm_deriv]
  exact hs_ub g ⟨hgd, hginj, hgM, hg0⟩

end Rigidity.External.RiemannMap
