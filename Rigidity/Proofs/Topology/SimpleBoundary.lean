import Rigidity.Draft.Section2Polyomino
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Simple boundary points

The curve visitation property forces its visit times to tend to the terminal time. It also implies
local interior path connectivity at a simple boundary point.
-/

open Set Filter Topology

namespace Rigidity.Section2

/-- Visit times of a curve in a set converge to its terminal time if the visited points converge
to a point outside the set. -/
theorem tendsto_visit_times {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Ω)
    {u : ℕ → EuclideanSpace ℝ (Fin 2)} (hu : Tendsto u atTop (𝓝 x))
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγc : ContinuousOn γ (Ico 0 1))
    (hγΩ : MapsTo γ (Ico 0 1) Ω) {t : ℕ → ℝ} (ht : StrictMono t)
    (ht0 : 0 < t 0) (ht1 : ∀ n, t n < 1) (hγt : ∀ n, γ (t n) = u n) :
    Tendsto t atTop (𝓝 (1 : ℝ)) := by
  have hbdd : BddAbove (range t) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (ht1 n).le⟩
  have hlim := tendsto_atTop_ciSup ht.monotone hbdd
  have hle : (⨆ n, t n) ≤ 1 := ciSup_le fun n => (ht1 n).le
  have hpos : 0 < ⨆ n, t n := ht0.trans_le (le_ciSup hbdd 0)
  have heq : (⨆ n, t n) = 1 := by
    by_contra hne
    have hmem : (⨆ n, t n) ∈ Ico (0 : ℝ) 1 := ⟨hpos.le, lt_of_le_of_ne hle hne⟩
    have hcomp : Tendsto (fun n => γ (t n)) atTop (𝓝 (γ (⨆ n, t n))) :=
      (hγc _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun n =>
          ⟨(ht0.trans_le (ht.monotone (Nat.zero_le n))).le, ht1 n⟩⟩)
    have hu' : Tendsto (fun n => γ (t n)) atTop (𝓝 x) := by
      simpa only [hγt] using hu
    exact hx (tendsto_nhds_unique hcomp hu' ▸ hγΩ hmem)
  simpa only [heq] using hlim

/-- At a simple boundary point of an open planar set, sufficiently close interior points can be
joined inside any prescribed neighborhood of the point. -/
theorem IsSimpleBoundaryPoint.exists_joinedIn_ball
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hs : IsSimpleBoundaryPoint Ω x) (hΩ : IsOpen Ω) (hx : x ∈ frontier Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Ω ∩ Metric.ball x δ, ∀ z ∈ Ω ∩ Metric.ball x δ,
      JoinedIn (Ω ∩ Metric.ball x ε) y z := by
  classical
  have hxΩ : x ∉ Ω := by
    rw [hΩ.frontier_eq] at hx
    exact hx.2
  by_contra h
  push Not at h
  have hbad : ∀ n : ℕ, ∃ y ∈ Ω ∩ Metric.ball x (1 / ((n : ℝ) + 1)),
      ∃ z ∈ Ω ∩ Metric.ball x (1 / ((n : ℝ) + 1)),
        ¬ JoinedIn (Ω ∩ Metric.ball x ε) y z := by
    intro n
    apply h
    positivity
  choose a ha b hb hab using hbad
  have hrad : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : ∀ v : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ n : ℕ, v n ∈ Metric.ball x (1 / ((n : ℝ) + 1))) → Tendsto v atTop (𝓝 x) := by
    intro v hv
    apply Metric.tendsto_atTop.2
    intro r hr
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hrad.eventually (Iio_mem_nhds hr))
    exact ⟨N, fun n hn => (hv n).trans (hN n hn)⟩
  have ha_lim := hseq a (fun n => (ha n).2)
  have hb_lim := hseq b (fun n => (hb n).2)
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2 * n)] with m hm
    omega
  let u : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n => if n % 2 = 0 then a (n / 2) else b (n / 2)
  have huΩ : ∀ n, u n ∈ Ω := by
    intro n
    dsimp only [u]
    split <;> first | exact (ha _).1 | exact (hb _).1
  have hulim : Tendsto u atTop (𝓝 x) :=
    (ha_lim.comp hdiv).if' (hb_lim.comp hdiv)
  obtain ⟨γ, hγc, hγΩ, hγx, t, ht, ht0, ht1, hγt⟩ := hs u huΩ hulim
  have htlim := tendsto_visit_times hxΩ hulim hγc hγΩ ht ht0 ht1 hγt
  obtain ⟨c, hc1, hc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (hγx (Metric.ball_mem_nhds x hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htlim.eventually (Ioi_mem_nhds hc1))
  have hlow : c < t (2 * N) := hN _ (by omega)
  have hinc : t (2 * N) ≤ t (2 * N + 1) := ht.monotone (by omega)
  have hpos : 0 ≤ t (2 * N) := (ht0.trans_le (ht.monotone (Nat.zero_le _))).le
  have hsub : Icc (t (2 * N)) (t (2 * N + 1)) ⊆ Ico (0 : ℝ) 1 := by
    intro s hs'
    exact ⟨hpos.trans hs'.1, hs'.2.trans_lt (ht1 _)⟩
  have himg : γ '' Icc (t (2 * N)) (t (2 * N + 1)) ⊆ Ω ∩ Metric.ball x ε := by
    rintro _ ⟨s, hs', rfl⟩
    exact ⟨hγΩ (hsub hs'), hc ⟨hlow.trans_le hs'.1, hs'.2.trans_lt (ht1 _)⟩⟩
  have hp := ((convex_Icc (𝕜 := ℝ) _ _).isPathConnected ⟨_, left_mem_Icc.mpr hinc⟩).image'
    (hγc.mono hsub)
  have hjoin := (hp.joinedIn _ (mem_image_of_mem γ (left_mem_Icc.mpr hinc)) _
    (mem_image_of_mem γ (right_mem_Icc.mpr hinc))).mono himg
  have hodd : (2 * N + 1) / 2 = N := by omega
  apply hab N
  simpa [hγt, u, hodd] using hjoin

/-- A bounded open planar set with simple boundary points has a uniform interior path radius. -/
theorem exists_uniform_joinedIn_ball
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hs : ∀ z ∈ frontier Ω, IsSimpleBoundaryPoint Ω z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, dist y x < δ →
      JoinedIn (Ω ∩ Metric.ball x ε) x y := by
  classical
  have hhalf : 0 < ε / 2 := by linarith
  have hlocal : ∀ z ∈ closure Ω, ∃ r > 0, r ≤ ε / 2 ∧
      ∀ x ∈ Ω ∩ Metric.ball z r, ∀ y ∈ Ω ∩ Metric.ball z r,
        JoinedIn (Ω ∩ Metric.ball z (ε / 2)) x y := by
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · obtain ⟨a, ha, haΩ⟩ := Metric.isOpen_iff.1 hΩ z hzΩ
      refine ⟨min a (ε / 2), lt_min ha hhalf, min_le_right _ _, ?_⟩
      intro x hx y hy
      have hball : Metric.ball z (min a (ε / 2)) ⊆ Ω ∩ Metric.ball z (ε / 2) := by
        intro w hw
        exact ⟨haΩ (Metric.ball_subset_ball (min_le_left _ _) hw),
          Metric.ball_subset_ball (min_le_right _ _) hw⟩
      exact (((convex_ball z _).isPathConnected ⟨x, hx.2⟩).joinedIn x hx.2 y hy.2).mono hball
    · have hfront : z ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hz, hzΩ⟩
      obtain ⟨a, ha, hjoin⟩ := (hs z hfront).exists_joinedIn_ball hΩ hfront hhalf
      refine ⟨min a (ε / 2), lt_min ha hhalf, min_le_right _ _, ?_⟩
      intro x hx y hy
      exact hjoin x ⟨hx.1, Metric.ball_subset_ball (min_le_left _ _) hx.2⟩
        y ⟨hy.1, Metric.ball_subset_ball (min_le_left _ _) hy.2⟩
  choose r hrpos hrle hrjoin using hlocal
  let c : closure Ω → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun z => Metric.ball z (r z z.property)
  have hcover : closure Ω ⊆ ⋃ z : closure Ω, c z := by
    intro z hz
    exact mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hrpos z hz)⟩
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric hb.isCompact_closure
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨z, hz⟩ := hδcover x (subset_closure hx)
  have hxz : x ∈ c z := hz (Metric.mem_ball_self hδ)
  have hyz : y ∈ c z := hz hxy
  apply (hrjoin z z.property x ⟨hx, hxz⟩ y ⟨hy, hyz⟩).mono
  intro w hw
  refine ⟨hw.1, ?_⟩
  have hxz' : dist x z < ε / 2 := hxz.trans_le (hrle z z.property)
  have hwz : dist w z < ε / 2 := hw.2
  change dist w x < ε
  calc
    dist w x ≤ dist w z.1 + dist z.1 x := dist_triangle _ _ _
    _ < ε := by rw [dist_comm z.1 x]; linarith

end Rigidity.Section2
