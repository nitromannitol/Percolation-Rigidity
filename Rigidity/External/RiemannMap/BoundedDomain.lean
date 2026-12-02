/- The extremal map and inverse are assembled as in Lattice-Probability
   (https://github.com/nitromannitol/Lattice-Probability),
   `LatticeProb/Bonanno/QuantumZipper/Proofs/Complex/RMTStep3.lean` at
   08f3048b1df641ec7ca237049e975628ebcfd7f8. -/
import Rigidity.External.RiemannMap.HoloLog
import Rigidity.External.RiemannMap.UnivalentInverse
import Rigidity.Proofs.Section5.Separation.SphereComplement
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The Riemann mapping theorem for the bounded planar domains of Lemma 2.13. -/

open Set Metric Complex
open Rigidity.Proofs.Section5

namespace Rigidity.External.RiemannMap

/-- A bounded open planar domain with connected spherical complement has holomorphic
inverse maps to and from the open unit disk. Ahlfors, *Complex Analysis*, 3rd ed.,
Ch. 6 §1.1, Theorem 1, pp. 230–231. -/
theorem exists_conformalEquiv_ball_of_spherical_compl {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (hs : IsConnected (toSphere '' Ω)ᶜ) :
    let U := Complex.orthonormalBasisOneI.repr.symm '' Ω
    ∃ f g : ℂ → ℂ,
      MapsTo f U (ball 0 1) ∧ MapsTo g (ball 0 1) U ∧
      LeftInvOn g f U ∧ LeftInvOn f g (ball 0 1) ∧
      DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g (ball 0 1) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let U := e '' Ω
  change ∃ f g : ℂ → ℂ, MapsTo f U (ball 0 1) ∧ MapsTo g (ball 0 1) U ∧
    LeftInvOn g f U ∧ LeftInvOn f g (ball 0 1) ∧
    DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g (ball 0 1)
  have hUo : IsOpen U := e.toHomeomorph.isOpenMap _ hΩ
  have hUb : Bornology.IsBounded U := e.isometry.lipschitz.isBounded_image hb
  have hUc : IsConnected U := hc.image _ e.continuous.continuousOn
  have hC : IsPreconnected Uᶜ := by
    rw [show U = e '' Ω from rfl, ← Set.image_compl_eq e.bijective]
    exact (isPreconnected_compl_of_isBounded_of_spherical_compl hb hs.isPreconnected).image
      _ e.continuous.continuousOn
  have hCb : ¬Bornology.IsBounded Uᶜ := fun h =>
    NormedSpace.unbounded_univ ℂ ℂ (by simpa only [union_compl_self] using hUb.union h)
  have hSq : HasHoloSqrt U := hasHoloSqrt_of_unbounded_compl hUo hUc.isPreconnected
    (fun a ha => by rwa [hC.connectedComponentIn (show a ∈ Uᶜ from ha)])
  obtain ⟨z, hz⟩ := hUc.nonempty
  obtain ⟨f, hfd, hfi, hfmap, hfz, hmax⟩ :=
    exists_extremal_of_isBounded hUo hUc.isPreconnected hUb hz
  have himg := image_eq_ball_of_extremal hUo hUc.isPreconnected hSq hz
    ⟨hfd, hfi, hfmap, hfz⟩ (fun g hg => hmax g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
  let g := (univalentOPH hUo hfd hfi).symm
  refine ⟨f, g, hfmap, ?_, ?_, ?_, hfd, ?_⟩
  · intro w hw
    have hw' : w ∈ (univalentOPH hUo hfd hfi).target := by
      rw [univalentOPH_target, himg]
      exact hw
    exact (univalentOPH hUo hfd hfi).map_target hw'
  · intro w hw
    exact univalentOPH_symm_apply_apply hUo hfd hfi hw
  · intro w hw
    exact univalentOPH_apply_symm_apply hUo hfd hfi (himg.symm ▸ hw)
  · rw [← himg]
    exact differentiableOn_univalentOPH_symm hUo hfd hfi

end Rigidity.External.RiemannMap
