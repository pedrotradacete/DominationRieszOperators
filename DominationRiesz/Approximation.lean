import DominationRiesz.Fredholm
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Algebra.Ring.Ideal

/-! # Finite-rank approximation of powers of Riesz operators -/

noncomputable section
open Set Filter
open scoped Topology NNReal ENNReal

namespace DominationRiesz

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

private def finiteRankIdeal : Ideal (E →L[ℂ] E) where
  carrier := {A | A.toLinearMap.HasFiniteRange}
  zero_mem' := LinearMap.HasFiniteRange.zero
  add_mem' := fun hf hg => LinearMap.HasFiniteRange.add hf hg
  smul_mem' A _ h := LinearMap.HasFiniteRange.comp_left h A.toLinearMap

private def approxIdeal := (finiteRankIdeal E).closure

private instance : (approxIdeal E).IsTwoSided where
  mul_mem_of_left B h := map_mem_closure (f := fun A : E →L[ℂ] E => A * B) (mulRight_continuous B) h
    (fun A (hA : A.toLinearMap.HasFiniteRange) => hA.comp_right B.toLinearMap)

private instance : IsClosed (approxIdeal E : Set (E →L[ℂ] E)) := isClosed_closure

private abbrev ApproxQuotient := (E →L[ℂ] E) ⧸ approxIdeal E
private instance : NormedRing (ApproxQuotient E) := normedRingQuotient (approxIdeal E)
private instance : NormedAlgebra ℂ (ApproxQuotient E) :=
  { Submodule.Quotient.normedSpace (approxIdeal E) ℂ, Ideal.Quotient.algebra ℂ with }

variable {E} [CompleteSpace E]

/-- Every compact perturbation of the identity is Fredholm, by a small finite cover. -/
theorem fredholm_of_compact_difference {V : E →L[ℂ] E} (h : IsCompactOperator (1 - V : E →L[ℂ] E)) :
    V.IsFredholm := by
  obtain ⟨N,_,hN,hc⟩ := Metric.exists_finite_isCover_of_isCompact_closure
    (by norm_num : (1 / 8 : ℝ≥0) ≠ 0)
    (h.isCompact_closure_image_closedBall (f := (1-V).toLinearMap) 1)
  simpa only [sub_sub_cancel] using fredholm_one_sub_of_cover (T := 1-V)
    (by norm_num : ((1 / 8 : ℝ≥0):ℝ) < 1 / 4) hN hc

/-- Lifting both inverses modulo compact operators gives inverses modulo the smaller ideal
of approximable operators. A finite-rank approximation property of the space is unnecessary. -/
private theorem approx_unit_of_calkin {A : E →L[ℂ] E} (h : IsUnit (calkinMap E A)) :
    IsUnit (Ideal.Quotient.mk (approxIdeal E) A) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨B,hB⟩ := Ideal.Quotient.mk_surjective (I := compactIdeal E) (↑u⁻¹ : Calkin E)
  change calkinMap E B = _ at hB
  let π := Ideal.Quotient.mk (approxIdeal E)
  have inv (V : E →L[ℂ] E) (hv : calkinMap E V = 1) : IsUnit (π V) := by
    have hz : calkinMap E (1-V) = 0 := by simp [hv]
    have hK : IsCompactOperator (1-V : E →L[ℂ] E) := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact isUnit_quotient_of_fredholm _ (fun F hF => subset_closure
      (show F ∈ finiteRankIdeal E from LinearMap.hasFiniteRange_iff_range.mpr
        ((Submodule.fg_iff_finiteDimensional _).mpr hF))) (fredholm_of_compact_difference hK)
  have hab := inv (A*B) (by rw [map_mul, ← hu, hB, Units.mul_inv])
  have hba := inv (B*A) (by rw [map_mul, ← hu, hB, Units.inv_mul])
  obtain ⟨v,hv,_⟩ := isUnit_iff_exists.mp hab
  obtain ⟨w,_,hw⟩ := isUnit_iff_exists.mp hba
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨π B * v, by simpa only [map_mul, mul_assoc] using hv⟩,
    ⟨w * π B, by simpa only [map_mul, mul_assoc] using hw⟩⟩

/-- For every positive exponential rate, some positive power admits a finite-rank
approximation with smaller error. -/
theorem exists_power_finiteRank_approx {T : E →L[ℂ] E} (hT : IsRiesz T) {s : ℝ} (hs : 0 < s) :
    ∃ (m : ℕ) (F : E →L[ℂ] E), 0 < m ∧ FiniteRank F ∧ ‖T^m-F‖ < s^m := by
  let π := Ideal.Quotient.mkₐ ℂ (approxIdeal E)
  have hspec : spectrum ℂ (π T) ⊆ spectrum ℂ (calkinMap E T) := by
    intro z hz
    contrapose! hz
    apply spectrum.notMem_iff.mpr
    have h := spectrum.notMem_iff.mp hz
    have h' : IsUnit (calkinMap E (algebraMap ℂ (E →L[ℂ] E) z - T)) := by simpa using h
    have hh := approx_unit_of_calkin h'
    change IsUnit (π (algebraMap ℂ (E →L[ℂ] E) z - T)) at hh
    simpa using hh
  have hrad : spectralRadius ℂ (π T) = 0 := by
    apply le_antisymm _ bot_le
    change spectralRadius ℂ (π T) ≤ 0
    rw [← hT]
    unfold essentialSpectralRadius
    simp only [spectralRadius_eq_of_unital]
    exact iSup₂_le fun z hz => le_iSup₂_of_le z (hspec hz) le_rfl
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hrad ▸ spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (π T))
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖π T ^ n‖ ^ (1 / n : ℝ) < s := by
    simpa [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using
      hlim.eventually_lt_const (show (0 : ℝ≥0∞).toReal < s from hs)
  obtain ⟨m,hm,hmr⟩ := ((eventually_gt_atTop 0).and hsmall).exists
  have hpow : ‖π (T^m)‖ < s^m := by
    rw [map_pow, ← Real.rpow_natCast]
    exact (Real.rpow_inv_lt_iff_of_pos (norm_nonneg _) hs.le (by exact_mod_cast hm)).mp (by simpa using hmr)
  let ε := (s^m - ‖π (T^m)‖)/3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨B,hB,hn⟩ := Submodule.Quotient.norm_mk_lt (π (T^m)) hε
  have hmem : T^m-B ∈ closure (finiteRankIdeal E : Set (E →L[ℂ] E)) := Ideal.Quotient.eq.mp hB.symm
  obtain ⟨F,hF,hd⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨m,F,hm,Module.Finite.of_fg (show F.toLinearMap.HasFiniteRange from hF).fg_range, ?_⟩
  have hadd : T^m-F = B + (T^m-B-F) := by abel
  rw [hadd]
  apply (norm_add_le ..).trans_lt
  rw [dist_eq_norm] at hd
  dsimp [ε] at hn hd
  linarith

end DominationRiesz
