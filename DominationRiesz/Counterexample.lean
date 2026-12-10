import DominationRiesz.Fredholm
import BanLat.Examples.Lp.Basic
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure

/-! # A strict increase in essential spectral radius under positive domination

On the real L² space of a sequence of fair coins take the positive noise multipliers
with biases `a` and `-a`. Their sum cancels the singleton Walsh coefficients. Removing
the constant mode leaves norm at most `2a²`, while the first multiplier has eigenvalue
`a` on infinitely many orthogonal unit vectors.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology symmDiff RealInnerProductSpace

namespace DominationRiesz
namespace WalshExample

private abbrev coin := bernoulliMeasure true false (⟨1/2, by norm_num⟩ : unitInterval)
private abbrev Ω := ℕ → Bool
private abbrev μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => coin)
private abbrev H := Lp ℝ 2 μ

private def sign (b : Bool) : ℝ := if b then -1 else 1
private def character (s : Finset ℕ) (x : Ω) : ℝ := ∏ i ∈ s, sign (x i)

private theorem sign_abs (b) : |sign b| = 1 := by cases b <;> norm_num [sign]
private theorem char_abs (s x) : |character s x| = 1 := by simp [character, Finset.abs_prod,sign_abs]
private theorem sign_meas : Measurable sign := Measurable.of_discrete
private theorem char_meas (s) : Measurable (character s) :=
  Finset.measurable_prod _ fun i _ => sign_meas.comp (measurable_pi_apply i)
private theorem char_mem (s) : MemLp (character s) 2 μ :=
  MemLp.of_bound (char_meas s).aestronglyMeasurable 1 (Eventually.of_forall fun x => (char_abs s x).le)
private def vector (s : Finset ℕ) : H := (char_mem s).toLp _
private theorem vector_ae (s) : ⇑(vector s) =ᵐ[μ] character s := (char_mem s).coeFn_toLp

private theorem integral_char (s : Finset ℕ) : ∫ x, character s x ∂μ = if s = ∅ then 1 else 0 := by
  have hmean : ∫ b, sign b ∂coin = 0 := by
    rw [integral_bernoulliMeasure]; norm_num [sign]
  have hfun : character s = fun x => ∏ i : s, sign ((s.restrict x) i) :=
    funext fun x => (s.prod_coe_sort (fun i => sign (x i))).symm
  rw [hfun, integral_restrict_infinitePi (μ := fun _ : ℕ => coin) (s := s)
    (f := fun x => ∏ i, sign (x i))
    ((Finset.measurable_prod _ fun i _ => sign_meas.comp (measurable_pi_apply i)).aestronglyMeasurable)]
  rw [integral_fintype_prod_eq_prod (f := fun _ b => sign b)]
  by_cases hs : s = ∅
  · simp [hs,hmean]
  · simp [hmean,hs,zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs))]

private theorem char_mul (s t : Finset ℕ) (x) : character s x * character t x = character (s ∆ t) x := by
  have hu := Finset.prod_union_inter (s₁ := s) (s₂ := t) (f := fun i => sign (x i))
  have hi := Finset.prod_sdiff (s₁ := s ∩ t) (s₂ := s ∪ t) (f := fun i => sign (x i))
    (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hsq : character (s ∩ t) x ^ 2 = 1 := by nlinarith [sq_abs (character (s ∩ t) x), char_abs (s ∩ t) x]
  rw [symmDiff_eq_sup_sdiff_inf]
  change character s x * character t x = character ((s ∪ t) \ (s ∩ t)) x
  change character (s ∪ t) x * character (s ∩ t) x = character s x * character t x at hu
  change character ((s ∪ t) \ (s ∩ t)) x * character (s ∩ t) x = character (s ∪ t) x at hi
  rw [← hu, ← hi, mul_assoc, ← sq, hsq, mul_one]

private theorem vector_orthonormal : Orthonormal ℝ vector := by
  apply orthonormal_iff_ite.mpr
  intro s t
  rw [L2.inner_def]
  calc
    _ = ∫ x, character (s ∆ t) x ∂μ := integral_congr_ae (by
      filter_upwards [vector_ae s,vector_ae t] with x hs ht
      simpa only [Real.inner_apply,hs,ht,mul_comm (character t x)] using char_mul s t x)
    _ = _ := by simp only [integral_char, Finset.symmDiff_eq_empty]

section Multipliers

variable {ι G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {w : ι → G} (hw : Orthonormal ℝ w) {c : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hc : ∀ i, |c i| ≤ M)

include hc in
omit [CompleteSpace G] in
private theorem weighted_sq (x : G) (i : ι) :
    ‖c i * inner ℝ (w i) x‖^2 ≤ M^2 * ‖inner ℝ (w i) x‖^2 := by
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc i) _) (sq_nonneg _)

include hw hc in
private theorem weighted_summable (x : G) :
    Summable (fun i => (c i * inner ℝ (w i) x) • w i) := by
  exact (hw.orthogonalFamily.summable_iff_norm_sq_summable (fun i => c i * inner ℝ (w i) x)).mpr
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (weighted_sq hc x)
      ((hw.inner_products_summable x).mul_left (M^2)))

omit [CompleteSpace G] in
include hw hM hc in
private theorem partial_norm (x : G) (s : Finset ι) :
    ‖∑ i ∈ s, (c i * inner ℝ (w i) x) • w i‖ ≤ M*‖x‖ := by
  have he := hw.orthogonalFamily.norm_sum (fun i => c i * inner ℝ (w i) x) s
  simp only [LinearIsometry.toSpanSingleton_apply] at he
  have hh : (∑ i ∈ s, ‖c i * inner ℝ (w i) x‖^2) ≤ M^2 * ‖x‖^2 := calc
    _ ≤ ∑ i ∈ s, M^2 * ‖inner ℝ (w i) x‖^2 := Finset.sum_le_sum fun i _ => weighted_sq hc x i
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hw.sum_inner_products_le x) (sq_nonneg _)
  nlinarith only [he,hh,mul_nonneg hM (norm_nonneg x),norm_nonneg (∑ i ∈ s, (c i * inner ℝ (w i) x) • w i)]

private def multiplier : G →L[ℝ] G :=
  let f : G →ₗ[ℝ] G :=
    { toFun := fun x => ∑' i, (c i * inner ℝ (w i) x) • w i
      map_add' := fun x y => by
        simpa only [inner_add_right, mul_add, add_smul] using
          (weighted_summable hw hc x).tsum_add (weighted_summable hw hc y)
      map_smul' := fun r x => by
        change (∑' i, (c i * inner ℝ (w i) (r • x)) • w i) = r • _
        rw [← (weighted_summable hw hc x).tsum_const_smul r]
        exact tsum_congr fun i => by simp [inner_smul_right, smul_smul, mul_left_comm] }
  f.mkContinuous M fun x => le_of_tendsto' (weighted_summable hw hc x).hasSum.norm (partial_norm hw hM hc x)

private theorem multiplier_hasSum (x : G) :
    HasSum (fun i => (c i * inner ℝ (w i) x) • w i) (multiplier hw hM hc x) :=
  (weighted_summable hw hc x).hasSum

private theorem multiplier_vector (i : ι) : multiplier hw hM hc (w i) = c i • w i := by
  classical
  calc _ = (c i * inner ℝ (w i) (w i)) • w i := tsum_eq_single i fun j hj => by
             simp [hw.2 hj]
       _ = _ := by simp [hw.1 i]

end Multipliers

private theorem coeff_bound {a : ℝ} (ha : |a| ≤ 1) (s : Finset ℕ) : |a^s.card| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha

private def noise (a : ℝ) (ha : |a| ≤ 1) : H →L[ℝ] H :=
  multiplier vector_orthonormal zero_le_one (coeff_bound ha)

private theorem vector_inner (s : Finset ℕ) (f : H) :
    inner ℝ (vector s) f = ∫ y, f y * character s y ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((vector_ae s).mono fun y hy => by simp only [Real.inner_apply, hy]; exact mul_comm ..)

private theorem noise_positive {a : ℝ} (ha : |a| ≤ 1) : Positive (noise a ha).toLinearMap := by
  intro f hf
  let c := fun s : Finset ℕ => a^s.card * inner ℝ (vector s) f
  have pos (I : Finset ℕ) : 0 ≤ ∑ s ∈ I.powerset, c s • vector s := by
    apply (Lp.coeFn_nonneg _).mp
    have hc (s : Finset ℕ) : ⇑(c s • vector s) =ᵐ[μ] (fun x => c s * character s x) :=
      (Lp.coeFn_smul (c s) (vector s)).trans ((vector_ae s).mono fun x hx => by simp [hx])
    have he := (Lp.coeFn_finsetSum I.powerset (fun s => c s • vector s)).trans
      (eventuallyEq_sum fun s _ => hc s)
    filter_upwards [he] with x hx
    rw [hx, Finset.sum_apply]
    change 0 ≤ ∑ s ∈ I.powerset, c s * character s x
    have hi (s) : Integrable (fun y => f y * character s y) μ :=
      (Lp.memLp f).integrable_mul (char_mem s)
    calc
      0 ≤ ∫ y, f y * (∏ i ∈ I, (1 + a * sign (x i) * sign (y i))) ∂μ :=
        integral_nonneg_of_ae (((Lp.coeFn_nonneg f).mpr hf).mono fun y hy =>
          mul_nonneg hy (Finset.prod_nonneg fun i _ => by
            have hh : |a * sign (x i) * sign (y i)| ≤ 1 := by simpa [abs_mul,sign_abs] using ha
            linarith [(abs_le.mp hh).1]))
      _ = ∫ y, ∑ s ∈ I.powerset, (a^s.card * character s x) * (f y * character s y) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y => by
          dsimp only
          rw [Finset.prod_one_add, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by simp [character, Finset.prod_mul_distrib]; ring)
      _ = _ := by
        rw [integral_finsetSum _ (fun s _ => (hi s).const_mul _)]
        exact Finset.sum_congr rfl fun s _ => by rw [integral_const_mul, ← vector_inner]; dsimp [c]; ring
  exact ge_of_tendsto' ((multiplier_hasSum vector_orthonormal zero_le_one (coeff_bound ha) f).comp
    tendsto_finset_powerset_atTop_atTop) pos

private abbrev bias : ℝ := 1/8
private def S := noise bias (by norm_num)
private def T := S + noise (-bias) (by norm_num)

private def constantPart : H →L[ℝ] H :=
  (2:ℝ) • (innerSL ℝ (vector ∅)).smulRight (vector ∅)

private theorem constantPart_apply (x : H) :
    constantPart x = (2 * inner ℝ (vector ∅) x) • vector ∅ := by
  change (2:ℝ) • (inner ℝ (vector ∅) x • vector ∅) = _
  rw [smul_smul]

private def residualCoeff (s : Finset ℕ) : ℝ :=
  bias^s.card + (-bias)^s.card - (if s = ∅ then 2 else 0)

private theorem residual_bound (s : Finset ℕ) : |residualCoeff s| ≤ 2*bias^2 := by
  by_cases h0 : s = ∅
  · subst s; norm_num [residualCoeff]
  have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  by_cases h1 : s.card = 1
  · norm_num [residualCoeff,h0,h1]
  have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ bias) (by norm_num : bias ≤ 1) (show 2 ≤ s.card by omega)
  calc
    |residualCoeff s| = |bias^s.card + (-bias)^s.card| := by simp [residualCoeff,h0]
    _ ≤ _ := abs_add_le ..
    _ ≤ _ := by simp only [abs_pow,abs_neg,abs_of_nonneg (by norm_num : 0 ≤ bias)]; linarith

private theorem norm_residual : ‖T-constantPart‖ ≤ 2*bias^2 := by
  have hM : 0 ≤ 2*bias^2 := by norm_num
  have he : T-constantPart = multiplier vector_orthonormal hM residual_bound := by
    apply ContinuousLinearMap.ext
    intro x
    have hc : HasSum (fun s : Finset ℕ => if s = ∅ then (2*inner ℝ (vector ∅) x) • vector ∅ else 0)
        (constantPart x) := constantPart_apply x ▸ hasSum_ite_eq _ _
    have h := ((multiplier_hasSum vector_orthonormal zero_le_one (coeff_bound (a := bias) (by norm_num)) x).add
      (multiplier_hasSum vector_orthonormal zero_le_one (coeff_bound (a := -bias) (by norm_num)) x)).sub hc
    exact h.unique ((multiplier_hasSum vector_orthonormal hM residual_bound x).congr_fun fun s => by
      by_cases hs : s = ∅ <;> simp [hs, residualCoeff, sub_smul, add_smul, sub_mul, add_mul])
  rw [he]
  exact ContinuousLinearMap.opNorm_le_bound _ hM fun x =>
    le_of_tendsto' (multiplier_hasSum vector_orthonormal hM residual_bound x).norm
      (partial_norm vector_orthonormal hM residual_bound x)

private theorem complex_constant_finite : FiniteRank (complexify constantPart) := by
  let v : Complexification H := ⟨vector ∅,0⟩
  apply Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ v)
  rintro _ ⟨x,rfl⟩
  let c : ℂ := ⟨2 * inner ℝ (vector ∅) x.re, 2 * inner ℝ (vector ∅) x.im⟩
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c,?_⟩
  ext <;> simp [v, c, complexify, constantPart_apply]

private theorem complexified_radius_le {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] (T P : X →L[ℝ] X) (hK : IsCompactOperator (complexify P)) :
    realEssentialSpectralRadius T ≤ ENNReal.ofReal (2 * ‖T-P‖) := by
  let A := complexify T
  let F := complexify P
  let π := calkinMap (Complexification X)
  have hπ : π (A-F) = π A := by
    rw [map_sub, show π F = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hK, sub_zero]
  have hs : A-F = complexify (T-P) := by ext x <;> rfl
  have hn : ‖π A‖ ≤ 2*‖T-P‖ := calc
    _ = ‖π (A-F)‖ := congrArg norm hπ.symm
    _ ≤ ‖A-F‖ := Submodule.Quotient.norm_mk_le (compactIdeal (Complexification X)) (A-F)
    _ ≤ _ := hs ▸ norm_complexify_le (T-P)
  have he : ENNReal.ofReal ‖π A‖ = (‖π A‖₊ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)
  exact (spectralRadius_le_nnnorm (𝕜 := ℂ) (π A)).trans (he ▸ ENNReal.ofReal_le_ofReal hn)

private theorem real_radius_T : realEssentialSpectralRadius T ≤ ENNReal.ofReal (4*bias^2) :=
  (complexified_radius_le T constantPart complex_constant_finite.isCompact).trans
    (ENNReal.ofReal_le_ofReal (by linarith [norm_residual]))

private theorem pair_norm (x : H) : ‖(⟨x,0⟩ : Complexification H)‖ = ‖x‖ := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice H
  change ‖VectorLattice.complexModulus x 0‖ = ‖x‖
  rw [VectorLattice.complexModulus_zero_right, norm_abs_eq_norm]

private theorem bias_mem_spectrum :
    (bias:ℂ) ∈ spectrum ℂ (calkinMap (Complexification H) (complexify S)) := by
  let A := algebraMap ℂ (Complexification H →L[ℂ] Complexification H) (bias:ℂ) - complexify S
  let π := calkinMap (Complexification H)
  intro hinv
  have hi : IsUnit (algebraMap ℂ _ (bias:ℂ) - π (complexify S)) := hinv
  have hh : IsUnit (π A) := by simpa only [A, map_sub, AlgHom.commutes] using hi
  obtain ⟨u,hu⟩ := hh
  obtain ⟨B,hB⟩ := Ideal.Quotient.mk_surjective (I := compactIdeal (Complexification H))
    (↑u⁻¹ : Calkin (Complexification H))
  change π B = _ at hB
  let K := 1 - B*A
  have hK : IsCompactOperator K := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change π (1-B*A) = 0; rw [map_sub,map_one,map_mul,hB,← hu,Units.inv_mul,sub_self])
  let e := fun j : ℕ => (⟨vector {j},0⟩ : Complexification H)
  have he (j) : ‖e j‖ = 1 := (pair_norm _).trans (vector_orthonormal.1 _)
  have hev (j) : S (vector {j}) = bias • vector {j} := by
    simpa only [Finset.card_singleton,pow_one,S,noise] using
      multiplier_vector vector_orthonormal zero_le_one (coeff_bound (a := bias) (by norm_num)) ({j} : Finset ℕ)
  have hk (j) : K (e j) = e j := by
    have hz : A (e j) = 0 := by
      change ((bias:ℂ) • e j) - complexify S (e j) = 0
      apply sub_eq_zero.mpr
      ext <;> simp [e,complexify,hev]
    change e j - B (A (e j)) = _
    rw [hz,map_zero,sub_zero]
  have sep {i j : ℕ} (hij : i ≠ j) : 1 ≤ ‖e i-e j‖ := by
    change 1 ≤ ‖(⟨vector {i} - vector {j}, (0:H)-0⟩ : Complexification H)‖
    rw [sub_zero,pair_norm]
    have hinner : inner ℝ (vector {i}) (vector {j}) = 0 :=
      vector_orthonormal.2 (by simpa using hij)
    have hsq := norm_sub_sq_real (vector {i}) (vector {j})
    rw [vector_orthonormal.1,vector_orthonormal.1,hinner] at hsq
    nlinarith [norm_nonneg (vector {i}-vector {j})]
  obtain ⟨C,hC,hcover⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) 1
  obtain ⟨_,_,s,hs,hlim⟩ := hC.tendsto_subseq (x := e) fun j =>
    hcover ⟨e j,mem_closedBall_zero_iff.mpr (he j).le,hk j⟩
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq 1 one_pos
  exact (sep (hs (Nat.lt_succ_self n)).ne').not_gt (by rw [← dist_eq_norm]; exact hn _ (Nat.le_succ n))

private theorem strict : Dominated S T ∧ realEssentialSpectralRadius T < realEssentialSpectralRadius S := by
  have hdom : Dominated S T := ⟨noise_positive _, by
    change Positive (S + noise (-bias) _ - S).toLinearMap
    rw [add_sub_cancel_left]; exact noise_positive _⟩
  have hlow : (‖(bias:ℂ)‖₊ : ℝ≥0∞) ≤ realEssentialSpectralRadius S := by
    rw [realEssentialSpectralRadius,essentialSpectralRadius,spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le _ bias_mem_spectrum le_rfl
  refine ⟨hdom, real_radius_T.trans_lt ((show ENNReal.ofReal (4*bias^2) < (‖(bias:ℂ)‖₊ : ℝ≥0∞) from ?_).trans_le hlow)⟩
  have he : ENNReal.ofReal ‖(bias:ℂ)‖ = (‖(bias:ℂ)‖₊ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)
  rw [← he]
  norm_num [bias,Complex.norm_real,Real.norm_eq_abs]

end WalshExample

/-- §1, de Pagter–Schep. There are dominated operators whose essential radii increase. -/
theorem exists_dominated_larger_radius :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : Lattice X) (_ : IsOrderedAddMonoid X)
      (_ : BanachLattice X) (S T : X →L[ℝ] X), Dominated S T ∧
        realEssentialSpectralRadius T < realEssentialSpectralRadius S := by
  exact ⟨WalshExample.H, inferInstance, inferInstance, inferInstance, inferInstance,
    WalshExample.S, WalshExample.T, WalshExample.strict⟩
end DominationRiesz
