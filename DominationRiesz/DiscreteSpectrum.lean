import DominationRiesz.Approximation
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Algebra.Polynomial.Roots

/-! # Discreteness of the nonzero spectrum of a Riesz operator -/

noncomputable section
open Set Filter
open scoped Topology

namespace DominationRiesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Outside the norm of the remainder, spectral points of a compact perturbation
are eigenvalues. Factor the shifted operator and apply the compact Fredholm alternative. -/
private theorem eigenvector_of_compact_perturbation {A F : E →L[ℂ] E} {z : ℂ}
    (hF : IsCompactOperator F) (hr : ‖A-F‖ < ‖z‖) (hz : z ∈ spectrum ℂ A) :
    ∃ x, Module.End.HasEigenvector A.toLinearMap z x := by
  let R := A-F
  have hzpos := (norm_nonneg (A-F)).trans_lt hr
  have hz0 := norm_pos_iff.mp hzpos
  have hD : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - R) := by
    have hnr : ‖z⁻¹ • R‖ < 1 := by rw [norm_smul, norm_inv, inv_mul_eq_div, div_lt_one hzpos]; exact hr
    have h := ((isUnit_iff_ne_zero.mpr hz0).map (algebraMap ℂ (E →L[ℂ] E))).mul (isUnit_one_sub_of_norm_lt_one hnr)
    simpa [← Algebra.smul_def, smul_sub, smul_smul, hz0, Algebra.algebraMap_eq_smul_one] using h
  let D := hD.unit
  let K := (↑D⁻¹ : E →L[ℂ] E) * F
  have hprod : (D : E →L[ℂ] E) * (1-K) = algebraMap ℂ (E →L[ℂ] E) z - A := by
    simp only [K, mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
    change (algebraMap ℂ (E →L[ℂ] E) z - (A-F)) - F = _
    abel
  have hsp : (1:ℂ) ∈ spectrum ℂ K := by
    contrapose! hz
    apply spectrum.notMem_iff.mpr
    rw [← hprod]
    exact D.isUnit.mul (by simpa using spectrum.notMem_iff.mp hz)
  have hK : IsCompactOperator K := hF.clm_comp (↑D⁻¹ : E →L[ℂ] E)
  obtain ⟨x,hx⟩ := ((hK.hasEigenvalue_iff_mem_spectrum one_ne_zero).2 hsp).exists_hasEigenvector
  refine ⟨x,Module.End.mem_eigenspace_iff.mpr ?_,hx.2⟩
  have hfix : K x = x := by simpa using hx.apply_eq_smul
  have he := DFunLike.congr_fun hprod x
  change (D : E →L[ℂ] E) (x - K x) = z • x - A x at he
  rw [hfix, sub_self, map_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

omit [CompleteSpace E] in
private theorem far_in_subspace {V W : Submodule ℂ E} (h : V < W) (hc : IsClosed (V : Set E)) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ ∀ y ∈ V, 1/2 ≤ ‖x-y‖ := by
  obtain ⟨a,ha,hav⟩ := IsConcreteLE.exists_of_lt h
  let S := V.comap W.subtype
  obtain ⟨x,_,hx,hd⟩ := riesz_lemma_of_lt_one (F := S) (hc.preimage W.subtypeL.continuous)
    ⟨⟨a,ha⟩,hav⟩ (by norm_num : (1/2:ℝ) < 1)
  exact ⟨x.val,x.2,hx,fun y hy => hd ⟨y,h.le hy⟩ hy⟩

/-- An infinite list of different peripheral eigenvalues gives a sequence of nested
invariant spans. Riesz's lemma separates their images too far for the compact approximant. -/
private theorem finite_outer_of_approx {A F : E →L[ℂ] E} (hF : IsCompactOperator F) {q : ℝ}
    (hq : 0 < q) (hAF : ‖A-F‖ < q/8) : {z ∈ spectrum ℂ A | q < ‖z‖}.Finite := by
  classical
  by_contra hinf
  let s := {z ∈ spectrum ℂ A | q < ‖z‖}
  let e := Set.Infinite.natEmbedding s hinf
  let z := fun n => (e n).val
  have hz (n) : q < ‖z n‖ := (e n).property.2
  choose v hv using fun n => eigenvector_of_compact_perturbation hF
    (hAF.trans ((by linarith : q/8 < q).trans (hz n))) (e n).property.1
  have hi := Module.End.eigenvectors_linearIndependent' A.toLinearMap z (Subtype.val_injective.comp e.injective) v hv
  let V := fun n : ℕ => Submodule.span ℂ (v '' Iio n)
  have hmono : Monotone V := fun _ _ h => Submodule.span_mono (image_mono (Iio_subset_Iio h))
  have hlt (n : ℕ) : V n < V (n+1) := lt_of_le_of_ne (hmono (Nat.le_succ n)) (fun he =>
    hi.notMem_span_image (s := Iio n) (lt_irrefl n) (by
      change v n ∈ V n; rw [he]; exact Submodule.subset_span ⟨n,Nat.lt_succ_self n,rfl⟩))
  have closed (n) : IsClosed (V n : Set E) := by
    have : FiniteDimensional ℂ (V n) := .of_fg (Submodule.fg_span ((Set.finite_lt_nat n).image v))
    exact (V n).closed_of_finiteDimensional
  choose x hx hnorm hfar using fun n => far_in_subspace (hlt n) (closed n)
  have hev (j) : A (v j) = z j • v j := (hv j).apply_eq_smul
  have invariant (n) : V n ≤ (V n).comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change A (v j) ∈ V n
    rw [hev]
    exact (V n).smul_mem _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  have lower (n) : V (n+1) ≤ (V n).comap (A - z n • 1 : E →L[ℂ] E).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change A (v j) - z n • v j ∈ V n
    rw [hev]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · simp
    · exact (V n).sub_mem ((V n).smul_mem _ (Submodule.subset_span ⟨j,hj',rfl⟩))
        ((V n).smul_mem _ (Submodule.subset_span ⟨j,hj',rfl⟩))
  have hsep {i j : ℕ} (hij : i < j) : q/2 ≤ ‖A (x j) - A (x i)‖ := by
    let d := A (x j) - z j • x j
    have hd : d ∈ V j := lower j (hx j)
    let y := (z j)⁻¹ • (A (x i) - d)
    have hy : y ∈ V j := (V j).smul_mem _ ((V j).sub_mem (invariant j (hmono hij (hx i))) hd)
    have hzne : z j ≠ 0 := norm_pos_iff.mp (hq.trans (hz j))
    have he : z j • (x j - y) = A (x j) - A (x i) := by
      simp [y, d, smul_sub, smul_smul, hzne]; module
    rw [← he, norm_smul]
    nlinarith [mul_le_mul (hz j).le (hfar j y hy) (by norm_num : (0:ℝ) ≤ 1/2) (norm_nonneg (z j))]
  obtain ⟨K,hK,hFK⟩ := hF.image_closedBall_subset_compact (f := F.toLinearMap) 1
  obtain ⟨_,_,p,hp,hlim⟩ := hK.tendsto_subseq fun j => hFK ⟨x j,mem_closedBall_zero_iff.mpr (hnorm j).le,rfl⟩
  obtain ⟨i,hi⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (q/4) (by positivity)
  have hdist : ‖F (x (p (i+1))) - F (x (p i))‖ < q/4 := by
    rw [← dist_eq_norm]; exact hi (i+1) (Nat.le_succ i)
  have herror (j) : ‖A (x j) - F (x j)‖ ≤ ‖A-F‖ := by
    simpa [sub_apply, hnorm] using (A-F).le_opNorm (x j)
  have htotal (j k) : ‖A (x j) - A (x k)‖ ≤ ‖A-F‖ + ‖F (x j) - F (x k)‖ + ‖A-F‖ := by
    calc
      _ = ‖((A (x j)-F (x j)) + (F (x j)-F (x k))) - (A (x k)-F (x k))‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (herror j) le_rfl)) (herror k))
  linarith [htotal (p (i+1)) (p i), hsep (hp (Nat.lt_succ_self i))]

theorem finite_riesz_outer_spectrum {T : E →L[ℂ] E} (hT : IsRiesz T) {q : ℝ} (hq : 0 < q) :
    {z ∈ spectrum ℂ T | q < ‖z‖}.Finite := by
  obtain ⟨m,F,hm,hF,ha⟩ := exists_power_finiteRank_approx hT (div_pos hq (by norm_num : (0:ℝ) < 8))
  have he : ‖T^m-F‖ < q^m / 8 := ha.trans_le (by
    rw [div_pow]; apply div_le_div_of_nonneg_left (pow_nonneg hq.le _) (by norm_num)
    exact le_self_pow₀ (by norm_num) hm.ne')
  have hf := finite_outer_of_approx hF.isCompact (pow_pos hq _) he
  have hroot (a : ℂ) : {z : ℂ | z^m = a}.Finite := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hm a)
  apply (hf.biUnion fun a _ => hroot a).subset
  intro z hz
  apply mem_iUnion.mpr
  exact ⟨z^m, mem_iUnion.mpr ⟨⟨spectrum.pow_mem_pow T m hz.1,
    by rw [norm_pow]; exact pow_lt_pow_left₀ hz.2 hq.le hm.ne'⟩, rfl⟩⟩

end DominationRiesz
