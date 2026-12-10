import DominationRiesz.Basic
import BanLat.Examples.CofK.Dual
import BanLat.Preliminaries.EberleinSmulian
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Positive bilinear forms on real spaces of continuous functions (§2) -/

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators NNReal ENNReal Topology

namespace DominationRiesz

/-- §§2–3. Currying equips real bounded bilinear forms with the norm over both unit balls. -/
abbrev RealBilinearForm (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := X →L[ℝ] Y →L[ℝ] ℝ

/-- §2. Bounded bilinear forms on the two spaces of real continuous functions. -/
abbrev BilinearForm (K L : Type*) [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] :=
  RealBilinearForm C(K, ℝ) C(L, ℝ)

variable {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [TopologicalSpace L] [CompactSpace L] [T2Space L]

/-- §2. Positivity in both arguments on their positive cones. -/
def PositiveForm (c : BilinearForm K L) : Prop :=
  ∀ f g, 0 ≤ f → 0 ≤ g → 0 ≤ c f g

/-- §2. The continuous function `(s,t) ↦ f(s)g(t)`. -/
def elementaryTensor (f : C(K, ℝ)) (g : C(L, ℝ)) : C(K × L, ℝ) :=
  f.comp ContinuousMap.fst * g.comp ContinuousMap.snd

/-- A finite continuous partition supported where the sampled values are within ε. -/
private theorem samplingPartition {V : Type*} [PseudoMetricSpace V] (F : C(K, V))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (s : Fin d → K) (w : Fin d → C(K, ℝ)), (∀ j, 0 ≤ w j) ∧
      (∀ x, ∑ j, w j x = 1) ∧ ∀ j x, w j x ≠ 0 → dist (F x) (F (s j)) < ε := by
  classical
  let U := fun a : K => F ⁻¹' Metric.ball (F a) ε
  have ho : ∀ a, IsOpen (U a) := fun _ => Metric.isOpen_ball.preimage F.continuous
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩)
  let s : Fin t.card → K := fun j => t.equivFin.symm j
  have hc : univ ⊆ ⋃ j, U (s j) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨t.equivFin ⟨a, hat⟩, by simpa [s] using hxa⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun j => U (s j)) (fun j => ho _) hc
  exact ⟨_, s, fun j => w j, fun j x => w.nonneg j x,
    fun x => by simpa [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x),
    fun j x hx => hw j (subset_tsupport _ hx)⟩

private theorem weighted_sample_error {d : ℕ} (a : ℝ) (b w : Fin d → ℝ)
    (hw : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1) {ε : ℝ}
    (h : ∀ j, w j ≠ 0 → |a - b j| ≤ ε) : |a - ∑ j, b j * w j| ≤ ε := by
  calc
    |a - ∑ j, b j * w j| = |∑ j, (a - b j) * w j| := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one]
    _ ≤ ∑ j, |(a - b j) * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ε * w j := Finset.sum_le_sum fun j _ => by
      by_cases hj : w j = 0
      · simp [hj]
      · simpa [abs_mul, abs_of_nonneg (hw j)] using mul_le_mul_of_nonneg_right (h j hj) (hw j)
    _ = ε := by rw [← Finset.mul_sum, h1, mul_one]

/-- Lemma 2.1, proof. One partition of unity approximates all the given functions. -/
theorem exists_partition_approximation {m : ℕ} (f : Fin m → C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (s : Fin d → K) (w : Fin d → C(K, ℝ)),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, ‖f i - ∑ j, f i (s j) • w j‖ ≤ ε := by
  let F : C(K, Fin m → ℝ) := ⟨fun x i => f i x, continuous_pi fun i => (f i).continuous⟩
  obtain ⟨d, s, w, hw, h1, h⟩ := samplingPartition F hε
  refine ⟨d, s, w, hw, ?_, fun i => (ContinuousMap.norm_le _ hε.le).2 fun x => ?_⟩
  · ext x
    simpa [ContinuousMap.sum_apply] using h1 x
  · simpa [ContinuousMap.sum_apply, Real.norm_eq_abs] using
      weighted_sample_error (f i x) (fun j => f i (s j)) (fun j => w j x)
        (fun j => hw j x) (h1 x) (fun j hj => by
          simpa [F, Real.dist_eq] using ((dist_pi_lt_iff hε).1 (h j x hj) i).le)

omit [T2Space K] [T2Space L] in
private theorem positiveForm_abs_le {c : BilinearForm K L} (hc : PositiveForm c)
    {w : C(K, ℝ)} (hw : 0 ≤ w) (g : C(L, ℝ)) {M : ℝ} (hg : ∀ y, |g y| ≤ M) :
    |c w g| ≤ M * c w 1 := by
  have hp : Positive (c w).toLinearMap := fun a ha => hc w a hw ha
  have h : |g| ≤ M • (1 : C(L, ℝ)) := fun y => by simpa using hg y
  calc
    |c w g| ≤ c w |g| := Positive.abs_le_map_abs hp g
    _ ≤ c w (M • 1) := (Positive.monotone_iff.mpr hp) h
    _ = _ := by simp

/-- Lemma 2.1, proof. Freezing the first coordinate in a positive partition of unity. -/
theorem partition_tensorSum_estimate {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L]
    {c : BilinearForm K L} (hc : PositiveForm c) {m d : ℕ}
    (f : Fin m → C(K, ℝ)) (g : Fin m → C(L, ℝ)) (s : Fin d → K) (w : Fin d → C(K, ℝ))
    (hw : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ i, ‖f i - ∑ j, f i (s j) • w j‖ ≤ ε) :
    let H := ∑ i, elementaryTensor (f i) (g i)
    let sampled := ∑ j, c (w j) (∑ i, f i (s j) • g i)
    |(∑ i, c (f i) (g i)) - sampled| ≤ ε * ‖c‖ * ∑ i, ‖g i‖ ∧
      |sampled| ≤ c 1 1 * ‖H‖ ∧ (0 ≤ H → 0 ≤ sampled) := by
  let H := ∑ i, elementaryTensor (f i) (g i)
  let v := fun j => ∑ i, f i (s j) • g i
  let p := fun i => ∑ j, f i (s j) • w j
  have hv (j y) : v j y = H (s j, y) := by
    simp [v, H, elementaryTensor, ContinuousMap.sum_apply]
  have hfreeze : ∑ i, c (p i) (g i) = ∑ j, c (w j) (v j) := by
    simp only [p, v, map_sum, map_smul, sum_apply, smul_apply]
    exact Finset.sum_comm
  have hmass : ∑ j, c (w j) 1 = c 1 1 := by
    simpa [map_sum, sum_apply] using congrArg (fun z => c z 1) h1
  refine ⟨?_, ?_, fun hH => Finset.sum_nonneg fun j _ =>
    hc _ _ (hw j) (fun y => by change 0 ≤ v j y; rw [hv]; exact hH _)⟩
  · calc
      |(∑ i, c (f i) (g i)) - ∑ j, c (w j) (v j)| =
          |∑ i, c (f i - p i) (g i)| := by
            simp only [← hfreeze, map_sub, sub_apply, Finset.sum_sub_distrib]
      _ ≤ ∑ i, |c (f i - p i) (g i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (ε * ‖c‖) * ‖g i‖ := Finset.sum_le_sum fun i _ =>
        (c.le_opNorm₂ (f i - p i) (g i)).trans (by
          rw [mul_comm ε]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hf i) (norm_nonneg c)) le_rfl
            (norm_nonneg _) (mul_nonneg (norm_nonneg c) hε.le))
      _ = _ := (Finset.mul_sum ..).symm
  · calc
      |∑ j, c (w j) (v j)| ≤ ∑ j, |c (w j) (v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ‖H‖ * c (w j) 1 := Finset.sum_le_sum fun j _ =>
        positiveForm_abs_le hc (hw j) _ (fun y => by rw [hv]; exact H.norm_coe_le_norm _)
      _ = _ := by rw [← Finset.mul_sum, hmass, mul_comm]

private theorem le_of_arbitrary_error {a b C : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * C) :
    a ≤ b := by
  have hc : Continuous (fun ε : ℝ => b + ε * C) := by fun_prop
  have hl : Tendsto (fun ε : ℝ => b + ε * C) (𝓝[>] 0) (𝓝 b) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto hl (Filter.mem_of_superset self_mem_nhdsWithin h)

/-- Lemma 2.1, proof. The tensor sum determines its evaluation, which is positive and bounded. -/
theorem tensorSum_estimates {c : BilinearForm K L} (hc : PositiveForm c) {m : ℕ}
    (f : Fin m → C(K, ℝ)) (g : Fin m → C(L, ℝ)) :
    let H := ∑ i, elementaryTensor (f i) (g i)
    |∑ i, c (f i) (g i)| ≤ c 1 1 * ‖H‖ ∧
      (0 ≤ H → 0 ≤ ∑ i, c (f i) (g i)) := by
  let H := ∑ i, elementaryTensor (f i) (g i)
  let a := ∑ i, c (f i) (g i)
  let D := ‖c‖ * ∑ i, ‖g i‖
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ b : ℝ,
      |a - b| ≤ ε * D ∧ |b| ≤ c 1 1 * ‖H‖ ∧ (0 ≤ H → 0 ≤ b) := by
    obtain ⟨d, s, w, hw, h1, hf⟩ := exists_partition_approximation f hε
    exact ⟨_, by simpa only [a, D, H, mul_assoc] using
      partition_tensorSum_estimate hc f g s w hw h1 hε hf⟩
  constructor
  · apply le_of_arbitrary_error (C := D)
    intro ε hε
    obtain ⟨b, hb, hnorm, _⟩ := approx ε hε
    calc |a| = |(a - b) + b| := by rw [sub_add_cancel]
         _ ≤ |a - b| + |b| := abs_add_le ..
         _ ≤ _ := by linarith
  · intro hH
    have hz : -a ≤ 0 := le_of_arbitrary_error (C := D) fun ε hε => by
      obtain ⟨b, hb, _, hpos⟩ := approx ε hε
      linarith [neg_abs_le (a - b), hpos hH]
    exact neg_nonpos.mp hz

/-- Lemma 2.1, proof. Finite sums of elementary tensors are uniformly dense. -/
theorem dense_span_elementaryTensor {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L]
    :
    Dense (Submodule.span ℝ (range (fun p : C(K, ℝ) × C(L, ℝ) =>
      elementaryTensor p.1 p.2)) : Set C(K × L, ℝ)) := by
  refine Metric.dense_iff.mpr fun H ε hε => ?_
  obtain ⟨d, s, w, hw, h1, h⟩ := samplingPartition H.curry (half_pos hε)
  let G := ∑ j, elementaryTensor (w j) (H.curry (s j))
  have hG : G ∈ Submodule.span ℝ (range (fun p : C(K, ℝ) × C(L, ℝ) =>
      elementaryTensor p.1 p.2)) :=
    Submodule.sum_mem _ fun j _ => Submodule.subset_span
      (mem_range_self (f := fun p : C(K, ℝ) × C(L, ℝ) => elementaryTensor p.1 p.2)
        (w j, H.curry (s j)))
  refine ⟨G, lt_of_le_of_lt ?_ (half_lt_self hε), hG⟩
  rw [dist_comm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (half_pos hε).le).2
  rintro ⟨x, y⟩
  have hxy (j : Fin d) (hj : w j x ≠ 0) : |H (x,y) - H (s j,y)| ≤ ε / 2 :=
    (ContinuousMap.norm_coe_le_norm (H.curry x - H.curry (s j)) y).trans
      (by simpa only [dist_eq_norm] using (h j x hj).le)
  simpa [G, elementaryTensor, ContinuousMap.sum_apply, Real.norm_eq_abs, mul_comm] using
    weighted_sample_error (H (x,y)) (fun j => H (s j,y)) (fun j => w j x)
      (fun j => hw j x) (h1 x) hxy

private theorem tensorCombination_bound {c : BilinearForm K L} (hc : PositiveForm c)
    (l : (C(K, ℝ) × C(L, ℝ)) →₀ ℝ) :
    |Finsupp.linearCombination ℝ (fun p : C(K, ℝ) × C(L, ℝ) => c p.1 p.2) l| ≤
      c 1 1 * ‖Finsupp.linearCombination ℝ (fun p : C(K, ℝ) × C(L, ℝ) =>
        elementaryTensor p.1 p.2) l‖ := by
  classical
  let e := l.support.equivFin.symm
  have smul_tensor (r : ℝ) (f : C(K, ℝ)) (g : C(L, ℝ)) :
      elementaryTensor (r • f) g = r • elementaryTensor f g := by
    ext x; simp [elementaryTensor]
  have hb := (tensorSum_estimates hc (fun i => l (e i) • (e i).val.1)
    (fun i => (e i).val.2)).1
  simp only [map_smul, smul_apply, smul_tensor] at hb
  rw [e.sum_comp (fun j : l.support => l j • c j.val.1 j.val.2),
    e.sum_comp (fun j : l.support => l j • elementaryTensor j.val.1 j.val.2)] at hb
  rw [l.support.sum_coe_sort (fun p => l p • c p.1 p.2),
    l.support.sum_coe_sort (fun p => l p • elementaryTensor p.1 p.2)] at hb
  exact hb

private theorem eq_of_agree_on_tensors {P Q : StrongDual ℝ C(K × L, ℝ)}
    (h : ∀ f g, P (elementaryTensor f g) = Q (elementaryTensor f g)) : P = Q :=
  ContinuousLinearMap.ext_on dense_span_elementaryTensor (by rintro _ ⟨⟨f,g⟩, rfl⟩; exact h f g)

/-- A bound through a linear map descends to its image and extends by Hahn–Banach. -/
private theorem extend_from_range {W V : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : W →ₗ[ℝ] V) (B : W →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ l, |B l| ≤ C * ‖A l‖) :
    ∃ Λ : StrongDual ℝ V, (∀ l, Λ (A l) = B l) ∧ ‖Λ‖ ≤ C := by
  have hs : Function.Surjective A.rangeRestrict := LinearMap.range_eq_top.mp A.range_rangeRestrict
  have hk : A.rangeRestrict.ker ≤ B.ker := by
    intro l hl
    have hz : A l = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hl)
    exact LinearMap.mem_ker.mpr (by simpa [hz] using hb l)
  let D := LinearMap.liftOfSurjective hs ⟨B, hk⟩
  have hD (l) : D (A.rangeRestrict l) = B l := LinearMap.equivOfSurjective_apply hs hk
  have hbound (x : A.range) : ‖D x‖ ≤ C * ‖x‖ := by
    obtain ⟨l, rfl⟩ := hs x
    rw [hD]; exact hb l
  let F := D.mkContinuous C hbound
  obtain ⟨Λ, hΛ, hnorm⟩ := exists_extension_norm_eq A.range F
  exact ⟨Λ, fun l => (hΛ (A.rangeRestrict l)).trans (hD l), hnorm.le.trans (F.opNorm_le_bound hC hbound)⟩

/-- Lemma 2.1, proof. The induced functional extends uniquely and positively. -/
theorem existsUnique_tensorFunctional {c : BilinearForm K L} (hc : PositiveForm c) :
    ∃! Λ : StrongDual ℝ C(K × L, ℝ), 0 ≤ Λ ∧
      ∀ f g, Λ (elementaryTensor f g) = c f g := by
  classical
  let A := Finsupp.linearCombination ℝ (fun p : C(K, ℝ) × C(L, ℝ) => elementaryTensor p.1 p.2)
  let B := Finsupp.linearCombination ℝ (fun p : C(K, ℝ) × C(L, ℝ) => c p.1 p.2)
  obtain ⟨Λ, hΛ, hΛnorm⟩ := extend_from_range A B (hc 1 1 zero_le_one zero_le_one)
    (tensorCombination_bound hc)
  have hagree (f g) : Λ (elementaryTensor f g) = c f g := by
    simpa only [A, B, Finsupp.linearCombination_single, one_smul] using hΛ (Finsupp.single (f, g) 1)
  have hc₁ := hc 1 1 zero_le_one zero_le_one
  have hΛ1 : Λ 1 = c 1 1 := by simpa [elementaryTensor] using hagree 1 1
  refine ⟨Λ, ⟨StrongDual.nonneg_iff.mpr (fun f hf => ?_), hagree⟩, ?_⟩
  · have hn : ‖‖f‖ • (1 : C(K × L, ℝ)) - f‖ ≤ ‖f‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
        have hx := (le_abs_self (f x)).trans (f.norm_coe_le_norm x)
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx)] using (show 0 ≤ f x from hf x)
    have hb := (le_abs_self (Λ (‖f‖ • 1 - f))).trans ((Λ.le_opNorm _).trans
      (mul_le_mul hΛnorm hn (norm_nonneg _) hc₁))
    rw [map_sub, map_smul, hΛ1, smul_eq_mul] at hb
    linarith
  · exact fun P hP => eq_of_agree_on_tensors fun f g => (hP.2 f g).trans (hagree f g).symm

-- On arbitrary compact Hausdorff spaces, use the Borel σ-algebra of the product topology.
local instance productBorel (K L : Type*) [TopologicalSpace K] [TopologicalSpace L] :
    MeasurableSpace (K × L) := borel (K × L)

local instance (K L : Type*) [TopologicalSpace K] [TopologicalSpace L] :
    BorelSpace (K × L) := ⟨rfl⟩

/-- Lemma 2.1. A finite regular positive Borel measure with all prescribed tensor integrals. -/
def Represents (γ : Measure (K × L)) (c : BilinearForm K L) : Prop :=
  γ.Regular ∧ IsFiniteMeasure γ ∧ ∀ f g, c f g = ∫ z, elementaryTensor f g z ∂γ

private def integralFunctional {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] : StrongDual ℝ C(Y, ℝ) :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 μ ℝ)

private theorem integralFunctional_apply {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (f : C(Y, ℝ)) :
    integralFunctional μ f = ∫ y, f y ∂μ :=
  ((L1.integral_eq _).symm.trans (L1.integral_eq_integral _)).trans
    (integral_congr_ae (ContinuousMap.coeFn_toLp μ f))

/-- Lemma 2.1 (`lem:measure`), existence and uniqueness. -/
theorem existsUnique_representingMeasure {c : BilinearForm K L} (hc : PositiveForm c) :
    ∃! γ : Measure (K × L), Represents γ c := by
  obtain ⟨Λ, ⟨hpos, hΛ⟩, _⟩ := existsUnique_tensorFunctional hc
  let μ := StrongDual.measureOfNonneg Λ hpos
  refine ⟨μ, ⟨inferInstance, inferInstance, fun f g =>
    (hΛ f g).symm.trans (StrongDual.integral_measureOfNonneg Λ hpos _).symm⟩, ?_⟩
  rintro ν ⟨hreg, hfin, hν⟩
  have heq : integralFunctional ν = Λ := eq_of_agree_on_tensors fun f g =>
    (integralFunctional_apply ν _).trans ((hν f g).symm.trans (hΛ f g).symm)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact (integralFunctional_apply ν f.toContinuousMap).symm.trans
    ((DFunLike.congr_fun heq _).trans (StrongDual.integral_measureOfNonneg Λ hpos _).symm)

/-- Lemma 2.1. The unique measure furnished by the existence theorem. -/
def representingMeasure {c : BilinearForm K L} (hc : PositiveForm c) : Measure (K × L) :=
  (existsUnique_representingMeasure hc).exists.choose

/-- Lemma 2.1. The chosen measure satisfies the integral identity and regularity conditions. -/
theorem representingMeasure_spec {c : BilinearForm K L} (hc : PositiveForm c) :
    Represents (representingMeasure hc) c := by
  exact (existsUnique_representingMeasure hc).exists.choose_spec

/-- Lemma 2.1 (`lem:measure`), monotonicity of the representing measure. -/
theorem representingMeasure_mono {a b : BilinearForm K L} (ha : PositiveForm a)
    (hab : PositiveForm (b - a)) {σ τ : Measure (K × L)}
    (hσ : Represents σ a) (hτ : Represents τ b) : σ ≤ τ := by
  obtain ⟨ρ, hρ⟩ := (existsUnique_representingMeasure hab).exists
  obtain ⟨hsr, hsf, hs⟩ := hσ
  obtain ⟨hrr, hrf, hr⟩ := hρ
  have hb : PositiveForm b := fun f g hf hg => by
    have := hab f g hf hg
    change 0 ≤ b f g - a f g at this
    linarith [ha f g hf hg]
  have hsum : Represents (σ + ρ) b := by
    refine ⟨inferInstance, inferInstance, fun f g => ?_⟩
    have hi (μ : Measure (K × L)) [IsFiniteMeasure μ] : Integrable (elementaryTensor f g) μ := by
      simpa using (elementaryTensor f g).continuous.continuousOn.integrableOn_compact
        (μ := μ) isCompact_univ
    rw [integral_add_measure (hi σ) (hi ρ), ← hs, ← hr]
    change b f g = a f g + (b f g - a f g)
    abel
  rw [← (existsUnique_representingMeasure hb).unique hsum hτ]
  exact Measure.le_add_right le_rfl

/-- Lemma 2.2. Every centre of an internal net belongs to the set being covered. -/
def HasInternalNet {X : Type*} [PseudoMetricSpace X] (t : ℝ≥0) (M : Set X) : Prop :=
  ∃ N ⊆ M, N.Finite ∧ Metric.IsCover t M N

private theorem finiteRank_pairing_expansion {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : RealBilinearForm X Y) (hk : FiniteRank k) :
    ∃ (d : ℕ) (μ : Fin d → StrongDual ℝ X) (ν : Fin d → StrongDual ℝ Y),
      ∀ f g, k f g = ∑ l, μ l f * ν l g := by
  let : Module.Free ℝ k.toLinearMap.range := Module.Free.of_divisionRing ℝ k.toLinearMap.range
  let : Module.Finite ℝ k.toLinearMap.range := hk
  let b := Module.finBasis ℝ k.toLinearMap.range
  let coord (l : Fin (Module.finrank ℝ k.toLinearMap.range)) : k.toLinearMap.range →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := k.toLinearMap.range) (F' := ℝ) (b.coord l)
  refine ⟨_, fun l => (coord l).comp k.rangeRestrict,
    fun l => (b l).val, fun f g => ?_⟩
  have eqn := congrArg (fun z : k.toLinearMap.range => z.val g) (b.sum_repr (k.rangeRestrict f))
  change k f g = ∑ l, b.repr (k.rangeRestrict f) l * (b l).val g
  simpa [sum_apply, smul_apply] using eqn.symm

/-- Lemma 2.2, proof. Finite rank gives a sum of products of bounded real functionals. -/
theorem finiteRankForm_expansion {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L]
    {k : BilinearForm K L} (hk : FiniteRank k) :
    ∃ (d : ℕ) (μ : Fin d → StrongDual ℝ C(K, ℝ)) (ν : Fin d → StrongDual ℝ C(L, ℝ)),
      ∀ f g, k f g = ∑ l, μ l f * ν l g := by
  exact finiteRank_pairing_expansion k hk

/-- Lemma 2.2, proof. Failure of an internal net produces separated images. -/
theorem separated_of_no_internalNet {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (a : BilinearForm K L) {t : ℝ≥0}
    (ht : ¬ HasInternalNet t (a '' unitBall C(K, ℝ))) :
    ∃ f : ℕ → C(K, ℝ), (∀ n, f n ∈ unitBall C(K, ℝ)) ∧
      ∀ i j, i ≠ j → (t : ℝ) < ‖a (f i) - a (f j)‖ := by
  classical
  obtain ⟨f, hf, hlt⟩ := exists_seq_of_forall_finset_exists (· ∈ unitBall C(K, ℝ))
    (fun x y => (t : ℝ) < dist (a x) (a y)) (by
      intro s hs
      let N := a '' (s : Set C(K, ℝ))
      have hfail : ¬ a '' unitBall C(K, ℝ) ⊆ ⋃ z ∈ N, Metric.closedBall z t :=
        fun h => ht ⟨N, image_mono hs, s.finite_toSet.image _, Metric.IsCover.of_subset_iUnion_closedBall h⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, hmiss⟩ := Set.not_subset.mp hfail
      refine ⟨y, hy, fun x hx => lt_of_not_ge fun hxy => hmiss ?_⟩
      exact mem_iUnion.mpr ⟨a x, mem_iUnion.mpr ⟨⟨x, hx, rfl⟩, by
        simpa [Metric.mem_closedBall, dist_comm] using hxy⟩⟩)
  refine ⟨f, hf, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · simpa only [dist_eq_norm] using hlt i j h
  · simpa only [dist_comm (a (f j)), dist_eq_norm] using hlt j i h

section WeakSelection

variable [MeasurableSpace K] [BorelSpace K]

/-- Lemma 2.2, proof. The sum of the total variations of the first factor measures. -/
def controlMeasure {d : ℕ} (μ : Fin d → StrongDual ℝ C(K, ℝ)) : Measure K :=
  ∑ l, (StrongDual.toSignedMeasure (μ l)).totalVariation

instance {d : ℕ} (μ : Fin d → StrongDual ℝ C(K, ℝ)) : IsFiniteMeasure (controlMeasure μ) := by
  unfold controlMeasure
  infer_instance

/-- Lemma 2.2, proof. Each signed factor has density of modulus at most one for the control measure. -/
theorem controlMeasure_density_bound {d : ℕ} (μ : Fin d → StrongDual ℝ C(K, ℝ)) (l : Fin d) :
    let σ := StrongDual.toSignedMeasure (μ l)
    σ.totalVariation ≤ controlMeasure μ ∧
      ∀ᵐ x ∂(controlMeasure μ), |σ.rnDeriv (controlMeasure μ) x| ≤ 1 := by
  let σ := StrongDual.toSignedMeasure (μ l)
  have hv : σ.totalVariation ≤ controlMeasure μ :=
    Finset.single_le_sum (fun j _ => (show (0 : Measure K) ≤ (StrongDual.toSignedMeasure (μ j)).totalVariation from bot_le))
      (Finset.mem_univ l)
  have hp : σ.toJordanDecomposition.posPart ≤ controlMeasure μ := (Measure.le_add_right le_rfl).trans hv
  have hn : σ.toJordanDecomposition.negPart ≤ controlMeasure μ := (Measure.le_add_left le_rfl).trans hv
  refine ⟨hv, ?_⟩
  filter_upwards [Measure.rnDeriv_le_one_of_le hp, Measure.rnDeriv_le_one_of_le hn] with x hx hy
  have h₁ := ENNReal.toReal_mono ENNReal.one_ne_top (show _ ≤ 1 from hx)
  have h₂ := ENNReal.toReal_mono ENNReal.one_ne_top (show _ ≤ 1 from hy)
  change |(σ.toJordanDecomposition.posPart.rnDeriv _ x).toReal -
    (σ.toJordanDecomposition.negPart.rnDeriv _ x).toReal| ≤ 1
  simp only [ENNReal.toReal_one] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := σ.toJordanDecomposition.posPart.rnDeriv (controlMeasure μ) x)],
    by linarith [ENNReal.toReal_nonneg (a := σ.toJordanDecomposition.negPart.rnDeriv (controlMeasure μ) x)]⟩

/-- Weak sequential compactness of bounded sequences in a real Hilbert space,
using Riesz representation to transport the weak-star compact dual ball. -/
private theorem weak_subsequence_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : ℕ → H) (R : ℝ) (hv : ∀ j, ‖v j‖ ≤ R) :
    ∃ (s : ℕ → ℕ) (u : H), StrictMono s ∧
      ∀ Λ : StrongDual ℝ H, Tendsto (fun j => Λ (v (s j))) atTop (𝓝 (Λ u)) := by
  let e := InnerProductSpace.toDual ℝ H
  let G : WeakDual ℝ H → WeakSpace ℝ H := fun z => toWeakSpace ℝ H (e.symm z.toStrongDual)
  have hc : Continuous G := by
    apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H).flip
    intro Λ
    apply (WeakDual.eval_continuous (e.symm Λ)).congr
    intro z
    change z.toStrongDual (e.symm Λ) = Λ (e.symm z.toStrongDual)
    rw [← InnerProductSpace.toDual_symm_apply, ← InnerProductSpace.toDual_symm_apply (y := Λ)]
    exact real_inner_comm ..
  have hK := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R).image hc
  have hm (j : ℕ) : toWeakSpace ℝ H (v j) ∈
      G '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R) :=
    ⟨StrongDual.toWeakDual (e (v j)), by
      change e (v j) ∈ Metric.closedBall 0 R; simpa [Metric.mem_closedBall] using hv j,
      congrArg (toWeakSpace ℝ H) (e.symm_apply_apply (v j))⟩
  obtain ⟨u, _, s, hs, hlim⟩ := WeakSpace.isCompact_iff_isSeqCompact.mp hK hm
  exact ⟨s, (toWeakSpace ℝ H).symm u, hs, fun Λ =>
    ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip Λ).tendsto u).comp hlim⟩

/-- Lemma 2.2, proof. Pass to a weakly convergent subsequence in the finite-measure Hilbert space. -/
theorem exists_weak_subsequence_toL2 {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [IsFiniteMeasure m]
    (f : ℕ → C(K, ℝ)) (hf : ∀ n, f n ∈ unitBall C(K, ℝ)) :
    ∃ (s : ℕ → ℕ) (v : Lp ℝ 2 m), StrictMono s ∧
      ∀ Λ : StrongDual ℝ (Lp ℝ 2 m),
        Tendsto (fun n => Λ (ContinuousMap.toLp 2 m ℝ (f (s n)))) atTop (𝓝 (Λ v)) := by
  let J := ContinuousMap.toLp 2 m ℝ (E := ℝ)
  exact weak_subsequence_hilbert (fun i => J (f i)) ‖J‖ fun i =>
    (J.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp (hf i)))

private theorem exists_pos_eval {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Λ : StrongDual ℝ Y) {t : ℝ≥0} (ht : (t : ℝ) < ‖Λ‖) : ∃ g : Y, ‖g‖ ≤ 1 ∧ (t : ℝ) < Λ g := by
  by_contra! h
  apply ht.not_ge
  apply ContinuousLinearMap.opNorm_le_of_unit_norm t.2
  intro g hg
  exact abs_le.mpr ⟨by simpa using neg_le_neg (h (-g) (by simp [hg])), h g hg.le⟩

/-- Lemma 2.2, proof. Differences of successive pairs are weakly null and retain norm witnesses. -/
theorem exists_paired_weaklyNull {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [IsFiniteMeasure m] (a : BilinearForm K L)
    (f : ℕ → C(K, ℝ)) (hf : ∀ n, f n ∈ unitBall C(K, ℝ)) {t : ℝ≥0}
    (hsep : ∀ i j, i ≠ j → (t : ℝ) < ‖a (f i) - a (f j)‖) :
    ∃ (s : ℕ → ℕ) (g : ℕ → C(L, ℝ)), StrictMono s ∧
      let h := fun j => f (s (2 * j + 1)) - f (s (2 * j))
      (∀ j, ‖h j‖ ≤ 2 ∧ ‖g j‖ ≤ 1 ∧ (t : ℝ) < a (h j) (g j)) ∧
      ∀ Λ : StrongDual ℝ (Lp ℝ 2 m),
        Tendsto (fun j => Λ (ContinuousMap.toLp 2 m ℝ (h j))) atTop (𝓝 0) := by
  obtain ⟨s, v, hs, hv⟩ := exists_weak_subsequence_toL2 m f hf
  let h := fun j => f (s (2 * j + 1)) - f (s (2 * j))
  have hg (j : ℕ) : ∃ g : C(L, ℝ), ‖g‖ ≤ 1 ∧ (t : ℝ) < a (h j) g := by
    apply exists_pos_eval
    simpa only [h, map_sub] using hsep _ _ (hs (Nat.lt_succ_self (2 * j))).ne'
  choose g hgn hgt using hg
  refine ⟨s, g, hs, ⟨fun j => ⟨(norm_sub_le ..).trans ?_, hgn j, hgt j⟩, fun Λ => ?_⟩⟩
  · have h₀ := mem_closedBall_zero_iff.mp (hf (s (2 * j)))
    have h₁ := mem_closedBall_zero_iff.mp (hf (s (2 * j + 1)))
    linarith
  · have h₀ : StrictMono (fun j : ℕ => 2 * j) := fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
    have h₁ : StrictMono (fun j : ℕ => 2 * j + 1) := fun i j h => Nat.succ_lt_succ (h₀ h)
    simpa [Function.comp_def, map_sub] using
      (((hv Λ).comp h₁.tendsto_atTop).sub ((hv Λ).comp h₀.tendsto_atTop))

/-- Lemma 2.2, proof. Testing weak convergence against a fixed function times the density. -/
theorem crossTerm_tendsto_zero {d : ℕ} (μ : Fin d → StrongDual ℝ C(K, ℝ)) (h : ℕ → C(K, ℝ))
    (hw : ∀ Λ : StrongDual ℝ (Lp ℝ 2 (controlMeasure μ)),
      Tendsto (fun j => Λ (ContinuousMap.toLp 2 (controlMeasure μ) ℝ (h j))) atTop (𝓝 0))
    (i : ℕ) (l : Fin d) : Tendsto (fun j => μ l (h i * h j)) atTop (𝓝 0) := by
  let m := controlMeasure μ
  let σ := StrongDual.toSignedMeasure (μ l)
  have hv : σ.totalVariation ≤ m := (controlMeasure_density_bound μ l).1
  have part (ν : Measure K) [IsFiniteMeasure ν] (hν : ν ≤ m) :
      Tendsto (fun j => ∫ x, h i x * h j x ∂ν) atTop (𝓝 0) := by
    have hν' : ν ≤ (1 : ℝ≥0∞) • m := by simpa using hν
    let J : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 ν := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν'
    have hJ (f : C(K, ℝ)) : J (ContinuousMap.toLp 2 m ℝ f) = ContinuousMap.toLp 2 ν ℝ f :=
      Lp.ext (((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν' _).trans
        ((ContinuousMap.coeFn_toLp m f).filter_mono (ae_mono hν))).trans (ContinuousMap.coeFn_toLp ν f).symm)
    apply (hw ((innerSL ℝ (ContinuousMap.toLp 2 ν ℝ (h i))).comp J)).congr
    intro j
    change inner ℝ (ContinuousMap.toLp 2 ν ℝ (h i)) (J (ContinuousMap.toLp 2 m ℝ (h j))) = _
    rw [hJ, MeasureTheory.ContinuousMap.inner_toLp]
    simp [mul_comm]
  have hp := part σ.toJordanDecomposition.posPart ((Measure.le_add_right le_rfl).trans hv)
  have hn := part σ.toJordanDecomposition.negPart ((Measure.le_add_left le_rfl).trans hv)
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from (sub_zero (0 : ℝ)) ▸ hp.sub hn).congr
  intro j
  exact StrongDual.toSignedMeasure_apply (μ l) (h i * h j)

end WeakSelection

/-- Lemma 2.2, (2.1). Selection of pairs with all cross terms simultaneously small. -/
theorem exists_crossTerm_witnesses {a : BilinearForm K L} {t : ℝ≥0}
    (ht : ¬ HasInternalNet t (a '' unitBall C(K, ℝ))) {d : ℕ}
    (μ : Fin d → StrongDual ℝ C(K, ℝ)) :
    ∃ (h : ℕ → C(K, ℝ)) (g : ℕ → C(L, ℝ)),
      (∀ j, ‖h j‖ ≤ 2 ∧ ‖g j‖ ≤ 1 ∧ (t : ℝ) < a (h j) (g j)) ∧
      ∀ i j, i < j → ∀ l, |μ l (h i * h j)| ≤ 1 / (j + 1 : ℝ) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨f, hf, hsep⟩ := separated_of_no_internalNet a ht
  obtain ⟨s, g, _, hg, hw⟩ := exists_paired_weaklyNull (controlMeasure μ) a f hf hsep
  let h := fun j => f (s (2*j+1)) - f (s (2*j))
  have threshold (n k : ℕ) : ∃ N : ℕ, ∀ j ≥ N, ∀ i : Fin (k+1), ∀ l,
      |μ l (h i * h j)| ≤ 1 / (n+1 : ℝ) := by
    apply eventually_atTop.mp
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    have hl := (crossTerm_tendsto_zero μ h hw i l).abs
    exact (hl.eventually_lt_const (by simpa using (show (0:ℝ) < 1 / (n+1 : ℝ) by positivity))).mono
      fun _ hh => hh.le
  choose N hN using threshold
  let p : ℕ → ℕ := fun n => Nat.rec 0 (fun j v => max (v+1) (N (j+1) v)) n
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self (p j)) (le_max_left _ _)
  refine ⟨h ∘ p, g ∘ p, fun j => hg (p j), ?_⟩
  intro i j hij l
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
  exact hN (j+1) (p j) (p (j+1)) (le_max_right _ _)
    ⟨p i, Nat.lt_succ_of_le (hp.monotone (Nat.le_of_lt_succ hij))⟩ l

/-- Lemma 2.2, proof. The mean of the first `N` elementary tensors. -/
def tensorMean (h : ℕ → C(K, ℝ)) (g : ℕ → C(L, ℝ)) (N : ℕ) : C(K × L, ℝ) :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, elementaryTensor (h j) (g j)

/-- Lemma 2.2, proof. The double sum obtained by expanding the square of the mean. -/
def squareMean (b : BilinearForm K L) (h : ℕ → C(K, ℝ)) (g : ℕ → C(L, ℝ)) (N : ℕ) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, b (h i * h j) (g i * g j)

/-- Lemmas 2.1–2.2. Total mass and the first moment are read off from the bilinear form. -/
theorem tensorMean_integral {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L]
    {a : BilinearForm K L} {σ : Measure (K × L)} (hσ : Represents σ a)
    (h : ℕ → C(K, ℝ)) (g : ℕ → C(L, ℝ)) (N : ℕ) :
    (σ univ).toReal = a 1 1 ∧ (∫ z, tensorMean h g N z ∂σ) =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, a (h j) (g j) := by
  have := hσ.2.1
  have htensor (f g) : integralFunctional σ (elementaryTensor f g) = a f g :=
    (integralFunctional_apply σ _).trans (hσ.2.2 f g).symm
  refine ⟨?_, ?_⟩
  · simpa [elementaryTensor, Measure.real] using (hσ.2.2 1 1).symm
  · rw [← integralFunctional_apply]
    simp [tensorMean, map_sum, htensor]

private theorem sq_integral_le {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (H : C(Y, ℝ)) :
    (∫ x, H x ∂μ)^2 ≤ (μ univ).toReal * ∫ x, (H x)^2 ∂μ := by
  have h := inner_mul_inner_self_le (𝕜 := ℝ) (ContinuousMap.toLp 2 μ ℝ (1 : C(Y, ℝ)))
    (ContinuousMap.toLp 2 μ ℝ H)
  simp only [MeasureTheory.ContinuousMap.inner_toLp] at h
  simpa [Real.norm_eq_abs, ← sq, Measure.real] using h

omit [CompactSpace K] [T2Space K] [CompactSpace L] [T2Space L] in
private theorem tensorMean_sq (h : ℕ → C(K, ℝ)) (g : ℕ → C(L, ℝ)) (N : ℕ) :
    (tensorMean h g N)^2 = ((N : ℝ)^2)⁻¹ • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      elementaryTensor (h i * h j) (g i * g j) := by
  have he (i j) : elementaryTensor (h i) (g i) * elementaryTensor (h j) (g j) =
      elementaryTensor (h i * h j) (g i * g j) := by
    ext x; simp [elementaryTensor]; ring
  simp only [tensorMean, pow_two, smul_mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
    he, mul_inv_rev]
  exact congrArg _ Finset.sum_comm

/-- Lemma 2.2, (2.2). Cauchy–Schwarz and domination for the squared tensor mean. -/
theorem tensorMean_secondMoment {a b : BilinearForm K L} {σ τ : Measure (K × L)}
    (hσ : Represents σ a) (hτ : Represents τ b) (hστ : σ ≤ τ)
    (h : ℕ → C(K, ℝ)) (g : ℕ → C(L, ℝ)) {t : ℝ≥0} (ht : ∀ j, (t : ℝ) < a (h j) (g j))
    {N : ℕ} (hN : 0 < N) :
    let H := tensorMean h g N
    let m := ∫ z, H z ∂σ
    (t : ℝ) ^ 2 < m ^ 2 ∧ m ^ 2 ≤ (σ univ).toReal * (∫ z, (H z) ^ 2 ∂σ) ∧
      (σ univ).toReal * (∫ z, (H z) ^ 2 ∂σ) ≤ b 1 1 * (∫ z, (H z) ^ 2 ∂τ) ∧
      (∫ z, (H z) ^ 2 ∂τ) = squareMean b h g N := by
  have := hσ.2.1
  have := hτ.2.1
  let H := tensorMean h g N
  have hmass := (tensorMean_integral hτ h g N).1
  have hlt : (t : ℝ) < ∫ z, H z ∂σ := by
    rw [(tensorMean_integral hσ h g N).2, inv_mul_eq_div, lt_div_iff₀ (by exact_mod_cast hN)]
    simpa [mul_comm] using Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr hN.ne') (fun j (_ : j ∈ Finset.range N) => ht j)
  refine ⟨by nlinarith [mul_self_lt_mul_self t.2 hlt], sq_integral_le σ H, ?_, ?_⟩
  · rw [← hmass]
    exact mul_le_mul (ENNReal.toReal_mono (measure_ne_top τ _) (hστ _))
      (integral_mono_measure hστ (Eventually.of_forall fun x => sq_nonneg (H x))
        ((H.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
      (integral_nonneg fun x => sq_nonneg (H x)) ENNReal.toReal_nonneg
  · have hb (f g) : integralFunctional τ (elementaryTensor f g) = b f g :=
      (integralFunctional_apply τ _).trans (hτ.2.2 f g).symm
    calc
      (∫ z, (H z)^2 ∂τ) = integralFunctional τ (H^2) := by
        rw [integralFunctional_apply]
        exact integral_congr_ae (Eventually.of_forall fun z => (ContinuousMap.pow_apply H 2 z).symm)
      _ = _ := by simp [H, tensorMean_sq, map_sum, hb, squareMean]

/-- Lemma 2.2, proof. Replacing the form changes the square mean by at most four times the error. -/
theorem squareMean_perturbation {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (b k : BilinearForm K L) (h : ℕ → C(K, ℝ)) (g : ℕ → C(L, ℝ))
    (hh : ∀ j, ‖h j‖ ≤ 2) (hg : ∀ j, ‖g j‖ ≤ 1) {N : ℕ} (hN : 0 < N) :
    |squareMean b h g N - squareMean k h g N| ≤ 4 * ‖b - k‖ := by
  let q := fun i j => (b-k) (h i * h j) (g i * g j)
  have he (i j) : |q i j| ≤ 4 * ‖b-k‖ := by
    have hh' : ‖h i * h j‖ ≤ 4 := (norm_mul_le ..).trans (by nlinarith [mul_le_mul (hh i) (hh j) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)])
    have hg' : ‖g i * g j‖ ≤ 1 := (norm_mul_le ..).trans (by simpa using mul_le_mul (hg i) (hg j) (norm_nonneg _) zero_le_one)
    calc |q i j| ≤ ‖b-k‖ * ‖h i * h j‖ * ‖g i * g j‖ := (b-k).le_opNorm₂ _ _
         _ ≤ ‖b-k‖ * 4 * 1 := by gcongr
         _ = _ := by ring
  have hd : squareMean b h g N - squareMean k h g N =
      ((N:ℝ)^2)⁻¹ * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, q i j := by
    simp [q, squareMean, sub_apply, Finset.sum_sub_distrib, mul_sub]
  rw [hd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹), inv_mul_eq_div,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N, q i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range N, 4 * ‖b-k‖ :=
      Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => he i j)
    _ = _ := by simp; ring

/-- Grow the square of indices by one row and one column at a time. -/
private theorem triangular_square_bound (a : ℕ → ℕ → ℝ) (D U : ℝ) (hU : 0 ≤ U)
    (hs : ∀ i j, a i j = a j i) (hd : ∀ i, |a i i| ≤ D)
    (hu : ∀ i j, i < j → |a i j| ≤ U / (j+1 : ℝ)) (N : ℕ) :
    |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, a i j| ≤ N * (D + 2 * U) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hedge : |∑ i ∈ Finset.range n, a i n| ≤ U := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, |a i n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range n, U / (n+1 : ℝ) :=
          Finset.sum_le_sum fun i hi => hu i n (Finset.mem_range.mp hi)
        _ ≤ U := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc']
          exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hrow : (∑ j ∈ Finset.range n, a n j) = ∑ j ∈ Finset.range n, a j n :=
      Finset.sum_congr rfl fun j _ => hs n j
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, hrow, Nat.cast_succ]
    have h₁ := abs_add_le (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i j) (∑ i ∈ Finset.range n, a i n)
    have h₂ := abs_add_le (∑ i ∈ Finset.range n, a i n) (a n n)
    exact (abs_add_le ..).trans (by linarith [hd n])

/-- Lemma 2.2, proof. Diagonal and cross-term bounds for a finite-rank expansion give a null mean. -/
theorem finiteRank_squareMean_tendsto_zero {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (k : BilinearForm K L) {d : ℕ}
    (μ : Fin d → StrongDual ℝ C(K, ℝ)) (ν : Fin d → StrongDual ℝ C(L, ℝ))
    (hk : ∀ f g, k f g = ∑ l, μ l f * ν l g) (h : ℕ → C(K, ℝ)) (g : ℕ → C(L, ℝ))
    (hh : ∀ j, ‖h j‖ ≤ 2) (hg : ∀ j, ‖g j‖ ≤ 1)
    (hcross : ∀ i j, i < j → ∀ l, |μ l (h i * h j)| ≤ 1 / (j + 1 : ℝ)) :
    (∀ N : ℕ, 0 < N → |squareMean k h g N| ≤
      (∑ l, (4 * ‖μ l‖ * ‖ν l‖ + 2 * ‖ν l‖)) / N) ∧
      Tendsto (squareMean k h g) atTop (𝓝 0) := by
  let D := ∑ l, 4 * ‖μ l‖ * ‖ν l‖
  let U := ∑ l, ‖ν l‖
  let a := fun i j => k (h i * h j) (g i * g j)
  have hν (l i j) : |ν l (g i * g j)| ≤ ‖ν l‖ := (ν l).le_opNorm _ |>.trans
    (mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le ..).trans
      (by simpa using mul_le_mul (hg i) (hg j) (norm_nonneg _) zero_le_one)))
  have hd (i) : |a i i| ≤ D := by
    rw [show a i i = _ from hk _ _]
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    apply mul_le_mul _ (hν l i i) (abs_nonneg _) (by positivity)
    calc |μ l (h i * h i)| ≤ ‖μ l‖ * ‖h i * h i‖ := (μ l).le_opNorm _
         _ ≤ ‖μ l‖ * (2 * 2) := mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
           (mul_le_mul (hh i) (hh i) (norm_nonneg _) (by norm_num))) (norm_nonneg (μ l))
         _ = _ := by ring
  have hu (i j) (hij : i < j) : |a i j| ≤ U / (j+1 : ℝ) := by
    change |k (h i * h j) (g i * g j)| ≤ (∑ l, ‖ν l‖) / _
    rw [hk, Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    simpa [abs_mul, one_div, div_eq_mul_inv, mul_comm] using
      mul_le_mul (hcross i j hij l) (hν l i j) (abs_nonneg _) (by positivity)
  have hDU : D + 2 * U = ∑ l, (4 * ‖μ l‖ * ‖ν l‖ + 2 * ‖ν l‖) := by
    simp [D, U, Finset.sum_add_distrib, Finset.mul_sum]
  have hbound (N : ℕ) (hN : 0 < N) : |squareMean k h g N| ≤ (D + 2*U) / N := by
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have h := triangular_square_bound a D U (Finset.sum_nonneg fun l _ => norm_nonneg (ν l))
      (fun i j => by simp [a, mul_comm]) hd hu N
    rw [squareMean, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹), inv_mul_eq_div]
    exact (div_le_div_iff₀ (sq_pos_of_pos hn) hn).mpr (by
      change |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, a i j| * _ ≤ _
      nlinarith [mul_le_mul_of_nonneg_right h hn.le])
  exact ⟨fun N hN => hDU ▸ hbound N hN, squeeze_zero_norm'
    ((eventually_gt_atTop 0).mono hbound) (tendsto_const_div_atTop_nhds_zero_nat _)⟩

/-- Lemma 2.2 (`lem:bilinear`). The centres are images of elements of the closed unit ball. -/
theorem bilinear_internalNet {a b k : BilinearForm K L} (ha : PositiveForm a)
    (hab : PositiveForm (b - a)) (hk : FiniteRank k) {t : ℝ≥0}
    (ht : 2 * Real.sqrt (b 1 1 * ‖b - k‖) < (t : ℝ)) :
    HasInternalNet t (a '' unitBall C(K, ℝ)) := by
  by_contra hnet
  obtain ⟨d, μ, ν, hkval⟩ := finiteRankForm_expansion hk
  obtain ⟨h, g, hp, hcross⟩ := exists_crossTerm_witnesses hnet μ
  have hb : PositiveForm b := fun f g hf hg => by
    have hdiff := hab f g hf hg
    change 0 ≤ b f g - a f g at hdiff
    linarith [ha f g hf hg]
  have hσ := representingMeasure_spec ha
  have hτ := representingMeasure_spec hb
  have hστ := representingMeasure_mono ha hab hσ hτ
  have hh : ∀ j, ‖h j‖ ≤ 2 := fun j => (hp j).1
  have hg : ∀ j, ‖g j‖ ≤ 1 := fun j => (hp j).2.1
  have hlim := (finiteRank_squareMean_tendsto_zero k μ ν hkval h g hh hg hcross).2
  have hb₁ := hb 1 1 zero_le_one zero_le_one
  have bound (N : ℕ) (hN : 0 < N) : (t : ℝ)^2 ≤ b 1 1 * (squareMean k h g N + 4 * ‖b-k‖) := by
    obtain ⟨hs, hc, hcmp, he⟩ := tensorMean_secondMoment hσ hτ hστ h g (fun j => (hp j).2.2) hN
    rw [he] at hcmp
    have hΔ := (abs_le.mp (squareMean_perturbation b k h g hh hg hN)).2
    exact hs.le.trans (hc.trans (hcmp.trans (mul_le_mul_of_nonneg_left (by linarith) hb₁)))
  have hsq : (t : ℝ)^2 ≤ b 1 1 * (4 * ‖b-k‖) := ge_of_tendsto
    (by simpa using (hlim.add_const (4 * ‖b-k‖)).const_mul (b 1 1))
    ((eventually_gt_atTop 0).mono bound)
  nlinarith [Real.sq_sqrt (mul_nonneg hb₁ (norm_nonneg (b-k))),
    mul_self_lt_mul_self (show 0 ≤ 2 * Real.sqrt (b 1 1 * ‖b-k‖) by positivity) ht]

/-- The compact case of the bilinear covering argument, using finite nets in the
transposed image. Each cross term is tested against one of finitely many functionals. -/
theorem bilinear_internalNet_of_compact_flip {a b : BilinearForm K L} (ha : PositiveForm a)
    (hab : PositiveForm (b-a)) (hcompact : IsCompactOperator b.flip) {t : ℝ≥0} (ht : 0 < t) :
    HasInternalNet t (a '' unitBall C(K, ℝ)) := by
  classical
  by_contra hnet
  have hb : PositiveForm b := fun f g hf hg => by
    have hdiff := hab f g hf hg
    change 0 ≤ b f g - a f g at hdiff
    linarith [ha f g hf hg]
  have hσ := representingMeasure_spec ha
  have hτ := representingMeasure_spec hb
  have hστ := representingMeasure_mono ha hab hσ hτ
  have h₁ := hb 1 1 zero_le_one zero_le_one
  have hsmall (ε : ℝ) (hε : 0 < ε) : (t:ℝ)^2 ≤ b 1 1 * (4*ε) := by
    let r : ℝ≥0 := ⟨ε,hε.le⟩
    obtain ⟨M,_,hM,hc⟩ := Metric.exists_finite_isCover_of_isCompact_closure
      (show r ≠ 0 from ne_of_gt hε) (hcompact.isCompact_closure_image_closedBall (f := b.flip.toLinearMap) 1)
    let e := hM.toFinset.equivFin.symm
    let μ := fun i => (e i).val
    obtain ⟨h,g,hp,hcross⟩ := exists_crossTerm_witnesses hnet μ
    let A := fun i j => b (h i * h j) (g i * g j)
    let H := fun i j => max (|A i j|-4*ε) 0
    have hhn (i j) : ‖h i * h j‖ ≤ 4 := (norm_mul_le ..).trans
      (by nlinarith [mul_le_mul (hp i).1 (hp j).1 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)])
    have hgn (i j) : ‖g i * g j‖ ≤ 1 := (norm_mul_le ..).trans
      (by simpa using mul_le_mul (hp i).2.1 (hp j).2.1 (norm_nonneg _) zero_le_one)
    have hH (i j) : 0 ≤ H i j := le_max_right ..
    have hD (i) : |H i i| ≤ 4*‖b‖ := by
      have hh := b.le_opNorm₂ (h i * h i) (g i * g i)
      have hh' : |A i i| ≤ (‖b‖*4)*1 := hh.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hhn i i) (norm_nonneg b)) (hgn i i) (norm_nonneg _) (by positivity))
      rw [abs_of_nonneg (hH ..)]; exact max_le (by linarith) (by positivity)
    have hU (i j : ℕ) (hij : i < j) : |H i j| ≤ 1/(j+1 : ℝ) := by
      let q := g i * g j
      obtain ⟨v,hv⟩ := mem_iUnion.mp (hc.subset_iUnion_closedBall
        (mem_image_of_mem b.flip (mem_closedBall_zero_iff.mpr (hgn i j))))
      obtain ⟨hvM,hd⟩ := mem_iUnion.mp hv
      let l := hM.toFinset.equivFin ⟨v,hM.mem_toFinset.mpr hvM⟩
      have he : μ l = v := congrArg Subtype.val (hM.toFinset.equivFin.symm_apply_apply _)
      have hdist : ‖b.flip q - v‖ ≤ ε := by rw [← dist_eq_norm]; exact hd
      have hΔ : |A i j - v (h i * h j)| ≤ ε*4 := ((b.flip q-v).le_opNorm _).trans
        (mul_le_mul hdist (hhn i j) (norm_nonneg _) hε.le)
      have hx := hcross i j hij l
      rw [he] at hx
      have htri := abs_add_le (A i j-v (h i*h j)) (v (h i*h j))
      rw [sub_add_cancel] at htri
      rw [abs_of_nonneg (hH ..)]
      exact max_le (by linarith) (by positivity)
    have htotal (N : ℕ) (hN : 0 < N) : squareMean b h g N ≤ 4*ε + (4*‖b‖+2)/N := by
      have htri := triangular_square_bound H (4*‖b‖) 1 zero_le_one
        (fun i j => by simp [H,A,mul_comm]) hD hU N
      have hupper : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, A i j) ≤
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (H i j+4*ε) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (le_abs_self _).trans (sub_le_iff_le_add.mp (le_max_left ..))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hupper
      have hn : (0:ℝ) < N := by exact_mod_cast hN
      rw [squareMean, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hn)]
      change ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, A i j ≤ _
      have hlin := (le_abs_self _).trans htri
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hupper hn.le, mul_le_mul_of_nonneg_right hlin hn.le]
    have hn (N : ℕ) (hN : 0 < N) := tensorMean_secondMoment hσ hτ hστ h g (fun j => (hp j).2.2) hN
    have hlim : Tendsto (fun n : ℕ => b 1 1 * (4*ε + (4*‖b‖+2)/n)) atTop (𝓝 (b 1 1 * (4*ε))) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat (4*‖b‖+2)).const_add (4*ε)).const_mul (b 1 1)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop 0] with n hn'
    obtain ⟨h₁',h₂,h₃,h₄⟩ := hn n hn'
    rw [h₄] at h₃
    exact h₁'.le.trans (h₂.trans (h₃.trans (mul_le_mul_of_nonneg_left (htotal n hn') h₁)))
  have hz : (t:ℝ)^2 ≤ 0 := le_of_arbitrary_error (C := 4 * b 1 1) fun ε hε => by
    linarith [hsmall ε hε]
  nlinarith [sq_pos_of_pos (show (0:ℝ) < t from ht)]

end DominationRiesz
