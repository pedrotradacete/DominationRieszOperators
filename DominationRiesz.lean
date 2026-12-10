import DominationRiesz.Cube
import DominationRiesz.Spectral
import DominationRiesz.Counterexample
import BanLat.ALSpace.Basic

/-! # Domination by positive Riesz operators (Theorem 1.1 and §4) -/

noncomputable section

open Set Filter
open scoped BigOperators NNReal ENNReal Topology ComplexStarModule

namespace DominationRiesz

section Real

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [BanachLattice X]

/-- §4. Bounded coordinates in a finite basis give an explicit order bound. -/
theorem coordinate_order_bound {d : ℕ} (v : Fin d → X) (a : Fin d → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ j, |a j| ≤ C) :
    abs (∑ j, a j • v j) ≤ C • ∑ j, |v j| := by
  have hs (s : Finset (Fin d)) : abs (∑ j ∈ s, a j • v j) ≤ C • ∑ j ∈ s, |v j| := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, abs_zero] using smul_nonneg hC (le_refl (0:X))
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, smul_add]
      have hterm : |a j • v j| ≤ C • |v j| := by
        rw [abs_smul']; exact smul_le_smul_of_nonneg_right (ha j) (abs_nonneg _)
      exact (abs_add_le ..).trans (add_le_add hterm ih)
  exact hs _

/-- §4. Every norm-bounded subset of a finite-dimensional subspace is order bounded. -/
theorem finiteDimensional_order_bound {V : Submodule ℝ X} [FiniteDimensional ℝ V]
    {M : Set X} (hM : Bornology.IsBounded M) (hV : M ⊆ V) :
    ∃ u : X, 0 ≤ u ∧ M ⊆ orderInterval u := by
  classical
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:X)).mp hM
  let b := Module.finBasis ℝ V
  let coord (j : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ) (b.coord j)
  let C := (∑ j, ‖coord j‖) * max R 0
  have hC : 0 ≤ C := mul_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (coord j)) (le_max_right ..)
  refine ⟨C • ∑ j, |(b j).val|, smul_nonneg hC (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro x hx
  let z : V := ⟨x,hV hx⟩
  have ha (j) : |b.repr z j| ≤ C :=
    ((coord j).le_opNorm z).trans (mul_le_mul
      (Finset.single_le_sum (fun k _ => norm_nonneg (coord k)) (Finset.mem_univ j))
      ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left ..)) (norm_nonneg z)
      (Finset.sum_nonneg fun k _ => norm_nonneg (coord k)))
  have hb := coordinate_order_bound (fun j => (b j).val) (b.repr z) hC ha
  have he : ∑ j, b.repr z j • (b j).val = x := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val (b.sum_repr z)
  rw [he, abs_le'] at hb
  exact ⟨neg_le.mpr hb.2, hb.1⟩

/-- §4. The adjoint of the finite-rank real projection also has finite rank. -/
theorem finiteRank_dualOperator {P : X →L[ℝ] X} (hP : FiniteRank P) :
    FiniteRank (dualOperator P) := by
  let j := P.toLinearMap.range.subtypeL
  have h : FiniteRank (dualOperator P.rangeRestrict) := by
    unfold FiniteRank
    infer_instance
  exact h.precomp (dualOperator j)

private theorem positive_complexify {T : X →L[ℝ] X} (hT : Positive T.toLinearMap) :
    ComplexPositive (complexify T) := by
  intro x hx
  refine ⟨Complexification.selfAdjointEquiv.symm (T x.val.re), hT _ hx, ?_⟩
  ext
  · rfl
  · change T x.val.im = 0
    rw [(Complexification.isSelfAdjoint_iff_im_eq_zero _).mp x.2, map_zero]

/-- §1 and §4. Real domination passes to the canonical lattice complexification. -/
theorem complexify_dominated {S T : X →L[ℝ] X} (hST : Dominated S T) :
    ComplexDominated (complexify S) (complexify T) := by
  have he : complexify (T-S) = complexify T - complexify S := by ext z <;> rfl
  exact ⟨positive_complexify hST.1, he ▸ positive_complexify hST.2⟩

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [StarAddMonoid E] [StarModule ℂ E] [Lattice (selfAdjoint E)]
  [IsOrderedAddMonoid (selfAdjoint E)] [ComplexBanachLattice E]

omit [StarModule ℂ E] [ComplexBanachLattice E] in
private theorem positive_add {A B : E →L[ℂ] E} (hA : ComplexPositive A) (hB : ComplexPositive B) :
    ComplexPositive (A + B) := by
  intro x hx
  obtain ⟨y, hy, he⟩ := hA x hx
  obtain ⟨z, hz, he'⟩ := hB x hx
  exact ⟨y+z, add_nonneg hy hz, congrArg₂ (·+·) he he'⟩

omit [StarModule ℂ E] [IsOrderedAddMonoid ↥(selfAdjoint E)] [ComplexBanachLattice E] in
private theorem positive_mul {A B : E →L[ℂ] E} (hA : ComplexPositive A) (hB : ComplexPositive B) :
    ComplexPositive (A * B) := by
  intro x hx
  obtain ⟨y, hy, he⟩ := hB x hx
  obtain ⟨z, hz, he'⟩ := hA y hy
  exact ⟨z, hz, (congrArg A he).trans he'⟩

omit [StarModule ℂ E] [ComplexBanachLattice E] in
private theorem majorant_positive {A B : E →L[ℂ] E} (h : ComplexDominated A B) : ComplexPositive B := by
  simpa only [sub_add_cancel] using positive_add h.2 h.1

private theorem lattice_smul_nonneg {V : Type*} [AddCommGroup V] [Lattice V] [IsOrderedAddMonoid V]
    [VectorLattice V] {r : ℝ} {v : V} (hr : 0 ≤ r) (hv : 0 ≤ v) : 0 ≤ r • v := smul_nonneg hr hv

private theorem positive_smul_real {A : E →L[ℂ] E} (h : ComplexPositive A) {r : ℝ} (hr : 0 ≤ r) :
    ComplexPositive (r • A) := by
  intro x hx
  obtain ⟨y, hy, he⟩ := h x hx
  exact ⟨_, lattice_smul_nonneg hr hy, (congrArg (r • ·) he).trans (ComplexVectorLattice.coe_smul r y).symm⟩

private theorem riesz_smul_real_iff (A : E →L[ℂ] E) {r : ℝ} (hr : r ≠ 0) :
    IsRiesz (r • A) ↔ IsRiesz A := by
  have hc : r • A = (r : ℂ) • A := (Complex.coe_smul r A).symm
  have hz (a : Calkin E) : spectralRadius ℂ a = 0 ↔ ∀ z ∈ quasispectrum ℂ a, z = 0 := by
    simp [spectralRadius, ENNReal.iSup_eq_zero]
  simp only [IsRiesz, essentialSpectralRadius, hc, map_smul, hz, quasispectrum_smul]
  constructor
  · intro h z hza
    exact (mul_eq_zero.mp (h ((r : ℂ)*z) ⟨z, hza, rfl⟩)).resolve_left (Complex.ofReal_ne_zero.mpr hr)
  · rintro h _ ⟨z,hz,rfl⟩
    simp [h z hz]

omit [StarModule ℂ E] [ComplexBanachLattice E] in
private theorem positive_maps_reals {A : E →L[ℂ] E} (hA : ComplexPositive A) (x : selfAdjoint E) :
    IsSelfAdjoint (A (x : E)) := by
  obtain ⟨y, _, hy⟩ := hA _ (posPart_nonneg x)
  obtain ⟨z, _, hz⟩ := hA _ (negPart_nonneg x)
  have he : A (x : E) = (y:E) - (z:E) := by
    rw [← hy, ← hz, ← map_sub]
    exact congrArg A (congrArg Subtype.val (posPart_sub_negPart x)).symm
  exact he ▸ y.2.sub z.2

omit [ComplexBanachLattice E] in
private theorem positive_preservesReal {A : E →L[ℂ] E} (hA : ComplexPositive A) : PreservesReal A := by
  intro z
  obtain ⟨x,y,rfl⟩ : ∃ x y : selfAdjoint E, (x:E) + Complex.I • (y:E) = z :=
    ⟨ℜ z, ℑ z, realPart_add_I_smul_imaginaryPart z⟩
  simp [star_add, star_smul, (positive_maps_reals hA x).star_eq, (positive_maps_reals hA y).star_eq]

private theorem realPart_apply (T : E →L[ℂ] E) (x : selfAdjoint E) :
    realPartOperator T x = ℜ (T x) := by
  change ℜ (T ((x:E) + Complex.I • (0:E))) = _
  simp

private theorem realPart_coe {T : E →L[ℂ] E} (h : PreservesReal T) (x : selfAdjoint E) :
    (realPartOperator T x : E) = T (x:E) := by
  rw [realPart_apply]
  exact IsSelfAdjoint.coe_realPart ((h x).symm.trans (congrArg T x.2))

private theorem positive_restriction {A : E →L[ℂ] E} (hA : ComplexPositive A) :
    Positive (realPartOperator A).toLinearMap := by
  intro x hx
  obtain ⟨y, hy, he⟩ := hA x hx
  change 0 ≤ realPartOperator A x
  simpa [realPart_apply, he] using hy

private theorem realPart_sub (A B : E →L[ℂ] E) :
    realPartOperator (A-B) = realPartOperator A - realPartOperator B := by
  ext x
  simp [realPart_apply, sub_apply, map_sub]

private theorem positive_modulus_le {A : E →L[ℂ] E} (hA : ComplexPositive A) (z : E) :
    |A z|_ℂ ≤ realPartOperator A |z|_ℂ := by
  have hr := realPart_coe (positive_preservesReal hA)
  have he : A z = (realPartOperator A (ℜ z) : E) + Complex.I • (realPartOperator A (ℑ z) : E) := by
    rw [hr, hr, ← map_smul, ← map_add, realPart_add_I_smul_imaginaryPart]
  apply ComplexVectorLattice.modulus_le_iff.mpr
  intro θ
  have hθ := (Positive.monotone_iff.mpr (positive_restriction hA))
    ((ComplexVectorLattice.modulus_le_iff.mp (le_refl |z|_ℂ)) θ)
  rw [he]
  have hsm (r : ℝ) (x : selfAdjoint E) :
      realPartOperator A (r • x) = r • realPartOperator A x := by
    apply Subtype.ext
    rw [hr]
    change A (r • (x:E)) = r • (realPartOperator A x : E)
    rw [hr, A.map_smul_of_tower]
  simpa [map_add, hsm] using hθ

private theorem norm_le_of_complexDomination {S T : E →L[ℂ] E} (h : ComplexDominated S T) :
    ‖S‖ ≤ ‖T‖ := by
  have hdiff := positive_restriction h.2
  rw [realPart_sub] at hdiff
  apply S.opNorm_le_bound (norm_nonneg T)
  intro x
  have hm := ComplexVectorLattice.modulus_nonneg x
  have hle : |S x|_ℂ ≤ realPartOperator T |x|_ℂ :=
    (positive_modulus_le h.1 x).trans (sub_nonneg.mp (hdiff _ hm))
  have hnon := positive_restriction (majorant_positive h) _ hm
  calc ‖S x‖ = ‖(|S x|_ℂ : selfAdjoint E)‖ := (ComplexBanachLattice.norm_modulus _).symm
       _ ≤ ‖realPartOperator T |x|_ℂ‖ := norm_le_norm_of_abs_le_abs (by
         rw [abs_of_nonneg (ComplexVectorLattice.modulus_nonneg _)]
         exact hle.trans (le_abs_self _))
       _ = ‖T (|x|_ℂ : E)‖ := congrArg norm (realPart_coe (positive_preservesReal (majorant_positive h)) _)
       _ ≤ ‖T‖ * ‖(|x|_ℂ : selfAdjoint E)‖ := T.le_opNorm (|x|_ℂ : E)
       _ = _ := by rw [ComplexBanachLattice.norm_modulus]

/-- §4. A common positive rescaling makes the majorant contractive and preserves the Riesz tests. -/
theorem exists_contractive_rescaling {S T : E →L[ℂ] E} (hST : ComplexDominated S T) :
    ∃ c : ℝ, 0 < c ∧ ‖c • T‖ ≤ 1 ∧ ComplexDominated (c • S) (c • T) ∧
      (IsRiesz (c • S) ↔ IsRiesz S) ∧ (IsRiesz (c • T) ↔ IsRiesz T) := by
  let c := (‖T‖ + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_, ⟨positive_smul_real hST.1 hc.le, ?_⟩,
    riesz_smul_real_iff S hc.ne', riesz_smul_real_iff T hc.ne'⟩
  · rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  · rw [← smul_sub]
    exact positive_smul_real hST.2 hc.le

/-- §§1, 4. Domination and the operator-norm inequality persist under powers. -/
theorem dominated_powers {S T : E →L[ℂ] E} (hST : ComplexDominated S T) (n : ℕ) :
    ComplexDominated (S ^ n) (T ^ n) ∧ ‖S ^ n‖ ≤ ‖T ^ n‖ ∧
      (‖T‖ ≤ 1 → ‖T ^ n‖ ≤ 1) := by
  have hd : ComplexDominated (S^n) (T^n) := by
    induction n with
    | zero => exact ⟨fun x hx => ⟨x, hx, rfl⟩, fun _ _ => ⟨0, le_rfl, by simp⟩⟩
    | succ n ih =>
      rw [pow_succ, pow_succ]
      refine ⟨positive_mul ih.1 hST.1, ?_⟩
      have he : T^n*T - S^n*S = T^n*(T-S) + (T^n - S^n)*S := by noncomm_ring
      rw [he]
      exact positive_add (positive_mul (majorant_positive ih) hST.2) (positive_mul ih.2 hST.1)
  refine ⟨hd, norm_le_of_complexDomination hd, fun hT => ?_⟩
  cases n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n => exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_one₀ (norm_nonneg T) hT)

/-- §4. Both positive operators preserve the real part, as does their difference. -/
theorem dominated_realParts {S T : E →L[ℂ] E} (hST : ComplexDominated S T) :
    PreservesReal S ∧ PreservesReal T ∧ PreservesReal (T - S) ∧
      Dominated (realPartOperator S) (realPartOperator T) := by
  exact ⟨positive_preservesReal hST.1, positive_preservesReal (majorant_positive hST),
    positive_preservesReal hST.2, positive_restriction hST.1,
    realPart_sub T S ▸ positive_restriction hST.2⟩

/-- §4. Restricting a real-preserving map agrees with its action and commutes with powers. -/
theorem realPartOperator_powers {T : E →L[ℂ] E} (hT : PreservesReal T) :
    (∀ x : selfAdjoint E, (realPartOperator T x : E) = T (x : E)) ∧
      ∀ n : ℕ, realPartOperator (T ^ n) = (realPartOperator T) ^ n := by
  refine ⟨realPart_coe hT, fun n => ?_⟩
  have he (x : selfAdjoint E) : (((realPartOperator T)^n) x : E) = (T^n) (x:E) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, realPart_coe hT, ih]; rfl
  ext x
  rw [realPart_apply, ← he]
  rw [selfAdjoint.realPart_coe]

omit [StarModule ℂ E] [Lattice ↥(selfAdjoint E)] [IsOrderedAddMonoid ↥(selfAdjoint E)] [ComplexBanachLattice E] in
private theorem preservesReal_pow {T : E →L[ℂ] E} (hT : PreservesReal T) (n : ℕ) :
    PreservesReal (T^n) := by
  induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; exact (congrArg (T^n) (hT z)).trans (ih (T z))

private theorem realPart_mul (A : E →L[ℂ] E) {B : E →L[ℂ] E} (hB : PreservesReal B) :
    realPartOperator (A*B) = realPartOperator A * realPartOperator B :=
  ContinuousLinearMap.ext fun x => by
    change realPartOperator (A*B) x = realPartOperator A (realPartOperator B x)
    rw [realPart_apply (A*B), realPart_apply A, realPart_coe hB]
    rfl

private theorem norm_realPart_le (T : E →L[ℂ] E) : ‖realPartOperator T‖ ≤ ‖T‖ :=
  (realPartOperator T).opNorm_le_bound (norm_nonneg T) fun x => by
    rw [realPart_apply]
    exact (realPart.norm_le _).trans (T.le_opNorm _)

private theorem finiteRank_realPart {P : E →L[ℂ] E} (hP : FiniteRank P) :
    FiniteRank (realPartOperator P) := by
  have : FiniteDimensional ℝ P.toLinearMap.range := Module.Finite.trans ℂ _
  have hf : FiniteRank (P.rangeRestrict.restrictScalars ℝ) :=
    FiniteDimensional.finiteDimensional_submodule _
  have h : FiniteRank (P.restrictScalars ℝ) :=
    hf.postcomp (P.toLinearMap.range.subtypeL.restrictScalars ℝ)
  exact (h.precomp _).postcomp _

private theorem finiteRank_interval_bounds {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [BanachLattice Y] {P : Y →L[ℝ] Y} (hP : FiniteRank P) :
    ∃ (u : Y) (φ : StrongDual ℝ Y), 0 ≤ u ∧ 0 ≤ φ ∧ BoundsUnitBalls P u φ := by
  have hd := finiteRank_dualOperator hP
  obtain ⟨u, hu, hpu⟩ := finiteDimensional_order_bound (V := P.toLinearMap.range)
    (P.lipschitzWith.isBounded_image Metric.isBounded_closedBall) (Set.image_subset_range _ _)
  obtain ⟨φ, hφ, hpφ⟩ := finiteDimensional_order_bound (V := (dualOperator P).toLinearMap.range)
    ((dualOperator P).lipschitzWith.isBounded_image Metric.isBounded_closedBall) (Set.image_subset_range _ _)
  exact ⟨u, φ, hu, hφ, hpu, hpφ⟩

/-- §4. One pair of primal and dual order bounds works for every approximating power. -/
theorem powerApproximation_order_bounds {T P : E →L[ℂ] E} (hT : ‖T‖ ≤ 1)
    (hrealT : PreservesReal T) (hrealP : PreservesReal P) (hcomm : Commute T P)
    (hrank : FiniteRank P) :
    ∃ (u : selfAdjoint E) (φ : StrongDual ℝ (selfAdjoint E)), 0 ≤ u ∧ 0 ≤ φ ∧
      BoundsUnitBalls (realPartOperator P) u φ ∧ ∀ n : ℕ,
        let F := realPartOperator (powerApproximation T P n)
        FiniteRank F ∧ F '' unitBall (selfAdjoint E) ⊆ realPartOperator P '' unitBall (selfAdjoint E) ∧
          dualOperator F '' unitBall (StrongDual ℝ (selfAdjoint E)) ⊆
            dualOperator (realPartOperator P) '' unitBall (StrongDual ℝ (selfAdjoint E)) ∧
          BoundsUnitBalls F u φ ∧ ‖(realPartOperator T) ^ n - F‖ ≤ tailNorm T P n := by
  let Q := realPartOperator P
  obtain ⟨u, φ, hu, hφ, hQ⟩ := finiteRank_interval_bounds (finiteRank_realPart hrank)
  refine ⟨u,φ,hu,hφ,hQ,fun n => ?_⟩
  let V := realPartOperator (T^n)
  have he : realPartOperator (powerApproximation T P n) = V * Q := realPart_mul _ hrealP
  have he' : realPartOperator (powerApproximation T P n) = Q * V := by
    rw [powerApproximation, (hcomm.pow_left n).eq, realPart_mul _ (preservesReal_pow hrealT n)]
  have hn : ‖V‖ ≤ 1 := (norm_realPart_le _).trans (by
    cases n with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ n => exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_one₀ (norm_nonneg _) hT))
  have hi : realPartOperator (powerApproximation T P n) '' unitBall (selfAdjoint E) ⊆ Q '' unitBall _ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨V x, mem_closedBall_zero_iff.mpr ((V.le_opNorm _).trans ?_), by rw [he']; rfl⟩
    simpa using mul_le_mul hn (mem_closedBall_zero_iff.mp hx) (norm_nonneg x) zero_le_one
  have hd : dualOperator (realPartOperator (powerApproximation T P n)) '' unitBall (StrongDual ℝ (selfAdjoint E)) ⊆
      dualOperator Q '' unitBall _ := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g.comp V, mem_closedBall_zero_iff.mpr ((g.opNorm_comp_le V).trans ?_), by rw [he]; rfl⟩
    simpa using mul_le_mul (mem_closedBall_zero_iff.mp hg) hn (norm_nonneg V) zero_le_one
  refine ⟨finiteRank_realPart (hrank.postcomp (T^n)), hi, hd, ⟨hi.trans hQ.1, hd.trans hQ.2⟩, ?_⟩
  rw [← (realPartOperator_powers hrealT).2, ← realPart_sub]
  exact (norm_realPart_le _).trans_eq (by rw [tailNorm, powerApproximation, mul_sub, mul_one])

/-- §4, (4.2). The projection, the order bounds and the covering constant are fixed before `n`. -/
theorem real_power_cover {S T : E →L[ℂ] E} (hST : ComplexDominated S T)
    (hT : IsRiesz T) (hcontract : ‖T‖ ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    let P := cutoffProjection hT hq
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      powerNoncompactness (realPartOperator S) (3 * n) ≤
        C * (tailNorm T P n + Real.sqrt (tailNorm T P n)) := by
  have hcut : q ∈ Ioo (0:ℝ) 1 := ⟨hq,hq₁⟩
  let P := cutoffProjection hT hcut.1
  obtain ⟨_, _, hcomm, hrank, _⟩ := cutoffProjection_spec hT hq
  obtain ⟨hSreal, hTreal, _, _⟩ := dominated_realParts hST
  obtain ⟨u,φ,hu,hφ,_,hF⟩ := powerApproximation_order_bounds hcontract hTreal
    (cutoffProjection_preservesReal hT hTreal hq) hcomm hrank
  let a := 1 + 2 * ‖u‖
  let b := 2 * ‖u‖ * ‖φ‖
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨a+b, add_pos_of_pos_of_nonneg ha hb, fun n _ => ?_⟩
  obtain ⟨hfin, _, _, hballs, herr⟩ := hF n
  obtain ⟨hdom, _, hnorm⟩ := dominated_powers hST n
  have hreal := (dominated_realParts hdom).2.2.2
  rw [(realPartOperator_powers hSreal).2, (realPartOperator_powers hTreal).2] at hreal
  have hn : ‖(realPartOperator T)^n‖ ≤ 1 := by
    rw [← (realPartOperator_powers hTreal).2]
    exact (norm_realPart_le _).trans (hnorm hcontract)
  have hc := cube_noncompactness_le hreal hn hfin hu hφ hballs
  change noncompactness (((realPartOperator S) ^ (3*n) : selfAdjoint E →L[ℝ] selfAdjoint E) '' _) ≤ _
  rw [Nat.mul_comm 3 n, pow_mul]
  apply hc.trans
  calc
    _ ≤ a * tailNorm T P n + b * Real.sqrt (tailNorm T P n) :=
      add_le_add (mul_le_mul_of_nonneg_left herr ha.le) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt herr) hb)
    _ ≤ _ := by
      change _ ≤ (a+b) * (tailNorm T P n + Real.sqrt (tailNorm T P n))
      have hd : 0 ≤ tailNorm T P n := norm_nonneg _
      nlinarith only [mul_nonneg ha.le (Real.sqrt_nonneg (tailNorm T P n)), mul_nonneg hb hd]

/-- §4. Lifting a real cover uses all pairs of real centres and doubles its radius. -/
theorem complex_cover_of_real {U : E →L[ℂ] E} (hU : PreservesReal U) {t : ℝ≥0}
    {N : Set (selfAdjoint E)} (hN : N.Finite)
    (hc : Metric.IsCover t (realPartOperator U '' unitBall (selfAdjoint E)) N) :
    let W := (fun p : selfAdjoint E × selfAdjoint E => (p.1 : E) + Complex.I • (p.2 : E)) ''
      (N ×ˢ N)
    W.Finite ∧ Metric.IsCover (2 * t) (U '' unitBall E) W := by
  refine ⟨(hN.prod hN).image _, Metric.IsCover.of_subset_iUnion_closedBall ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have chooseCentre (x : selfAdjoint E) (hx : ‖x‖ ≤ 1) :
      ∃ w ∈ N, ‖realPartOperator U x - w‖ ≤ t := by
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hc.subset_iUnion_closedBall
      (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx)))
    obtain ⟨hwN, hd⟩ := mem_iUnion.mp hw
    exact ⟨w, hwN, by simpa [Metric.mem_closedBall, dist_eq_norm] using hd⟩
  have hz' := mem_closedBall_zero_iff.mp hz
  obtain ⟨w, hw, hdw⟩ := chooseCentre (ℜ z) ((realPart.norm_le _).trans hz')
  obtain ⟨v, hv, hdv⟩ := chooseCentre (ℑ z) ((imaginaryPart.norm_le _).trans hz')
  refine mem_iUnion.mpr ⟨(w:E) + Complex.I • (v:E), mem_iUnion.mpr ⟨⟨(w,v), ⟨hw,hv⟩, rfl⟩, ?_⟩⟩
  have he : U z = (realPartOperator U (ℜ z) : E) + Complex.I • (realPartOperator U (ℑ z) : E) := by
    rw [realPart_coe hU, realPart_coe hU, ← map_smul, ← map_add, realPart_add_I_smul_imaginaryPart]
  rw [Metric.mem_closedBall, dist_eq_norm, he]
  calc
    _ = ‖((realPartOperator U (ℜ z) - w : selfAdjoint E) : E) +
          Complex.I • ((realPartOperator U (ℑ z) - v : selfAdjoint E) : E)‖ := by
      congr 1; simp only [AddSubgroup.coe_sub, smul_sub]; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ (2*t : NNReal) := by
      rw [norm_smul, Complex.norm_I, one_mul]
      change ‖realPartOperator U (ℜ z) - w‖ + ‖realPartOperator U (ℑ z) - v‖ ≤ 2 * (t : ℝ)
      linarith

/-- §4. The resulting comparison of complex and real measures of noncompactness. -/
theorem complex_powerNoncompactness_le {S : E →L[ℂ] E} (hS : PreservesReal S) (n : ℕ) :
    powerNoncompactness S n ≤ 2 * powerNoncompactness (realPartOperator S) n := by
  let R := (realPartOperator S)^n
  let M := R '' unitBall (selfAdjoint E)
  let radii := {r : ℝ≥0 | ∃ N : Set (selfAdjoint E), N.Finite ∧ Metric.IsCover r M N}
  have hne : radii.Nonempty := by
    refine ⟨‖R‖₊, {0}, finite_singleton _, Metric.IsCover.of_subset_iUnion_closedBall ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rfl, mem_closedBall_zero_iff.mpr
      ((R.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg R) (mem_closedBall_zero_iff.mp hx)))⟩⟩
  have hR : realPartOperator (S^n) = R := (realPartOperator_powers hS).2 n
  have bound (r : ℝ≥0) (hr : r ∈ radii) : powerNoncompactness S n ≤ 2 * (r : ℝ) := by
    obtain ⟨N,hN,hc⟩ := hr
    have hc' : Metric.IsCover r (realPartOperator (S^n) '' unitBall _) N := hR ▸ hc
    obtain ⟨hW, hw⟩ := complex_cover_of_real (preservesReal_pow hS n) hN hc'
    apply noncompactness_le_cover (by positivity) hW
    intro x hx
    obtain ⟨w, hw'⟩ := mem_iUnion.mp (hw.subset_iUnion_closedBall hx)
    obtain ⟨hwN, hd⟩ := mem_iUnion.mp hw'
    exact ⟨w, hwN, hd⟩
  change powerNoncompactness S n ≤ 2 * ((sInf radii : ℝ≥0) : ℝ)
  rw [NNReal.coe_sInf radii]
  have h : powerNoncompactness S n / 2 ≤ sInf ((↑) '' radii : Set ℝ) :=
    le_csInf (hne.image _) (by rintro _ ⟨r, hr, rfl⟩; linarith [bound r hr])
  linarith

private theorem root_cover_bound {x d C p : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hp : 0 ≤ p) (h : x ≤ C * (d + Real.sqrt d)) :
    x^p ≤ (2*C)^p * max (d^p) (Real.sqrt (d^p)) := by
  have hs : (Real.sqrt d)^p = Real.sqrt (d^p) := by
    simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hd, mul_comm (1/2 : ℝ) p]
  have hmax : max d (Real.sqrt d) ^ p = max (d^p) (Real.sqrt (d^p)) := by
    rw [← hs]
    rcases le_total d (Real.sqrt d) with hle | hle
    · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow hd hle hp)]
    · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) hle hp)]
  calc x^p ≤ ((2*C) * max d (Real.sqrt d))^p := Real.rpow_le_rpow hx (h.trans (by
         have hm := add_le_add (le_max_left d (Real.sqrt d)) (le_max_right d (Real.sqrt d))
         nlinarith only [mul_le_mul_of_nonneg_left hm hC])) hp
       _ = _ := by rw [Real.mul_rpow (by positivity) (hd.trans (le_max_left ..)), hmax]

/-- §4, final display. Taking roots along the cubic subsequence gives the bound for every cutoff. -/
theorem essentialSpectralRadius_cube_le {S T : E →L[ℂ] E} (hST : ComplexDominated S T)
    (hT : IsRiesz T) (hcontract : ‖T‖ ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (powerNoncompactness S (3 * n) ^ (1 / n : ℝ)))
      atTop (𝓝 (essentialSpectralRadius S ^ 3)) ∧
      essentialSpectralRadius S ^ 3 ≤ ENNReal.ofReal (Real.sqrt q) := by
  let P := cutoffProjection hT hq
  let d := tailNorm T P
  let s := (spectralRadius ℂ (T*(1-P))).toReal
  let a := fun n => powerNoncompactness S (3*n)
  have ha (n) : 0 ≤ a n := NNReal.coe_nonneg _
  have hd (n) : 0 ≤ d n := norm_nonneg _
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (a n ^ (1 / n : ℝ))) atTop
      (𝓝 (essentialSpectralRadius S ^ 3)) := by
    have hm : StrictMono (fun n : ℕ => 3*n) := fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
    apply (((ENNReal.continuous_pow 3).tendsto _).comp ((nussbaum_formula S).comp hm.tendsto_atTop)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change ENNReal.ofReal (a n ^ (1 / (↑(3*n) : ℝ))) ^ 3 = _
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (ha n) _) 3,
      ← Real.rpow_mul_natCast (ha n)]
    congr 2
    push_cast
    field_simp
  refine ⟨hl, ?_⟩
  obtain ⟨C,hC,hcover⟩ := real_power_cover hST hT hcontract hq hq₁
  have hlim : Tendsto (fun n : ℕ => d n ^ (1 / n : ℝ)) atTop (𝓝 s) := tailNorm_root_tendsto hT hq
  have hs := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cutoff_spectralRadius_le hT hq).2).trans_eq
    (ENNReal.toReal_ofReal hq.le)
  have hr : Tendsto (fun n : ℕ => (2*(2*C)) ^ (1 / n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := 2*(2*C))).rpow
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)) (Or.inl (by positivity))
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hr.mul (hlim.max (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)))
  have hb : essentialSpectralRadius S ^ 3 ≤ ENNReal.ofReal (1 * max s (Real.sqrt s)) := by
    apply le_of_tendsto_of_tendsto hl hlim'
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply ENNReal.ofReal_le_ofReal (root_cover_bound (ha n) (hd n) (show 0 ≤ 2*C by positivity)
      (by positivity) ?_)
    exact (complex_powerNoncompactness_le (dominated_realParts hST).1 (3*n)).trans (by
      have hh := mul_le_mul_of_nonneg_left (hcover n hn) (by norm_num : (0:ℝ) ≤ 2)
      simpa only [mul_assoc, d, P] using hh)
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [one_mul]
  exact max_le ((show s ≤ q from hs).trans (Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq₁.le)])))
    (Real.sqrt_le_sqrt hs)



/-- Theorem 1.1 (`thm:main`), complex Banach lattices. -/
theorem isRiesz_of_dominated {S T : E →L[ℂ] E} (hST : ComplexDominated S T)
    (hT : IsRiesz T) : IsRiesz S := by
  obtain ⟨c, _, hnorm, hdom, hS, hT'⟩ := exists_contractive_rescaling hST
  have hb : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      essentialSpectralRadius (c • S) ^ 3 ≤ ENNReal.ofReal (Real.sqrt q) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with q hq hq₁ using
      (essentialSpectralRadius_cube_le hdom (hT'.mpr hT) hnorm hq hq₁).2
  have hl : Tendsto (fun q : ℝ => ENNReal.ofReal (Real.sqrt q)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds
  exact hS.mp (eq_zero_of_pow_eq_zero (le_antisymm (ge_of_tendsto hl hb) bot_le))

/-- §1, Aliprantis–Burkinshaw. The cube of an operator dominated by a compact operator is compact. -/
theorem compact_cube_of_dominated {S T : E →L[ℂ] E} (hST : ComplexDominated S T)
    (hT : IsCompactOperator T) : IsCompactOperator (S ^ 3 : E →L[ℂ] E) := by
  have hr := dominated_realParts hST
  have hc : IsCompactOperator (realPartOperator T) := by
    let e := (ComplexBanachLattice.realImagEquiv (Z := E)).toContinuousLinearMap
    let embed := (ComplexBanachLattice.realImagEquiv (Z := E)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (selfAdjoint E) (selfAdjoint E))
    exact (hT.comp_clm embed).clm_comp ((ContinuousLinearMap.fst ℝ (selfAdjoint E) (selfAdjoint E)).comp e)
  have hc' : IsCompactOperator (realPartOperator (S^3)) := by
    rw [(realPartOperator_powers hr.1).2]
    exact compact_real_cube hr.2.2.2 hc
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (S^3 : E →L[ℂ] E).toLinearMap zero_lt_one).mpr
  apply compact_closure_of_small_covers
  intro r hr'
  obtain ⟨N,_,hN,hn⟩ := Metric.exists_finite_isCover_of_isCompact_closure
    (show r/2 ≠ 0 from (half_pos hr').ne')
    (hc'.isCompact_closure_image_closedBall (f := (realPartOperator (S^3)).toLinearMap) 1)
  obtain ⟨hf,hcov⟩ := complex_cover_of_real (preservesReal_pow hr.1 3) hN hn
  rw [two_mul, add_halves] at hcov
  exact ⟨_,hf,hcov⟩

/-- §1. Power-compact domination with the exponent `3m`. -/
theorem compact_power_of_dominated {S T : E →L[ℂ] E} (hST : ComplexDominated S T) (m : ℕ)
    (hT : IsCompactOperator (T ^ m : E →L[ℂ] E)) :
    IsCompactOperator (S ^ (3 * m) : E →L[ℂ] E) := by
  simpa only [← pow_mul, Nat.mul_comm m 3] using compact_cube_of_dominated (dominated_powers hST m).1 hT

private theorem noncompactness_comp_intervalCompact {X : Type*} [NormedAddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X] (C : X →L[ℝ] X)
    (hC : ∀ a b, IsCompact (closure (C '' Icc a b))) {A B : X →L[ℝ] X} (hAB : Dominated A B) :
    noncompactness ((C.comp A) '' unitBall X) ≤ ‖C‖ * noncompactness (B '' unitBall X) := by
  apply le_mul_noncompactness (B.lipschitzWith.isBounded_image Metric.isBounded_closedBall) (norm_nonneg C)
  intro r N hN hcover
  obtain ⟨u,_,hA⟩ := interval_of_dominated_cover hAB hN hcover
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ≥0 := ⟨ε,hε.le⟩
  obtain ⟨W,_,hW,hw⟩ := Metric.exists_finite_isCover_of_isCompact_closure
    (show δ ≠ 0 from ne_of_gt hε) (hC (-u) u)
  apply noncompactness_le_cover (by positivity) hW
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,e,he,hs⟩ := Set.mem_add.mp (hA (mem_image_of_mem A hx))
  obtain ⟨w, hw'⟩ := mem_iUnion.mp (hw.subset_iUnion_closedBall (mem_image_of_mem C hz))
  obtain ⟨hwN,hd⟩ := mem_iUnion.mp hw'
  refine ⟨w,hwN,?_⟩
  change dist (C (A x)) w ≤ _
  rw [← hs, map_add, dist_eq_norm, add_sub_right_comm]
  exact (norm_add_le ..).trans (by have h₁ := (C.le_opNorm e).trans
                                      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp he) (norm_nonneg C))
                                   have h₂ : ‖C z-w‖ ≤ ε := by rw [← dist_eq_norm]; exact hd
                                   linarith)

private theorem restriction_noncompactness_le (U : E →L[ℂ] E) :
    noncompactness (realPartOperator U '' unitBall (selfAdjoint E)) ≤ noncompactness (U '' unitBall E) := by
  rw [← one_mul (noncompactness (U '' unitBall E))]
  apply le_mul_noncompactness (U.lipschitzWith.isBounded_image Metric.isBounded_closedBall) zero_le_one
  intro r N hN hc
  rw [one_mul]
  apply noncompactness_le_cover r.2 (hN.image (fun z : E => ℜ z))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hc.subset_iUnion_closedBall (mem_image_of_mem U
    (show (x:E) ∈ unitBall E from mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hx))))
  obtain ⟨hwN,hd⟩ := mem_iUnion.mp hw
  refine ⟨ℜ w, mem_image_of_mem _ hwN, ?_⟩
  rw [dist_eq_norm, realPart_apply, ← map_sub]
  exact (realPart.norm_le _).trans (by rw [← dist_eq_norm]; exact hd)

private theorem radius_finite (U : E →L[ℂ] E) : essentialSpectralRadius U ≠ ∞ :=
  ((essentialSpectralRadius_le_four_noncompactness U).trans_lt ENNReal.ofReal_lt_top).ne

private theorem powerRoot_limit (U : E →L[ℂ] E) :
    Tendsto (fun n : ℕ => powerNoncompactness U n ^ (1 / n : ℝ)) atTop (𝓝 (essentialSpectralRadius U).toReal) := by
  apply ((ENNReal.tendsto_toReal (radius_finite U)).comp (nussbaum_formula U)).congr
  exact fun n => ENNReal.toReal_ofReal (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

private theorem shifted_powerRoot_limit (U : E →L[ℂ] E) :
    Tendsto (fun n : ℕ => powerNoncompactness U (n+1) ^ (1 / n : ℝ)) atTop (𝓝 (essentialSpectralRadius U).toReal) := by
  have h := (powerRoot_limit U).comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1
  have hv := h.rpow he (Or.inr zero_lt_one)
  rw [Real.rpow_one] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (powerNoncompactness U (n+1) ^ (1 / (↑(n+1) : ℝ))) ^ (1+1/(n:ℝ)) = _
  rw [← Real.rpow_mul (show 0 ≤ powerNoncompactness U (n+1) from NNReal.coe_nonneg _)]
  congr 1
  push_cast
  field_simp

/-- §1, de Pagter–Schep. Domination compares the radii when the minorant is AM-compact. -/
theorem radius_le_of_compact_orderIntervals {S T : E →L[ℂ] E} (hST : ComplexDominated S T)
    (hS : ∀ a b : selfAdjoint E, IsCompact (closure (realPartOperator S '' Icc a b))) :
    essentialSpectralRadius S ≤ essentialSpectralRadius T := by
  have hs := dominated_realParts hST
  let C := 1 + 2 * ‖realPartOperator S‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (n : ℕ) : powerNoncompactness S (n+1) ≤ C * powerNoncompactness T n := by
    have hdom := (dominated_realParts (dominated_powers hST n).1).2.2.2
    have hreal := noncompactness_comp_intervalCompact (realPartOperator S) hS hdom
    rw [(realPartOperator_powers hs.1).2] at hreal
    have he := complex_powerNoncompactness_le hs.1 (n+1)
    have hT := restriction_noncompactness_le (T^n)
    change _ ≤ powerNoncompactness T n at hT
    apply he.trans
    change 2 * noncompactness (((realPartOperator S) ^ (n+1)) '' unitBall _) ≤ _
    rw [pow_succ']
    calc
      _ ≤ 2 * (‖realPartOperator S‖ * noncompactness (realPartOperator (T^n) '' unitBall _)) :=
        mul_le_mul_of_nonneg_left hreal (by norm_num)
      _ ≤ (2 * ‖realPartOperator S‖) * powerNoncompactness T n := by
        rw [mul_assoc]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (NNReal.coe_nonneg _)
  have hCroot : Tendsto (fun n : ℕ => C ^ (1/n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := C)).rpow (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)) (Or.inl hC.ne')
  apply (ENNReal.toReal_le_toReal (radius_finite S) (radius_finite T)).mp
  have h := le_of_tendsto_of_tendsto' (shifted_powerRoot_limit S) (hCroot.mul (powerRoot_limit T))
    (fun n => by simpa only [Real.mul_rpow hC.le (show 0 ≤ powerNoncompactness T n from NNReal.coe_nonneg _)]
                 using Real.rpow_le_rpow (show 0 ≤ powerNoncompactness S (n+1) from NNReal.coe_nonneg _)
                   (hbound n) (show (0:ℝ) ≤ 1/n by positivity))
  simpa using h

end Complex

/-- Theorem 1.1 (`thm:main`), real Banach lattices with the complexification convention of §1. -/
theorem isRealRiesz_of_dominated {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] {S T : X →L[ℝ] X} (hST : Dominated S T)
    (hT : IsRealRiesz T) : IsRealRiesz S := by
  exact isRiesz_of_dominated (complexify_dominated hST) hT

/-- §1, Raubenheimer. The previously known AM-space case. -/
theorem amSpace_domination {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [AMSpace X] {S T : X →L[ℝ] X} (hST : Dominated S T)
    (hT : IsRealRiesz T) : IsRealRiesz S := by
  exact isRealRiesz_of_dominated hST hT

/-- §1, Raubenheimer. The previously known AL-space case. -/
theorem alSpace_domination {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [ALSpace X] {S T : X →L[ℝ] X} (hST : Dominated S T)
    (hT : IsRealRiesz T) : IsRealRiesz S := by
  exact isRealRiesz_of_dominated hST hT



end DominationRiesz
