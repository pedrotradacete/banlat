/-
Authors: Pedro Tradacete
-/

import BanLat.Examples.Lp.Convexity
import BanLat.PConvexity.Factorization
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplicative factorization of convex operators

For a lattice homomorphism into Lp, the images of a norming sequence determine a
density. The associated multiplication map factors the operator through Lq.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace MeasureTheory.Lp

section Scalar

variable {p q : ℝ}

/-- For `0 < p < q` and `0 ≤ t < 1`, the p-th power of the q-mean of `1` and `t`
strictly exceeds the mean of their p-th powers. -/
private lemma midpoint_gap (hp : 0 < p) (hpq : p < q) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    0 < 2 * ((1 + t ^ q) / 2) ^ (p / q) - 1 - t ^ p := by
  have hq := hp.trans hpq
  have h := (Real.strictConcaveOn_rpow (div_pos hp hq) ((div_lt_one hq).mpr hpq)).2
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (Real.rpow_nonneg ht q))
    (Real.rpow_lt_one ht ht' hq).ne' (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow, ← Real.rpow_mul ht,
    mul_div_cancel₀ _ hq.ne'] at h
  rw [show (1 + t ^ q) / 2 = 1 / 2 * 1 + 1 / 2 * t ^ q by ring]
  linarith

/-- For `0 ≤ t ≤ 1`, the gap between the p-th power of the q-mean and the mean of
the p-th powers of `1` and `t` controls `(1 - t) ^ p` up to an arbitrarily small error. -/
private lemma uniform_gap (hp : 0 < p) (hpq : p < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) ^ p ≤
      ε + D * (2 * ((1 + t ^ q) / 2) ^ (p / q) - 1 - t ^ p) := by
  let g (t : ℝ) := 2 * ((1 + t ^ q) / 2) ^ (p / q) - 1 - t ^ p
  have hq := hp.trans hpq
  let K := Set.Icc (0 : ℝ) 1 ∩ {t | ε ≤ (1 - t) ^ p}
  have hc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hg (t : ℝ) (ht : t ∈ K) : 0 < g t :=
    midpoint_gap hp hpq ht.1.1 (lt_of_le_of_ne ht.1.2 fun he ↦ by
      simpa only [Set.mem_ofPred, he, sub_self, Real.zero_rpow hp.ne', not_le.mpr hε] using
        ht.2)
  by_cases h : K.Nonempty
  · obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn h (show Continuous g by
      unfold g
      fun_prop (disch := positivity)).continuousOn
    refine ⟨(g a)⁻¹, inv_nonneg.mpr (hg a ha).le, fun t ht ↦ ?_⟩
    change (1 - t) ^ p ≤ ε + (g a)⁻¹ * g t
    by_cases hεt : ε ≤ (1 - t) ^ p
    · exact le_add_of_nonneg_of_le hε.le
        ((Real.rpow_le_one (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1) hp.le).trans
          ((one_le_inv_mul₀ (hg a ha)).mpr (hmin ⟨ht, hεt⟩)))
    have hgt : 0 ≤ g t := by
      rcases ht.2.eq_or_lt with rfl | ht'
      · norm_num [g]
      exact (midpoint_gap hp hpq ht.1 ht').le
    exact le_add_of_le_of_nonneg (not_le.mp hεt).le (mul_nonneg (inv_nonneg.mpr
      (hg a ha).le) hgt)
  exact ⟨0, le_rfl, fun t ht ↦ by
    simpa using (lt_of_not_ge fun h' ↦ h ⟨t, ht, h'⟩).le⟩

/-- By homogeneity, the gap estimate for `1` and `t` extends to `0 ≤ b ≤ a`, with
error at most `ε * (a ^ p + b ^ p)`. -/
private lemma scaled_gap (hp : 0 < p) (hpq : p < q) {ε D : ℝ} (hε : 0 < ε)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) ^ p ≤
      ε + D * (2 * ((1 + t ^ q) / 2) ^ (p / q) - 1 - t ^ p))
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    |a - b| ^ p ≤ ε * (a ^ p + b ^ p) +
      D * (2 * ((a ^ q + b ^ q) / 2) ^ (p / q) - a ^ p - b ^ p) := by
  have ha := hb.trans hba
  have hq := hp.trans hpq
  let t := b / a
  have ht := div_nonneg hb ha
  have he : a * t = b := by
    rcases ha.eq_or_lt with h | h
    · exact (congrArg (· * t) h.symm).trans
        ((zero_mul _).trans (hb.antisymm (hba.trans h.ge)))
    exact mul_div_cancel₀ _ h.ne'
  have ht₁ : t ≤ 1 := div_le_one_of_le₀ hba ha
  have hg := mul_le_mul_of_nonneg_left (hD t ⟨ht, ht₁⟩) (Real.rpow_nonneg ha p)
  have hscale : a ^ p * ((1 + t ^ q) / 2) ^ (p / q) =
      ((a ^ q + b ^ q) / 2) ^ (p / q) := by
    have he' : (a ^ q) ^ (p / q) = a ^ p := by
      rw [← Real.rpow_mul ha, mul_div_cancel₀ _ hq.ne']
    rw [← he', ← Real.mul_rpow (by positivity) (by positivity), ← mul_div_assoc, mul_add,
      mul_one, ← Real.mul_rpow ha ht, he]
  have hsub : a ^ p * (1 - t) ^ p = |a - b| ^ p := by
    rw [← Real.mul_rpow ha (sub_nonneg.mpr ht₁), mul_sub, mul_one, he,
      abs_of_nonneg (sub_nonneg.mpr hba)]
  have hmul : a ^ p * t ^ p = b ^ p := by rw [← Real.mul_rpow ha ht, he]
  rw [← hsub, ← hscale, ← hmul]
  linarith [mul_nonneg hε.le (mul_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg ht p))]

/-- For nonnegative `a` and `b`, the gap between the p-th power of their q-mean
and the mean of their p-th powers controls `|a - b| ^ p` up to `ε * (a ^ p + b ^ p)`. -/
private lemma exists_gap_bound (hp : 0 < p) (hpq : p < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |a - b| ^ p ≤ ε * (a ^ p + b ^ p) +
        D * (2 * ((a ^ q + b ^ q) / 2) ^ (p / q) - a ^ p - b ^ p) := by
  obtain ⟨D, hd, hD⟩ := uniform_gap hp hpq hε
  refine ⟨D, hd, fun a b ha hb ↦ ?_⟩
  rcases le_total b a with h | h
  · exact scaled_gap hp hpq hε hD hb h
  rw [abs_sub_comm, add_comm (a ^ p), add_comm (a ^ q), sub_right_comm]
  exact scaled_gap hp hpq hε hD ha h

end Scalar

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The p-th power of the pointwise lattice q-sum of `x` and `y` agrees almost
everywhere with `(|x| ^ q + |y| ^ q) ^ (p / q)`. -/
private lemma pair_rpow (hq : q ≠ ∞) (x y : Lp ℝ p μ) :
    ∀ᵐ a ∂μ, ‖latticePSum q ![x, y] a‖ ^ p.toReal =
      (‖x a‖ ^ q.toReal + ‖y a‖ ^ q.toReal) ^ (p.toReal / q.toReal) := by
  have hq₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  filter_upwards [coeFn_latticePSum q ![x, y]] with a ha
  rw [ha, norm_norm, PiLp.norm_eq_sum hq₀, Fin.sum_univ_two, ← Real.rpow_mul (by positivity),
    one_div, inv_mul_eq_div]
  rfl

/-- The p-th power of the Lp distance between `|x|` and `|y|` is bounded by a multiple
of the integrated q-mean gap plus `ε * (‖x‖ ^ p + ‖y‖ ^ p)`. -/
private lemma pair_gap (hpq : p < q) (hq : q ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : Lp ℝ p μ,
      ‖|x| - |y|‖ ^ p.toReal ≤ ε * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) +
        D * (2 * (‖latticePSum q ![x, y]‖ ^ p.toReal / 2 ^ (p.toReal / q.toReal)) -
          ‖x‖ ^ p.toReal - ‖y‖ ^ p.toReal) := by
  have hp := (hpq.trans_le le_top).ne
  have hp₀ := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨D, hd, hD⟩ := exists_gap_bound (ENNReal.toReal_pos hp₀ hp)
    ((ENNReal.toReal_lt_toReal hp hq).mpr hpq) hε
  refine ⟨D, hd, fun x y ↦ ?_⟩
  have hi (f : Lp ℝ p μ) := (Lp.memLp f).integrable_norm_rpow hp₀ hp
  have he (f : Lp ℝ p μ) : ‖f‖ ^ p.toReal = ∫ a, ‖f a‖ ^ p.toReal ∂μ := by
    lift p to NNReal using hp
    exact norm_rpow_eq_integral_norm_rpow (ENNReal.coe_ne_zero.mp hp₀) f
  let z := latticePSum q ![x, y]
  have hi' := ((hi z).div_const (2 ^ (p.toReal / q.toReal))).const_mul (2 : ℝ)
  simp only [he, ← integral_div, ← integral_const_mul, ← integral_add (hi x) (hi y)]
  erw [← integral_sub hi' (hi x), ← integral_sub (hi'.sub (hi x)) (hi y),
    ← integral_const_mul]
  erw [← integral_add (((hi x).add (hi y)).const_mul ε)
    (((hi'.sub (hi x)).sub (hi y)).const_mul D)]
  refine integral_mono_ae (hi _) ((((hi x).add (hi y)).const_mul ε).add
    (((hi'.sub (hi x)).sub (hi y)).const_mul D)) ?_
  filter_upwards [Lp.coeFn_sub |x| |y|, Lp.coeFn_abs x, Lp.coeFn_abs y,
    pair_rpow hq x y] with a hs hx hy hz
  have h := hD ‖x a‖ ‖y a‖ (norm_nonneg _) (norm_nonneg _)
  rw [Real.div_rpow (by positivity) (by positivity), ← hz] at h
  simpa only [z, hs, Pi.sub_apply, Pi.add_apply, hx, hy, Real.norm_eq_abs] using h

variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X] {S : X →L[ℝ] Lp ℝ p μ}

/-- For a lattice homomorphism `S` on a lattice of q-convexity constant at most one,
the Lp norm of the q-sum of `S x` and `S y` is at most `‖S‖` times the ℓᑫ norm
of the pair `‖x‖`, `‖y‖`. -/
private lemma norm_pair_le (hq : q ≠ ∞) (hX : IsPConvexWith q 1 X)
    (hS : IsVecLatHom S) (x y : X) :
    ‖latticePSum q ![S x, S y]‖ ^ p.toReal ≤
      ‖S‖ ^ p.toReal * (‖x‖ ^ q.toReal + ‖y‖ ^ q.toReal) ^ (p.toReal / q.toReal) := by
  have hq₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  have he : S (latticePSum q ![x, y]) = latticePSum q ![S x, S y] :=
    (latticePSum_map q (VecLatHom.ofIsVecLatHom S hS) ![x, y]).trans
      (congrArg (latticePSum q) (by ext i; fin_cases i <;> rfl))
  have hb : ‖latticePSum q ![x, y]‖ ≤
      (‖x‖ ^ q.toReal + ‖y‖ ^ q.toReal) ^ q.toReal⁻¹ := by
    simpa [PiLp.norm_eq_sum hq₀, Fin.sum_univ_two, one_div] using hX.2 2 ![x, y]
  rw [← he]
  refine (Real.rpow_le_rpow (norm_nonneg _) ((S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) ENNReal.toReal_nonneg).trans_eq ?_
  rw [Real.mul_rpow (norm_nonneg _) (by positivity), ← Real.rpow_mul (by positivity),
    inv_mul_eq_div]

/-- There is a sequence in the unit ball whose image norms tend to `‖S‖`. -/
private lemma exists_norming_seq (S : X →L[ℝ] Lp ℝ p μ) :
    ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧ Tendsto (fun n ↦ ‖S (x n)‖) atTop (𝓝 ‖S‖) := by
  choose x hx h using fun n : ℕ ↦
    S.exists_lt_apply_of_lt_opNorm (sub_lt_self _ (show (0 : ℝ) < 1 / (n + 1) by positivity))
  refine ⟨x, fun n ↦ (hx n).le, tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ ↦ ‖S‖ - 1 / (n + 1)) ?_ tendsto_const_nhds
    (fun n ↦ (h n).le) (fun n ↦ S.unit_le_opNorm _ (hx n).le)⟩
  simpa using (tendsto_const_nhds (x := ‖S‖)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- On the unit ball, the deficits of `‖S x‖ ^ p` and `‖S y‖ ^ p` from `‖S‖ ^ p`
control the p-th power of the distance between `|S x|` and `|S y|` up to a small error. -/
private lemma norming_gap (hpq : p < q) (hq : q ≠ ∞) (hX : IsPConvexWith q 1 X)
    (hS : IsVecLatHom S) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖|S x| - |S y|‖ ^ p.toReal ≤ ε * (2 * ‖S‖ ^ p.toReal) +
        D * (2 * ‖S‖ ^ p.toReal - ‖S x‖ ^ p.toReal - ‖S y‖ ^ p.toReal) := by
  obtain ⟨D, hd, hD⟩ := pair_gap (μ := μ) hpq hq hε
  refine ⟨D, fun x y hx hy ↦ (hD (S x) (S y)).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ hε.le) (mul_le_mul_of_nonneg_left ?_ hd))⟩
  · rw [two_mul]
    exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) (S.unit_le_opNorm _ hx)
      ENNReal.toReal_nonneg) (Real.rpow_le_rpow (norm_nonneg _)
        (S.unit_le_opNorm _ hy) ENNReal.toReal_nonneg)
  gcongr
  apply (div_le_iff₀ (by positivity)).mpr
  refine (norm_pair_le hq hX hS x y).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) (by positivity))
  exact (add_le_add (Real.rpow_le_one (norm_nonneg _) hx ENNReal.toReal_nonneg)
    (Real.rpow_le_one (norm_nonneg _) hy ENNReal.toReal_nonneg)).trans_eq one_add_one_eq_two

/-- Along any norming sequence for `S`, the moduli of the images form a Cauchy
sequence in Lp. -/
private lemma norming_cauchy (hpq : p < q) (hq : q ≠ ∞) (hX : IsPConvexWith q 1 X)
    (hS : IsVecLatHom S) {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1)
    (ht : Tendsto (fun n ↦ ‖S (x n)‖) atTop (𝓝 ‖S‖)) :
    CauchySeq (fun n ↦ |S (x n)|) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    (hpq.trans_le le_top).ne
  let K := ‖S‖ ^ p.toReal
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (Real.rpow_pos_of_pos hε p.toReal) (2 * K)
  obtain ⟨D, hD⟩ := norming_gap hpq hq hX hS hδ
  have hl : Tendsto (fun n ↦ D * (K - ‖S (x n)‖ ^ p.toReal)) atTop (𝓝 0) := by
    simpa [K] using ((tendsto_const_nhds (x := K)).sub
      (ht.rpow_const (Or.inr hp.le))).const_mul D
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually
    (gt_mem_nhds (half_pos (sub_pos.mpr hδ'))))
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  rw [_root_.dist_eq_norm, ← Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp]
  refine (hD _ _ (hx i) (hx j)).trans_lt ?_
  change δ * (2 * K) + D * (2 * K - _ - _) < _
  linarith [hN i hi, hN j hj]

/-- There is a function `g` of norm `‖S‖` whose q-sum with each `S y` satisfies the
same bound as if `g` were the image of a unit vector. -/
private lemma exists_extremal (hpq : p < q) (hq : q ≠ ∞) (hX : IsPConvexWith q 1 X)
    (hS : IsVecLatHom S) :
    ∃ g : Lp ℝ p μ, ‖g‖ = ‖S‖ ∧ ∀ y : X,
      ‖latticePSum q ![g, S y]‖ ^ p.toReal ≤
        ‖g‖ ^ p.toReal * (1 + ‖y‖ ^ q.toReal) ^ (p.toReal / q.toReal) := by
  obtain ⟨x, hx, ht⟩ := exists_norming_seq S
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (norming_cauchy hpq hq hX hS hx ht)
  have he : ‖g‖ = ‖S‖ := tendsto_nhds_unique hg.norm (by simpa only [norm_abs_eq_norm])
  refine ⟨g, he, fun y ↦ ?_⟩
  have hpair : Tendsto (fun n ↦ ![|S (x n)|, S y]) atTop (𝓝 ![g, S y]) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · exact hg
    exact tendsto_const_nhds
  rw [he]
  apply le_of_tendsto (((continuous_latticePSum q).continuousAt.tendsto.comp
    hpair).norm.rpow_const (Or.inr ENNReal.toReal_nonneg))
  refine Eventually.of_forall fun n ↦ ?_
  have h := norm_pair_le hq hX hS |x n| y
  have habs : S |x n| = |S (x n)| := (VecLatHom.ofIsVecLatHom S hS).map_abs _
  rw [habs, norm_abs_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (add_le_add_left (Real.rpow_le_one (norm_nonneg _) (hx n) ENNReal.toReal_nonneg) _)
    (by positivity)) (by positivity))

/-- The difference quotient of `x ↦ x ^ r` at `u` in the direction `v` with step `t`. -/
private def slopePow (r u v t : ℝ) : ℝ :=
  ((u + t * v) ^ r - u ^ r) / t

/-- At `u > 0`, the right directional derivative of the power function is
`r * u ^ (r - 1) * v`. -/
private lemma tendsto_slopePow {r u v : ℝ} (hu : 0 < u) :
    Tendsto (slopePow r u v) (𝓝[>] 0) (𝓝 (r * u ^ (r - 1) * v)) := by
  have hd : HasDerivAt (fun t ↦ (u + t * v) ^ r) (r * u ^ (r - 1) * v) 0 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add u).rpow_const
      (p := r) (Or.inl (by simpa using hu.ne'))
  unfold slopePow
  simpa only [zero_add, zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul]
    using hd.tendsto_slope_zero_right

/-- For `0 < r < 1`, the difference quotient at zero tends to infinity in every
positive direction. -/
private lemma tendsto_slopePow_zero {r v : ℝ} (hr : 0 < r) (hr' : r < 1) (hv : 0 < v) :
    Tendsto (slopePow r 0 v) (𝓝[>] 0) atTop := by
  refine ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hr')).atTop_mul_const
    (Real.rpow_pos_of_pos hv r)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [slopePow, zero_add, Real.zero_rpow hr.ne', sub_zero, Real.rpow_sub_one ht.ne',
    Real.mul_rpow ht.le hv.le, div_mul_eq_mul_div]

/-- For `0 < r < 1` and nonnegative `u` and `v`, the extended right derivative is
`r * v / u ^ (1 - r)`, which is infinite when `u = 0 < v`. -/
private lemma tendsto_slopePow_ofReal {r u v : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Tendsto (fun t ↦ ENNReal.ofReal (slopePow r u v t)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal r * (ENNReal.ofReal v / ENNReal.ofReal (u ^ (1 - r))))) := by
  rcases hu.eq_or_lt with hu | hu
  · subst u
    rw [Real.zero_rpow (sub_pos.mpr hr').ne', ENNReal.ofReal_zero]
    rcases hv.eq_or_lt with hv | hv
    · subst v
      simp [slopePow]
    rw [ENNReal.div_zero (ENNReal.ofReal_pos.mpr hv).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
    exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_slopePow_zero hr hr' hv)
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hu _), ← ENNReal.ofReal_mul hr.le,
    div_eq_mul_inv, ← Real.rpow_neg hu.le, neg_sub, mul_comm v, ← mul_assoc]
  exact ENNReal.tendsto_ofReal (tendsto_slopePow hu)

/-- Fatou's lemma turns the integral bounds on the difference quotients into the
bound `∫ v / u ^ (1 - r) ≤ 1`. -/
private lemma lintegral_div_le {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu₀ : ∀ a, 0 ≤ u a) (hv₀ : ∀ a, 0 ≤ v a)
    (h : ∀ t : ℝ, 0 < t →
      ∫⁻ a, ENNReal.ofReal (slopePow r (u a) (v a) t) ∂μ ≤ ENNReal.ofReal (slopePow r 1 1 t)) :
    ∫⁻ a, ENNReal.ofReal (v a) / ENNReal.ofReal (u a ^ (1 - r)) ∂μ ≤ 1 := by
  let F (t : ℝ) (a : α) := ENNReal.ofReal (slopePow r (u a) (v a) t)
  have hm (t : ℝ) : Measurable (F t) := by
    unfold F slopePow
    fun_prop
  have hb : Tendsto (fun t ↦ ENNReal.ofReal (slopePow r 1 1 t)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal r)) := by
    simpa using tendsto_slopePow_ofReal hr hr' zero_le_one zero_le_one
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top, mul_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (b := ∫⁻ a, liminf (fun t ↦ F t a) (𝓝[>] 0) ∂μ)
    (lintegral_mono fun a ↦ ?_) ((lintegral_liminf_le hm).trans ?_)
  · exact (tendsto_slopePow_ofReal hr hr' (hu₀ a) (hv₀ a)).liminf_eq.symm.le
  exact (liminf_le_liminf (show (fun t ↦ ∫⁻ a, F t a ∂μ) ≤ᶠ[𝓝[>] 0]
    fun t ↦ ENNReal.ofReal (slopePow r 1 1 t) from
      mem_of_superset self_mem_nhdsWithin fun t ht ↦ h t ht)).trans_eq hb.liminf_eq

/-- The Lp bound on the q-sum of `g` and `t ^ (1 / q) • f` bounds the integral of the
power difference quotient at `|g| ^ q` in direction `|f| ^ q` by its value at `u = v = 1`. -/
private lemma lintegral_slopePow_le (hpq : p < q) (hq : q ≠ ∞)
    {g f z : Lp ℝ p μ} (hg : ‖g‖ = 1) {t : ℝ} (ht : 0 < t)
    (hz : ‖z‖ ^ p.toReal ≤ (1 + t) ^ (p.toReal / q.toReal))
    (he : ∀ᵐ a ∂μ, ‖z a‖ ^ p.toReal =
      (‖g a‖ ^ q.toReal + t * ‖f a‖ ^ q.toReal) ^ (p.toReal / q.toReal)) :
    ∫⁻ a, ENNReal.ofReal (slopePow (p.toReal / q.toReal)
      (‖g a‖ ^ q.toReal) (‖f a‖ ^ q.toReal) t) ∂μ ≤
        ENNReal.ofReal (slopePow (p.toReal / q.toReal) 1 1 t) := by
  have hp := (hpq.trans_le le_top).ne
  have hp₀ := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  have hi (x : Lp ℝ p μ) := (Lp.memLp x).integrable_norm_rpow hp₀ hp
  have hi' (x : Lp ℝ p μ) : ∫ a, ‖x a‖ ^ p.toReal ∂μ = ‖x‖ ^ p.toReal := by
    lift p to NNReal using hp
    exact (norm_rpow_eq_integral_norm_rpow (ENNReal.coe_ne_zero.mp hp₀) x).symm
  let d (a : α) := (‖z a‖ ^ p.toReal - ‖g a‖ ^ p.toReal) / t
  have hd : (fun a ↦ slopePow (p.toReal / q.toReal)
      (‖g a‖ ^ q.toReal) (‖f a‖ ^ q.toReal) t) =ᵐ[μ] d := by
    filter_upwards [he] with a ha
    rw [slopePow, ← ha, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq₀.ne']
  have hpos : 0 ≤ᵐ[μ] d := by
    filter_upwards [hd] with a ha
    rw [← ha]
    exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
      (le_add_of_nonneg_right (by positivity)) (by positivity))) ht.le
  erw [lintegral_congr_ae (hd.fun_comp ENNReal.ofReal),
    ← ofReal_integral_eq_lintegral_ofReal (((hi z).sub (hi g)).div_const t) hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  change ∫ a, (‖z a‖ ^ p.toReal - ‖g a‖ ^ p.toReal) / t ∂μ ≤ _
  rw [integral_div, integral_sub (hi z) (hi g), hi', hi', hg, Real.one_rpow, slopePow,
    Real.one_rpow, mul_one]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hz _) ht.le

/-- For `‖S‖ = 1`, a single unit vector `g` in Lp gives the weighted estimate
`∫ |S x| ^ q / |g| ^ (q - p) ≤ 1` for every `x` in the unit ball. -/
private lemma exists_weighted_bound (hpq : p < q) (hq : q ≠ ∞)
    (hX : IsPConvexWith q 1 X) (hS : IsVecLatHom S) (hn : ‖S‖ = 1) :
    ∃ g : Lp ℝ p μ, ‖g‖ = 1 ∧ ∀ x : X, ‖x‖ ≤ 1 →
      ∫⁻ a, ENNReal.ofReal (‖S x a‖ ^ q.toReal) /
        ENNReal.ofReal ((‖g a‖ ^ q.toReal) ^ (1 - p.toReal / q.toReal)) ∂μ ≤ 1 := by
  obtain ⟨g, hg, h⟩ := exists_extremal hpq hq hX hS
  replace hg := hg.trans hn
  have hp := (hpq.trans_le le_top).ne
  have hp₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hpq' := (ENNReal.toReal_lt_toReal hp hq).mpr hpq
  have hq₀ := hp₀.trans hpq'
  refine ⟨g, hg, fun x hx ↦ lintegral_div_le
    (div_pos hp₀ hq₀) ((div_lt_one hq₀).mpr hpq') (by fun_prop) (by fun_prop)
      (fun a ↦ by positivity) (fun a ↦ by positivity) fun t ht ↦ ?_⟩
  let c := t ^ q.toReal⁻¹
  have hc : 0 ≤ c := Real.rpow_nonneg ht.le _
  have hcq : c ^ q.toReal = t := Real.rpow_inv_rpow ht.le hq₀.ne'
  refine lintegral_slopePow_le hpq hq hg ht (z := latticePSum q ![g, S (c • x)]) ?_ ?_
  · refine (h _).trans ?_
    rw [hg, Real.one_rpow, one_mul]
    exact Real.rpow_le_rpow (by positivity) (add_le_add_right
      ((Real.rpow_le_rpow (norm_nonneg _) ((norm_smul_of_nonneg hc x).trans_le
        (mul_le_of_le_one_right hc hx)) hq₀.le).trans_eq hcq) _) (by positivity)
  rw [map_smul]
  filter_upwards [pair_rpow hq g (c • S x), Lp.coeFn_smul c (S x)] with a ha hc'
  rw [ha, hc', Pi.smul_apply, norm_smul_of_nonneg hc, Real.mul_rpow hc (norm_nonneg _), hcq]

/-- The weighted integral bound forces `f` to vanish almost everywhere on the zero
set of `w`, so multiplication by `w` recovers `f` from `f / w` almost everywhere. -/
private lemma mul_div_ae {f w : α → ℝ} (hf : Measurable f) (hw : Measurable w)
    {r : ℝ} (hr : 0 < r)
    (h : ∫⁻ a, ENNReal.ofReal (‖f a‖ ^ r) / ENNReal.ofReal (w a ^ r) ∂μ ≤ 1) :
    ∀ᵐ a ∂μ, w a * (f a / w a) = f a := by
  filter_upwards [ae_lt_top (by fun_prop) (h.trans_lt ENNReal.one_lt_top).ne] with a ha
  by_cases hw₀ : w a = 0
  · by_cases hf₀ : f a = 0
    · simp [hf₀]
    have hpos := Real.rpow_pos_of_pos (norm_pos_iff.mpr hf₀) r
    rw [hw₀, Real.zero_rpow hr.ne', ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr hpos).ne'] at ha
    exact (lt_irrefl _ ha).elim
  exact mul_div_cancel₀ _ hw₀

/-- For a nonnegative weight `w`, the bound `∫ |f| ^ q / w ^ q ≤ 1` puts `f / w` in
the Lq unit ball. -/
private lemma eLpNorm_div_le (hq : q ≠ ∞) {f w : α → ℝ} (hf : Measurable f)
    (hw : Measurable w) (hw₀ : ∀ a, 0 ≤ w a)
    (h : ∫⁻ a, ENNReal.ofReal (‖f a‖ ^ q.toReal) / ENNReal.ofReal (w a ^ q.toReal) ∂μ ≤ 1) :
    eLpNorm (fun a ↦ f a / w a) q μ ≤ 1 := by
  have hq₀ := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hr := ENNReal.toReal_pos hq₀ hq
  erw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ hq (hf.div hw).aestronglyMeasurable]
  refine ENNReal.rpow_le_one (le_trans (lintegral_mono fun a ↦ ?_) h) (by positivity)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
    Pi.div_apply, norm_div, Real.norm_of_nonneg (hw₀ a), Real.div_rpow (norm_nonneg _) (hw₀ a)]
  rcases (hw₀ a).eq_or_lt with h₀ | h₀
  · simp [← h₀, Real.zero_rpow hr.ne']
  exact (ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h₀ _)).le

open NormedSpace

/-- The weighted unit ball estimate gives `‖S x / w‖ ≤ ‖x‖` in Lq for every `x`,
and multiplication by `w` recovers `S x` almost everywhere. -/
private lemma div_bounds (hq : q ≠ ∞) {w : α → ℝ} (hw : Measurable w)
    (hw₀ : ∀ a, 0 ≤ w a)
    (h : ∀ x : X, ‖x‖ ≤ 1 → ∫⁻ a, ENNReal.ofReal (‖S x a‖ ^ q.toReal) /
      ENNReal.ofReal (w a ^ q.toReal) ∂μ ≤ 1) (x : X) :
    eLpNorm (fun a ↦ S x a / w a) q μ ≤ ‖x‖ₑ ∧
      ∀ᵐ a ∂μ, w a * (S x a / w a) = S x a := by
  let y := normalize x
  have hy : ‖y‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [y, hx]
    exact (norm_normalize_eq_one_iff.mpr hx).le
  have he : ⇑(S x) =ᵐ[μ] ‖x‖ • ⇑(S y) := by
    simpa only [← map_smul, y, norm_smul_normalize] using Lp.coeFn_smul ‖x‖ (S y)
  have hm := (Lp.stronglyMeasurable (S y)).measurable
  have hd : (fun a ↦ S x a / w a) =ᵐ[μ] ‖x‖ • (fun a ↦ S y a / w a) := by
    filter_upwards [he] with a ha
    simp only [ha, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  constructor
  · rw [eLpNorm_congr_ae hd, eLpNorm_const_smul]
    simpa using mul_le_of_le_one_right (show 0 ≤ ‖‖x‖‖ₑ from bot_le)
      (eLpNorm_div_le hq hm hw hw₀ (h y hy))
  have hr := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  filter_upwards [he, hd, mul_div_ae hm hw hr (h y hy)] with a ha hb hc
  rw [hb, Pi.smul_apply, smul_eq_mul, mul_left_comm, hc, ha, Pi.smul_apply, smul_eq_mul]

/-- The Lq bound for `S x / w` makes pointwise division of the images of `S` by `w`
a contraction into Lq. -/
private lemma exists_div_map {w : α → ℝ}
    (h : ∀ x : X, eLpNorm (fun a ↦ S x a / w a) q μ ≤ ‖x‖ₑ) :
    ∃ R : X →L[ℝ] Lp ℝ q μ, ‖R‖ ≤ 1 ∧ ∀ x, ⇑(R x) =ᵐ[μ] fun a ↦ S x a / w a := by
  have hm (x : X) : MemLp (fun a ↦ S x a / w a) q μ :=
    (h x).trans_lt enorm_lt_top
  let f (x : X) := (hm x).toLp _
  have hf (x : X) : ⇑(f x) =ᵐ[μ] fun a ↦ S x a / w a := (hm x).coeFn_toLp
  have hadd (x y : X) : f (x + y) = f x + f y := by
    refine Lp.ext ?_
    filter_upwards [hf (x + y), hf x, hf y, Lp.coeFn_add (f x) (f y),
      Lp.coeFn_add (S x) (S y)] with a h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₄, Pi.add_apply, h₂, h₃, map_add, h₅, add_div]
  have hsmul (c : ℝ) (x : X) : f (c • x) = c • f x := by
    refine Lp.ext ?_
    filter_upwards [hf (c • x), hf x, Lp.coeFn_smul c (f x), Lp.coeFn_smul c (S x)]
      with a h₁ h₂ h₃ h₄
    simp only [h₁, h₃, Pi.smul_apply, h₂, map_smul, h₄, smul_eq_mul, mul_div_assoc]
  let A : X →ₗ[ℝ] Lp ℝ q μ := ⟨⟨f, hadd⟩, hsmul⟩
  have hb (x : X) : ‖A x‖ ≤ 1 * ‖x‖ := by
    change ‖(hm x).toLp _‖ ≤ _
    rw [Lp.norm_toLp, one_mul]
    simpa using ENNReal.toReal_mono enorm_ne_top (h x)
  exact ⟨A.mkContinuous 1 hb, A.mkContinuous_norm_le zero_le_one hb, hf⟩

/-- For `p < q < ∞`, the exponent `r = p / (1 - p / q)` satisfies the Hölder relation
`1 / r + 1 / q = 1 / p`. -/
private lemma weight_exponent (hpq : p < q) (hq : q ≠ ∞) :
    ENNReal.HolderTriple (p / ENNReal.ofReal (1 - p.toReal / q.toReal)) q p := by
  have hp := (hpq.trans_le le_top).ne
  have hp₀ := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq₀ := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hp' := ENNReal.toReal_pos hp₀ hp
  have hq' := ENNReal.toReal_pos hq₀ hq
  have hd := sub_pos.mpr ((div_lt_one hq').mpr
    ((ENNReal.toReal_lt_toReal hp hq).mpr hpq))
  refine ⟨?_⟩
  rw [ENNReal.inv_div (Or.inr hp) (Or.inr hp₀)]
  have h₁ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hp₀
    (x := ENNReal.ofReal (1 - p.toReal / q.toReal))
  have h₂ := ENNReal.inv_ne_top.mpr hq₀
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
    (ENNReal.inv_ne_top.mpr hp₀), ENNReal.toReal_add h₁ h₂, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hd.le, ENNReal.toReal_inv, ENNReal.toReal_inv]
  field_simp
  ring

/-- If `g` has Lp norm one, multiplication by `|g| ^ (1 - p / q)` is a contraction
from Lq to Lp. -/
private lemma exists_mul_map (hpq : p < q) (hq : q ≠ ∞) {g : Lp ℝ p μ} (hg : ‖g‖ = 1) :
    ∃ B : Lp ℝ q μ →L[ℝ] Lp ℝ p μ, ‖B‖ ≤ 1 ∧
      ∀ f, ⇑(B f) =ᵐ[μ] fun a ↦ ‖g a‖ ^ (1 - p.toReal / q.toReal) * f a := by
  let d := 1 - p.toReal / q.toReal
  let r := p / ENNReal.ofReal d
  let : ENNReal.HolderTriple r q p := weight_exponent hpq hq
  have hq' := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  have hd : 0 < d := sub_pos.mpr ((div_lt_one hq').mpr
    ((ENNReal.toReal_lt_toReal (hpq.trans_le le_top).ne hq).mpr hpq))
  have he : eLpNorm (fun a ↦ ‖g a‖ ^ d) r μ = 1 := by
    rw [eLpNorm_norm_rpow g (Lp.aestronglyMeasurable g) hd,
      show r * ENNReal.ofReal d = p from
        ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,
      ← Lp.enorm_def, ← ofReal_norm, hg, ENNReal.ofReal_one, ENNReal.one_rpow]
  have hm : MemLp (fun a ↦ ‖g a‖ ^ d) r μ := he.trans_lt ENNReal.one_lt_top
  let w := hm.toLp _
  have hw : ‖w‖ = 1 := (Lp.norm_toLp _ hm).trans (by rw [he, ENNReal.toReal_one])
  let A : Lp ℝ q μ →ₗ[ℝ] Lp ℝ p μ :=
    { toFun := fun f ↦ w • f
      map_add' := Lp.add_smul w
      map_smul' := fun c f ↦ (Lp.smul_comm c w f).symm }
  have hb (f : Lp ℝ q μ) : ‖A f‖ ≤ 1 * ‖f‖ :=
    (Lp.norm_smul_le w f).trans_eq (congrArg (· * ‖f‖) hw)
  refine ⟨A.mkContinuous 1 hb, A.mkContinuous_norm_le zero_le_one hb, fun f ↦ ?_⟩
  refine (Lp.coeFn_lpSMul w f).trans ?_
  filter_upwards [hm.coeFn_toLp] with a ha
  exact congrArg (· * f a) ha

/-- For `p < q < ∞`, a norm-one lattice homomorphism from a lattice of q-convexity
constant at most one into Lp factors through Lq by a contraction followed by a
contractive nonnegative multiplier. -/
private lemma exists_multiplier_unit (hpq : p < q) (hq : q ≠ ∞)
    (hX : IsPConvexWith q 1 X) (hS : IsVecLatHom S) (hn : ‖S‖ = 1) :
    ∃ (R : X →L[ℝ] Lp ℝ q μ) (B : Lp ℝ q μ →L[ℝ] Lp ℝ p μ) (w : α → ℝ),
      ‖R‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ B.comp R = S ∧ Measurable w ∧ (∀ᵐ a ∂μ, 0 ≤ w a) ∧
        ∀ f, ⇑(B f) =ᵐ[μ] fun a ↦ w a * f a := by
  obtain ⟨g, hg, h⟩ := exists_weighted_bound hpq hq hX hS hn
  let w (a : α) := ‖g a‖ ^ (1 - p.toReal / q.toReal)
  have hw (a : α) : 0 ≤ w a := Real.rpow_nonneg (norm_nonneg _) _
  have he (a : α) : (‖g a‖ ^ q.toReal) ^ (1 - p.toReal / q.toReal) = w a ^ q.toReal := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_comm, Real.rpow_mul (norm_nonneg _)]
  simp_rw [he] at h
  have hm : Measurable w := by unfold w; fun_prop
  have hb := div_bounds hq hm hw h
  obtain ⟨R, hR, hR'⟩ := exists_div_map (S := S) (w := w) (fun x ↦ (hb x).1)
  obtain ⟨B, hB, hB'⟩ := exists_mul_map hpq hq hg
  refine ⟨R, B, w, hR, hB, ?_, hm, Eventually.of_forall hw, hB'⟩
  refine ContinuousLinearMap.ext fun x ↦ Lp.ext ((hB' (R x)).trans ?_)
  filter_upwards [hR' x, (hb x).2] with a ha ha'
  exact (congrArg (w a * ·) ha).trans ha'

/-- For `p < q < ∞`, a lattice homomorphism `S` from a lattice of q-convexity
constant at most one into Lp factors through Lq by a contraction followed by a
nonnegative multiplier of norm at most `‖S‖`. -/
private lemma exists_multiplier (hpq : p < q) (hq : q ≠ ∞)
    (hX : IsPConvexWith q 1 X) (hS : IsVecLatHom S) :
    ∃ (R : X →L[ℝ] Lp ℝ q μ) (B : Lp ℝ q μ →L[ℝ] Lp ℝ p μ) (w : α → ℝ),
      ‖R‖ ≤ 1 ∧ ‖B‖ ≤ ‖S‖ ∧ B.comp R = S ∧ Measurable w ∧ (∀ᵐ a ∂μ, 0 ≤ w a) ∧
        ∀ f, ⇑(B f) =ᵐ[μ] fun a ↦ w a * f a := by
  by_cases hs : S = 0
  · subst S
    refine ⟨0, 0, 0, by simp, by simp, by simp, measurable_const,
      Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
    exact fun f ↦ (Lp.coeFn_zero ℝ p μ).trans
      (Eventually.of_forall fun a ↦ (zero_mul (f a)).symm)
  let A := ‖S‖⁻¹ • S
  have hA : IsVecLatHom A := by
    refine IsVecLatHom.of_abs A.isLinear fun x ↦ ?_
    have h : S |x| = |S x| := (VecLatHom.ofIsVecLatHom S hS).map_abs x
    simp only [A, smul_apply, h, abs_smul',
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have hn : ‖A‖ = 1 := norm_normalize_eq_one_iff.mpr hs
  obtain ⟨R, B, w, hR, hB, he, hw', hw, hm⟩ := exists_multiplier_unit hpq hq hX hA hn
  refine ⟨R, ‖S‖ • B, fun a ↦ ‖S‖ * w a, hR, ?_, ?_,
    measurable_const.mul hw', hw.mono fun a ha ↦ mul_nonneg (norm_nonneg _) ha, fun f ↦ ?_⟩
  · rw [norm_smul_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) hB
  · rw [ContinuousLinearMap.smul_comp, he]
    exact norm_smul_normalize S
  filter_upwards [Lp.coeFn_smul ‖S‖ (B f), hm f] with a ha hb
  simp only [smul_apply, ha, Pi.smul_apply, hb, smul_eq_mul, mul_assoc]

/-- For `p < q < ∞`, an operator into real Lp is q-convex with constant `C` iff it
factors through Lq on the same measure space by a contraction followed by multiplication
by a nonnegative measurable function, with multiplier norm at most `C`. -/
theorem convexWith_iff_exists_multiplier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] Lp ℝ p μ} {C : ℝ} (hpq : p < q) (hq : q ≠ ∞) :
    ConvexWith q C T ↔
      ∃ (R : E →L[ℝ] Lp ℝ q μ) (B : Lp ℝ q μ →L[ℝ] Lp ℝ p μ) (w : α → ℝ),
        ‖R‖ ≤ 1 ∧ ‖B‖ ≤ C ∧ B.comp R = T ∧ Measurable w ∧ (∀ᵐ a ∂μ, 0 ≤ w a) ∧
          ∀ f, ⇑(B f) =ᵐ[μ] fun a ↦ w a * f a := by
  constructor
  · intro hT
    obtain ⟨W, _, _, _, _, hW, A, S, hS, hA, hn, rfl⟩ := hT.exists_factorization
    obtain ⟨R, B, w, hR, hB, he, hw', hw, hm⟩ := exists_multiplier hpq hq hW hS
    exact ⟨R.comp A, B, w, (R.opNorm_comp_le A).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hA).trans hR), hB.trans hn,
      congrArg (fun L ↦ L.comp A) he, hw', hw, hm⟩
  rintro ⟨R, B, w, hR, hB, rfl, _, hw, hm⟩
  refine convexWith_iff_exists_factorization.mpr
    ⟨Lp ℝ q μ, _, _, _, _, Lp.convexWith_id hq, R, B, ?_, hR, hB, rfl⟩
  refine IsVecLatHom.of_abs B.isLinear fun f ↦ Lp.ext ?_
  filter_upwards [hm |f|, hm f, Lp.coeFn_abs f, Lp.coeFn_abs (B f), hw]
    with a h₁ h₂ h₃ h₄ ha
  simp only [h₁, h₄, h₂, h₃, abs_mul, abs_of_nonneg ha]

end MeasureTheory.Lp
