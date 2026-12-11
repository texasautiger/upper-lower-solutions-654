import TimeScales.Inequalities.UpperLower
import TimeScales.SelfAdjoint.BVP

/-!
# Green fixed points and ambient solutions for BP (6.14)

Bohner and Peterson, *Dynamic Equations on Time Scales*, Theorem 6.50, pp. 279–280.
Write d = σ²(b) and J = [a,d] ∩ T. The book assumes joint continuity of f on
([a,b] ∩ T) × ℝ. For existence it requires M > max(|A|, |B|) and Q > 0
bounding |f(t,u)| on ([a,b] ∩ T) × [-2M,2M], with D ≤ M/Q. Here D is the
maximum over J of the delta integral of |G(t,s)| from a to σ(b).

The theorem operator_iff_ambient proves the equivalence used in that existence
argument on a nondegenerate solution interval. Only continuity is needed at this
stage. The lemma forcing_rd extends the frozen forcing to T. The lemma
green_eq_kernel identifies its twice-integrated Dirichlet solution with the
integral for the kernel of BP 4.76. Equality of traces holds on J and the
derivatives in IsBVPSolution are on the ambient T^κ.
Existence of a fixed point requires a further argument.

Checked with Lean 4.36.0 and timescales-lean/TimeScales at
28a1f47482f58a00d91088b7914eacc8bb51e6c1.
-/

open Set
namespace TimeScale.Inequalities.Green650
variable {T : TimeScale} {a b A B : ℝ} {g x : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

noncomputable def primitive (T : TimeScale) (a : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  T.deltaIntegral g a t

noncomputable def slope (T : TimeScale) (a d A B : ℝ) (g : ℝ → ℝ) :=
  (B - A - primitive T a (primitive T a g) d) / (d - a)

noncomputable def green (T : TimeScale) (a d A B : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  A + slope T a d A B g * (t - a) + primitive T a (primitive T a g) t

noncomputable def velocity (T : TimeScale) (a d A B : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  slope T a d A B g + primitive T a g t

abbrev interval (T : TimeScale) (a b : ℝ) := (T : Set ℝ) ∩ Icc a b

theorem frozen (ha : a ∈ T) (had : a < T.σ (T.σ b)) (hg : T.IsRdContinuous g) :
    IsBVPSolution T (fun t _ ↦ g t) a b A B
      (green T a (T.σ (T.σ b)) A B g) (velocity T a (T.σ (T.σ b)) A B g) g := by
  let d := T.σ (T.σ b)
  let c := slope T a d A B g
  have hp : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (primitive T a g) (g t) t :=
    fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hg ha ht.1
  have hpr : T.IsRdContinuous (primitive T a g) :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hp)
  constructor
  · constructor
    · intro t ht
      have hl := ((T.hasDeltaDerivAt_id t).sub (T.hasDeltaDerivAt_const a t)).const_mul c
      have H := ((T.hasDeltaDerivAt_const A t).add hl).add
        (T.hasDeltaDerivAt_deltaIntegral hpr ha ht.1)
      change T.HasDeltaDerivAt (fun s ↦ A + c * (s-a) + T.deltaIntegral (primitive T a g) a s) (c + primitive T a g t) t
      simpa using H
    · intro t ht
      change T.HasDeltaDerivAt (fun s ↦ c + primitive T a g s) (g t) t
      simpa using (T.hasDeltaDerivAt_const c t).add (hp t ht)
    · exact hg
  · intro _ _; rfl
  · simp [green, primitive]
  · simp only [green, slope, div_mul_cancel₀ _ (sub_ne_zero.mpr had.ne')]
    ring

private theorem shift_mem (hb : b ∈ T) {t : ℝ} (ht : t ∈ interval T a b) :
    T.σ t ∈ interval T a (T.σ (T.σ b)) :=
  ⟨T.sigma_mem ht.1, ht.2.1.trans (T.le_sigma t),
    (T.sigma_mono hb ht.2.2).trans (T.le_sigma _)⟩

/-- A trace is fixed iff it has an ambient solution representative. Any ambient
rd-continuous extension of the frozen local forcing gives the same criterion. -/
theorem fixed_iff_solution (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (had : a < T.σ (T.σ b)) (hg : T.IsRdContinuous g)
    (hmatch : ∀ t ∈ interval T a b, g t = f t (x (T.σ t))) :
    EqOn x (green T a (T.σ (T.σ b)) A B g) (interval T a (T.σ (T.σ b))) ↔
      ∃ y v w, IsBVPSolution T f a b A B y v w ∧
        EqOn x y (interval T a (T.σ (T.σ b))) := by
  have H := frozen (A := A) (B := B) ha had hg
  constructor
  · intro hx
    refine ⟨_, _, g, ⟨H.toIsC2rd, ?_, H.left, H.right⟩, hx⟩
    intro t ht
    rw [hmatch t ht, hx (shift_mem hb ht)]
  · rintro ⟨y, v, w, hy, hxy⟩
    have hlin : IsBVPSolution T (fun t _ ↦ g t) a b A B y v w := by
      refine ⟨hy.toIsC2rd, ?_, hy.left, hy.right⟩
      intro t ht
      rw [hy.eq t ht, hmatch t ht, hxy (shift_mem hb ht)]
    intro t ht
    exact (hxy ht).trans (bvp_unique ha hb hab (fun _ _ _ _ _ ↦ le_rfl) hlin H t ht.1 ht.2.1 ht.2.2)


private def clip (a b t : ℝ) := max a (min b t)

private theorem clip_mem (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {t : ℝ} (ht : t ∈ T) :
    clip a b t ∈ interval T a b := by
  refine ⟨?_, le_max_left _ _, max_le hab (min_le_left _ _)⟩
  unfold clip
  rcases le_total b t with h | h
  · simpa [min_eq_left h, max_eq_right hab] using hb
  · rw [min_eq_right h]
    rcases le_total a t with h' | h'
    · simpa [max_eq_right h'] using ht
    · simpa [max_eq_left h'] using ha

private theorem clip_eq {t : ℝ} (ht : t ∈ Icc a b) : clip a b t = t := by
  simp [clip, min_eq_right ht.2, max_eq_right ht.1]

/-- Extend the two time arguments separately. The left limit at a left-dense
point uses sigma(s) → t from the left, even when sigma(t) > t. -/
noncomputable def forcing (T : TimeScale) (a b : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (s : ℝ) :=
  f (clip a b s) (x (clip a (T.σ (T.σ b)) (T.σ s)))

theorem forcing_rd (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (interval T a b ×ˢ univ))
    (hx : ContinuousOn x (interval T a (T.σ (T.σ b)))) :
    T.IsRdContinuous (forcing T a b f x) := by
  let d := T.σ (T.σ b)
  have hd : d ∈ T := T.sigma_mem (T.sigma_mem hb)
  have had : a ≤ d := hab.trans ((T.le_sigma b).trans (T.le_sigma _))
  have hclip (v : ℝ) : Continuous (clip a v) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hy : ContinuousOn (fun s ↦ x (clip a d s)) (T : Set ℝ) :=
    hx.comp (hclip d).continuousOn (fun _ ht ↦ clip_mem ha hd had ht)
  have limit {l : Filter ℝ} {t : ℝ} (ht : t ∈ T)
      (h₁ : Filter.Tendsto id l (nhdsWithin t (T : Set ℝ)))
      (h₂ : Filter.Tendsto T.σ l (nhdsWithin t (T : Set ℝ))) :
      Filter.Tendsto (forcing T a b f x) l (nhds (f (clip a b t) (x (clip a d t)))) := by
    have htime := ((hclip b).continuousAt.tendsto.comp
      (h₁.mono_right nhdsWithin_le_nhds))
    have hval := (hy t ht).tendsto.comp h₂
    have pairlim : Filter.Tendsto (fun s ↦ (clip a b s, x (clip a d (T.σ s)))) l
        (nhdsWithin (clip a b t, x (clip a d t)) (interval T a b ×ˢ univ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨htime.prodMk_nhds hval, ?_⟩
      have hev := h₁.eventually self_mem_nhdsWithin
      filter_upwards [hev] with s hs
      exact ⟨clip_mem ha hb hab hs, trivial⟩
    exact (hf (clip a b t, x (clip a d t)) ⟨clip_mem ha hb hab ht, trivial⟩).tendsto.comp pairlim
  constructor
  · intro t ht he
    have h := limit ht Filter.tendsto_id (T.tendsto_sigma_nhdsWithin_of_sigma_eq ht he)
    simpa [ContinuousWithinAt, forcing, he, d] using h
  · intro t ht
    have hm := nhdsWithin_mono t (inter_subset_left : (T : Set ℝ) ∩ Iio t ⊆ (T : Set ℝ))
    exact ⟨_, limit ht.mem (Filter.tendsto_id.mono_right hm)
      ((T.tendsto_sigma_nhdsWithin_Iio ht).mono_right hm)⟩

theorem forcing_match (hb : b ∈ T) {t : ℝ} (ht : t ∈ interval T a b) :
    forcing T a b f x t = f t (x (T.σ t)) := by
  rw [forcing, clip_eq ht.2, clip_eq (shift_mem hb ht).2]





/-- Dirichlet kernel of BP Corollary 4.76, with the sign for the second delta derivative equal to g. -/
noncomputable def kernel (T : TimeScale) (a d t s : ℝ) : ℝ :=
  if t ≤ s then -((t-a)*(d-T.σ s))/(d-a)
  else -((T.σ s-a)*(d-t))/(d-a)

private theorem moment (ha : a ∈ T) {t : ℝ} (ht : t ∈ T) (hg : T.IsRdContinuous g) :
    primitive T a (primitive T a g) t = t * primitive T a g t -
      primitive T a (fun s ↦ T.σ s * g s) t := by
  have H := T.deltaIntegral_mul_deriv_sigma (f := id) (g := primitive T a g)
    (f' := fun _ ↦ (1 : ℝ)) (g' := g) (IsRdContinuous.of_continuous continuous_const) hg
    (fun t _ ↦ T.hasDeltaDerivAt_id t) (fun _ ht ↦ T.hasDeltaDerivAt_deltaIntegral hg ha ht.1) ha ht
  simp [primitive] at H
  change T.deltaIntegral (fun s ↦ T.deltaIntegral g a s) a t = t * T.deltaIntegral g a t - T.deltaIntegral (fun s ↦ T.σ s * g s) a t
  linarith

private theorem truncated_moment (ha : a ∈ T) (hb : b ∈ T) (hg : T.IsRdContinuous g)
    {t : ℝ} (ht : t ∈ interval T a (T.σ (T.σ b))) :
    primitive T a (primitive T a g) t =
      t * primitive T a g (min t (T.σ b)) -
        primitive T a (fun s ↦ T.σ s * g s) (min t (T.σ b)) := by
  by_cases h : t ≤ T.σ b
  · simpa [min_eq_left h] using moment ha ht.1 hg
  have hc := T.sigma_mem hb
  have he : t = T.σ (T.σ b) := ht.2.2.eq_of_not_lt (fun hlt ↦
    T.not_mem_of_lt_of_lt_sigma (lt_of_not_ge h) hlt ht.1)
  rw [min_eq_right (le_of_not_ge h), he]
  have hp : T.IsRdContinuous (primitive T a g) := IsRdContinuous.of_continuousOn
    (T.continuousOn_of_hasDeltaDerivAt (f' := g)
      (fun _ ht ↦ T.hasDeltaDerivAt_deltaIntegral hg ha ht.1))
  have H := (T.hasDeltaDerivAt_deltaIntegral hp ha hc).apply_sigma hc
  change primitive T a (primitive T a g) _ = primitive T a (primitive T a g) (T.σ b) + T.μ (T.σ b) • primitive T a g (T.σ b) at H
  rw [H, smul_eq_mul, moment ha hc hg]
  unfold TimeScale.μ
  ring

theorem green_eq_kernel (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (had : a < T.σ (T.σ b))
    (hg : T.IsRdContinuous g) {t : ℝ} (ht : t ∈ interval T a (T.σ (T.σ b))) :
    green T a (T.σ (T.σ b)) A B g t =
      A + ((B-A)/(T.σ (T.σ b)-a))*(t-a) +
      T.deltaIntegral (fun s ↦ kernel T a (T.σ (T.σ b)) t s * g s) a (T.σ b) := by
  let c := T.σ b
  let d := T.σ c
  have hc : c ∈ T := T.sigma_mem hb
  have hd : d ∈ T := T.sigma_mem hc
  have hcd : c ≤ d := T.le_sigma _
  have hac : a ≤ c := hab.trans (T.le_sigma b)
  have hden : d-a ≠ 0 := sub_ne_zero.mpr had.ne'
  have hm : min t c ∈ T := by
    rcases le_total t c with h | h
    · simpa [min_eq_left h] using ht.1
    · simpa [min_eq_right h] using hc
  have H := SelfAdjoint.deltaIntegral_split (T := T)
    (f := fun s ↦ kernel T a d t s * g s) hg ((T.isRdContinuous_sigma).mul hg)
    (m := min t c) (l := -(t-a)*d/(d-a)) (k := (t-a)/(d-a)) (l' := t) (k' := -1)
    ha hc hm (le_min ht.2.1 hac) (min_le_right _ _) (by
      intro s _ _ hsc
      by_cases hst : s < t <;>
        simp [kernel, lt_min_iff, hsc, hst, show (t ≤ s) ↔ ¬ s < t from not_lt.symm] <;>
        field_simp [hden] <;> ring)
  have Ht := truncated_moment ha hb hg ht
  have Hd := truncated_moment ha hb hg (t := d) ⟨hd, had.le, le_rfl⟩
  change primitive T a (primitive T a g) d = _ at Hd
  rw [show min d (T.σ b) = c from min_eq_right hcd] at Hd
  change green T a d A B g t = A + ((B-A)/(d-a))*(t-a) + _
  rw [green, slope, Ht, Hd, H]
  unfold primitive
  dsimp only [c, d] at *
  field_simp [hden]
  ring

/-- The nonlinear Green integral with the interval values of f and x. -/
noncomputable def operator (T : TimeScale) (a b A B : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  let d := T.σ (T.σ b)
  A + ((B-A)/(d-a))*(t-a) +
    T.deltaIntegral (fun s ↦ kernel T a d t s * f s (x (T.σ s))) a (T.σ b)

theorem operator_iff_ambient (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (had : a < T.σ (T.σ b))
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (interval T a b ×ˢ univ))
    (hx : ContinuousOn x (interval T a (T.σ (T.σ b)))) :
    EqOn x (operator T a b A B f x) (interval T a (T.σ (T.σ b))) ↔
      ∃ y v w, IsBVPSolution T f a b A B y v w ∧
        EqOn x y (interval T a (T.σ (T.σ b))) := by
  let g := forcing T a b f x
  have hg := forcing_rd ha hb hab hf hx
  have hm : ∀ s ∈ interval T a b, g s = f s (x (T.σ s)) := fun _ hs ↦ forcing_match hb hs
  have he : EqOn (green T a (T.σ (T.σ b)) A B g) (operator T a b A B f x)
      (interval T a (T.σ (T.σ b))) := by
    intro t ht
    rw [green_eq_kernel ha hb hab had hg ht]
    unfold operator
    congr 1
    apply T.deltaIntegral_congr_Ico
    · have hac := hab.trans (T.le_sigma b)
      intro s hs
      rw [min_eq_left hac, max_eq_right hac] at hs
      have hsb : s ≤ b := le_of_not_gt (fun h ↦ T.not_mem_of_lt_of_lt_sigma h hs.2.2 hs.1)
      exact congrArg (fun z ↦ kernel T a (T.σ (T.σ b)) t s * z) (hm s ⟨hs.1, hs.2.1, hsb⟩)
  exact (show EqOn x _ _ ↔ EqOn x _ _ from ⟨fun h ↦ h.trans he.symm, fun h ↦ h.trans he⟩).trans
    (fixed_iff_solution ha hb hab had hg hm)

#print axioms operator_iff_ambient



end TimeScale.Inequalities.Green650
