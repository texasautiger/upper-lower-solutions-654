import TimeScales.Inequalities.UpperLower

open Set Filter Topology
namespace TimeScale.Inequalities.Printed654

def mixed : TimeScale where
  carrier := Icc (-1) 0 ∪ Icc 1 2
  isClosed' := isClosed_Icc.union isClosed_Icc
  nonempty' := ⟨0, Or.inl ⟨by norm_num, le_rfl⟩⟩

abbrev I := (mixed : Set ℝ) ∩ Icc (-1) 1

/-- BP p. 281. The neighboring formulas agree at either branch boundary. -/
noncomputable def printed (T : TimeScale) (f : ℝ → ℝ → ℝ) (l u : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  if u (T.σ t) ≤ x then f t (u (T.σ t)) + (x-u (T.σ t))/(1+|x|)
  else if x ≤ l (T.σ t) then f t (l (T.σ t)) + (x-l (T.σ t))/(1+|x|)
  else f t x

noncomputable abbrev F := printed mixed (fun _ _ ↦ 0) id id

theorem barriers :
    IsLowerSolution mixed (fun _ _ ↦ 0) (-1) 1 id (fun _ ↦ 1) (fun _ ↦ 0) ∧
    IsUpperSolution mixed (fun _ _ ↦ 0) (-1) 1 id (fun _ ↦ 1) (fun _ ↦ 0) := by
  have h : IsC2rd mixed id (fun _ ↦ 1) (fun _ ↦ 0) :=
    ⟨fun t _ ↦ mixed.hasDeltaDerivAt_id t, fun t _ ↦ mixed.hasDeltaDerivAt_const 1 t,
     mixed.isRdContinuous_const 0⟩
  exact ⟨⟨h, fun _ _ ↦ le_rfl⟩, ⟨h, fun _ _ ↦ le_rfl⟩⟩

theorem sigma_zero : mixed.σ 0 = 1 := by
  have h1 : (1 : ℝ) ∈ mixed := Or.inr ⟨le_rfl,by norm_num⟩
  apply le_antisymm (mixed.sigma_le_of_lt h1 zero_lt_one)
  rw [mixed.sigma_eq_sInf ⟨1,h1,zero_lt_one⟩]
  apply le_csInf (s := {s : ℝ | s ∈ mixed ∧ 0 < s}) ⟨1,h1,zero_lt_one⟩
  rintro t ⟨ht, hp⟩
  rcases (show t ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2 from ht) with h | h
  · linarith [h.2]
  · exact h.1

theorem sigma_left {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 0) : mixed.σ s = s := by
  apply le_antisymm _ (mixed.le_sigma _)
  by_contra! h
  obtain ⟨r,h1,h2⟩ := exists_between (lt_min hs.2 h)
  have hr : r ∈ mixed := Or.inl ⟨hs.1.le.trans h1.le,(h2.trans_le (min_le_left _ _)).le⟩
  exact mixed.not_mem_of_lt_of_lt_sigma h1 (h2.trans_le (min_le_right _ _)) hr

theorem value_left {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 0) : F s 0 = -s := by
  simp [F,printed,sigma_left hs,hs.2.le]

theorem value_zero : F 0 0 = -1 := by norm_num [F,printed,sigma_zero]

theorem left_limit : Tendsto (fun s ↦ F s 0) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ ↦ -s) (𝓝[<] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s : ℝ ↦ -s) (𝓝[<] 0) (𝓝 (-0)))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num))] with s h0 h1
  exact (value_left ⟨h1,h0⟩).symm

theorem not_continuousOn :
    ¬ ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (I ×ˢ univ) := by
  intro h
  have h0 : (0 : ℝ) ∈ I := ⟨Or.inl ⟨by norm_num, le_rfl⟩,by norm_num,by norm_num⟩
  have H := h (0,0) (show ((0,0) : ℝ × ℝ) ∈ I ×ˢ univ from ⟨h0,trivial⟩)
  have path : Tendsto (fun s : ℝ ↦ (s,(0 : ℝ))) (𝓝[<] 0) (𝓝[I ×ˢ univ] (0,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.prodMk (continuous_const (y := (0:ℝ)))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num))] with s h0 h1
    have hs : s < 0 := h0
    have hl : -1 < s := h1
    exact ⟨⟨Or.inl ⟨hl.le,hs.le⟩,hl.le,by linarith⟩,trivial⟩
  have eq := tendsto_nhds_unique left_limit (H.tendsto.comp path)
  change 0 = F 0 0 at eq
  linarith [value_zero]

#print axioms barriers
#print axioms value_zero
#print axioms value_left
#print axioms left_limit
#print axioms not_continuousOn
end TimeScale.Inequalities.Printed654
