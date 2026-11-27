/-
  Chemistry: a weak acid in water (e.g. acetic acid), as an acid test of the language.

      HA ⇌ H⁺ + A⁻     Ka·[HA] = [H⁺]·[A⁻]
      H₂O ⇌ H⁺ + OH⁻   Kw = [H⁺]·[OH⁻]
      acid balance     c₀ = [HA] + [A⁻]
      charge balance   [H⁺] + [Na⁺] = [A⁻] + [OH⁻]

  Two lab setups. In `solution` the amounts are fixed (acid c₀, and Na⁺ from any
  NaOH added) and the pH is what comes out. In `titrated` the pH is held at a
  chosen value and the charge balance reports how much NaOH that took: the same
  four laws, a different causal order.

  `titrated` is linear in its block, and `#causal_eval` gives exact numbers.
  `solution` is one cyclic, nonlinear block whose answer is irrational, and the
  automatic criteria do not apply. Lean proves instead, by a monotonicity
  argument, that it has exactly one outcome, and encloses [H⁺] in a rational
  interval: for 0.1 M acetic acid, 1.3326·10⁻³ M < [H⁺] < 1.3327·10⁻³ M, so
  pH = 2.875.
-/
import CausalPhys.Lang.Syntax

open CausalPhys CausalPhys.Lang

namespace CausalPhys

/-- **A bracket encloses the zero of a strictly increasing function.** If `f` is
    strictly increasing on `D`, negative at `a` and positive at `b`, every zero of
    `f` in `D` lies strictly between `a` and `b`. -/
theorem bracket_of_strictMonoOn {f : ℝ → ℝ} {D : Set ℝ} (hf : StrictMonoOn f D)
    {a b x : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D)
    (hfa : f a < 0) (hfb : 0 < f b) (h0 : f x = 0) : a < x ∧ x < b := by
  constructor
  · by_contra h
    have := hf.monotoneOn hx ha (not_lt.1 h)
    linarith
  · by_contra h
    have := hf.monotoneOn hb hx (not_lt.1 h)
    linarith

end CausalPhys

namespace CausalPhys.Examples

causal_model Acid where
  variables Ka Kw c0 Na H OH A HA
  units Ka : M, Kw : M^2, c0 : M, Na : M, H : M, OH : M, A : M, HA : M
  domain 0 < H ∧ 0 < OH ∧ 0 < A ∧ 0 < HA
  law acid : Ka * HA = H * A
  law water : Kw = H * OH
  law balance : c0 = HA + A
  law charge : H + Na = A + OH
  witness Ka := 1, Kw := 1, c0 := 2, Na := 1, H := 1, OH := 1, A := 1, HA := 1
  setup solution fixes Ka Kw c0 Na     -- amounts fixed, pH comes out
  setup titrated fixes Ka Kw c0 H      -- pH held fixed, NaOH needed comes out

/--
info: acid determines A, reading [Ka, HA, H]
water determines OH, reading [Kw, H]
balance determines HA, reading [c0, A]
charge determines H, reading [Na, A, OH]
cyclic block: [acid, water, balance, charge]
-/
#guard_msgs in
#causal_order Acid.solution

/--
info: acid determines A, reading [Ka, HA, H]
water determines OH, reading [Kw, H]
balance determines HA, reading [c0, A]
charge determines Na, reading [H, A, OH]
cyclic block: [acid, balance]
-/
#guard_msgs in
#causal_order Acid.titrated

/--
info: cyclic: neither criterion applies (the block is not linear, and no reading of its laws gives multi-affine residuals with a P-matrix secant on the domain); uniqueness needs a domain-specific argument (monotonicity, Gale–Nikaido, Minty–Browder), plugged in with Setup.unique_of_laws
-/
#guard_msgs in
#causal_check Acid.solution

-- 0.1 M acetic acid (Ka = 1.8·10⁻⁵ M) titrated to pH 5 at 25 °C: exact, and
-- Henderson–Hasselbalch (pKa + lg([A⁻]/[HA]) = 4.74 + 0.26 = 5.00).
/--
info: Ka = 9/500000  (fixed)
Kw = 1/100000000000000  (fixed)
c0 = 1/10  (fixed)
Na = 449930007/7000000000  (computed)
H = 1/100000  (fixed)
OH = 1/1000000000  (computed)
A = 9/140  (computed)
HA = 1/28  (computed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Acid.titrated with Ka := 9/500000, Kw := 1/10^14, c0 := 1/10, H := 1/10^5

namespace Acid

/-! ## The solution: one equation in [H⁺] -/

/-- The proton condition: the charge balance with [OH⁻] and [A⁻] written in
    terms of [H⁺]. A state satisfies the laws exactly when this is zero. -/
noncomputable def proton (Ka Kw c0 Na : ℝ) (H : ℝ) : ℝ :=
  H + Na - c0 * Ka / (Ka + H) - Kw / H

/-- The proton condition is strictly increasing in [H⁺]: more H⁺ means less A⁻
    and OH⁻ to balance it. -/
theorem proton_strictMonoOn {Ka Kw c0 Na : ℝ} (hKa : 0 < Ka) (hKw : 0 < Kw) (hc : 0 < c0) :
    StrictMonoOn (proton Ka Kw c0 Na) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have h1 : c0 * Ka / (Ka + y) < c0 * Ka / (Ka + x) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < c0 * Ka := by positivity
    nlinarith
  have h2 : Kw / y < Kw / x := by
    rw [div_lt_div_iff₀ hy hx]
    nlinarith
  simp only [proton]
  linarith

theorem proton_continuousOn {Ka Kw c0 Na a b : ℝ} (hKa : 0 < Ka) (ha : 0 < a) :
    ContinuousOn (proton Ka Kw c0 Na) (Set.Icc a b) := by
  have hpos : ∀ x ∈ Set.Icc a b, 0 < x := fun x hx => lt_of_lt_of_le ha hx.1
  show ContinuousOn (fun H => H + Na - c0 * Ka / (Ka + H) - Kw / H) _
  refine ContinuousOn.sub (ContinuousOn.sub (by fun_prop) ?_) ?_
  · refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro x hx
    have := hpos x hx
    positivity
  · refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro x hx
    exact ne_of_gt (hpos x hx)

/-- Every state in the domain that satisfies the laws has proton condition zero,
    and [A⁻], [OH⁻] are determined by [H⁺]. -/
theorem laws_reduce {s : V → ℝ} (hD : model.dom s) (h : model.Sat s) (hKa : 0 < s .Ka) :
    s .A = s .c0 * s .Ka / (s .Ka + s .H) ∧ s .OH = s .Kw / s .H ∧
      proton (s .Ka) (s .Kw) (s .c0) (s .Na) (s .H) = 0 := by
  have h_acid : s .Ka * s .HA = s .H * s .A := h .acid
  have h_water : s .Kw = s .H * s .OH := h .water
  have h_bal : s .c0 = s .HA + s .A := h .balance
  have h_ch : s .H + s .Na = s .A + s .OH := h .charge
  have hH : 0 < s .H := hD.1
  have hA : s .A = s .c0 * s .Ka / (s .Ka + s .H) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-s .Ka) * h_bal - h_acid
  have hOH : s .OH = s .Kw / s .H := by
    rw [eq_div_iff (ne_of_gt hH)]
    linear_combination -h_water
  refine ⟨hA, hOH, ?_⟩
  simp only [proton]
  rw [← hA, ← hOH]
  linarith

/-! ## Exactly one outcome -/

/-- The solution setup has at most one outcome in the domain, for positive Ka, Kw
    and c₀ (any amount of NaOH). -/
theorem solution_unique {u s t : V → ℝ} (hKa : 0 < u .Ka) (hKw : 0 < u .Kw) (hc : 0 < u .c0)
    (hDs : model.dom s) (hDt : model.dom t)
    (hs : solution.scm.Solves u s) (ht : solution.scm.Solves u t) : s = t := by
  have exs := ((solution.solves_iff u s hDs).1 hs).2
  have ext := ((solution.solves_iff u t hDt).1 ht).2
  have eKa : s .Ka = t .Ka := (exs .Ka (by simp [solution])).trans (ext .Ka (by simp [solution])).symm
  have eKw : s .Kw = t .Kw := (exs .Kw (by simp [solution])).trans (ext .Kw (by simp [solution])).symm
  have ec : s .c0 = t .c0 := (exs .c0 (by simp [solution])).trans (ext .c0 (by simp [solution])).symm
  have eNa : s .Na = t .Na := (exs .Na (by simp [solution])).trans (ext .Na (by simp [solution])).symm
  have hKa' : 0 < s .Ka := (exs .Ka (by simp [solution])) ▸ hKa
  have hKw' : 0 < s .Kw := (exs .Kw (by simp [solution])) ▸ hKw
  have hc' : 0 < s .c0 := (exs .c0 (by simp [solution])) ▸ hc
  obtain ⟨hAs, hOHs, hps⟩ := laws_reduce hDs (solution.sat_of_solves hs hDs) hKa'
  obtain ⟨hAt, hOHt, hpt⟩ := laws_reduce hDt (solution.sat_of_solves ht hDt) (eKa ▸ hKa')
  rw [← eKa, ← eKw, ← ec, ← eNa] at hpt
  have eH : s .H = t .H :=
    (proton_strictMonoOn hKa' hKw' hc').injOn hDs.1 hDt.1 (hps.trans hpt.symm)
  have eA : s .A = t .A := by rw [hAs, hAt, eKa, ec, eH]
  have eOH : s .OH = t .OH := by rw [hOHs, hOHt, eKw, eH]
  have h_bs : s .c0 = s .HA + s .A := (solution.sat_of_solves hs hDs) .balance
  have h_bt : t .c0 = t .HA + t .A := (solution.sat_of_solves ht hDt) .balance
  have eHA : s .HA = t .HA := by linarith
  funext v
  cases v <;> assumption

/-- The state with [H⁺] = x, the rest read off the laws. -/
noncomputable def stateAt (u : V → ℝ) (x : ℝ) : V → ℝ
  | .Ka => u .Ka
  | .Kw => u .Kw
  | .c0 => u .c0
  | .Na => u .Na
  | .H => x
  | .OH => u .Kw / x
  | .A => u .c0 * u .Ka / (u .Ka + x)
  | .HA => u .c0 - u .c0 * u .Ka / (u .Ka + x)

/-- **Enclosure.** If the proton condition changes sign on [a, b], the solution
    setup has exactly one outcome in the domain, and its [H⁺] lies strictly
    between a and b. -/
theorem solution_enclosed (u : V → ℝ) (hKa : 0 < u .Ka) (hKw : 0 < u .Kw) (hc : 0 < u .c0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hfa : proton (u .Ka) (u .Kw) (u .c0) (u .Na) a < 0)
    (hfb : 0 < proton (u .Ka) (u .Kw) (u .c0) (u .Na) b) :
    ∃! s, solution.scm.Solves u s ∧ model.dom s ∧ a < s .H ∧ s .H < b := by
  have hmono := proton_strictMonoOn (Na := u .Na) hKa hKw hc
  obtain ⟨x, hx, hx0⟩ :=
    intermediate_value_Ioo hab (proton_continuousOn (Kw := u .Kw) (c0 := u .c0) (Na := u .Na) (b := b) hKa ha)
      ⟨hfa, hfb⟩
  have hx0' : 0 < x := lt_trans ha hx.1
  have hden : 0 < u .Ka + x := by positivity
  have hAx : 0 < u .c0 * u .Ka / (u .Ka + x) := by positivity
  have hHAx : 0 < u .c0 - u .c0 * u .Ka / (u .Ka + x) := by
    rw [sub_pos, div_lt_iff₀ hden]
    nlinarith
  have hD : model.dom (stateAt u x) := by
    simp only [model, CausalPhys.Lang.Model.ofSolvers, stateAt]
    exact ⟨hx0', by positivity, hAx, hHAx⟩
  have hsat : model.Sat (stateAt u x) := by
    unfold CausalPhys.Lang.Model.Sat
    intro e
    cases e <;> simp only [model, CausalPhys.Lang.Model.ofSolvers, stateAt]
    · field_simp
      ring
    · field_simp
    · ring
    · simp only [proton] at hx0
      linarith
  have hs : solution.scm.Solves u (stateAt u x) := by
    refine (solution.solves_iff u _ hD).2 ⟨hsat, ?_⟩
    intro v hv
    cases v <;> simp_all [solution, stateAt]
  refine ⟨stateAt u x, ⟨hs, hD, hx.1, hx.2⟩, ?_⟩
  rintro t ⟨ht, hDt, -, -⟩
  exact solution_unique hKa hKw hc hDt hD ht hs

/-! ## 0.1 M acetic acid: pH = 2.875 -/

/-- 0.1 M acetic acid, no NaOH: exactly one outcome, with
    1.3326·10⁻³ M < [H⁺] < 1.3327·10⁻³ M, so 2.87527 < pH < 2.87531. -/
theorem acetic_pH (u : V → ℝ) (hKa : u .Ka = 9 / 500000) (hKw : u .Kw = 1 / 10 ^ 14)
    (hc : u .c0 = 1 / 10) (hNa : u .Na = 0) :
    ∃! s, solution.scm.Solves u s ∧ model.dom s ∧
      13326 / 10 ^ 7 < s .H ∧ s .H < 13327 / 10 ^ 7 := by
  refine solution_enclosed u (by rw [hKa]; norm_num) (by rw [hKw]; norm_num)
    (by rw [hc]; norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rw [hKa, hKw, hc, hNa]; norm_num [proton]
  · rw [hKa, hKw, hc, hNa]; norm_num [proton]

end Acid

end CausalPhys.Examples
