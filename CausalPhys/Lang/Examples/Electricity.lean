/-
  Physics: electricity at school level, in three models.

  * `Battery`: a battery with EMF ε and internal resistance r driving a load R.
    The current and the terminal voltage come out of one small linear block, and
    Lean proves the maximum power theorem: the load gets the most power when
    R = r, and then only half the EMF reaches it.
  * `EmfMeasurement`: how to measure ε and r. Two readings of terminal voltage and
    current make a cyclic block of two laws, solvable exactly when the two
    currents differ: one measurement is never enough.
  * `Network`: two batteries and three resistors (Kirchhoff's laws). Three
    currents, three laws, one cyclic block: the simultaneous equations of the
    textbook. With the numbers below one current comes out negative: the
    weaker battery is being charged.
-/
import CausalPhys.Lang.Syntax

open CausalPhys CausalPhys.Lang

namespace CausalPhys.Examples

/-! ## A battery with internal resistance -/

causal_model Battery where
  variables E r R I U P
  units E : V, r : ohm, R : ohm, I : A, U : V, P : W
  domain 0 < r ∧ 0 < R
  law source : E = U + r * I
  law ohm : U = R * I
  law power : P = U * I
  witness E := 2, r := 1, R := 1, I := 1, U := 1, P := 1
  setup load fixes E r R

#causal_order Battery.load
#causal_check Battery.load

-- A 4.5 V battery with r = 0.5 Ω and a 4 Ω lamp.
#causal_eval Battery.load with E := 9/2, r := 1/2, R := 4

namespace Battery

/-- The terminal voltage is the EMF minus the drop over the internal resistance. -/
theorem terminal_voltage {s : V → ℝ} (h : model.Sat s) : s .U = s .E - s .r * s .I := by
  have : s .E = s .U + s .r * s .I := h .source
  linarith

/-- **Maximum power theorem.** Whatever the load, the power it gets is at most
    ε²/(4r). -/
theorem power_le {s : V → ℝ} (hD : model.dom s) (h : model.Sat s) :
    s .P ≤ s .E ^ 2 / (4 * s .r) := by
  have hE : s .E = s .U + s .r * s .I := h .source
  have hU : s .U = s .R * s .I := h .ohm
  have hP : s .P = s .U * s .I := h .power
  have hr : 0 < s .r := hD.1
  rw [le_div_iff₀ (by positivity), hP, hE, hU]
  nlinarith [sq_nonneg ((s .R - s .r) * s .I)]

/-- … and it gets exactly ε²/(4r) when the load matches the internal resistance
    (for a battery that is not flat). -/
theorem power_eq_iff {s : V → ℝ} (hD : model.dom s) (h : model.Sat s) (hE0 : s .E ≠ 0) :
    s .P = s .E ^ 2 / (4 * s .r) ↔ s .R = s .r := by
  have hE : s .E = s .U + s .r * s .I := h .source
  have hU : s .U = s .R * s .I := h .ohm
  have hP : s .P = s .U * s .I := h .power
  have hr : 0 < s .r := hD.1
  have hI : s .I ≠ 0 := by
    intro h0
    apply hE0
    rw [hE, hU, h0]
    ring
  rw [eq_div_iff (by positivity), hP, hE, hU]
  constructor
  · intro heq
    have : ((s .R - s .r) * s .I) ^ 2 = 0 := by linear_combination -heq
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hI
  · intro hRr
    rw [hRr]
    ring

/-- At maximum power only half the EMF reaches the load: the efficiency is 50 %. -/
theorem half_voltage_at_match {s : V → ℝ} (h : model.Sat s) (hRr : s .R = s .r) :
    s .U = s .E / 2 := by
  have hE : s .E = s .U + s .r * s .I := h .source
  have hU : s .U = s .R * s .I := h .ohm
  rw [hRr] at hU
  linarith

end Battery

/-! ## Measuring the EMF and the internal resistance -/

causal_model EmfMeasurement where
  variables E r U1 I1 U2 I2
  units E : V, r : ohm, U1 : V, I1 : A, U2 : V, I2 : A
  domain 0 < I1 ∧ 0 < I2
  law first : E = U1 + r * I1
  law second : E = U2 + r * I2
  witness E := 2, r := 1, U1 := 1, I1 := 1, U2 := 0, I2 := 2
  setup measure fixes U1 I1 U2 I2

#causal_order EmfMeasurement.measure
#causal_check EmfMeasurement.measure

-- 4.0 V at 1 A and 3.5 V at 2 A.
#causal_eval EmfMeasurement.measure with U1 := 4, I1 := 1, U2 := 7/2, I2 := 2

/-! ## Kirchhoff's laws: two batteries, three resistors -/

causal_model Network where
  variables E1 E2 R1 R2 R3 I1 I2 I3
  units E1 : V, E2 : V, R1 : ohm, R2 : ohm, R3 : ohm, I1 : A, I2 : A, I3 : A
  domain 0 < R1 ∧ 0 < R2 ∧ 0 < R3
  law junction : I3 = I1 + I2
  law loop1 : E1 = R1 * I1 + R3 * I3
  law loop2 : E2 = R2 * I2 + R3 * I3
  witness E1 := 3, E2 := 3, R1 := 1, R2 := 1, R3 := 1, I1 := 1, I2 := 1, I3 := 2
  setup batteries fixes E1 E2 R1 R2 R3

#causal_order Network.batteries
#causal_check Network.batteries

-- 12 V and 6 V, 2 Ω, 3 Ω and 6 Ω in the middle branch.
#causal_eval Network.batteries with E1 := 12, E2 := 6, R1 := 2, R2 := 3, R3 := 6

end CausalPhys.Examples
