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

/--
info: source determines I, reading [E, U, r]
ohm determines U, reading [R, I]
power determines P, reading [U, I]
cyclic block: [source, ohm]
-/
#guard_msgs in
#causal_order Battery.load
/--
info: cyclic, linear in each block: exactly one outcome of the causal model provided that
  ¬1 + (u Battery.V.r)⁻¹ * u Battery.V.R = 0
(finish `block_linear` with a proof of this)
-/
#guard_msgs in
#causal_check Battery.load

-- A 4.5 V battery with r = 0.5 Ω and a 4 Ω lamp.
/--
info: E = 9/2  (fixed)
r = 1/2  (fixed)
R = 4  (fixed)
I = 1  (computed)
U = 4  (computed)
P = 4  (computed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Battery.load with E := 9/2, r := 1/2, R := 4

namespace Battery

/-- Every battery and load have exactly one current: `linear_block` reduces it to
    1 + R/r ≠ 0. -/
theorem load_existsUnique (u : V → ℝ) (hr : 0 < u .r) (hR : 0 < u .R) :
    ∃! s, load.scm.Solves u s := by
  linear_block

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

/--
info: first determines r, reading [E, U1, I1]
second determines E, reading [U2, r, I2]
cyclic block: [first, second]
-/
#guard_msgs in
#causal_order EmfMeasurement.measure
/--
info: cyclic, linear in each block: exactly one outcome of the causal model provided that
  ¬1 - (u EmfMeasurement.V.I1)⁻¹ * u EmfMeasurement.V.I2 = 0
(finish `block_linear` with a proof of this)
-/
#guard_msgs in
#causal_check EmfMeasurement.measure

/-- Two readings at different currents always determine ε and r. -/
theorem EmfMeasurement.measure_existsUnique (u : EmfMeasurement.V → ℝ) (h1 : 0 < u .I1)
    (h12 : u .I1 ≠ u .I2) : ∃! s, EmfMeasurement.measure.scm.Solves u s := by
  linear_block
  rw [sub_ne_zero, ne_comm, inv_mul_eq_one₀ (ne_of_gt h1)]
  exact h12

-- 4.0 V at 1 A and 3.5 V at 2 A.
/--
info: E = 9/2  (computed)
r = 1/2  (computed)
U1 = 4  (fixed)
I1 = 1  (fixed)
U2 = 7/2  (fixed)
I2 = 2  (fixed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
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

/--
info: junction determines I3, reading [I1, I2]
loop1 determines I1, reading [E1, R3, I3, R1]
loop2 determines I2, reading [E2, R3, I3, R2]
cyclic block: [junction, loop1, loop2]
-/
#guard_msgs in
#causal_order Network.batteries
/--
info: cyclic, linear in each block: exactly one outcome of the causal model provided that
  ¬1 + (u Network.V.R1)⁻¹ * u Network.V.R3 + (u Network.V.R2)⁻¹ * u Network.V.R3 = 0
(finish `block_linear` with a proof of this)
-/
#guard_msgs in
#causal_check Network.batteries

/-- Every network of this shape with positive resistances has exactly one set of
    currents, whatever the two EMFs. -/
theorem Network.batteries_existsUnique (u : Network.V → ℝ) (h1 : 0 < u .R1) (h2 : 0 < u .R2)
    (h3 : 0 < u .R3) : ∃! s, Network.batteries.scm.Solves u s := by
  linear_block

-- 12 V and 6 V, 2 Ω, 3 Ω and 6 Ω in the middle branch.
/--
info: E1 = 12  (fixed)
E2 = 6  (fixed)
R1 = 2  (fixed)
R2 = 3  (fixed)
R3 = 6  (fixed)
I1 = 2  (computed)
I2 = -2/3  (computed)
I3 = 4/3  (computed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Network.batteries with E1 := 12, E2 := 6, R1 := 2, R2 := 3, R3 := 6

end CausalPhys.Examples
