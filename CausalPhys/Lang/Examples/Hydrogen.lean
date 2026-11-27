/-
  Chemistry: hydrogen gas by electrolysis of water (Hofmann's apparatus).

      cathode   2 H₂O + 2 e⁻ → H₂ + 2 OH⁻     two electrons per H₂
      anode     2 H₂O → O₂ + 4 H⁺ + 4 e⁻     four electrons per O₂
      overall   2 H₂O → 2 H₂ + O₂

  The charge Q = I·t through the cell gives n(H₂) = Q/(2F) (Faraday), the overall
  reaction gives n(H₂) = 2·n(O₂), and the ideal gas law gives the volumes.

  Two lab setups. In `run` the current and the time are chosen and the volumes
  come out. In `collect` the volume of hydrogen wanted is chosen and the time it
  takes comes out: the same laws, the causal order reversed along the chain.
-/
import CausalPhys.Lang.Syntax
import CausalPhys.Physics

open CausalPhys CausalPhys.Lang

namespace CausalPhys

/-- The Faraday constant, in C/mol (exact since the 2019 SI). -/
noncomputable def Faraday : ℝ := 96485.33212

theorem Faraday_pos : 0 < Faraday := by unfold Faraday; norm_num

end CausalPhys

namespace CausalPhys.Examples

causal_model Hydrogen where
  variables I t Q nH2 nO2 VH2 VO2 T p
  units I : A, t : s, Q : C, nH2 : mol, nO2 : mol, VH2 : m^3, VO2 : m^3, T : K, p : Pa,
    R : J/(mol*K), Faraday : C/mol
  domain 0 < I ∧ 0 < T ∧ 0 < p
  facts R_pos, Faraday_pos
  law charge : Q = I * t
  law faraday : Q = 2 * Faraday * nH2
  law reaction : nH2 = 2 * nO2
  law gasH : p * VH2 = nH2 * R * T
  law gasO : p * VO2 = nO2 * R * T
  witness I := 1, t := 1, Q := 1, nH2 := 1 / (2 * Faraday), nO2 := 1 / (4 * Faraday),
    VH2 := R / (2 * Faraday), VO2 := R / (4 * Faraday), T := 1, p := 1
  setup run fixes I t T p          -- choose current and time
  setup collect fixes VH2 I T p    -- choose how much hydrogen

/--
info: charge determines Q, reading [I, t]
faraday determines nH2, reading [Q]
reaction determines nO2, reading [nH2]
gasH determines VH2, reading [nH2, T, p]
gasO determines VO2, reading [nO2, T, p]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Hydrogen.run

/--
info: charge determines t, reading [Q, I]
faraday determines Q, reading [nH2]
reaction determines nO2, reading [nH2]
gasH determines nH2, reading [p, VH2, T]
gasO determines VO2, reading [nO2, T, p]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Hydrogen.collect

-- 2 A for 10 minutes at 25 °C and 1 atm: 6.22 mmol H₂, about 152 mL (and 76 mL O₂).
/--
info: I = 2  (fixed)
t = 600  (fixed)
Q = 1200  (computed)
nH2 = 15000000/2412133303  (computed)
nO2 = 7500000/2412133303  (computed)
VH2 = 88489637863/581927159348750  (computed)
VO2 = 88489637863/1163854318697500  (computed)
T = 298  (fixed)
p = 101325  (fixed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Hydrogen.run with I := 2, t := 600, T := 298, p := 101325 using R, Faraday

-- How long does 100 mL of hydrogen take at 2 A? About 395 s, 6 min 35 s.
/--
info: I = 2  (fixed)
t = 34915629560925/88489637863  (computed)
Q = 69831259121850/88489637863  (computed)
nH2 = 361875000/88489637863  (computed)
nO2 = 180937500/88489637863  (computed)
VH2 = 1/10000  (fixed)
VO2 = 1/20000  (computed)
T = 298  (fixed)
p = 101325  (fixed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Hydrogen.collect with VH2 := 1/10000, I := 2, T := 298, p := 101325 using R, Faraday

namespace Hydrogen

/-- **Twice as much hydrogen as oxygen, by volume.** In every state that satisfies
    the laws, at any current, time, temperature and pressure. -/
theorem volume_ratio {s : V → ℝ} (hD : model.dom s) (h : model.Sat s) :
    s .VH2 = 2 * s .VO2 := by
  have hr : s .nH2 = 2 * s .nO2 := h .reaction
  have hH : s .p * s .VH2 = s .nH2 * R * s .T := h .gasH
  have hO : s .p * s .VO2 = s .nO2 * R * s .T := h .gasO
  have hp : 0 < s .p := hD.2.2
  have : s .p * s .VH2 = s .p * (2 * s .VO2) := by
    rw [hH, hr]
    linear_combination 2 * hO.symm
  exact mul_left_cancel₀ (ne_of_gt hp) this

/-- **Faraday's law for the hydrogen.** The amount of hydrogen is the charge
    divided by 2F: twice the current or twice the time gives twice the gas. -/
theorem hydrogen_amount {s : V → ℝ} (h : model.Sat s) :
    s .nH2 = s .I * s .t / (2 * Faraday) := by
  have hq : s .Q = s .I * s .t := h .charge
  have hf : s .Q = 2 * Faraday * s .nH2 := h .faraday
  have := Faraday_pos
  rw [eq_div_iff (by positivity)]
  linarith

end Hydrogen

end CausalPhys.Examples
