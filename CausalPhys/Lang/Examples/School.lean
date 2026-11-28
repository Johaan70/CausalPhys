/-
  Lower secondary school (10th grade): the laws behind docs/kausal-10.html.

  Each law is written once; each setup says what the experiment holds fixed.
  Lean computes which quantity the law determines (the effect), and the numbers
  for one set of values, so the page's answers are checked here:

    * force and motion: F = m·a, and v = a·t from rest;
    * work, power and the law of energy: W = m·g·h, P·t = W, and
      Ep₀ = Ep + Ek + Q on a slope (Q: heat from friction);
    * electricity: U = R·I, and P = U·I for the lamp.

  The numbers on the page are computed in the browser with the same formulas.
-/
import CausalPhys.Lang.Syntax

open CausalPhys CausalPhys.Lang

namespace CausalPhys.Examples

/-! ## Force and motion -/

causal_model Newton where
  variables F m a
  units F : N, m : kg, a : m/s^2
  domain 0 < m
  law newton : F = m * a
  witness F := 1, m := 1, a := 1
  setup sameForce fixes F m      -- the same pull, different loads: a follows
  setup sameAcc fixes m a        -- the same start, different loads: F is needed

/--
info: newton determines a, reading [F, m]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Newton.sameForce
/--
info: newton determines F, reading [m, a]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Newton.sameAcc

-- 10 N on a 2 kg cart gives 5 m/s².
/--
info: F = 10  (fixed)
m = 2  (fixed)
a = 5  (computed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Newton.sameForce with F := 10, m := 2

causal_model Speed where
  variables v a t
  units v : m/s, a : m/s^2, t : s
  domain 0 < t
  law speed : v = a * t
  witness v := 1, a := 1, t := 1
  setup accelerate fixes a t      -- speeding up for a while: v follows
  setup reach fixes v t           -- reach a speed in a given time: a is needed

/--
info: speed determines a, reading [v, t]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Speed.reach

/-! ## Work, power and energy -/

causal_model Lift where
  variables m g h W P t
  units m : kg, g : m/s^2, h : m, W : J, P : W, t : s
  domain 0 < t ∧ 0 < P
  law work : W = m * g * h
  law power : P * t = W
  witness m := 1, g := 1, h := 1, W := 1, P := 1, t := 1
  setup sameTime fixes m g h t   -- the same stairs in the same time: W, then P
  setup motor fixes m g h P      -- a motor with fixed power: W, then t

/--
info: work determines W, reading [m, g, h]
power determines P, reading [W, t]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Lift.sameTime
/--
info: work determines W, reading [m, g, h]
power determines t, reading [W, P]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Lift.motor

-- A 50 kg pupil climbs 3 m in 6 s (g = 9.8): W = 1470 J, P = 245 W.
/--
info: m = 50  (fixed)
g = 49/5  (fixed)
h = 3  (fixed)
W = 1470  (computed)
P = 245  (computed)
t = 6  (fixed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Lift.sameTime with m := 50, g := 49/5, h := 3, t := 6

causal_model Slope where
  variables m g h0 h Ep0 Ep Ek Q
  units m : kg, g : m/s^2, h0 : m, h : m, Ep0 : J, Ep : J, Ek : J, Q : J
  law start : Ep0 = m * g * h0
  law height : Ep = m * g * h
  law energy : Ep0 = Ep + Ek + Q
  witness m := 1, g := 1, h0 := 1, Ep0 := 1, Ek := 1
  setup sled fixes m g h0 h Q     -- a sled on the hill: the kinetic energy follows

/--
info: start determines Ep0, reading [m, g, h0]
height determines Ep, reading [m, g, h]
energy determines Ek, reading [Ep0, Ep, Q]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Slope.sled

-- 30 kg from 5 m down to 1 m with 200 J lost to friction: Ek = 976 J.
/--
info: m = 30  (fixed)
g = 49/5  (fixed)
h0 = 5  (fixed)
h = 1  (fixed)
Ep0 = 1470  (computed)
Ep = 294  (computed)
Ek = 976  (computed)
Q = 200  (fixed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Slope.sled with m := 30, g := 49/5, h0 := 5, h := 1, Q := 200

/-! ## Electricity -/

causal_model Lamp where
  variables U R I P
  units U : V, R : ohm, I : A, P : W
  domain 0 < R
  law ohm : U = R * I
  law power : P = U * I
  witness U := 1, R := 1, I := 1, P := 1
  setup battery fixes U R         -- a battery holds the voltage: I, then P
  setup supply fixes I R          -- a supply holds the current: U, then P

/--
info: ohm determines I, reading [U, R]
power determines P, reading [U, I]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Lamp.battery
/--
info: ohm determines U, reading [R, I]
power determines P, reading [U, I]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Lamp.supply

-- A 4.5 V battery over 9 Ω: 1/2 A and 9/4 W.
/--
info: U = 9/2  (fixed)
R = 9  (fixed)
I = 1/2  (computed)
P = 9/4  (computed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Lamp.battery with U := 9/2, R := 9

/-! ## Acids and bases -/

-- Diluting an acid: the amount of acid n stays, the volume V grows, and the
-- concentration c follows. Pouring more from the same bottle: c stays, n follows.
causal_model Dilution where
  variables n c vol
  units n : mol, c : M, vol : L
  domain 0 < vol
  law amount : n = c * vol
  witness n := 1, c := 1, vol := 1
  setup water fixes n vol          -- same acid, more water: c follows
  setup pour fixes c vol           -- same bottle, more poured: n follows

/--
info: amount determines c, reading [n, vol]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Dilution.water
/--
info: amount determines n, reading [c, vol]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Dilution.pour

-- 0.01 mol acid in 0.1 L, then in 1 L: 1/10 and 1/100 mol/L (pH 1 and pH 2).
/--
info: n = 1/100  (fixed)
c = 1/10  (computed)
vol = 1/10  (fixed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Dilution.water with n := 1/100, vol := 1/10
/--
info: n = 1/100  (fixed)
c = 1/100  (computed)
vol = 1  (fixed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Dilution.water with n := 1/100, vol := 1

namespace Dilution

/-- **Ten times the water, a tenth of the concentration.** For a strong acid this
    is one step up on the pH scale. -/
theorem tenfold {s t : V → ℝ} (hs : model.dom s)
    (hSs : model.Sat s) (hSt : model.Sat t) (hn : t .n = s .n) (hV : t .vol = 10 * s .vol) :
    t .c = s .c / 10 := by
  have h1 : s .n = s .c * s .vol := hSs .amount
  have h2 : t .n = t .c * t .vol := hSt .amount
  have hv : 0 < s .vol := hs
  rw [hn, hV, h1] at h2
  have : s .vol * (10 * t .c - s .c) = 0 := by linear_combination -h2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (ne_of_gt hv)
  · linarith

end Dilution

-- Neutralisation: HCl + NaOH → NaCl + H₂O, one acid particle for one base
-- particle. `excess` is the acid left over (negative: base left over).
causal_model Neutralization where
  variables ca Va cb Vb na nb excess
  units ca : M, Va : L, cb : M, Vb : L, na : mol, nb : mol, excess : mol
  domain 0 < cb
  law acid : na = ca * Va
  law base : nb = cb * Vb
  law reaction : excess = na - nb
  witness ca := 1, Va := 1, cb := 1, Vb := 1, na := 1, nb := 1, excess := 0
  setup drip fixes ca Va cb Vb        -- drip base in: how much acid is left?
  setup endpoint fixes ca Va cb excess  -- how much base makes it neutral?

/--
info: acid determines na, reading [ca, Va]
base determines nb, reading [cb, Vb]
reaction determines excess, reading [na, nb]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Neutralization.drip
/--
info: acid determines na, reading [ca, Va]
base determines Vb, reading [nb, cb]
reaction determines nb, reading [excess, na]
acyclic: every intervention has exactly one outcome of the causal model
-/
#guard_msgs in
#causal_order Neutralization.endpoint

-- 50 mL of 0.1 mol/L HCl and 20 mL of 0.2 mol/L NaOH: 1 mmol acid left.
/--
info: ca = 1/10  (fixed)
Va = 1/20  (fixed)
cb = 1/5  (fixed)
Vb = 1/50  (fixed)
na = 1/200  (computed)
nb = 1/250  (computed)
excess = 1/1000  (computed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Neutralization.drip with ca := 1/10, Va := 1/20, cb := 1/5, Vb := 1/50
-- The same acid is neutral after 25 mL of the base.
/--
info: ca = 1/10  (fixed)
Va = 1/20  (fixed)
cb = 1/5  (fixed)
Vb = 1/40  (computed)
na = 1/200  (computed)
nb = 1/200  (computed)
excess = 0  (fixed)
proved: in the domain, satisfies every law, and is the only outcome of the setup with these fixed values
-/
#guard_msgs in
#causal_eval Neutralization.endpoint with ca := 1/10, Va := 1/20, cb := 1/5, excess := 0

namespace Neutralization

/-- **The base needed.** Neutral exactly when the base volume is c_a·V_a / c_b:
    twice as strong an acid needs twice as much base. -/
theorem neutral_iff {s : V → ℝ} (hD : model.dom s) (h : model.Sat s) :
    s .excess = 0 ↔ s .Vb = s .ca * s .Va / s .cb := by
  have h1 : s .na = s .ca * s .Va := h .acid
  have h2 : s .nb = s .cb * s .Vb := h .base
  have h3 : s .excess = s .na - s .nb := h .reaction
  have hc : 0 < s .cb := hD
  rw [eq_div_iff (ne_of_gt hc), h3, h1, h2]
  constructor <;> intro e <;> linarith

end Neutralization

end CausalPhys.Examples
