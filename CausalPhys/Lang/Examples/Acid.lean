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
-/
import CausalPhys.Lang.Syntax

open CausalPhys CausalPhys.Lang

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

#causal_order Acid.solution
#causal_order Acid.titrated
#causal_check Acid.solution
#causal_check Acid.titrated

-- 0.1 M acetic acid (Ka = 1.8·10⁻⁵ M) titrated to pH 5 at 25 °C.
#causal_eval Acid.titrated with Ka := 9/500000, Kw := 1/10^14, c0 := 1/10, H := 1/10^5

end CausalPhys.Examples
