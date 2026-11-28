# CausalPhys

A Lean 4 library for **causal ordering of equation systems** in physics, chemistry and economics, building on Herbert Simon's idea that an equation system becomes causal once each equation is assigned to the variable it determines.

Given an equation system and a choice of exogenous variables, the library

- computes which equation determines which variable (a perfect matching) and the strongly connected blocks, and proves that the blocks do not depend on the matching chosen (Dulmage–Mendelsohn);
- turns the result into a structural causal model where `do(x := c)` replaces one mechanism;
- proves conditions under which cyclic blocks have exactly one solution;
- derives conditional independences through a decidable d-separation check, connected to [PearlDoCalculus](https://github.com/Johaan70/PearlDoCalculus).

Worked examples include the ideal gas law under different lab setups, chemical equilibrium and Le Chatelier, metal–ligand complexation, electrical circuits, supply–demand markets with taxes and the Lucas critique, the cobweb model, and counterfactuals.

## The language

A model is written the way it is written on a blackboard (`CausalPhys/Lang/Examples/Gas.lean`):

```lean
causal_model Gas where
  variables p vol n T
  units p : Pa, vol : m^3, n : mol, T : K, R : J/(mol*K)
  domain 0 < p ∧ 0 < vol ∧ 0 < n ∧ 0 < T
  facts R_pos
  law gas : p * vol = n * R * T
  witness p := 1, vol := 1, n := 1, T := 1 / R
  setup locked fixes vol n T      -- locked piston, heat bath, closed vessel
  setup weighted fixes p n T      -- weighted piston, heat bath, closed vessel

#causal_solvable Gas.model
-- gas can be solved for [p, vol, n, T]

#causal_order Gas.locked
-- gas determines p, reading [n, T, vol]
-- acyclic: every intervention has exactly one outcome
```

What the user writes is only domain content: variables, laws, the domain where they make sense, facts about constants (such as `R_pos : 0 < R`), and which variables a lab holds fixed. Everything else is field-independent machinery:

- `causal_model` (`Lang/Syntax.lean`) finds the formulas itself. When a law is affine in a variable (as pV = nRT is in each of p, V, n and T), it writes the formula for that variable and proves with `law_solve` that it solves the law on the domain; a formula that needs more than the domain gives (dividing by something that may be zero) is left out, and `#causal_solvable` shows what is left. Laws that are not affine in a variable can be given a formula by hand with `solve x := … ` (and a proof after `by` when the algebra needs more). What each formula reads is collected from the formula itself.
- `Lang/Core.lean` computes the Simon order of each setup (`struct_decide`, checked by the kernel, also for models with symbolic parameters) and proves general theorems for every model: solutions of the causal model are the solutions of the laws (`solves_iff`), setups cannot be told apart by data (`obs_equiv`), do(x := c) is equation surgery (`do_iff`), and an acyclic setup gives exactly one outcome for every intervention (`do_existsUnique`). For a cyclic block, uniqueness is the domain-specific part and is plugged in through `unique_of_laws`.
- `Lang/Tactic.lean` has `read_solution h`, which turns a solution, before or after an intervention, into one equation per variable, and `#causal_order`.
- Cyclic blocks are handled by a toolbox. `Lang/Linear.lean` proves once for every model that affine formulas with det(I − C) ≠ 0 give exactly one outcome (`linear_existsUnique`). The tactic `linear_block` applies it: it enumerates the computed matching, checks that every formula is affine, computes the determinant, and tries to show it is nonzero; if it cannot, the determinant condition is left as the domain-specific goal. Nonlinear blocks have two automatic criteria (`Lang/Secant.lean`, `Lang/Exist.lean`). *At most one* outcome in the domain: the secant P-matrix criterion, on the formulas (`secant_unique`) or on the laws themselves (`law_secant_unique`: each law gives a residual ±(lhs − rhs), paired with a variable so that the diagonal is positive; this does not depend on which formula the matching chose). *At least one*: `block_exists` computes the other variables from a small set of core variables, puts the core in a box whose tops are the totals, and applies the Poincaré–Miranda theorem (proved from Brouwer, `PoincareMiranda.lean`), with the inequalities proved from the hypotheses in context. `#causal_check S` reports which case a setup is in: acyclic; cyclic and linear (with the condition still to show) or singular; nonlinear with at most one outcome, or exactly one whenever every fixed value is positive; or neither (then a domain argument goes in through `unique_of_laws`). The closed flask of the complexation example and the weak acid under titration (with less base than acid) are decided this way.
- Numbers: `#causal_eval Gas.locked with vol := 1/40, n := 1, T := 300 using R` computes the outcome exactly, as rational numbers, for acyclic setups and setups whose cyclic blocks are linear (`Lang/Eval.lean`). The numbers are found block by block in causal order (a cyclic block by solving its linear system over ℚ), and then proved: the state lies in the domain, satisfies every law, solves the causal model with these fixed values, and is the only outcome. Nonlinear blocks, values that are not rational (an exponential) and values for variables the lab does not hold fixed are reported.

For the closed market, `linear_block` leaves 1 + e/b ≠ 0, which is the economics; for the ligand buffer it leaves 1 + K₁L + K₁K₂L² ≠ 0, the familiar denominator of complexation chemistry; for the current divider it finishes on its own.

`docs/test-suite.md` lists twelve textbook models (five physics, four chemistry, three economics) with the answers expected from the subject. In `CausalPhys/Lang/Tests` the expected answers are theorems and the computed causal orders are pinned with `#guard_msgs`, so the build fails if the language starts computing something else; negative tests pin the errors for wrong models.

Mistakes are caught with plain messages: a formula that does not solve its law, an unknown variable, a setup that fixes too many variables, or a false claim about the causal order.

The examples are special cases, each a model plus two setups that give opposite answers to the same question:

| Example | Field | Setups | Same intervention, different answers |
|---|---|---|---|
| `Gas` | physics | locked vs weighted piston | heating raises p, or raises V |
| `Circuit` | physics | voltage vs current source | a larger resistor runs cooler, or hotter |
| `Complexation` | chemistry | closed flask vs ligand buffer | one cyclic block of four laws, or the ligand balance determines the ligand delivered; Le Chatelier as do(m₀) |
| `Market` | economics | closed vs small open economy | a tax raises the price by e/(b+e)·Δ, or leaves it and raises imports by e·Δ |
| `Divider` | physics | current vs voltage source | a linear cyclic block (solved by `linear_block`), or acyclic; the current divider rule |

## Functional analysis along the way

Proving that cyclic blocks have solutions led to a sequence of results, several of which are not in Mathlib as far as we know. The infinite-dimensional ones are not needed by the language and live in a separate library, `CausalPhysAnalysis`, so that a Mathlib update can move the language forward even when they need repair (CI builds and checks both):

| Result | Module |
|---|---|
| Banach and Zarantonello (strongly monotone Lipschitz operators) | `Existence`, `BrowderMinty` |
| Gale–Nikaido (P-matrix Jacobians give injectivity) | `GaleNikaido` |
| Brouwer's fixed point theorem via Sperner's lemma | `Brouwer` |
| Minty–Browder in finite dimensions, Hilbert spaces and reflexive Banach spaces | `MintyBrowder`, `CausalPhysAnalysis.MintyBrowderHilbert`, `CausalPhysAnalysis.MintyBrowderBanach` |
| Minty–Browder with hemicontinuity only (via KKM) | `CausalPhysAnalysis.MintyBrowderHemi` |
| (ℓᵖ)* ≅ ℓ^q and reflexivity of ℓᵖ and of finite-dimensional spaces | `CausalPhysAnalysis.LpReflexive` |
| Goldstine and Milman–Pettis | `CausalPhysAnalysis.Reflexivity` |
| Clarkson's inequality and reflexivity of Lᵖ(μ), 1 < p < ∞, arbitrary measures | `CausalPhysAnalysis.LpMeasure` |
| Causal models with infinitely many variables on ℓ² | `CausalPhysAnalysis.InfiniteSCM` |

## The Platonic Representation Theorem

`Platonic/` is a separate library, unrelated to the language, with the finite, exact form of the theorem of Balestriero and LeCun (2026): modalities trained separately with the same objective, through injective observations of a finite world, learn the same embedding of the world up to an orthogonal matrix, for any number of modalities, provided the optimum is unique up to rotation (`platonic`, `platonic_family`). Injectivity is needed (`blind`). In the spectral case, two orthonormal frames in the same `k`-dimensional subspace differ by an orthogonal matrix (`frames_rotate`), so the optimum is unique up to rotation (`platonic_spectral`). Assumed, not proved: that the optimal frames of the spectral objective are those spanning the top-`k` eigenspace when there is an eigengap (Ky Fan). Not covered: the paper's bound for different positive pairs, its experiments, and its claims about next-token prediction.

Agreement up to rotation is not causal agreement: a rotation can turn uncorrelated coordinates (no edge, in a linear-Gaussian model) into correlated ones (`rotation_breaks_independence`, a centred four-state world), while renaming and rescaling the coordinates keep which pairs are uncorrelated (`relabel_keeps_zeros`). To read a causal graph, in the sense of `PearlDoCalculus`, off a learned representation, it must be determined up to renaming and rescaling, which the theorem does not give.

The converse holds too (`MonomialMatrix.lean`, a self-contained file over any field that imports nothing from the rest of the repository; applied in `Platonic.Monomial`): an invertible change of coordinates that never creates a correlation where there was none is monomial, a renaming and rescaling (`preserves_iff_monomial`), and these form a group. So the rotations that keep causal structure are exactly the permutations with signs (`rotation_preserves_iff`). The group and the converse are proved over any field; the connection to second moments is over ℝ, where it has that meaning.

The same point in the language: `Lang/Examples/Variables.lean` writes the sled on a hill once with Ep and Ek and once with S = Ep + Ek and D = Ep − Ek. `#causal_eval` gives the same state in both, but the causal order differs: with the mixed variables the friction loss Q becomes an ancestor of D through the height law. Causal ordering belongs to the equations in the variables you measure.

## Status

- 39 modules in `CausalPhys/` (about 11,000 lines) and 7 in `CausalPhysAnalysis/` (about 2,000 lines).
- No `sorry`. `#print axioms` on the main theorems shows only `propext`, `Classical.choice` and `Quot.sound`.
- **How it was made:** the code was developed together with Claude (Anthropic), an AI assistant, under the direction of the repository owner. It compiles, but it has not yet been reviewed by anyone else. Feedback is very welcome.

## Checks

Every push runs `.github/workflows/ci.yml`: a full build and then `scripts/ci.sh`, which fails on

1. any build error;
2. any `sorry`;
3. any warning in `CausalPhys/` (the vendored `PearlDoCalculus/` copy is exempt);
4. any declaration of the project that depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (`scripts/AxiomCheck.lean`, which also catches `sorry` and `native_decide`);
5. any change in the errors the language gives for wrong models (`CausalPhys/Lang/Tests/Rejects.lean`, which is not part of the library because Lean keeps the failed declarations).

Run the same checks locally with `lake build 2>&1 | tee build.log && scripts/ci.sh build.log`.

## Building

Requires Lean `v4.36.0-rc1` and Mathlib at commit `807d383`, both pinned in `lean-toolchain` and `lakefile.toml`.

```
lake exe cache get   # if the Mathlib cache is available for this commit
lake build
```

The build prints warnings that Mathlib modules are "designed for use with the module system"; these are harmless for this toolchain.

## Contents

- `CausalPhys/` — the library (see `CausalPhys.lean` for the module list)
- `CausalPhysAnalysis/` — functional analysis beyond what the language needs (Minty–Browder in Hilbert and Banach spaces, reflexivity of ℓᵖ and Lᵖ, infinite causal models)
- `Platonic/` — the Platonic Representation Theorem in its finite, exact form, and what it does not give (not used by the language)
- `MonomialMatrix.lean` — the group of monomial matrices over a field, and the matrices that keep diagonal matrices diagonal; standalone
- `docs/roadmap.md` — the development plan
- `docs/kausal-10.html` — a simpler teaching page (Norwegian) for 10th grade: force and motion, work, energy and power, the law of energy, electricity and magnetism, a molecule builder for hydrocarbons, alcohols and carboxylic acids, and acids and bases (dilution, pH, neutralisation and the titration curve). What each experiment determines, and sample numbers, are checked in `Lang/Examples/School.lean`.
- `PearlDoCalculus/` — a copy of PearlDoCalculus ported to this toolchain; the changes are in `docs/pearldocalculus-lean-4.36-port.patch`
- `docs/kausal-lab.html` — an interactive teaching page (Norwegian) on causal ordering for secondary school. Its builder section lets students pick a model, choose what the lab holds fixed and intervene; every answer (causal order, blocks, `#causal_check` verdict, units, interventions, and the numbers for the named setups from `#causal_eval`) was computed by Lean for every possible setup by `scripts/build_lab.py` (with `scripts/Export.lean`), and CI fails if the page differs from what Lean computes. Its "Finn feilen" section shows wrong models with the errors pinned in `Tests/Rejects.lean`.

## Known limitations

- The surface language uses `variables`, `units`, `domain`, `facts`, `law`, `solve`, `witness`, `setup` and `fixes` as keywords in files that import it, and values are real numbers.
- The duality (Lᵖ)* ≅ L^q is proved for sequence spaces ℓᵖ but not for general measures (only the isometric embedding Lᵖ → (L^q)* that reflexivity needs).
- Uniqueness for infinite models holds among square-summable solutions only.
- Mechanisms have finitely many parents, so aggregates over infinitely many variables are not expressible.
- Some examples (such as the nonlinear lattice) are equilibrium equations in Simon's sense rather than acyclic causal assignments.
