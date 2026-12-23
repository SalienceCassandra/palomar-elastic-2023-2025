# Elastic Mathematics: arithmetic of pairs, interval ranges and attainable values

**Cassandra Gustafson · Mathematical source review, 2023–2025**

When two numbers are written together, their meaning affects which operations make sense. An October 2023 draft uses the second number as an elasticity. Other drafts interpret the two numbers as endpoints. The formulas look similar, yet even the validity of regrouping depends on which definition is used.

The [root statement file](Challenge.lean) sets out sixteen precise tests covering three proposals from October 5–6, 2023, and a differential equation. The [proof module](Solution.lean) supplies the proofs. Each theorem with a negative conclusion proves that a specified proposed implication fails. Each occurrence of `sorry` in a Challenge is the intended placeholder for comparison with the corresponding proof.

## The October 6 question about distributivity

The [second project](Further/README.md) starts with the user’s October 6 transcript. It answers the question about distributivity for attainable sets, then examines a four-spiral intersection rule, a 2024 slider and a 2025 numerical table. Its [38 statements](Further/Challenge.lean), [proofs](Further/Solution.lean) and [source map](Further/declaration-map.csv) are separate from the 192 targets in the nine root configurations. To check it, change into `Further` and use the same commands as below. In Palomar, select project path `Further` and leave the other paths at their defaults.

## The original arithmetic questions

### 1. Real base and elasticity

The October 5 message `366377fb` gives a pair a real base and a coefficient between zero and one, inclusive. Its reading is the base multiplied by one plus the coefficient. To add, take the sum of the readings as the new base and the sum of the coefficients as the new coefficient. To multiply, use the corresponding two products.

The operations commute. A product stays within the prescribed domain. A sum stays within it exactly when the coefficient sum is at most one. The proposed addition therefore fails closure, for example on two pairs with coefficient one. One might ask whether regrouping always works if all the intermediate pairs happen to be legal.

For the legal triple `(2, 0.1)`, `(3, 0.2)`, `(5, 0.3)` the exact outputs are

| First operation | Addition | Multiplication |
| --- | --- | --- |
| Combine the first two inputs | (14.04, 0.6) | (52.5096, 0.006) |
| Combine the last two inputs | (17.35, 0.6) | (54.5688, 0.006) |

Both calculations apply a new elasticity to the intermediate base. Different intermediate bases receive different adjustments. Every coefficient in the calculation stays within the prescribed interval. The eight `Archive.Pair` theorems include the domain criterion, each failed associative law, and the values of all four computations.

### 2. Products at matching endpoints

The October 6 message `95a8ddd6` multiplies left endpoints together and right endpoints together. For arbitrary real pairs, addition commutes and associates, and this product distributes over addition. However, using the ordered interval [−2,−1] twice gives the reversed endpoints (4,1). Both algebra and order matter when interpreting the result as an interval. See `Source23.early_rules` and `Source23.paired_is_not_closed`.

### 3. The full set of attainable values

Message `167af624` uses all four corner products. Two ordered real input intervals give ordered output endpoints for the sum and this product. The three theorems in `Elastic.RealRanges` yield the following conclusions.

* Every possible numerical sum or product lies within the respective stated interval, and every member of the respective interval is attained. The proof bounds interior products using the sign of the other factor. The image of the rectangle is connected under either continuous operation, so there are no gaps between the attained endpoints.
* Both operations commute and associate. Identifying the intervals with actual image sets allows the real-number laws to pass to the sets.
* In the unit interval the two matching endpoint products already give the entire numerical product range. The proposed e-AND in message `08fc5691` receives this numerical interpretation. Independence of events is a separate hypothesis in a probabilistic interpretation.

These interval laws are classical. Chapters 2 and 4 of [Moore, Kearfott and Cloud, *Introduction to Interval Analysis*](https://doi.org/10.1137/1.9780898717716) provide context. The purpose here is to determine which earlier proposals have those properties, including the specific calculation that defeats an unrestricted extension to signed endpoints. This comparison can be useful to specialists formalizing interval operations, partial domains or computations on numerical representations. No claim of historical priority is made.

### 4. Attainability for the scalar differential equation

Message `08fc5691` also considers the equation y′ = ky when k belongs to an interval. We specify one constant k per trajectory and one common initial value y₀. This interpretation is visible in the order of the quantifiers. For any real observation time t, the set of possible readings consists of every value between y₀ exp(lo t) and y₀ exp(hi t), with the endpoints sorted. The minimum and maximum account for negative times, negative initial values and degeneracy.

`Archive.ODE.solution_iff` proves the usual exponential solution and uniqueness. The proof uses an integrating factor. The theorem `endpoint_bounds` applies the extremal coefficients and `attainable_iff` uses continuity with respect to k to reach every intermediate value. Time-dependent coefficients are outside this statement.

## Provenance and scope

These four record prefixes refer to assistant messages in a private conversation directed by Cassandra Gustafson. Their mathematical proposals have been kept separate. The historical record includes requests, replies and material quoted from other sources. A sender label records who posted a passage, which may differ from who wrote it. The original text is preserved in the separate private audit archive. The formal translations, diagnostics and counterexamples were prepared later.

Cassandra Gustafson directed the investigation through natural-language questions and instructions. OpenAI models generated substantial mathematical content, proofs, translation and review materials. [Formalization metadata](formalization.yaml) gives scope, sources, automation and limitations. Its review status makes no assertion of independent human peer review. The source-to-formal interpretation requires its own judgment.

## Reading the proof collection

[Declaration map](declaration-map.csv) gives the Challenge and Solution locations, prior file, prior line, proof-block SHA-256, private review entry references and historical message prefixes. Auxiliary lemmas can have no direct source line. A source entry may contribute several claims or a counterexample to an implication. The source archive was not exhaustively formalized.

The root [Comparator configuration](comparator.json) selects only the sixteen arithmetic and ODE results. Eight further groups have their own Challenge, Comparator configuration, metadata and scope. For each group the metadata file contains a plain-language alignment with each theorem. The configurations share one proof module. Each configuration would require its own submission and review. The collection includes elementary diagnostics and examples whose independent suitability for research registration is undetermined.

| Group | Targets | Statement | Configuration | Metadata |
| --- | ---: | --- | --- | --- |
| Arithmetic and attainability | 16 | [Challenge](Challenge.lean) | [Comparator](comparator.json) | [Metadata](formalization.yaml) |
| Sets, intervals and algebraic structures | 34 | [Foundations](FoundationsChallenge.lean) | [Comparator](checks/Foundations/comparator.json) | [Metadata](checks/Foundations/formalization.yaml) |
| Continuity, representation and calculus | 26 | [Mappings](MappingsChallenge.lean) | [Comparator](checks/Mappings/comparator.json) | [Metadata](checks/Mappings/formalization.yaml) |
| Finite matrix formulas and perturbations | 23 | [Matrices](MatricesChallenge.lean) | [Comparator](checks/Matrices/comparator.json) | [Metadata](checks/Matrices/formalization.yaml) |
| Radial integrals, gaps and sampling | 26 | [Spirals](SpiralsChallenge.lean) | [Comparator](checks/Spirals/comparator.json) | [Metadata](checks/Spirals/formalization.yaml) |
| Rates, inequalities and scales | 20 | [Rates](RatesChallenge.lean) | [Comparator](checks/Rates/comparator.json) | [Metadata](checks/Rates/formalization.yaml) |
| Finite spectral and continuum checks | 12 | [Physical models](PhysicalModelsChallenge.lean) | [Comparator](checks/PhysicalModels/comparator.json) | [Metadata](checks/PhysicalModels/formalization.yaml) |
| Digits, indices and coordinate rules | 17 | [Coordinates](CoordinatesChallenge.lean) | [Comparator](checks/Coordinates/comparator.json) | [Metadata](checks/Coordinates/formalization.yaml) |
| Series, transforms and finite patterns | 18 | [Series](SeriesChallenge.lean) | [Comparator](checks/Series/comparator.json) | [Metadata](checks/Series/formalization.yaml) |

## Reproduce a check

The project uses Lean 4.37.1 and Mathlib v4.37.1. See the committed Lake manifest for the resolved revisions. From the project root, with Lean's toolchain manager and Lake available, run

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

For a different group supply its configuration path in the final command. Local execution of Comparator requires its supported environment and dependencies. A clean Lean build of a Challenge alone cannot certify a theorem because the statement file deliberately contains placeholders. Check the comparison result and its axiom and kernel reports. The [license](LICENSE) concerns this repository snapshot. It does not publish the private source conversations.
