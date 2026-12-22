# Adelic tensor capacity

This repository proves a sharp coefficient for an adjustable spectral estimate, a related root-product maximum and conditional linear height comparisons in Lean 4.36.0. The main link is between two optimization problems: a root product in a height bound and a uniform coefficient for a family of spectral estimates. Seven theorems are Comparator targets; 20 further finite comparison results are compiled and audited alongside them.

## A common extremum

Let $N(u)=1-3u^2$, $D(u)=N(u)+2u^3$ and $r=(\sqrt{17}-1)/8$. On $0\le u\le 1/2$ the maximum of $64N(u)/D(u)^2$ is attained only at $r$ and is strictly below $1983/25$.

For a positive integer $N$, a real $y\ge1$, an integer $M\ge1$ and a scale $Z>0$, put $h=\lfloor(N-1)/M\rfloor$. Consider the adjustable expression

$$
E=MZ^2\exp\left(\frac{y^2+h(\sqrt{2Z^2+h^2}+h)}{Z^2}-1\right).
$$

A choice of $M,Z$ with $E\le y^2+C(N-1)y$ exists for **every** $N,y$ exactly when

$$
C\ge C_* = \sqrt{7+12r}\,\exp(2r-1/2).
$$

The statements `sharpArch`, `root_product`, `fee_iff` and `shared_optimizer` prove these claims algebraically and analytically. The optimality assertion concerns this expression, not the cost of the underlying measurements. The decimal enclosures in [Bounds.md](Bounds.md) are separate Python rational-interval calculations, not conclusions of Lean.

## Prime orders

The original and refined two-cover estimates imply a total-product bound with $41\log 2$ instead of $42\log 2$. The improved rate also gives a specified-pair bound. The comparison inequalities and prime-support gaps are hypotheses, not a proof of the global height theorem or its Diophantine applications. The statements are `orderThreeBound`, `refinedOrderBound` and `refinedPairBound`.

## Supporting results

These theorems are proved in [Solution.lean](Solution.lean) and covered by the axiom audit. They are not Comparator targets.

* **Rank.** For arbitrary positive rank $q$, nonnegative squared lengths $s_i$ with $\prod d_i^2\le\prod s_i$ and $\sum s_i\le F$ give $q^q\prod d_i^2\le F^q$. The constant-length case gives equality when both budgets are exact. The product-form result uses an explicit scaling map and a product identity. A dyadic minor is one application, not a restriction on $q$.
* **Three wires.** For sorted positive side lengths, the central layer has size $w=ab-\lfloor\max(0,a+b-c)^2/4\rfloor$. The least nonnegative deletion cost under all stated cut inequalities is $\max(0,2^n-w)$. A matching subset of the layer exists. This does not supply a projective dimension argument for arbitrary tensor maps. A separate rank-one staircase has a controlled Frobenius residual.
* **Quotients.** A discrepancy between noncommuting lifts survives subtraction of any function of their common observation when the coordinates separate each fibre. For a commutator given in the falling-factorial basis, the exact test uses $j!c_j$ in the residue ring. No factorial is inverted. Flooring and clamping give an explicit remainder.
* **Calibration.** For three ceiling cells with real inputs, the strict inequality in `helly_exact` is necessary and sufficient. For a separate three-row family with nonnegative latent inputs on the grid $(1/t)\mathbb Z$, the exact integer-radius criterion is $R\ge1$ and $(3+R)t\ge2M+1$. The integer and rational thresholds are therefore $2M-2$ and $1$.

## Verification

Use the pinned toolchain and Mathlib revision:

```sh
lake --wfail build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env leanchecker Solution
lake comparator --paranoid
```

[Challenge.lean](Challenge.lean) imports only Mathlib. Its definitions are complete; the seven theorem bodies are intentional Comparator specification placeholders. [Solution.lean](Solution.lean) proves those statements without importing the challenge. The two modules declare the same target names and must be checked separately. The [audit](scripts/Audit.lean) covers every declaration of the library and the solution, including private ones. There are no proof holes in the solution or its [supporting library](Capacity/).

[comparator.json](comparator.json) lists the targets and permitted foundational axioms. [formalization.yaml](formalization.yaml) records the source editions, per-declaration relationships and foundational dependencies. [Bounds.md](Bounds.md) explains the reductions and where their hypotheses enter.

Apache-2.0.
