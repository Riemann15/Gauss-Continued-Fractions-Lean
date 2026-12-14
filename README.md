# Two-sided bounds for continued fractions with varying digit restrictions

Companion to the [paper](paper/GaussCaps.pdf) by Rafik Zeraoulia.
The Lean development uses only Std in Lean 4.36.0.
ChatGPT assisted with proof development, writing and testing.

## What is proved

The rational transfer recursion assigns a mass to each finite list of upper bounds on regular continued-fraction digits. Each factor after the first depends on two adjacent bounds. The Lean proofs compare this mass to explicit lower and upper products and give a refinement using the exact first pair.

For ten bounds equal to two the ordinary upper bound is about 0.017342. The refined upper bound is about 0.004480 and the exact mass is about 0.003462.

## Reproduce locally

From the repository root with elan and Python 3 installed, run

    lake build
    lake env lean -DwarningAsError=true GaussCaps.lean
    python3 check.py

Compare the Lean output with verification.txt. The Python cross-check uses the standard library and direct enumeration of continuant denominators. Its columns are length, lower bound, exact mass, refined upper bound, unrefined pair upper bound and single-step upper bound.

## Reading the code

GaussCaps.lean encodes every positive digit and bound k by the natural number k-1. For example, the list [1,1] means that both digits are at most 2. The initial rational state is 0.

| Declaration in GaussCaps | Result |
| --- | --- |
| mass_cons | Recursive definition agrees with the explicit branch sum |
| beta_mono | Conditional factor increases weakly with the state |
| beta_strict | Strict improvement on the one-step upper factor |
| sandwich | Lower and upper bounds for any nonempty schedule |
| fixed_cap | Geometric bounds for a repeated restriction |
| mass_pair and refined | Exact first pair and refined products |

The connection to Lebesgue measure, the relative entropy inequality and asymptotics are mathematical arguments in the paper. No implication about unboundedness at a specific number follows from these estimates alone. No claim of priority is made.

## Paper

Compile paper/GaussCaps.tex twice with pdfLaTeX. The proof project and the paper are self-contained and can be distributed separately.
