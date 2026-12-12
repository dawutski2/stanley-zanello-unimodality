# Eventual unimodality of centered differences of Gaussian polynomials

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem](StanleyZanello.lean) · [Original conjecture](https://arxiv.org/abs/1711.10033)

For every fixed integer $k\ge 5$ there is a threshold $N(k)$ such that for every $L\ge N(k)$ and all nonnegative integers $B,h$ satisfying $2h+(k-2)B=kL$, the polynomial

$$
\left[\begin{matrix}L+k\\ k\end{matrix}\right]_q - q^h \left[\begin{matrix}B+k-2\\ k-2\end{matrix}\right]_q
$$

has nonnegative, unimodal coefficients exactly when $h\ne 1$. For the exceptional shift the coefficients start with $1,0,1$. This is Conjecture 1.1(iv) of Stanley and Zanello with $m=L+k$ and $b=B+k-2$.

The manuscript gives two proofs. Sections 2–3 estimate the first two differences using the density of a sum of independent uniform variables. Section 4 gives a discrete proof using the Gaussian recurrence. The Lean project formalizes the discrete proof for arbitrary parameters, including the existence of a single threshold for all admissible smaller rectangles.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and run these commands at the project root. The toolchain and dependency revisions are pinned to Lean 4.19.0 and the accompanying Mathlib release.

```sh
lake exe cache get
lake build
lake exe audit
```

The audit independently computes the full coefficient arrays for $5\le k\le16$ and $80\le m\le120$ and checks every admissible width. Expected output is `42700 triples, 42594 passed, 106 exceptions at h=1`. The theorem has no dependency on this executable.

To inspect the theorem and its axioms, run

```sh
lake env lean --stdin <<'EOF'
import StanleyZanello
#check StanleyZanello.stanley_zanello
#print axioms StanleyZanello.stanley_zanello
EOF
```

The dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

## Guide to the proof

| File | Content |
| --- | --- |
| [Basic](StanleyZanello/Basic.lean) | The coefficient function `G` by q-Pascal recursion, reflection and identities for differences |
| [Edge](StanleyZanello/Edge.lean) | Width independence, shifts by two and three, and the low-degree comparison |
| [Bounds](StanleyZanello/Bounds.lean) | Uniform bounds for three orders of differences by cancellation |
| [Bulk](StanleyZanello/Bulk.lean) | The induction in equation (9) of the paper |
| [Center](StanleyZanello/Center.lean) | Curvature, reflection and domination up to the middle index |
| [StanleyZanello](StanleyZanello.lean) | Definitions of the difference and unimodality, the exception, and the quantified theorem |

The coefficient sequences are indexed by integers with zeros outside the rectangle. Unimodality uses adjacent comparisons with a freely chosen peak in the inclusive interval $[0,kL]$. This allows equal middle coefficients and zero endpoints.

## Rebuild the paper

Run `tectonic paper/main.tex` from the project root. Alternatively, run `latexmk -pdf -cd paper/main.tex`. The bibliography is included in the source.
