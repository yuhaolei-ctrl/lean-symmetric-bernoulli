# Singularity of a random symmetric Bernoulli matrix

**Research in progress.** The asymptotic formula below is the target of the
formalization. This repository does not yet certify the upper bound.

Let $A_n$ be a real symmetric matrix. The entries on and above its diagonal
are independent uniform signs. The goal is to prove

$$\lim_{n\to\infty}\frac{\Pr(\det A_n = 0)}{n^2 2^{-n}}=1.$$

We use one bit per unordered pair with repetition, the uniform counting
measure, and the determinant over the reals. A repeated pair means equal
or opposite rows. The main difficulty is to control the contribution from
singular matrices with no such pair.

## Development

- [Model](Bernoulli/Model.lean) defines the sample, matrix, events, and normalization.
- [Sample](Bernoulli/Sample.lean) proves the sample size and the bijection
  that exposes a chosen row and leaves a smaller symmetric sample.

The project pins Lean and Mathlib v4.35.0. For a fresh checkout run
`lake exe cache get` and `lake build`.

## Provenance

Responsible maintainer: Yuhao Lei ([@yuhaolei-ctrl](https://github.com/yuhaolei-ctrl)).
The mathematical development draws on a working manuscript about the leading
term for symmetric random sign matrices. OpenAI Codex contributed to the
mathematical reasoning, Lean code, testing, and documentation. This is a
working formalization. A completed Palomar review has not been claimed.

Licensed under [Apache-2.0](LICENSE).
