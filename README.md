# oeis-a227463

Lean 4 / Mathlib formalization proving Peter Bala's four 2-adic valuation
conjectures (September 3, 2026) for [OEIS A227463](https://oeis.org/A227463)
(Paul D. Hanna, July 13, 2013), where `A(x) = sum_{n >= 1} a(n) x^n / n!` is
the series reversion of `arcsinh(x) / exp(x)`, together with the complete
exact formula for `v_2(a(n))` across all eight residue classes modulo `8`,
universal dyadic periodicity for odd-block Bell numbers (`A003724`) and even
central-factorial row sums (`A135920`), formal Lagrange inversion for the
shifted family `A_c(x) = sinh(x exp(c A_c(x)))`, and modulo-`p^(4r + 1)` base-3
Wieferich supercongruences across all odd primes.

## Main results

Writing `T(n, k)` for the odd-block partition triangle (`A136630`),
`P_n(z) = sum_{k=0}^n T(n, k) z^k`, `B_odd(n) = P_n(1)` (`A003724`),
`a(n) = sum_{k=1}^n T(n, k) n^(k - 1)`, and `S(m) = sum_{k=1}^m T_cf(2m, 2k)`
(`A135920`), the module `OeisA227463.lean` proves:

1. `egf_reversion_and_lagrange` and `egfShifted_functional_and_lagrange`: `A(x)`
   is the unique compositional inverse of `arcsinh(x) / exp(x)` in `Q[[x]]` and
   unique zero-constant-term solution of `A(x) = sinh(x exp(A(x)))`, with
   `a(n) = (n - 1)! [x^n] exp(n sinh(x)) = P_n(n) / n > 0`, and analogously for
   `A_c(x) = sinh(x exp(c A_c(x)))` for all `c : Int`.
2. `odd_index_scaled_and_dyadic_periodicity`: for every odd `z : Int`,
   `P_{2m+1}(z) = 2^m Q_m(z)` with `Q_{m + 2^(s+1)}(z) == Q_m(z) (mod 2^s)` for
   all `m >= 0` and `s >= 1` (including `B_odd(2m + 1) / 2^m`).
3. `bala_two_adic_conjectures` and `odd_index_mod16_and_shifted_branch`: for all
   `n >= 0`, `v_2(a(8n + 1)) = 4n`, `v_2(a(8n + 3)) = 4n + 1`,
   `v_2(a(8n + 5)) = 4n + 2`, and `v_2(a(8n + 4)) = 8n + 4`, with periodic
   mod-`16` odd parts and `v_2(a_c(8n + 7)) = 4n + 5` for `c == 3, 5 (mod 8)`.
4. `odd_index_8n_add_7_hensel_classification`,
   `even_index_central_factorial_and_complete_hensel`, and
   `two_adic_parity_envelopes_and_unbounded_excess`: `S(m + 3 * 2^s) == S(m)
   (mod 2^(s+2))` (`m, s >= 1`), `v_2(a(8n)) = 8n + 1 + v_2(n)` (`n >= 1`),
   complete determination of `v_2(a(8n + 7))`, `v_2(a(8n + 2))`, and
   `v_2(a(8n + 6))` via four unique simple 2-adic roots `nu_1 == 133`,
   `nu_2 == 150 (mod 256)` and `mu_1 == 92`, `mu_2 == 75 (mod 128)`, and sharp
   lower parity envelopes with unbounded excess.
5. `bala_congruences_and_wieferich_supercongruences`: `2n | a(2n)`,
   `a(2n + 1) == 1 (mod (2n + 1)^2)`, `8 a(n) == 8 + n^2 (3^(n-1) - 1)
   (mod n^4)` for `gcd(n, 30) = 1`, `a(p + 1) == 2 (mod p)` for odd primes
   `p >= 3`, and modulo-`p^(4r + 1)` base-3 Wieferich supercongruences for all
   odd primes `p >= 3` and `r >= 1`.

All exported theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Repository layout

- `OeisA227463.lean` - self-contained definitions and proofs (7,517 lines).
- `Challenge.lean` and `Solution.lean` - statement/solution pair with
  `comparator.json` for kernel-level verification via `comparator`.
- `paper/oeis_a227463.tex` and `paper/oeis_a227463.pdf` - mathematical
  exposition.
- `formalization.yaml` - Palomar metadata (`v0.4`).

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
