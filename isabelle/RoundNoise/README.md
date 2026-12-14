# Session FHE_RoundNoise: rounding after the Laplace noise

Repair (B) of the integer/real output mismatch in the proof of Theorem 8 (App. D.6) of
Hwang, Min, Seo, Song (ASIACRYPT 2025, ePrint 2025/382).

The gap: with the plaintext semantics `m / q` of rescaling, the function value `f` is a
real vector. The paper's ideal output `M = f + round(t)` is then not integral, while the
real output is. `KeyAttack/Rounding_Mismatch.thy` proves that these are not close for any
epsilon. Repair (A) makes `f` integral (rescaling rounds the ideal plaintext). Repair (B),
here, keeps `f` real and defines the ideal output as `M = round(f + t)`, `t <- Lap(b)`
real, independently in every coordinate.

## Files

| File | Content |
|---|---|
| `Rounded_Shift_Laplace.thy` | `rround b c`: the distribution of `round(c + t)`, `t <- Lap(b)`, as an `int spmf`, built from the real Laplace measure of the AFP entry Differential_Privacy (`measure_rround`). `rround_ratio`: if `|x - y| <= r` then `Pr[rround b x in A] <= exp(r/b) Pr[rround b y in A]` for every set A. `rround_shift`: adding an integer commutes with the rounding |
| `Rounded_Output_Privacy.thy` | `rround_dp_close` (one coordinate, as `dp_close (r/b) 0`). `rround_vec_dp_close`, `rround_vec_dp_equiv`: vectors with independent noise are `(l1(x - y)/b, 0)`-close. `repaired_output_private`: the real output `round(f + e + t)` with any error vector `e`, `|e_i| <= tau`, is `(N tau / b, 0)`-close in both directions to the ideal output `round(f + t)`. No integrality condition on `f` |

## Scope

* No `sorry`, `oops` or `axiomatization`; no hardness assumption (the statements are
  information-theoretic).
* delta is 0 here because the error bound is worst case. The paper's Theorem 8 has a
  delta from the tail of the noise that keeps decryption correct; that part is not in
  this session.
* The link to the protocol (the ciphertext decrypts to `round(f + e + t)` with
  `|e_i| <= tau` for keys in R_CKKS) is the job of the CKKS error library (session
  FHE_CKKS) and of `DPHE/CKKS_Sender_Privacy.thy`.

## Build

```
isabelle build -d <AFP>/thys -d isabelle FHE_RoundNoise
```

The parent is FHE_Security; the theories of Differential_Privacy are loaded from source.
From FHE_DPHE only `DP_Closeness` is used.
