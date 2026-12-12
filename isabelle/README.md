# FHE_Security: Isabelle/CryptHOL formalization (stage 2)

Abstract model of FHE schemes, protocol variants and security games, machine-checked in
Isabelle2026 with the AFP (CryptHOL, Game_Based_Crypto). No `sorry`, `oops` or `axiomatization`.

## Build

```
isabelle components -u <path-to-afp>/thys   # AFP for Isabelle2026
isabelle build -D isabelle        # sessions FHE_Base and FHE_Security
```

## Contents

| Theory | What it defines | Proved results |
|---|---|---|
| `Base/Prob_Distance` | statistical closeness `sd_close ε`, DP closeness `dp_close ε δ`, `differentially_private` on spmf | refl/sym/trans/mono, post-processing, `sd_close δ ⟷ dp_close 0 δ` both ways |
| `Base/Prob_Hybrid` | composition of `sd_close` through `bind_spmf` | post-processing by randomised continuations, close continuations, sequential composition (ε + ε'); **q-query hybrid**: oracles that are ε-close on every query give `n·ε`-close executions for any adaptive adversary making ≤ n queries (`exec_gpv_sd_close`) |
| `Base/Discrete_Gaussian` | `discrete_gaussian s :: int spmf`, Pr[x] ∝ exp(−πx²/s²) | normalising constant finite and ≥ 1 (via the bijection ℤ≅ℕ and a geometric bound), exact pmf formula, lossless, full support, symmetric |
| `Base/FHE_Interface` | locale `fhe` (key_gen, enc, dec, eval, ideal semantics `ev`), `exact_correct δ`, `approx_correct dist B δ`, `error_simulatable ε Sim`; locales `threshold_fhe`, `multikey_fhe` | perfect ⇒ exact(0); exact(δ) ⇒ approx(B, δ); perfect ⇒ error-simulatable(0) |
| `Base/Protocol_Syntax` | one transcript model (sender, receiver, payload); variants P1 fire-and-forget, P2 sender–receiver, P3 decryption feedback, P4 client-aided, P5 threshold, P6 multi-key, P7 scheme switching; `semi_honest_secure` | P1 output = honest evaluation experiment; P1 correct with prob ≥ 1−δ |
| `Games/Security_Games` | IND-CPA (AFP game reused), adaptive IND-CPA-D (Li–Micciancio oracle), KR-D, circuit privacy (semi-honest and malicious receiver), DPHE (semi-honest and malicious) | IND-CPA-D ⇒ IND-CPA (exact advantage equality), DPHE closed under decryption, circuit privacy(ε) ⇒ DPHE(0, 2ε) for output-preserving adjacency, also for malicious receivers |

## Modelling choices to review

* Decryption is total (`dec :: sk ⇒ ct ⇒ m`); a decryption failure is a wrong plaintext.
* The public key carries evaluation/relinearisation keys.
* DPHE adjacency `adj ms c c'` is a parameter that may depend on the receiver's input;
  the reference paper's concrete relation (distance between ideal outputs) is an instance.
* Malicious-receiver definitions take a well-formedness relation `wf` and an extractor `ext`
  (what the ZKAoK provides) as parameters.
* Invalid plaintexts in IND-CPA-D abort the game (then a fair coin is returned), matching the
  AFP IND-CPA game; invalid evaluation/decryption queries are answered with ⊥.

## Not yet in this stage

KL/Rényi divergence, Gaussian tail and smudging bounds, and the CKKS-specific model are the next
pieces for the noise-flooding and DPHE proofs of stage 3.

## Notes on the build machine

Checked with Isabelle2026 and the AFP release for Isabelle2026
(`github.com/isabelle-prover/mirror-afp-2026`). On a machine with about 9 GB of memory, building
HOL-Analysis needs a heap cap, for example `ML_OPTIONS32="--minheap 500 --maxheap 6G --enablegcsharing"`
in `~/.isabelle/etc/settings`, and `isabelle build -j 1`.
