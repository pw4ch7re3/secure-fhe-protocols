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
| `Base/Smudging` | `uniform_noise S` = U[−S, S] on ℤ | **smudging lemma**: SD(U + e, U) ≤ \|e\|/(2S+1) (`smudging_uniform`) |
| `Base/Gaussian_Smudging` | L1 bound ⇒ statistical distance; χ² divergence of a shifted discrete Gaussian computed exactly by completing the square; Cauchy–Schwarz (`Cauchy_Schwarz_nn_integral`) | **`gaussian_smudging`**: SD(D_{ℤ,s} + e, D_{ℤ,s}) ≤ √(exp(2π e²/s²) − 1) for integer e; bounded form for \|e\| ≤ B |
| `Base/Bhattacharyya` | Bhattacharyya coefficient BC(p,q) = Σ√(p·q) on pmfs (an spmf is a pmf on options); supermultiplicative under (adaptive) bind and under oracle interactions; L1 ≤ 2√(1 − BC²); BC ≥ 1/√(Σp²/q) by two Cauchy–Schwarz steps | **`exec_gpv_bc`**: β per query ⇒ β^q for q queries; **`sd_close_bc`**; **`gaussian_bc`**: BC(D_{ℤ,s} + e, D_{ℤ,s}) ≥ exp(−π e²/s²) |
| `Base/FHE_Interface` | locale `fhe` (key_gen, enc, dec, eval, ideal semantics `ev`), `exact_correct δ`, `approx_correct dist B δ`, `error_simulatable ε Sim`; locales `threshold_fhe`, `multikey_fhe` | perfect ⇒ exact(0); exact(δ) ⇒ approx(B, δ); perfect ⇒ error-simulatable(0) |
| `Base/Protocol_Syntax` | one transcript model (sender, receiver, payload); variants P1 fire-and-forget, P2 sender–receiver, P3 decryption feedback, P4 client-aided, P5 threshold, P6 multi-key, P7 scheme switching; `semi_honest_secure` | P1 output = honest evaluation experiment; P1 correct with prob ≥ 1−δ |
| `Games/Security_Games` | IND-CPA (AFP game reused), adaptive IND-CPA-D (Li–Micciancio oracle), KR-D, circuit privacy (semi-honest and malicious receiver), DPHE (semi-honest and malicious) | IND-CPA-D ⇒ IND-CPA (exact advantage equality), DPHE closed under decryption, circuit privacy(ε) ⇒ DPHE(0, 2ε) for output-preserving adjacency, also for malicious receivers |

| `Games/Noise_Flooding` | IND-CPA-D game with a parametric decryption answer; locale `noise_flooding` (noise distribution smudging every admissible error by δ, invariant `good` on honest ciphertexts) | **`flood_to_sim`**: for any adversary with ≤ q oracle queries, the IND-CPA-D game with noise-flooded decryption differs by at most q·δ from the game whose decryption oracle answers "ideal value + fresh noise" without the secret key; uniform instance: δ = B/(2S+1) |

| `Games/CPAD_Reduction` | multi-challenge IND-CPA (left-or-right oracle); reduction `R(A)` that forwards encryptions and simulates evaluation and decryption from public data (CryptHOL `inline`) | key-free IND-CPA-D game = mc-IND-CPA game of `R(A)` (exact, via oracle bisimulation); **`flooded_cpad_security`**: Adv^{IND-CPA-D, flooded}(A) ≤ Adv^{mc-IND-CPA}(R(A)) + q·δ |

| `Games/Hybrid_CPA` | single-challenge IND-CPA (one-shot LR oracle), hybrids H_j, reduction guessing the switching index; budgeted oracle bisimulation | **`mc_to_sc_cpa`**: Adv_dist^{mc}(A) = q · Adv_dist^{sc}(B) for A with ≤ q queries; guessing = distinguishing/2 under losslessness; **`flooded_cpad_from_sc_cpa`**: Adv^{IND-CPA-D, flooded}(A) ≤ (q/2)·Adv_dist^{sc-IND-CPA}(B) + q·δ |

| `Games/LWE_Instance` | concrete scheme: Regev-style LWE encryption over Z_q with integer plaintexts, linear homomorphic evaluation, public noise/plaintext tags and the check `lwe_eval_ok` (noise budget T); instantiates `noise_flooding` with uniform flooding U[-S, S] | correctness invariant proved from the key and encryption equations (no noise lemma assumed); **`lwe_flooded_cpad`**: Adv^{IND-CPA-D, flooded}(A) ≤ (k/2)·Adv_dist^{sc-IND-CPA}(B) + k·T·m·B_e/(2S+1) for A with ≤ k queries |
| `Games/LWE_LP` | decision-LWE game (`lwe_real`/`lwe_ideal`/`lwe_adv`, extensional uniform matrices); Lindner–Peikert-style scheme (short secret, short encryption randomness r, e1, e2) on the shared `lwe_core`; lazy/eager sampling for a one-shot oracle; uniform-distribution bijections (transpose-and-append, one-time pad on Z_q) | **`lp_sc_cpa`**: Adv_dist^{sc-IND-CPA}(B) ≤ sum of four decision-LWE advantages of explicit distinguishers (two with secret s, two with secret r); **`lp_flooded_cpad`**: Adv^{IND-CPA-D, flooded}(A) ≤ (k/2)·(those four LWE advantages for B = hybrid reduction of A) + k·T·E0/(2S+1), E0 = m·B_r·B_e + B_2 + n·B_1·B_s. Only decision LWE remains as an assumption |
| `Games/LWE_Gauss` | the Lindner–Peikert scheme with discrete Gaussian flooding D_{ℤ,σ} of decryptions (locale `lp_gauss`) | **`lp_gauss_flooded_cpad`**: Adv^{IND-CPA-D, flooded}(A) ≤ (k/2)·(four LWE advantages) + k·√(exp(2π(T·E0)²/σ²) − 1) |
| `Games/Flooding_BC` | noise flooding with a per-query BC bound β instead of a statistical-distance bound δ (context `noise_flooding`) | **`flood_to_sim_bc`**: \|flooded − simulated\| ≤ 2√(1 − β^{2q}); **`flooded_cpad_from_sc_cpa_bc`**; Gaussian loss ≤ 2√(2πqB²/s²) (`gauss_bc_loss`) |
| `Games/LWE_Gauss_BC` | the same scheme analysed with the Bhattacharyya coefficient | **`lp_gauss_flooded_cpad_sqrt`**: Adv ≤ (k/2)·(four LWE advantages) + 2·√(2πk·(T·E0)²/σ²), i.e. the flooding loss grows with √k instead of k |
| `Games/GSW_Core` | GSW-style ciphertext matrices over Z_q with t^T C = m·t^T G + e; gadget matrix and binary decomposition; addition and multiplication C1·G⁻¹(C2) | **`ggood_mul`**: noise \|m1\|·E2 + N·E1 (N = (n+1)·l); **`good_evalc`**: invariant for arbitrary addition/multiplication circuits with public noise tags; **`gdec_good`** |
| `Games/GSW_LP` | the GSW scheme on Lindner–Peikert keys (each column an LP encryption of 0, plaintext on the gadget); no evaluation key, so no circular-security assumption | `gsw_good_enc`, `gsw_good_eval`, `gsw_good_small`; Gaussian noise-flooding instance `gf` |
| `Games/GSW_CPA` | IND-CPA from decision LWE: one LWE hop for the key, then N column hybrids (one LWE instance each); uniform columns hide m·G | **`gsw_sc_cpa`**; **`gsw_flooded_cpad`**: Adv^{IND-CPA-D} ≤ (k/2)·(2 + 2N LWE advantages) + 2·√(2πk·Emax²/σ²) for add/mul circuits |
| `CKKS_Sec/CKKS_PKE` (session `FHE_CKKS_Sec`) | ring elements of Z_q[X]/(X^N+1) as reduced integer polynomials (`canon`, uniform `Ur`); decision ring-LWE game (`rlwe_real`/`rlwe_ideal`/`rlwe_adv`, k samples, common secret); coefficient-wise discrete Gaussian `gpoly σ` | `pcong_canon`, `canon_shift` (one-time pad on R_q); **`gpoly_bc`**: BC(e + D, D) ≥ exp(−πB²/σ²)^N for ‖e‖∞ ≤ B |
| `CKKS_Sec/CKKS_Scheme` | CKKS-style public-key scheme: pk = (a·s + e, a), sk = −s, Enc(m) = (v·b + e0 + m, v·a + e1); circuits of additions and multiplications by public plaintext polynomials with public noise tags; reuses the CKKS noise library of `FHE_CKKS` | **`ck_good_enc`** (fresh noise ≤ N·Bv·Be + B0 + N·B1·Bs), **`ck_good_eval`**, **`ck_good_small`**; Gaussian noise-flooding instance `cf` |
| `CKKS_Sec/CKKS_CPA` | reductions D1c (one RLWE sample, secret s) and D2c (two RLWE samples, secret v); lazy/eager sampling of the encryption randomness | **`ck_sc_cpa`**: Adv_dist^{sc-IND-CPA} ≤ four ring-LWE advantages (needs χ1 = χ0, the same error distribution for both ciphertext components); **`ck_flooded_cpad`**: Adv^{IND-CPA-D, flooded}(A) ≤ (k/2)·(four RLWE advantages) + 2·√(2πkN·Emax²/σ²) |

The q-query hybrid in `Base/Prob_Hybrid` also has an invariant form (`exec_gpv_sd_close_inv`, `exec_gpv_eq_inv`).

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

Rényi divergence (multiplicative, not additive, loss), IND-CPA of the Regev instance (it needs the leftover hash lemma; the
Lindner–Peikert instance avoids it), and bootstrapping (with an explicit circular-security assumption) are
the next pieces for the noise-flooding and DPHE proofs of stage 3.

## Notes on the build machine

Checked with Isabelle2026 and the AFP release for Isabelle2026
(`github.com/isabelle-prover/mirror-afp-2026`). On a machine with about 9 GB of memory, building
HOL-Analysis needs a heap cap, for example `ML_OPTIONS32="--minheap 500 --maxheap 6G --enablegcsharing"`
in `~/.isabelle/etc/settings`, and `isabelle build -j 1`.
