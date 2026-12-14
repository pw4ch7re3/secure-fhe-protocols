# Session FHE_KeyAttack: the trapdoor-key attack on the CKKS DPHE protocol

Machine-checked vulnerability theorems for the protocol Pi_CKKS (Fig. 7) of Hwang, Min,
Seo, Song, "On the Security and Privacy of CKKS-based Homomorphic Evaluation Protocols"
(ASIACRYPT 2025, ePrint 2025/382), for every ring dimension N.

The flaw: the relation R_CKKS (Fig. 8) checks `ek0 + s*ek1 = e_ek` and norm bounds, but
puts no condition on `ek1`. The proof of Theorem 8 (App. D.6) uses Hint-RLWE with `ek1`
as its uniform public element. A malicious receiver chooses `ek1`.

`Thm8_Counterexample.thy` in session FHE_DPHE proves the failure for N = 1 and ek1 = 0.
This session proves it in R = Z[X]/(X^N + 1) for every N, every evaluation function and
every key with a known trapdoor.

## Files

| File | Content |
|---|---|
| `Attack_Prob.thy` | Probability helpers that depend only on FHE_Base: union bound for lists of independent samples (`prob_sequence_spmf_exists_le`) and the discrete Gaussian tail bound (`gaussian_tail`) |
| `Leak_Attack.thy` | Scheme-independent. The stand-alone game SP-IND (`spind_adv`) and its relation to Def. 11 (`sender_private_imp_spind`). A message that leaks with probability 1 - delta loses SP-IND for every epsilon (`leak_spind_adv`, V4), admits no simulator (`leak_no_simulator`, V3) and is not a DP prediction (`leak_not_dp_prediction`, V5) |
| `Trapdoor_Algebra.thy` | The algebra of the attack in any commutative ring (`trapdoor_recovers`, V1): from `f*ek1 = g` in R_Q1, `f` invertible in R_q0 and `g*r0 + f*r3` small, the receiver computes `c1` in R_q0 |
| `Negacyclic.thy` | Z[X]/(X^N + 1) as integer polynomials with the canonical reduction `red` (existence and uniqueness of the representative below degree N). Product bound `red_mult_bnd`: the coefficients of `g*r` are at most `l1 g` times the sup norm of `r` |
| `Ring_Attack.thy` | The protocol's second ciphertext component in the ring with discrete Gaussian `r0`, `r3`. `attack_hit`, `attack_miss`: recovery fails with probability at most `2 N Pr[|DG| > B]` when `2 (l1 f + l1 g) B < q1`. Then `attack_spind`, `attack_no_simulator`, `attack_not_dp_prediction`. Special keys (V2): `zero_key_hit`, `zero_key_not_dp_prediction` (ek1 = 0, condition `2 B < q1`), `short_key_hit`, `short_key_not_dp_prediction` (short ek1 = u, condition `2 (l1 u + 1) B < q1`) |
| `No_Relation_Fix.thy` | V6: for any relation and any honest witness computation that uses only the mask, a key with mask from another distribution passes with the honest probability minus the advantage of an explicit distinguisher (`no_relation_excludes_trapdoor`) |
| `Bounded_Hint.thy` | Towards the repaired protocol (S2). Adaptive Hint-RLWE game where the adversary picks the hint coefficients after seeing `a`. A reduction that outputs short coefficients whenever the relation holds and ignores its challenge otherwise can be replaced by one whose coefficients are always short, with the same advantage (`hint_game_guard`, `rel_adversary_bounded`). So the explicit assumption can be the norm-bounded game |
| `Rounding_Mismatch.thy` | S5. The paper's mechanism `M = f + round(t)` when `f` is not integral (plaintext rescaling `m / q`): the real output is integral, the simulated one is not, so they are not close for any epsilon (`paper_mechanism_mismatch`). Repair by rounding after the noise: the real output equals `round(f + e_Eval + t)` (`real_output_is_rounding`) |
| `Witness_Extraction.thy` | S4. `knowledge_sound`: the extractor may depend on the receiver's whole first stage, must reproduce its view and output a witness except with probability kappa (witness-extended emulation). `rewinding_knowledge_sound`: for a three-move public-coin argument with special soundness, the extractor that rewinds the response stage to the other challenges has knowledge error `1 / #challenges`. `transcript_extractor_leaks`: an extractor that sees only the reference string, statement and proof outputs a valid witness whenever the verifier accepts, except with probability kappa; so the verifier learns a witness of an honest prover, and environment-independent (UC-style) extraction needs a trapdoor in the setup |
| `RO_Instantiation.thy` | S6. The public element taken from a random oracle, for any game of the shape "uniform `a`, adversary query, challenge, guess" (adaptive Hint-RLWE has it). Receiver-chosen oracle input: with a uniform table of candidates and the adversary picking the index, `guess_index_adv`: advantage = (number of candidates) * single-instance advantage of an explicit reduction. Sender-chosen input (`a = T n` for the sender's uniform nonce `n`): `sender_nonce_lossless`, the game equals the single-instance game for an explicit reduction, even if the adversary sees the whole table first |
| `RO_Tightness.thy` | S6. The factor of `guess_index_adv` cannot be removed in general: in the game whose challenge reveals the bit exactly on a set `W` of weak elements, every single-instance adversary has advantage at most `|W| / |A|` (`single_instance_le`), and with `n` candidates an adversary reaches `1 - (1 - |W| / |A|)^n` (`candidates_attack`). This is a statement about generic games, not about Hint-RLWE |
| `RO_Receiver.thy` | S6. Receiver privacy when the sender picks the oracle input: a malicious sender sees `q` uniform elements and picks the one the receiver must use; the game equals the ordinary `q`-sample game for an explicit reduction (`sender_choice_multi_sample`), so no factor `q` is lost |
| `Trapdoor_Extraction.thy` | S4/S6. Extraction that does not depend on the environment: the prover encrypts its witness under a public key from the setup and proves, with a proof system that is only assumed sound, that the ciphertext holds a witness; the extractor decrypts with the trapdoor. Its error is at most the soundness error (`trapdoor_extractor`), uniformly over provers (`trapdoor_extractor_uniform`). The setup has to be trusted by the receiver: whoever holds the trapdoor reads the witness |
| `General_Impossibility.thy` | F3, scheme-independent. The sender's answer depends on a receiver-supplied public value and is released only if a relation holds. If some distribution yields values with a trapdoor that tells the answers for two inputs apart (up to beta), then for every relation that honest receivers satisfy with probability `1 - alpha` the trapdoor receiver wins the stand-alone game with advantage at least `1 - alpha - dist - beta - e^eps beta`, where `dist` is the advantage of an explicit distinguisher between honest and trapdoor values (`general_impossibility`, `general_not_dp_close`) |
| `General_Compiler.thy` | F2, scheme-independent. Locale `compiler`: a source `Src` of the public value, a relation, the sender's answer, an ideal mechanism `M`, the mechanism on the real value `out`, and a simulated answer. If `out` and `M` are `(eps, 0)`-close for statements in the relation, the protocol has sender's privacy (Definition 11, dummy adversary, witness given to the relation check) with slack `e^eps * rr_adv`, where `rr_adv` is the advantage in telling the real answer from the simulated answer on the real output (`compiler_sender_private`, `compiler_sender_private_bound`) |
| `UC_Style.thy` | The same with a proof instead of the witness and a simulator fixed before the environment. The receiver sends an encryption of its witness under the setup key and a proof; the simulator draws the setup with its trapdoor, runs each stage of the environment once and decrypts. Slack `e^eps * (rr_adv + soundness error)` (`uc_sender_private`) |
| `UC_Adversaries.thy` | The UC-style theorem for every adversary. An adversary sits between the environment and the protocol; its absorption into the environment is an equality of distributions (`real_uc_absorb`, the paper's Theorem 6 without a hypothesis on the execution model). `uc_sender_private_all`: for every adversary there is a simulator (the adversary run inside the trapdoor simulator) such that for every environment both directions hold |
| `CKKS_UC.thy` | The repaired CKKS protocol of FHE_DPHE is a case of the locale `compiler` (sublocale `gc`), and its re-randomisation advantage equals the adaptive Hint-RLWE advantage of the reduction `red` (`gc_rr_adv`). Locale `ckks_uc` adds setup key, witness encryption and proof check: `ckks_uc_sender_private` (every adversary, simulator fixed before the environment, slack `e^eps * (Hint-RLWE advantage + soundness error)`), `ckks_uc_dp_prediction` (the paper's Theorem 9 for this protocol) |
| `UC_Receiver.thy` | Receiver's privacy of the proof-carrying protocol (`uc_receiver_private`): the sender's view for two inputs differs by at most two zero-knowledge advantages, two IND-CPA advantages (adversary knows the simulation trapdoor) and one statement-hiding advantage, each for an explicit reduction (`zkA`, `cpaA`, `hideA`). `honest_no_abort`: with a complete proof system the honest run equals the run without proofs |
| `UC_Sessions.thy` | Sequential composition by the hybrid argument (`sessions_close`): `k` sessions run by a stateful, adaptive environment are `k eps`-close with slack `beta * sum_{i<k} e^(i eps)`. Instance for the UC-style protocol with a fresh setup per session, both directions (`uc_sessions`, `uc_sessions'`) |
| `UC_Shared.thy` | Sequential composition of sessions that share one setup key. Hybrid argument with a key in the state (`sessions_close_keyed`); the single-session step is the theorem of `UC_Adversaries` for an instance of the locale whose public key carries the whole key and the state reached so far (`inst`, `real_shared`, `ideal_shared`, `shared_single`). `uc_sessions_shared`, `uc_sessions_shared'`: `n eps` with slack `beta * sum_{i<n} e^(i eps)`, where `beta` bounds the single-session slack of that instance (soundness is then needed against provers that know the decryption trapdoor) |
| `L2_Attack.thy` | V1 in its l2 form. Each coefficient of `g r0 + f r3` is a weighted sum of the 2N noise coefficients (`coeff_lin`), and the squared weights add up to `||g||_2^2 + ||f||_2^2` (`red_monom_mult`, `wt_sq_sum`: negacyclic multiplication is a signed permutation). For independent bounded noise with mean zero, Hoeffding's inequality (`weighted_hoeffding`) gives the failure bound `2 N exp(-q1^2 / (8 B^2 (||g||_2^2 + ||f||_2^2)))` (`not_small_le`, `l2_attack_hit`, `l2_attack_miss`) |

## What is and is not proved

* Proved without `sorry`, `oops` or `axiomatization`. The attack theorems have no
  hardness assumption: they are unconditional.
* `Ring_Attack.thy` states the recovery condition with the l1 norm of the trapdoor and a
  sup-norm bound on discrete Gaussians. `L2_Attack.thy` has the l2 form for bounded noise
  with mean zero (centred binomial, uniform on an interval, truncated Gaussian), with
  Hoeffding's constant: failure at most delta when
  `B * sqrt(2 ln(2N/delta)) * ||(g, f)||_2 <= q1/2`. The sub-Gaussian form for the
  untruncated discrete Gaussian (`sigma / sqrt(pi)` in place of `B * sqrt 2`) needs the
  moment generating function of the discrete Gaussian and is not formalized.
* The evaluation result `c1 theta` is an arbitrary function of the sender's input. The
  theorems need two inputs whose `c1` differ in R_q0; `const_cong_dvd` shows that
  constants that differ modulo q0 qualify. A full CKKS `Eval` in the ring is not modelled
  here (the N = 1 file has one).
* `Witness_Extraction.thy` does not model running time: the rewinding extractor tries all other
  challenges. With random re-sampling the expected number of rewinds is bounded (the
  standard argument for witness-extended emulation); that analysis is not formalized.
  The paper's argument is a multi-round PIOP with a polynomial commitment, not a
  three-move protocol; the theorem shows the shape of the statement, not its instance.
* The UC-style theorems (`UC_Style`, `UC_Adversaries`, `CKKS_UC`, `UC_Receiver`,
  `UC_Sessions`) cover: every adversary corrupting the receiver, a simulator fixed before
  the environment, a proof system in place of the ideal proof functionality, receiver's
  privacy, and sequential composition of sessions with fresh setups or with one shared
  setup key. They assume a trusted
  setup (the simulator draws it with the trapdoor) and state the slack in terms of the
  adaptive Hint-RLWE advantage (session FHE_UC_RLWE replaces it by an RLWE advantage
  plus the statistical term of Theorem 1), the soundness error,
  zero knowledge, IND-CPA of the witness encryption and hiding of the statement. Not
  covered: concurrent (interleaved) sessions; a
  general-purpose UC framework with arbitrary outer protocols is not formalized. The
  ideal functionality has the sender's input as a parameter, as in the paper, so there
  is no simulation for a corrupted sender beyond receiver's privacy.
* `No_Relation_Fix.thy` is a reduction statement. Whether NTRU keys `g/f` are hard to
  tell from uniform at the paper's parameters (large Q1, possibly overstretched) is a
  separate, concrete-cost question and is not addressed.

## Build

The session's parent is FHE_Security. From FHE_DPHE it loads `DP_Closeness`,
`DPHE_Definition` and, for `CKKS_UC`, `CKKS_Sender_Privacy`.

```
isabelle build -d <AFP>/thys -d isabelle FHE_KeyAttack
```

Status (2026-12-13, Isabelle2026): `isabelle build -d isabelle FHE_KeyAttack` finishes
with all twenty-two theories checked. `CKKS_UC` loads `CKKS_Sender_Privacy` of FHE_DPHE, which
builds as well.
