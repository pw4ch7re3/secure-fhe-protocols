# Session FHE_DPHE: the DPHE results of Hwang, Min, Seo, Song (ASIACRYPT 2025)

Formalizes Section 5 and Appendix D of "On the Security and Privacy of CKKS-based
Homomorphic Evaluation Protocols" (ePrint 2025/382), in concrete-security form:
every PPT/negl statement is replaced by an explicit advantage function, so each
theorem states its exact privacy loss and slack.

This session does not change PR 1's `dphe` notion (`Games/Security_Games.thy`). That
notion (one-sided DP of `Eval` on adjacent circuits) is a different, weaker notion than
the paper's Definition 11, which is formalized here.

## Files

| File | Content |
|---|---|
| `DP_Closeness.thy` | `dp_close` calculus (transitivity with `(e1+e2, d1 + e^e1 d2)`, bind, map); distinguisher form `cdp_close eps adv p q` with per-distinguisher slack |
| `DPHE_Definition.thy` | Def. 11: locale `dphe_model`, UC-style sender privacy (`forall A exists S forall Z theta D`, both directions), usefulness, receiver privacy; Thm. 5 (`composition_CDP_DPHE`) with the concrete slack |
| `Rounded_Laplace.thy` | Rounded Laplace on Z derived from AFP `Differential_Privacy` (continuous Laplace) through the CDF; closed-form pmf, shift ratio `e^{|d|/b}`, exact tail `exp(-(floor a + 1/2)/b)`; vector Laplace mechanism, `lap_mech_dp` |
| `Laplace_DPHE.thy` | Def. 12 (`ro_stable`), Thm. 9 (`thm9`), usefulness with the corrected union bound, and `paper_usefulness_bound_fails` (the paper's `1/2 exp(...)` bound is false) |
| `CKKS_Sender_Privacy.thy` | Repaired protocol (ek1 from a CRS): sender privacy against the dummy adversary, reduction to adaptive Hint-RLWE |
| `Thm8_Counterexample.thy` | Paper's protocol with ek1 chosen by the receiver: the ek1 = 0 attack, `no_simulator`, and `paper_thm8_fails` (no simulator achieves the claimed bound) |
| `UC_Composition.thy` | Thm. 6 (dummy adversary completeness) and Thm. 7 (subprotocol composition) |
| `CKKS_All_Adversaries.thy` | Thm. 6 applied to the repaired protocol: sender privacy against all adversaries |
| `ZK_Knowledge_Soundness.thy` | The repaired protocol with a concrete argument of knowledge (verifier `V`, extractor `Ext`, error `kappa`) in place of the ideal F_ZKAoK; identical-until-bad lemma; `sender_private_zk` with slack `exp eps * (hint_adv + kappa)` |

## Explicit assumptions

Nothing is left as `sorry`, `oops` or `axiomatization`. The theorems take the following as
hypotheses (locale assumptions or theorem premises), and each appears in the statement:

1. **Adaptive Hint-RLWE with bounded coefficients** (`hint_game`, `hint_adv`). The bound is
   stated as `exp eps * hint_adv (red theta Z D)` for an explicit reduction `red`. Unlike
   the paper's Def. 2, the hint coefficients are chosen after seeing the uniform `a`,
   because the receiver picks its secret key after seeing the CRS. The coefficients must
   satisfy a norm bound, the locale parameter `ok` (Hint-RLWE is false for unbounded
   coefficients); the game replaces coefficients outside the bound by `(0, 0)`, and the
   locale assumes `rel_ok` (the relation enforces the bound).
   **Discharged in session `FHE_DPHE_Inst`** (`DPHE_Inst/Hint_Instance.thy`): with
   `chi0..chi3` the images of spherical discrete Gaussians, Theorem 1 of session
   `FHE_HintRLWE` bounds `hint_adv` by `rlwe_adv (red (zadv ...))` plus the statistical
   term `1 - ((1 - eps1 t)/(1 + eps1 t))^(2n)`; theorem `sender_private_rlwe`.
2. **Error estimation** (`eval_correct`, `err_bound` in locale `ckks_dphe`). These
   stand for the paper's Thm. 2: the evaluated ciphertext decrypts to `f(theta, x) + e`
   with `||e||_inf <= tau`.
   **Discharged in session `FHE_DPHE_Inst`** (`DPHE_Inst/CKKS_Instance.thy`): with `Eval`
   the concrete CKKS circuit evaluation of session `FHE_CKKS` and `R_CKKS` containing
   Theorem 2's hypotheses on the witness (keys_ok, noisy integral inputs with
   `||m_i||_inf <= Bm`), `eval_correct`, `err_bound`, `emb_add` and `len_f` are proved
   from `estim_correct` and `CKKS_Bridge`. What is left are conditions on public
   parameters only: `phi` is a ring map on integer polynomials compatible with reduction
   and with `q1 * (. mod Q_lout)` (the embedding of `R_{Q0}` in `R_{Q1}`), admissible
   moduli and Galois indices, and each circuit `C theta` is well formed, ends at level
   `lout` and has error estimate at most `tau`. Note that the paper's Lemmas 4-8 need
   no-wraparound side conditions (e.g. `||m+m'|| + E + E' < Q_l/2` for Add), and that
   Lemma 8's statement drops the `Err/q_l` term its own proof has.
   `DPHE_Inst/CKKS_RLWE_Instance.thy` combines both instances:
   `ckks_sender_private_rlwe` has RLWE as its only hardness assumption.
3. **Argument of knowledge.** In `CKKS_Sender_Privacy.thy` the receiver's proof of
   `R_CKKS` is modelled by F_ZKAoK (the sender sees a witness `w` with `rel a st w`).
   `ZK_Knowledge_Soundness.thy` replaces it by a concrete verifier `V` and the hypothesis
   `knowledge_sound rel V Z1 (Ext Z1) (kappa Z1)`: witness-extended emulation. The
   extractor gets the receiver's whole first stage, so it may rewind it; it must
   reproduce its output exactly and add a witness, and `kappa` bounds the probability that
   `V` accepts without a valid witness. Because the simulator runs `Ext` on the
   environment's first stage, `sender_private_zk` is a **stand-alone** sender-privacy
   statement (a simulator per environment), not the UC-style Def. 11. A concrete
   instantiation (three-move public-coin argument with special soundness, error
   `1/|challenge set|`) is `rewinding_knowledge_sound` in `KeyAttack/Witness_Extraction.thy`.
4. **Thm. 6 and 7 composition hypotheses.** `dummy_adversary_complete` takes the
   absorption equations (`absorb_real`, `absorb_ideal`) relating a composed environment to
   the real and ideal executions; `subprotocol_composition` takes UC emulation
   (`emul`) of the subprotocol as a premise. The paper assumes the UC theorem for these.
   In `CKKS_All_Adversaries.thy` the absorption equations are proved for the concrete
   protocol, so no hypothesis remains there.

## Findings about the paper

* **Thm. 8 / Thm. 9 (malicious receiver) are false** for the protocol as written:
  `R_CKKS` only checks `ek0 + s*ek1 = e_ek`, so a receiver may choose `ek1 = 0` and read
  `Eval`'s `c1`, which depends on `theta`. `paper_thm8_fails` shows that no simulator
  meets the claimed bound (slack at least 1/2 for `eps <= 5`).
  The repair takes ek1 from a common reference string.
* **Usefulness tail (App. D.6)**: the correct bound is `N exp(-eps a / (N tau))`, not
  `1/2 exp(...)`; `paper_usefulness_bound_fails` gives a counterexample (N = 1).
* **Thm. 5**: the concrete slack is `d1 (1 + e^(e1+e2)) + e^e1 dM`.
* **Rounding (App. D)**: with the plaintext semantics `m/q` of rescaling, `f` is not
  integral and `M = f + round(t)` does not match the protocol's output. This session uses
  repair (A): integral rescale semantics, so `f :: int list` (see `KeyAttack/Rounding_Mismatch.thy`;
  repair (B), `M = round(f + t)`, is in session `FHE_RoundNoise`).

## Build

```
isabelle build -d <AFP>/thys -d isabelle FHE_DPHE
```
Needs AFP `Differential_Privacy` and `Game_Based_Crypto`.

The instances (Theorem 1 for Hint-RLWE, concrete CKKS evaluation, and both together):
```
isabelle build -d <AFP>/thys -d isabelle FHE_DPHE_Inst
```
