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

## Explicit assumptions

Nothing is left as `sorry`, `oops` or `axiomatization`. The theorems take the following as
hypotheses (locale assumptions or theorem premises), and each appears in the statement:

1. **Adaptive Hint-RLWE** (`hint_game`, `hint_adv`). The bound is stated as
   `exp eps * hint_adv (red theta Z D)` for an explicit reduction `red`. Unlike the
   paper's Def. 2, the hint coefficients are chosen after seeing the uniform `a`, because
   the receiver picks its secret key after seeing the CRS. Whether this adaptive variant
   is as hard as standard Hint-RLWE is open.
2. **Error estimation** (`eval_correct`, `err_bound` in locale `ckks_dphe`). These
   stand for the paper's Thm. 2: the evaluated ciphertext decrypts to `f(theta, x) + e`
   with `||e||_inf <= tau`. The CKKS arithmetic that proves it is not formalized here.
   The thread "Discharge leftover assumptions" is building it (session FHE_CKKS). It notes
   that the paper's Lemmas 4-8 need no-wraparound side conditions (e.g.
   `||m+m'|| + E + E' < Q_l/2` for Add), and that Lemma 8's statement drops the `Err/q_l` term
   its own proof has.
3. **ZKAoK as its ideal functionality.** The receiver's proof of the relation
   `R_CKKS` is modelled by the sender seeing a witness `w` with `rel a st w`, so
   knowledge soundness is assumed perfect and extraction is free.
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

## Build

```
isabelle build -d <AFP>/thys -D isabelle      # or: -b FHE_DPHE
```
Needs AFP `Differential_Privacy` and `Game_Based_Crypto`.
