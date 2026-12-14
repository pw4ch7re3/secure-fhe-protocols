# FHE_UC_RLWE

One theory, `CKKS_UC_RLWE.thy`. It joins two results that live in different sessions:

* `FHE_KeyAttack.CKKS_UC`: UC-style sender's privacy of the repaired CKKS protocol
  (reference string for `ek1`, witness encryption under a setup key, proof checked by `V`)
  for every adversary, with slack `e^eps * (adaptive Hint-RLWE advantage + soundness error)`;
* `FHE_DPHE_Inst.Hint_Instance`: Theorem 1 of the paper (session FHE_HintRLWE), which bounds
  the adaptive Hint-RLWE advantage for Gaussian hint distributions by an RLWE advantage plus
  a statistical term.

Results (locale `ckks_uc_rlwe`):

* `ckks_uc_sender_private_rlwe`: for every adversary corrupting the receiver there is a
  simulator, fixed before the environment, such that for every environment and every sender
  input both directions hold with slack
  `e^eps * (RLWE advantage of an explicit reduction + statistical term + soundness error)`;
* `ckks_uc_dp_prediction_rlwe`: the paper's Theorem 9 for this protocol.

Assumptions left: RLWE (as an advantage), the soundness error of the proof system (as a
quantity), a trusted setup, and the locale hypotheses of `ckks_dphe_rlwe` on public
parameters and on the relation (see `isabelle/DPHE_Inst`).

```
isabelle build -d <AFP>/thys -d isabelle FHE_UC_RLWE
```
