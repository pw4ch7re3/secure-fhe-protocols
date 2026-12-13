# FHE_HintRLWE: RLWE ⇒ Hint-RLWE (Theorem 1 of the reference paper)

Machine-checked proof of the reduction from RLWE to Hint-RLWE (Hwang–Min–Seo–Song,
ePrint 2025/382, Theorem 1, which cites [KLSS23, Thm 1]). Everything is proved in
Isabelle2026/AFP: no `sorry`, `oops` or `axiomatization`. The only assumption left is the
RLWE advantage of the reduction itself. Concrete security is used throughout.

```
isabelle build -d isabelle FHE_HintRLWE     # parent FHE_Base; also needs the AFP entry Fourier
```

## Main result (`Hint_RLWE.thm1`)

The setting is a finite commutative ring `'r` (R_q) with an additive reduction map
`emb : Z^N → R_q`. Widths are σ (the RLWE secret and error), σs and σe (the Hint-RLWE
secret and error), and σf and σg (the hint noises). Write `N = CARD('n)`. The adversary
picks the hint matrices (c_s, c_e) **adaptively**, after it sees the uniform `a`. Each
matrix must satisfy ‖C x‖ ≤ B ‖x‖, which is the condition `opbound`. If

    1/σs² + Bs²/σf² ≤ 1/(2σ²),   1/σe² + Be²/σg² ≤ 1/(2σ²),   0 < t,  2t² < σ²,  eps1 t ≤ 1

then

    Adv^{Hint-RLWE}(A) ≤ Adv^{RLWE_{σ,σ}}(red A) + 1 − ((1 − eps1 t)/(1 + eps1 t))^{2N}

where `eps1 t = 2 Σ_{m≥1} exp(−π t² m²)`. Hence `(1 + eps1 t)^N − 1 = ρ_{1/t}(Z^N \ 0)`,
which is the smoothing error ε of Z^N at t.

The hints are given over Z as `C s + f` and `C e + g`. This is at least as strong as hints
mod q, which are a post-processing of them.

## Theories

| Theory | Content |
|---|---|
| `Gauss_Poisson`, `Gauss_Fourier`, `Poisson_Gauss_Bound` | the periodic Gaussian θ(v) = Σ_k exp(−b(v+k)²), its Fourier coefficients (AFP `Fourier`) and **`rho_int_bound`**: \|Σ_k ρ_t(v+k) − t\| ≤ t·eps1 t (Poisson summation for the Gaussian) |
| `Lattice_Sums` | lattice sums over Z^n, **`LS_rhov_bounds`**: (t(1−ε1))^n ≤ Σ_{z∈Z^n} ρ_t(z+u) ≤ (t(1+ε1))^n |
| `Quad_Form` | quadratic forms, positive definiteness, the inverse of a pd matrix, lower eigenvalue bound |
| `NS_Smoothing` | **`ns_smoothing`**: if I − t²Q is pd, then L·Σ_z ρ_Q(z+w) ≤ U·Σ_z ρ_Q(z+v) for all shifts v, w. The proof writes ρ_Q as a continuous mixture of spherical Gaussians of width t, using Tonelli and translation invariance of Lebesgue measure |
| `DGauss` | discrete Gaussian `dgauss Q c` on Z^n with any pd precision Q; **domination** p ≥ α·q and **`dominates_bind_diff`**: any game run on p or on q differs by ≤ 1 − α; `dominates_ratio` |
| `Conv` | **`conv_dominates`**: D_{pI,0} + D_{Q2,μ} dominates D_{Qh,μ} with factor ((1−ε1)/(1+ε1))^n, where (pI)⁻¹ + Q2⁻¹ = Qh⁻¹. This is completing the square, then smoothing for pI + Q2 |
| `Hint_Cond` | **`joint_decomp`**: the law of (C s + f, s) equals hint first, then s ~ D_{Qh, μ(h)} with Qh = I/σs² + CᵀC/σf² |
| `Hint_Split` | Loewner-order bounds for inverses (via Cauchy–Schwarz). Q2 = (Qh⁻¹ − σ²I)⁻¹ exists, satisfies the convolution identity, and pI + Q2 ≤ 2pI; **`split_dominates`** |
| `Negacyclic` | **`nc_opbound`**: the matrix of multiplication by c in Z[X]/(X^N+1) has operator norm ≤ ‖c‖₁ (each X^k is a signed permutation); **`thm1_l1`**: Theorem 1 with the paper's hypothesis ‖c_s‖₁ ≤ Bs, ‖c_e‖₁ ≤ Be |
| `Hint_Boundary` | **`continuous_on_eps1`** (Weierstrass M-test), **`thm1_closed`** and **`thm1_l1_closed`**: Theorem 1 under 2t² ≤ σ², so t = σ/√2 is allowed |
| `Hint_Ring` | **`thm1_ring`**: Theorem 1 for the Hint-RLWE game with hints in R_q, written exactly like the DPHE formalization's `hint_game` (adversary picks ring coefficients after seeing a, coefficients failing `ok` are replaced by 0), under 2t² ≤ σ². Takes χ_i = emb(D_{σ_i}), `emb` additive and mapping the negacyclic product to ring multiplication, and `ok` bounding the ‖·‖₁ of fixed integer lifts. **`game_eq`**: the ring game equals the integer game for an adversary that maps its hints into R_q, so there is no extra loss |
| `Hint_RLWE` | the RLWE and adaptive Hint-RLWE games, the reduction, `uniform_eq` (the uniform case is reproduced exactly) and **`thm1`** |

## Differences from the paper's statement

* The paper allows σ = √2·η_ε(Z^N) and writes the loss as negl(λ). Here the loss is
  concrete. `thm1` needs t < σ/√2; `thm1_closed` (in `Hint_Boundary`) also allows the
  boundary t = σ/√2, by continuity of eps1 and a limit from the left.
* `thm1` takes the operator-norm bound ‖Cx‖ ≤ B‖x‖; `thm1_l1` (in `Negacyclic`) derives it from
  the paper's ‖c‖₁ ≤ B for negacyclic multiplication.
* `thm1` and `thm1_l1` use integer hints. `thm1_ring` (in `Hint_Ring`) gives the same bound for
  the ring game of the DPHE formalization, when its χ distributions are images of spherical
  discrete Gaussians and its `ok` check implies ‖lift c_s‖₁ ≤ Bs and ‖lift c_e‖₁ ≤ Be.
