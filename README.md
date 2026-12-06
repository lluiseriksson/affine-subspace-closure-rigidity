# Elementary Affine-Line Closure Rigidity in $\mathbb{F}_q^n$, Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ Down to $q \ge 157$, $O(1)$-Constant Universal $\Theta(q^{-2})$ Breaking, and Conic Freiman–Kneser Structure

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**AIRR.SCIENCE Identifier:** `ARR-2026-6XG0C8JXNX9C18EY`  
**Live Paper:** `https://airr.science/papers/ARR-2026-6XG0C8JXNX9C18EY/`

## Overview

This repository contains the manuscript (`paper.tex`, `paper.pdf`), Computer Modern figure generator (`generate_figures.py`), zero-dependency constructive Lean 4.31.0 formalization (`Lean4/`), and dual AST-audited zero-float stdlib Python verifiers (`verify_zero_float.py`, `verify_independent.py`) for:

> **Lluis Eriksson**, *Elementary Affine-Line Closure Rigidity in $\mathbb{F}_q^n$, Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ Down to $q \ge 157$, $O(1)$-Constant Universal $\Theta(q^{-2})$ Breaking, and Conic Freiman–Kneser Structure* (2026).

### Main Results

1. **Theorem 1 (Elementary 10-Line Affine-Line Closure Rigidity with Zero $q^{-n}$ Error):**
   Eliminates Fourier analysis, Kneser's theorem, and Lagrange's subgroup index from full-line rigidity: the physical-space affine-line coverage score $p(z)$ obeys $p(z)(1 - p(z)) \le 2\eta_0$ for all $q \ge 4$ (and $p(z)(1 - 2\eta_0 - p(z)) \le 2\eta_0$ for $q = 3$). Whenever $\eta_0 < \frac{\sqrt{2} - 1}{4} \approx 0.10355$ ($q \ge 4$) or $\eta_0 < \frac{1}{15}$ ($q = 3$), $C^* = \{z : p(z) \ge r_+\}$ is an **exact** $\mathbb{F}_q$-affine subspace with $|A \triangle C^*|/|C^*| \le \frac{2 r_-}{2 - r_-}$ (and identically $\le \tilde{r}_- < \frac{1}{5}$ at $q = 3$), forcing $\lambda^*_q(n, d, 1, A) \le p_1(n, d)$ via a single uniform transverse-Markov bound.
2. **Theorem 2 (Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ Down to $q \ge 157$, All $d \ge 2$):**
   Slashes the exactness threshold by $31\times$–$47\times$ below `ARR-2026-77AHEGFZCG81ZB5M` ($> 2{,}000\times$ below `ARR-2026-12NAJK3WHW9HJVBS`), proving exact $\lambda^*_q(d, 1) = c_q(d, 0)$ (with global $L^1$ stability) for **every** finite dimension $d \ge 2$ and **every** prime power $q \ge 157$ (every prime $p \ge 157$, every square $q \ge 169$, every power of $2$ with $q \ge 256$), leaving only $48$ prime powers $3 \le q \le 151$ open.
3. **Theorem 3 ($O(1)$-Constant Universal $\Theta(q^{-2})$ Breaking Across All $q \ge 3$):**
   Resolves Open Problem 3 of `ARR-2026-77AHEGFZCG81ZB5M`: for every prime power $q \ge 3$, $\limsup_{d \to \infty} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{8 q^2}$ ($10\times$ sharper), $\sup_{d \ge 3} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{21 q^2}$ (and $\le 1 - \frac{1}{q} - \frac{1}{15 q^2}$ for $q = 3$ and every $q \ge 7, d \ge 3$), and $\sup_{d \ge 2} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{36 q^2}$ ($> 11\times$ sharper); moreover, $\sup_{d \ge 2} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{9 q^2}$ holds **purely analytically** for all $q \ge 11$ ($44\times$ sharper, requiring zero cubic certificates for $q \ge 11$).
4. **Theorem 4 (Exact $\mathbb{F}_q$-Conic Freiman–Kneser Theorem & $\eta_0 = \frac{1}{2}$ Phase Sharpness):**
   Every $\mathbb{F}_q^\times$-invariant cone $\Gamma \subseteq \mathbb{F}_q^n$ ($0 \in \Gamma$) with $\Gamma + \Gamma \neq \mathrm{Stab}(\Gamma + \Gamma)$ satisfies $|\Gamma + \Gamma| \ge (2 - \frac{1}{3 q - 2})|\Gamma|$, paired with the explicit punctured-line cone family attaining $q - 1 + \frac{2}{q} - \frac{1}{q^2}$ (proved sharp at $\frac{23}{9}$ over all $8{,}191$ cones in $\mathbb{F}_3^3$) and exact $2$-coset sharpness at $\eta_0 = \frac{1}{2}$.

## Reproducibility

```bash
# 1. Dual AST-audited zero-float stdlib Python verifiers
python3 verify_zero_float.py
python3 verify_independent.py

# 2. Constructive Lean 4.31.0 build & axiom audit (28 theorems: 18 [propext, Quot.sound] + 10 zero-axiom; 0 sorry, 0 warnings, 0 Classical.choice)
cd Lean4 && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
