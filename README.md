# Certified Full-$Q_4$ Flag-Algebra Bounds for Generalized Turán Densities in the Hypercube

[![Verify Certificates and Lean 4 Proofs](https://github.com/lluiseriksson/hypercube-generalized-turan-q4/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/hypercube-generalized-turan-q4/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Main Results

We establish three certified full-$Q_4$ generalized hypercube Turán bounds improving Theorems 1, 5, and 6 of Axenovich–Benz–Offner–Tompkins (*Discrete Mathematics* 346, 2023) and the Balogh–Lidický flag-algebra bound:

| Density | Prior Best Bounds | New Certified Bounds (Full-$Q_4$ + AKS) | Finite-$n$ Thresholds |
| :--- | :--- | :--- | :--- |
| $\delta(Q_n, C_6, C_4)$ | $[1/32,\; 0.06875]$ (ABOT + Balogh–Lidický) | $\le \frac{97{,}111{,}099}{1{,}600{,}000{,}000} = 0.060694436875 < \frac{607}{10000} < \frac{1}{16}$ | $< 0.1625$ ($n \ge 8$), $< 0.06875$ ($n \ge 74$), $< 1/16$ ($n \ge 319$) |
| $\delta(Q_n, C_4, Q_3)$ | $[1/3,\; 2/3]$ (ABOT Thm. 1) | $\le \frac{737{,}762{,}249}{1{,}600{,}000{,}000} = 0.461101405625 < \frac{4612}{10000} < \frac{1}{2}$ | $< 2/3$ ($n \ge 14$), $< 1/2$ ($n \ge 63$) |
| $\delta(Q_n, C_6, Q_3)$ | $[1/24,\; 1 - \alpha\log(3)/24]$ (ABOT Thm. 5; elementary $[1/6,\; 1/2]$) | $\frac{25}{128} = 0.1953125 \le \delta \le \frac{8{,}530{,}839}{25{,}000{,}000} = 0.34123356 < \frac{7}{20}$ | $< 1/2$ ($n \ge 17$), $< 7/20$ ($n \ge 251$) |

## Verification

### 1. Dual AST-Audited Zero-Float Pure-Stdlib Python Verifiers
```bash
python3 verify/verify_zero_float.py
python3 verify/verify_cross_and_invariance.py
```
- Certificates (`113 KB` total, exact integer Gram factors $Q = D^{-1} R^\top R$, $D = 10^8$, $L_3 = 96$, $L_4 = 768$):
  - `certs/cert_c6_in_c4free.json` (`34,471` bytes, SHA-256 `9c36434b002d18eecbfbb3c7fab0a244779dcbb15795aeda8933df8969d4b62b`)
  - `certs/cert_c4_in_q3free.json` (`42,630` bytes, SHA-256 `691dac230fc8e13572095d925bbe132022b8522548514a4ce7d9009fdf86ccf4`)
  - `certs/cert_c6_in_q3free.json` (`35,882` bytes, SHA-256 `29796ab1b48650619b20c93b1de68414c4d77ee7f4741d2734e84d4da75e313d`)

### 2. Lean 4.31.0 Formalization (`HypercubeGenTuran/`)
Formalizes **23 theorems** with **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`):
```bash
lake exe cache get
lake build HypercubeGenTuran
lake env lean CheckAxioms.lean
```

## License
MIT License (see [LICENSE](LICENSE)).
