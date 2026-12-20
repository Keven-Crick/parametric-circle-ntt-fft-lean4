# Parametric Radix-16 Prime-Field NTTs, Convolutions, and Circle-Domain FFTs in Pure Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25440585.svg)](https://doi.org/10.5281/zenodo.25440585)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-1B3B6F.svg)](lean-toolchain)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.0.0` (December 20, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25440585`](https://doi.org/10.5281/zenodo.25440585) (Concept DOI: [`10.5281/zenodo.25440584`](https://doi.org/10.5281/zenodo.25440584))  
**Paper:** [`paper/main.pdf`](paper/main.pdf)  
**Companion Release:** Extends [`table-free-prime-ntt-lean4`](https://doi.org/10.5281/zenodo.25428349) from fixed $N = 256$ to full parametric families in pure-`Init` `Lean 4.37.0` (zero `Mathlib`, zero `sorry`, zero `native_decide`).  
**Scope Disclaimer & Priority:** The circle-domain modules prove properties of a **lab-defined circle FFT, low-degree extension, and vanishing polynomial** on the standard twin-coset domain over $\mathbb{F}_{2^{31}-1}$; **no claim is made about the Circle-STARK protocol, FRI, Stwo, any external prover library, or hardware runtime**. **Priority is unassessed** (dated December 20, 2026 comparison).

---

## Dual-ISA Verified Families (`x86_64` + `aarch64`, Official `Lean 4.37.0`)

1. **Parametric Radix-16 Mersenne-31 Circle-Group DFT ($m \le 7$, $N = 16^m \le 2^{28}$):** Forward network (`fe9a9440…`), reversal inverse (`9770b02e…`), and dedicated conjugate-twiddle inverse (`26f498f9…`), plus dual-ISA executable differential cross-checks from $N = 16$ through $2^{20}$.
2. **Parametric Radix-16 BabyBear NTT & Convolutions ($m \le 6$, $N = 16^m \le 2^{24}$):** Forward, reversal, and dedicated inverse networks (`5a2bbae0…`), plus cyclic and negacyclic polynomial convolutions verified against dual-ISA schoolbook differentials.
3. **Parametric-$n$ Lab-Defined M31 Circle FFT ($n \le 29$), LDE, & Vanishing Polynomial:** Hypothesis-free standard twin-coset domain theorems (`goodC_std`, `fftStd_inv`, `fftStd_left`, `fftUStd_eq`, `D256_eq_std`, `pp.all` `b15c0bb0…`), low-degree extension (`0937fac2…`, 19-module fresh replay), and vanishing polynomial (`7fdcb7dc…`, 20-module fresh replay).

## Credits

Cooley & Tukey (*Math. Comp.* **19**, 1965, `doi:10.1090/S0025-5718-1965-0178586-1`); Haböck, Levit, & Papini (*Circle STARKs*, IACR ePrint 2024/278); de Moura & Ullrich (*CADE 28*, 2021, `doi:10.1007/978-3-030-79876-5_37`); Crick (`doi:10.5281/zenodo.25428349`).

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
lake build
```
