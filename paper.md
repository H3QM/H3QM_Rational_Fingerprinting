---
title: 'H3QM_Rational_Fingerprinting: Over-Constrained Exact-Rational and Lean 4 Verification for Effective Field Theories'
tags:
  - Python
  - Lean 4
  - formal verification
  - effective field theory
  - mathematical software
  - black-hole entropy
authors:
  - name: Cosmo Chou
    orcid: 0009-0006-5048-1406
    affiliation: 1
affiliations:
  - name: H3QM Lab
    index: 1
date: 29 December 2026
bibliography: paper.bib
---

# Summary

`H3QM_Rational_Fingerprinting` is an open-source, pure-ASCII verification suite for four-dimensional effective field theories (EFTs) that combines an exact-rational Python CLI (`cap_verify_unified_pgt.py`) with a machine-checked Lean 4 kernel (`UnifiedPGTLedger.lean`) driven by a single versioned JSON ledger (`h3qm_master_params.json`) [@chou2026rfsw; @chou2026rf]. Given the light massless field content $(n_S, n_V, n_F)$ of a candidate EFT---real scalars, massless Abelian or non-Abelian gauge vectors, and Dirac fermions---the software computes exact rational heat-kernel, Weyl-anomaly, black-hole logarithmic-entropy, and cosmological relativistic-species invariants, checks conformal collider bounds, and round-trip inverts the resulting fingerprint back to the underlying multiplet counts.

The package targets theoretical physicists, phenomenologists, and formal-methods researchers who need reproducible, zero-floating-point consistency checks across quantum gravity, beyond-the-Standard-Model (BSM) model building, and mathematical physics. Version 2.2.0 ships with zero external Python dependencies, a pinned Lean 4 toolchain (`leanprover/lean4:v4.35.0-rc2`) [@demoura2021], a `lake-manifest.json` lockfile, and continuous integration that enforces axiom-clean proofs alongside sub-10-millisecond standalone CLI audits.

# Statement of need

Quantitative checks of four-dimensional EFT consistency rely on exact rational numbers: Weyl trace-anomaly coefficients $(a, c)$ [@duff1994], one-loop logarithmic corrections $c_{\log}$ to Schwarzschild and extremal Reissner-Nordstrom black-hole entropy [@sen2012; @sen2013], Hofman-Maldacena conformal collider ratios $a/c \in [1/3, 31/18]$ [@hofman2008], anomaly-cancellation sums, two-loop renormalization-group fixed points, and topological index identities. In routine research workflows, these rational coefficients are scattered across papers with conflicting normalization conventions, copied manually into ad hoc scripts, or evaluated in floating-point arithmetic where exact cancellations and linear degeneracies can be obscured.

Existing high-energy physics software addresses complementary parts of this landscape. Global-fit and phenomenology frameworks such as GAMBIT, smelli, and HEPfit excel at likelihood scans, flavor observables, and electroweak precision fits in floating-point arithmetic, rather than exact algebraic identity certification or theorem proving. On the formal-verification side, `HepLean` [@toobysmith2024heplean] and its successor `PhysLean` [@toobysmith2024physlean] formalize core high-energy physics definitions, index notation, and Standard Model structures in Lean 4, providing general foundational libraries rather than a lightweight, dual-verified CLI fingerprinting engine tied to a portable JSON parameter ledger.

`H3QM_Rational_Fingerprinting` fills this gap by coupling an exact `fractions.Fraction` Python verifier with a self-contained Lean 4 proof artifact that independently certifies every rational identity without `sorryAx` or custom axioms. In particular, the suite exposes and resolves a subtle algebraic degeneracy in black-hole logarithmic entropy: any two EFTs differing along the rank-1 mimic kernel $\mathrm{span}\{(48, 1, -10)\}$---where 48 real scalars plus 1 Maxwell vector mimic 10 Dirac fermions---share identical values across all six Weyl-anomaly, black-hole entropy, and entanglement-entropy traces, requiring an orthogonal cosmological observable ($\Delta g_*$) to restore unique species identifiability [@chou2026rf].

# Software design and features

The repository is organized into three pure-ASCII layers synchronized through a shared schema (`2.2.0`):

1. **Master parameter ledger (`h3qm_master_params.json`)**: A 6.4 KB human-readable JSON specification storing exact numerator/denominator rational tables for spin-0, spin-1/2, spin-1, and 2-form fields, microcanonical pure-gravity entropy coefficients, supersymmetric multiplet benchmarks, two-loop $\mathrm{SU}(3)$ beta-function constants, Standard Model anomaly counts, and K3 topological invariants.
2. **Zero-dependency Python CLI (`cap_verify_unified_pgt.py`)**: Uses only the Python 3 standard library (`fractions.Fraction`, `json`, `argparse`) to execute 24 standalone checks (30 when optional in-tree manuscript sources are present) plus 6 adversarial negative turnstiles that verify deliberate perturbations fail deterministically. It exposes `--json` for machine-readable CI reporting and `--fingerprint n_S n_V n_F` for interactive BSM model auditing, completing the full standalone suite in under 10 ms (0.743 ms measured locally).
3. **Lean 4 formal kernel (`UnifiedPGTLedger.lean`)**: Contains 22 machine-checked theorems compiled under `leanprover/lean4:v4.35.0-rc2` [@demoura2021] with an exhaustive `#print axioms` audit confirming zero `sorryAx` and dependence solely on a subset of the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

Across both the Python and Lean 4 layers, the software verifies nine mathematically linked domains:

- **Over-constrained EFT fingerprinting and exact inversion**: Proves that the $6 \times 3$ Weyl/black-hole/entanglement trace map has rank 2 with kernel $\mathrm{span}\{(48, 1, -10)\}$, and that adjoining $\Delta g_*$ yields a full-rank $3 \times 3$ bijection with determinant $\det M_{3\times 3} = +1/144$ and closed-form inverse $n_V = -6\, c_{\log}^{\mathrm{Schw,mat}} + \frac{1}{15}\Delta g_*$.
- **Quantum 2-form Hodge-duality shift**: Certifies the local Seeley-DeWitt $a_4$ shift for a massless antisymmetric 2-form $B_{\mu\nu}$ relative to a real scalar, $a_B = -179/360$ ($\Delta a = -1/2$, $\Delta c_{\log}^{\mathrm{loc}} = +1$), with an explicit caveat excluding the $b_2 = 1$ harmonic zero mode on $S^2$ and horizon edge modes [@duff1980; @donnelly2016], and notes that the resulting non-Weyl-invariant ratio $a_B/c_B = -179/3$ does not violate the Hofman-Maldacena CFT bounds $[1/3, 31/18]$ [@hofman2008].
- **Supersymmetry, gravity, cosmology, gauge, and topology benchmarks**: Verifies $\mathcal{N}=1, 2, 4$ supersymmetric multiplet $(a, c)$ tables; pure-GR microcanonical Schwarzschild ($77/90$) versus Kerr ($167/90$, difference $1$) logarithmic coefficients [@sen2013]; late-thermal cosmological $\Delta N_{\mathrm{eff}}$ shifts ($4/7$ and $8/7 > 3/10$); two-loop $\mathrm{SU}(3)$ Yang-Mills and Banks-Zaks fixed points ($a_*(16) = 1/302$); Standard Model local and Witten $\mathrm{SU}(2)_L$ anomaly cancellation; quadratic-gravity $\mathrm{Weyl}^2$ running ($\beta_\lambda = -133/10$); and K3 Rohlin/Hitchin-Thorpe invariants ($\chi = 24$, $\tau = -16$, $\mathrm{ind}(D) = +2$, $\mathrm{ind}(D_{3/2}) = -42$, $2\chi = 3|\tau| = 48$).

# Example usage

Users can run the full standalone exact-rational verification suite or fingerprint a custom BSM sector (for example, one real scalar and one massless dark-photon vector, matching `examples/custom_bsm_model.json`) directly from the repository root without installing third-party Python packages:

```bash
# Run all 24 standalone exact-rational checks in machine-readable JSON mode
python3 cap_verify_unified_pgt.py --json

# Fingerprint a custom BSM dark sector: n_S=1 scalar, n_V=1 vector, n_F=0 Dirac fermions
python3 cap_verify_unified_pgt.py --fingerprint 1 1 0
```

The `--json` command exits with status `0` and reports `24/24` passing checks (with 6 optional in-tree manuscript checks skipped when run standalone). The `--fingerprint 1 1 0` command returns exact rational invariants---`c_log_schw_mat: -2/15`, `c_log_ext_rn_mat: -7/20`, `Weyl (a, c, a/c): (7/40, 13/120, 21/13)`, `HM_bounds_ok [1/3,31/18]: True`, `delta_g_star: 3`, and `delta_neff_late_thermal: 12/7` (exceeding the Planck 2018 95% CL upper bound `3/10`)---verifies the inverse map round-trip (`M_inv round-trip check: PASS -> ('1', '1', '0')`), and prints a ready-to-compile Lean 4 theorem stub for formal archival. Running `lake build` in the same directory independently machine-checks all 22 theorems in `UnifiedPGTLedger.lean`.

# Acknowledgements

The author thanks the Lean 4 community for developing and maintaining the Lean theorem prover and Lake build system, and the authors of the heat-kernel, Weyl-anomaly, and black-hole entropy literature whose exact coefficients form the reference benchmarks of this verification ledger. Large language model assistance was used solely for prose editing and software boilerplate; every mathematical identity and code assertion is independently verified by the deterministic Python `fractions.Fraction` suite and the Lean 4 kernel.

# References
