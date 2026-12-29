# H3QM_Rational_Fingerprinting

[![Verify Rational Fingerprinting (Python + Lean 4)](https://github.com/H3QM/H3QM_Rational_Fingerprinting/actions/workflows/ci.yml/badge.svg)](https://github.com/H3QM/H3QM_Rational_Fingerprinting/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25746753.svg)](https://doi.org/10.5281/zenodo.25746753)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.35.0--rc2-purple.svg)](lean-toolchain)

**Machine-Checked Rational Fingerprinting for Effective Field Theories: Over-Constrained Consistency Verification in Lean 4** (v2.2.0)

**Author:** Cosmo Chou (H3QM Lab · `cosmo@h3qm.org` · ORCID: [0009-0006-5048-1406](https://orcid.org/0009-0006-5048-1406))

---

## What Is This?

A lightweight, **model-agnostic**, zero-free-parameter verification framework for four-dimensional gravitational and matter effective field theories (EFTs). It **assumes no new physical theory** and strictly decouples **exact algebraic/rational consistency** from experimental falsification.

Three tightly coupled layers (all pure 7-bit ASCII):

| Layer | File | Role | Verification |
| :--- | :--- | :--- | :--- |
| **1. Truth Ledger** | `h3qm_master_params.json` | Single-source exact rational strings (`schema 2.2.0`) | SHA-256 `10a06688...412a5e86` |
| **2. Python Verifier** | `cap_verify_unified_pgt.py` | Zero-dependency `fractions.Fraction` suite + CLI (`--fingerprint`, `--json`) | **24/24 standalone** (`30/30` in-tree), 6 adversarial negative turnstiles, `< 10 ms` |
| **3. Lean 4 Kernel** | `UnifiedPGTLedger.lean` | **22 theorems**, exhaustive `#print axioms` audit, **0 `sorryAx`**, standard axioms only | SHA-256 `b8dbb580...cdef98a` |

---

## Quick Start (30 Seconds)

### 1. Run the zero-dependency Python verifier
Requires Python 3.9+ (stdlib only, no `pip install`):
```bash
python3 cap_verify_unified_pgt.py
# Or machine-readable CI output:
python3 cap_verify_unified_pgt.py --json
```
In standalone mode, Suite 6 (sibling-manuscript disk audit) auto-skips cleanly and reports `"mode": "standalone"`, `"checks_passed": 24`, `"checks_skipped": 6`.

### 2. Fingerprint your own EFT / BSM model
Pass `(nS, nV, nF)` as exact non-negative integers or fractions (real scalars, massless Abelian vectors, Dirac fermions; 1 Weyl fermion = `1/2`):
```bash
# Minimal dark sector: 1 real scalar + 1 dark photon (see examples/custom_bsm_model.json)
python3 cap_verify_unified_pgt.py --fingerprint 1 1 0

# Famous rank-2 mimic collision (broken by Delta g_*: 50 != 35)
python3 cap_verify_unified_pgt.py --fingerprint 48 1 0
python3 cap_verify_unified_pgt.py --fingerprint 0 0 10
```
Outputs exact `c_log_schw_mat`, `c_log_ext_rn_mat`, Weyl `(a, c, a/c)`, Hofman–Maldacena check, `Delta g_*`, late-thermal `Delta N_eff`, exact `M_inv` round-trip check, and a ready-to-paste Lean 4 theorem stub.

### 3. Verify the Lean 4 proof kernel locally
Pinned toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `@ "v4.35.0-rc2"`.
```bash
lake exe cache get
lake env lean UnifiedPGTLedger.lean
```
All 22 theorems compile with `0 Errors`, `0 Warnings`, and `0 sorryAx` (`hitchin_thorpe_k3_saturates` depends on zero axioms; `rohlin_spin_index_even` uses `[propext, Quot.sound]`; the remaining 20 use `[propext, Classical.choice, Quot.sound]`).

---

## Core Results Formalized (22 Theorems)

- **Rank-2 Mimic Kernel & Full-Rank-3 Lifting (`Module 1`)**: `(nS, nV, nF) -> (c_log^{Schw,mat}, c_log^{ext-RN,mat})` has rank 2 with parametric nullspace `span{(48, 1, -10)}` (`mimic_kernel_general`). Adjoining `Delta g_* = nS + 2 nV + (7/2) nF` yields `det M_{3x3} = +1/144` and an exact closed-form inverse with `nV = -6 c_S + (1/15) Delta g_*` (for free/minimally coupled IR matter with `n_{3/2}=0` and no 2-forms).
- **2-Form Hodge Duality Shift (`Module 1`)**: Exact local `a_4` heat-kernel shift for a massless 2-form `B_{mu nu}` (`a_B = -179/360`, `c_B = 1/120`, `Delta a = -1/2`, `c_log^{Schw,loc} = +91/90`, `c_log^{ext-RN,loc} = +179/180`, `Delta c_log^{loc} = +1` per `ln(A_H/G_N)`), with explicit zero-mode/edge-mode (Donnelly & Wall 2016, *PRD* 94, 104053) and non-Weyl-invariance caveats.
- **SUSY Multiplet Benchmarks (`Module 1`)**: Exact `(a, c, a/c)` for `N=1` chiral (`1/2`), `N=1` vector (`3/2`), `N=2` hyper (`1/2`), `N=2` vector (`5/4`), and `N=4` SYM (`1`).
- **Four Orthogonal Kill-Switch Modules (`Modules 2–5`)**: Cosmological `g_*` & Planck 2018 `Delta N_eff`, scheme-independent 1- and 2-loop Yang–Mills / Banks–Zaks RG & SM GUT betas, SM local & Witten `SU(2)_L` anomaly cancellation, quadratic-gravity `Weyl^2` (`-133/10`), Hayward/Bardeen regular cores, Rohlin's theorem, K3 spin-1/2 (`+2`) / spin-3/2 (`-42`) indices, and Hitchin–Thorpe K3 saturation (`2*chi = 3*|tau| = 48`).
- **Pure-GR Ensembles & Sen Conventions (`Bridge`)**: Microcanonical Schwarzschild (`77/90`) vs. Kerr (`167/90`, diff `1`), Majorana gravitino `360 alpha_{3/2} = -233/2`, and extremal-RN `nV_add = nV - 1` baseline (`-241/45`).

---

## Cryptographic Integrity (v2.2.0)

```text
b8dbb5803af5983f6ada42cbecbd5df3043378330f7e84504ba233b34cdef98a  UnifiedPGTLedger.lean
10a06688031a7a065bebb7bd7da70ff7a2f690bca026a256fa0eed03412a5e86  h3qm_master_params.json
043d717294677bfac6c93b173bcfb5e425eb338dbb7d65b08526226b2a6bfe28  cap_verify_unified_pgt.py
```

These hashes match verbatim the `anc/` ancillary suite accompanying the paper *"Machine-Checked Rational Fingerprinting for Effective Field Theories: Over-Constrained Consistency Verification in Lean 4"* (Cosmo Chou, H3QM Lab, 2026; Paper DOI: [10.5281/zenodo.25756145](https://doi.org/10.5281/zenodo.25756145)).

---

## Related Repository & License

- Related formalization repository under the same organization: [H3QM/Palomar_H3QM](https://github.com/H3QM/Palomar_H3QM) (kept strictly decoupled from this standalone tool).
- Released under the [MIT License](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
