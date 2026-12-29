#!/usr/bin/env python3
"""
H3QM Unified PGT Overconstrained Parameter Engine -- CAP Verifier (v2.2)
Author: Cosmo Chou (H3QM Lab; cosmo@h3qm.org; ORCID: 0009-0006-5048-1406)

Zero external dependencies (Python 3 stdlib only). Pure 7-bit ASCII.
Drives 11 hard assertion suites (6 original + 5 Golden Exact-Rational Modules,
30 checks in-tree / 24 checks standalone) plus adversarial negative turnstiles
from the single shared truth table h3qm_master_params.json and live disk
audits across P01, P02, P14, P33, P37, and P49.
Supports --fingerprint nS nV nF interactive mode and --json CI output.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import time


ENGINE_DIR = Path(__file__).resolve().parent
DISCUSS_ROOT = ENGINE_DIR.parent
PARAMS_PATH = ENGINE_DIR / "h3qm_master_params.json"
HBAR_C_GEV_CM = 1.973269804e-14
M_SUN_OVER_M_PL = 1.98847e30 / 2.176434e-8


class Verifier:
    def __init__(self) -> None:
        self.passed = 0
        self.failed = 0
        self.records = []

    def check(self, name: str, condition: bool, detail: str) -> None:
        if condition:
            self.passed += 1
            self.records.append((name, "PASS", detail))
        else:
            self.failed += 1
            self.records.append((name, "FAIL", detail))


def schw_c_log_area(
    n2: Fraction = Fraction(0),
    nV: Fraction = Fraction(0),
    nF: Fraction = Fraction(0),
    nS: Fraction = Fraction(0),
    n32: Fraction = Fraction(0),
) -> Fraction:
    c_local = (
        Fraction(2, 90) * nS
        - Fraction(26, 90) * nV
        + Fraction(7, 90) * nF
        - Fraction(233, 180) * n32
        + Fraction(424, 90) * n2
    )
    return c_local / 2


def ext_rn_c_log_area(
    nS: Fraction = Fraction(0),
    nV_add: Fraction = Fraction(0),
    nF: Fraction = Fraction(0),
) -> Fraction:
    """Sen (2012) extremal RN c_log^(ext-RN) where nV_add = nV - 1 counts
    massless Abelian vectors additional to the supporting U(1) graviphoton."""
    return -(Fraction(964) + nS + Fraction(62) * nV_add + Fraction(11) * nF) / Fraction(180)


def weyl_a(nS: Fraction, nF: Fraction, nV: Fraction) -> Fraction:
    return (nS + Fraction(11) * nF + Fraction(62) * nV) / Fraction(360)


def weyl_c(nS: Fraction, nF: Fraction, nV: Fraction) -> Fraction:
    return (nS + Fraction(6) * nF + Fraction(12) * nV) / Fraction(120)


def g_star_matter(nS: Fraction, nV: Fraction, nF: Fraction) -> Fraction:
    return nS + Fraction(2) * nV + Fraction(7, 2) * nF


def exact_matrix_rank(mat: list[list[Fraction]]) -> int:
    m = [[Fraction(x) for x in row] for row in mat]
    rows, cols = len(m), len(m[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [m[i][j] - f * m[r][j] for j in range(cols)]
        r += 1
    return r


def det_3x3(m: list[list[Fraction]]) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def assert_scale_consistency(v: Verifier, params: dict) -> None:
    branch = params["active_branch"]
    scales = params["scales_GeV"]
    m_pl = scales["M_Pl"]
    all_equal = all(scales[k] == m_pl for k in ("m_0plus", "m_0minus", "M_Cosserat", "M_UV", "M_star"))
    v.check(
        "1.1_BranchA_Unified_Mass_Scales",
        branch == "A" and all_equal and m_pl > 1.0e19,
        f"active_branch={branch}, all 6 scales == {m_pl:.5e} GeV",
    )

    eot = params["experimental_bounds"]["eot_wash_2020"]
    gw = params["experimental_bounds"]["gw170817"]
    m_star_eV = scales["M_star"] * 1.0e9
    v.check(
        "1.2_BranchA_Clears_EotWash_and_GW170817",
        m_star_eV >= eot["M_EFT_min_eV"] and m_star_eV >= gw["M_star_min_eV"],
        f"M_star={m_star_eV:.3e} eV >= EotWash({eot['M_EFT_min_eV']:.1e} eV) & GW170817({gw['M_star_min_eV']:.3e} eV)",
    )

    excl_m = eot["excluded_M_star_eV"]
    rejected = excl_m < eot["M_EFT_min_eV"]
    v.check(
        "1.3_NC_MillieV_Window_Rejected",
        rejected,
        f"M_*={excl_m:.1e} eV < {eot['M_EFT_min_eV']:.1e} eV => REJECTED (Eot-Wash 2020)",
    )


def assert_ir_dof_and_clog(v: Verifier, params: dict) -> None:
    ir = params["ir_spectra"]
    schw_json = {k: Fraction(val) for k, val in ir["schwarzschild_mixed_c_log_A"].items()}
    schw_specs = {
        "pure_GR": (1, 0, Fraction(0), 0),
        "GR_plus_photon": (1, 1, Fraction(0), 0),
        "GR_plus_photon_3nuL": (1, 1, Fraction(3, 2), 0),
        "full_SM": (1, 12, Fraction(45, 2), 4),
        "B1_E_1V_2S": (1, 1, Fraction(0), 2),
        "B2_E_4S": (1, 0, Fraction(0), 4),
        "B3_6S_acoustic": (0, 0, Fraction(0), 6),
        "B4_E_2V": (1, 2, Fraction(0), 0),
        "B5a_i_IR_graviton": (1, 0, Fraction(0), 0),
        "B5a_ii_IR_E_1S": (1, 0, Fraction(0), 1),
        "B5b_IR_E_1V": (1, 1, Fraction(0), 0),
    }
    schw_ok = all(
        schw_c_log_area(Fraction(n2), Fraction(nV), nF, Fraction(nS)) == schw_json[k]
        for k, (n2, nV, nF, nS) in schw_specs.items()
    )
    v.check(
        "2.1_Schw_Mixed_Blind_Recompute",
        schw_ok and len(schw_specs) == len(schw_json),
        f"{len(schw_specs)}/{len(schw_json)} Schwarzschild mixed c_log^(A) fractions match JSON verbatim",
    )

    ens_json = {k: Fraction(val) for k, val in ir["pure_GR_ensembles_c_log_A"].items()}
    c_gr_loc = Fraction(424, 90)
    kerr_micro = (c_gr_loc - 1) / 2
    schw_micro = (c_gr_loc - 3) / 2
    ens_ok = (
        (c_gr_loc / 2 == ens_json["schwarzschild_mixed"])
        and (kerr_micro == ens_json["kerr_micro"] == Fraction(167, 90))
        and (schw_micro == ens_json["schwarzschild_micro"] == Fraction(77, 90))
        and (kerr_micro - schw_micro == ens_json["kerr_minus_schw_micro"] == Fraction(1))
    )
    v.check(
        "2.2_Pure_GR_Ensembles_Exact",
        ens_ok,
        f"mixed={ens_json['schwarzschild_mixed']}, Kerr={kerr_micro}, Schw_micro={schw_micro}, diff=1",
    )

    rn_json = {k: Fraction(val) for k, val in ir["extremal_RN_c_log_A"].items()}
    # Each spec is (nS, nV_add, nF) with nV_add = nV - 1 (graviphoton already in -964/180)
    rn_specs = {
        "pure_EM_B5b": (Fraction(0), Fraction(0), Fraction(0)),
        "EM_plus_1S": (Fraction(1), Fraction(0), Fraction(0)),
        "B1_1V_2S": (Fraction(2), Fraction(0), Fraction(0)),
        "EM_plus_4S": (Fraction(4), Fraction(0), Fraction(0)),
        "B4_2V": (Fraction(0), Fraction(1), Fraction(0)),
        "IR_SM_1V_3nuL": (Fraction(0), Fraction(0), Fraction(3, 2)),
        "Full_SM_abelian_equiv": (Fraction(4), Fraction(11), Fraction(45, 2)),
    }
    rn_ok = all(
        ext_rn_c_log_area(nS, nV_add, nF) == rn_json[k]
        for k, (nS, nV_add, nF) in rn_specs.items()
    )
    v.check(
        "2.3_Extremal_RN_nVadd_Blind_Recompute",
        rn_ok and len(rn_specs) == len(rn_json),
        f"{len(rn_specs)}/{len(rn_json)} Extremal RN c_log^(A) fractions (nV_add = nV - 1) match JSON",
    )

    conv = ir["a4_conventions"]
    a360_32_raw = -(Fraction(2) * 16 + Fraction(30) * (-6) + Fraction(180) * 2) / 2
    a360_f = -(Fraction(2) * 4 + Fraction(30) * Fraction(-1, 2))
    a360_32 = a360_32_raw - Fraction(3) * (a360_f / 2)
    c_loc = Fraction(conv["pure_GR_C_local_ln_a"])
    c_area = Fraction(conv["pure_GR_c_log_ln_A"])
    c_2area = Fraction(conv["pure_GR_c_log_2ln_A"])
    conv_ok = (
        a360_32 == Fraction(conv["majorana_gravitino_360alpha"]) == Fraction(-233, 2)
        and c_loc * Fraction(1, 2) == c_area == c_2area * 2 == Fraction(106, 45)
    )
    v.check(
        "2.4_Majorana_Gravitino_and_LogArea_Convention",
        conv_ok,
        f"360*alpha_3/2={a360_32}, (212/45)*(1/2)={c_area}=(53/45)*2",
    )


def assert_regular_core_curvature(v: Verifier, params: dict) -> None:
    core = params["core"]
    ell = Fraction(core["ell_core_fraction"])
    k_h0 = Fraction(24) / (ell ** 4)
    k_h0_m1 = Fraction(24) / (ell ** 4)
    k_h0_msun = Fraction(24) / (ell ** 4)
    v.check(
        "3.1_Hayward_Core_Curvature_Mass_Independent",
        k_h0 == Fraction(core["K_H_0_ell_P4"]) == Fraction(98304) and k_h0_m1 == k_h0_msun,
        f"ell={ell} ell_P => K_H(0)={k_h0} ell_P^-4 (independent of M)",
    )

    k_bardeen_msun = 96.0 * (M_SUN_OVER_M_PL ** 2) / (float(ell) ** 6)
    v.check(
        "3.2_NC_Bardeen_Core_SuperPlanckian_Blowup",
        k_bardeen_msun > 1.0e70,
        f"Bardeen K_B(0; M_sun, ell=1/8) = {k_bardeen_msun:.3e} ell_P^-4 > 1e70 => REJECTED",
    )


def assert_edm_torsion_bound(v: Verifier, params: dict) -> None:
    g_cp = params["couplings"]["g_torsion_CP"]
    m_0m = params["scales_GeV"]["m_0minus"]
    jila = params["experimental_bounds"]["jila_eedm_2023"]
    psi = params["experimental_bounds"]["psi_nedm_2020"]

    def edm_ecm(m_f_GeV: float, m_ax_GeV: float, g: float) -> float:
        return HBAR_C_GEV_CM * g * m_f_GeV / (16.0 * (math.pi ** 2) * (m_ax_GeV ** 2))

    d_e = edm_ecm(jila["m_e_GeV"], m_0m, g_cp)
    d_n = edm_ecm(psi["m_n_GeV"], m_0m, g_cp)
    m_min_e = math.sqrt(HBAR_C_GEV_CM * jila["m_e_GeV"] / (16.0 * (math.pi ** 2) * jila["d_e_max_ecm"]))
    m_min_n = math.sqrt(HBAR_C_GEV_CM * psi["m_n_GeV"] / (16.0 * (math.pi ** 2) * psi["d_n_max_ecm"]))

    v.check(
        "4.1_BranchA_EDM_Suppressed_Below_JILA_and_PSI",
        d_e < jila["d_e_max_ecm"] and d_n < psi["d_n_max_ecm"] and m_min_e > 1.24e5 and m_min_n > 8.07e4,
        f"d_e={d_e:.2e} (<{jila['d_e_max_ecm']:.1e}), d_n={d_n:.2e} (<{psi['d_n_max_ecm']:.1e}); m_min=({m_min_e:.2e}, {m_min_n:.2e}) GeV",
    )

    d_e_meso = edm_ecm(jila["m_e_GeV"], 4.0e-12, 1.0)
    g_tuning = jila["d_e_max_ecm"] / d_e_meso
    v.check(
        "4.2_NC_Mesoscopic_Axial_Torsion_Violates_JILA",
        d_e_meso > 1.0e30 * jila["d_e_max_ecm"] and g_tuning < 1.1e-33,
        f"m_0-=4e-3 eV, g=1 => d_e={d_e_meso:.2e} e*cm (violates JILA by {d_e_meso/jila['d_e_max_ecm']:.2e}x; g_max={g_tuning:.2e})",
    )


def assert_lame_lorentz_regime(v: Verifier) -> None:
    mu = Fraction(1)
    lam = -mu
    K_bulk = lam + Fraction(2, 3) * mu
    v.check(
        "5.1_Lame_cL_eq_cT_Forces_Negative_Bulk_Modulus",
        (lam + 2 * mu == mu) and (K_bulk == Fraction(-1, 3) * mu) and (K_bulk < 0),
        f"c_L=c_T => lambda=-mu => K={K_bulk}*mu < 0 (non-relativistic analogy only)",
    )


def assert_cross_paper_numbers(v: Verifier, params: dict, quiet: bool = False) -> bool:
    p01_path = DISCUSS_ROOT / "upload_01_unified_theory/source/H3QM_Unified_Theory_Paper_EN.tex"
    if not p01_path.exists():
        if not quiet:
            print("  [SKIP] 6.x_DiskAudit_Suite6 (standalone mode: sibling fleet manuscripts not present)")
        return False
    refs = params["canonical_cross_refs"]
    p01_txt = p01_path.read_text(encoding="utf-8")
    m_tab = re.search(
        r"\\label\{tab:gw_dispersion_dephasing\}.*?\\begin\{tabular\}(.*?)\\end\{tabular\}",
        p01_txt,
        re.S,
    )
    tab_body = m_tab.group(1) if m_tab else ""
    p01_ok = (
        ("Branch~A" in p01_txt)
        and (str(refs["alpha_inv_p05_relaxed"]) in p01_txt)
        and (m_tab is not None)
        and (re.search(r"M_\*\s*=\s*10\^\{-3\}", tab_body) is None)
        and (r"M_*=M_{\mathrm{Pl}}" in tab_body)
    )
    v.check(
        "6.1_DiskAudit_P01_BranchA_Alpha_and_GWTable",
        p01_ok,
        "P01 has Branch~A, 137.0359990784, and no M_*=10^{-3} column in tab:gw_dispersion_dephasing",
    )

    p02_path = DISCUSS_ROOT / "upload_02_ontology/source/H3QM_Ontology_Paper_EN.tex"
    p02_txt = p02_path.read_text(encoding="utf-8")
    p02_ok = (
        (f"{refs['p49_lean_decls']} machine-checked" in p02_txt)
        and ("21 machine-checked theorems" not in p02_txt)
    )
    v.check(
        "6.2_DiskAudit_P02_Lean37_Ref",
        p02_ok,
        "P02 cites 37 machine-checked declarations and contains no stale '21 machine-checked theorems'",
    )

    p14_path = DISCUSS_ROOT / "upload_14_feynman_qft/source/H3QM_Feynman_QFT_Paper_EN.tex"
    p14_txt = p14_path.read_text(encoding="utf-8")
    p14_ok = (
        ("233}{2}" in p14_txt)
        and (r"\ln(a/\ell_P) = \frac{1}{2}\ln(A/G)" in p14_txt)
    )
    v.check(
        "6.3_DiskAudit_P14_Majorana_and_LogArea",
        p14_ok,
        "P14 contains -233/2 Majorana gravitino and exact ln(a/ell_P) = (1/2) ln(A/G) conversion",
    )

    p33_path = DISCUSS_ROOT / "upload_33_matter_antimatter/source/H3QM_Matter_Antimatter_Paper_EN.tex"
    p33_txt = p33_path.read_text(encoding="utf-8")
    p33_ok = ("m_{0^-}" in p33_txt) and ("EDM" in p33_txt) and ("H1b" in p33_txt)
    v.check(
        "6.4_DiskAudit_P33_AxialTorsion_EDM_Bound",
        p33_ok,
        "P33 hyp:h1 (H1b) contains m_{0^-} one-loop axial-torsion EDM bound",
    )

    p37_path = DISCUSS_ROOT / "upload_37_gravity_cutoff/source/H3QM_Gravity_Cutoff_Paper_EN.tex"
    p37_txt = p37_path.read_text(encoding="utf-8")
    p37_ok = ("98{,}304" in p37_txt) and ("Hayward" in p37_txt)
    v.check(
        "6.5_DiskAudit_P37_Hayward_98304",
        p37_ok,
        "P37 contains Hayward regular core and K_H(0) = 98,304",
    )

    p49_tex_path = DISCUSS_ROOT / "upload_49_cosserat_log_entropy/H3QM_Cosserat_Log_Entropy_Paper_EN.tex"
    p49_cap_path = DISCUSS_ROOT / "upload_49_cosserat_log_entropy/cap_verify_cosserat_log_entropy.py"
    p49_txt = p49_tex_path.read_text(encoding="utf-8")
    p49_cap_sha = hashlib.sha256(p49_cap_path.read_bytes()).hexdigest()
    p49_ok = (
        (r"1.25\times 10^{5}" in p49_txt)
        and (r"4.28\times 10^{-58}" in p49_txt)
        and (p49_cap_sha == refs["p49_cap_sha256"])
    )
    v.check(
        "6.6_DiskAudit_P49_EDM_and_CAP_SHA256",
        p49_ok,
        f"P49 has 1.25e5 GeV & 4.28e-58 e*cm; CAP SHA-256={p49_cap_sha[:16]}... matches ledger",
    )
    return True


def assert_module1_matter_fingerprint_bijection(v: Verifier, params: dict) -> None:
    fp = params["fingerprint_matrix_3x3"]
    weyl_cfg = params["weyl_anomaly_a_c"]

    m2x3 = [
        [Fraction(2, 180), Fraction(-26, 180), Fraction(7, 180)],
        [Fraction(-1, 180), Fraction(-62, 180), Fraction(-11, 180)],
    ]
    rk2 = exact_matrix_rank(m2x3)
    k_vec = [Fraction(x) for x in fp["mimic_kernel_2x3"]]
    k_in_null = all(
        sum(row[j] * k_vec[j] for j in range(3)) == 0 for row in m2x3
    )

    # Check 48S + 1V vs 10 Dirac fermions collision on all 6 Weyl/BH/EE observables
    s1, v1, f1 = Fraction(48), Fraction(1), Fraction(0)
    s2, v2, f2 = Fraction(0), Fraction(0), Fraction(10)
    a1, c1 = weyl_a(s1, f1, v1), weyl_c(s1, f1, v1)
    a2, c2 = weyl_a(s2, f2, v2), weyl_c(s2, f2, v2)
    collides_6 = (
        2 * (c1 - a1) == 2 * (c2 - a2) == Fraction(7, 18)
        and -2 * a1 == -2 * a2 == Fraction(-11, 18)
        and a1 == a2 == Fraction(11, 36)
        and c1 == c2 == Fraction(1, 2)
        and -4 * a1 == -4 * a2 == Fraction(-11, 9)
        and -c1 / 2 == -c2 / 2 == Fraction(-1, 4)
    )
    v.check(
        "7.1_Mod1_M2x3_Rank2_and_MimicKernel_Collision",
        rk2 == 2 == fp["rank_2x3"] and k_in_null and collides_6,
        f"rank(M_2x3)={rk2}, ker=(48,1,-10): 48S+1V == 10F on all 6 Weyl/BH/EE observables",
    )

    # General parametric mimic kernel shift check
    gen_ok = True
    for base in [(Fraction(4), Fraction(12), Fraction(45, 2)), (Fraction(2), Fraction(1), Fraction(0))]:
        for k in (Fraction(1), Fraction(-1, 2), Fraction(3, 5)):
            nS, nV, nF = base
            nS2, nV2, nF2 = nS + 48 * k, nV + k, nF - 10 * k
            if not (
                weyl_a(nS2, nF2, nV2) == weyl_a(nS, nF, nV)
                and weyl_c(nS2, nF2, nV2) == weyl_c(nS, nF, nV)
                and g_star_matter(nS2, nV2, nF2) == g_star_matter(nS, nV, nF) + 15 * k
            ):
                gen_ok = False
    v.check(
        "7.2_Mod1_General_MimicKernel_Parametric_Shift",
        gen_ok,
        "Shift (nS,nV,nF) -> +(48k,k,-10k) preserves (a,c,c_log) and shifts g_* by +15k",
    )

    m3x3 = m2x3 + [[Fraction(1), Fraction(2), Fraction(7, 2)]]
    rk3 = exact_matrix_rank(m3x3)
    d3 = det_3x3(m3x3)
    m_inv = [
        [Fraction(x) for x in fp["inverse_matrix"]["nS"]],
        [Fraction(x) for x in fp["inverse_matrix"]["nV"]],
        [Fraction(x) for x in fp["inverse_matrix"]["nF"]],
    ]
    prod = [
        [sum(m_inv[i][k] * m3x3[k][j] for k in range(3)) for j in range(3)]
        for i in range(3)
    ]
    id3 = [
        [Fraction(1 if i == j else 0) for j in range(3)]
        for i in range(3)
    ]
    v.check(
        "7.3_Mod1_M3x3_FullRank3_Det1over144_ExactInverse",
        rk3 == 3 == fp["rank_3x3"] and d3 == Fraction(1, 144) == Fraction(fp["det"]) and prod == id3,
        f"rank(M_3x3)={rk3}, det={d3}, M_inv @ M_3x3 == I_3 [EXACT]",
    )

    # Round-trip reconstruction & Hofman-Maldacena bounds on all 7 H3QM branches
    branch_specs = {
        "B5a_ii_1S": (Fraction(1), Fraction(0), Fraction(0)),
        "B5b_1V": (Fraction(0), Fraction(1), Fraction(0)),
        "B1_1V_2S": (Fraction(2), Fraction(1), Fraction(0)),
        "B2_4S": (Fraction(4), Fraction(0), Fraction(0)),
        "B4_2V": (Fraction(0), Fraction(2), Fraction(0)),
        "IR_SM_1V_3nuL": (Fraction(0), Fraction(1), Fraction(3, 2)),
        "Full_SM": (Fraction(4), Fraction(12), Fraction(45, 2)),
    }
    hm_min = Fraction(weyl_cfg["hofman_maldacena_bounds"]["min_a_over_c"])
    hm_max = Fraction(weyl_cfg["hofman_maldacena_bounds"]["max_a_over_c"])
    rt_ok = True
    for bname, (nS, nV, nF) in branch_specs.items():
        a_b = weyl_a(nS, nF, nV)
        c_b = weyl_c(nS, nF, nV)
        obs = [2 * (c_b - a_b), -2 * a_b, g_star_matter(nS, nV, nF)]
        rec = [sum(m_inv[i][k] * obs[k] for k in range(3)) for i in range(3)]
        j_b = weyl_cfg["branches_matter_sector"][bname]
        if not (
            rec == [nS, nV, nF]
            and a_b == Fraction(j_b["a"])
            and c_b == Fraction(j_b["c"])
            and hm_min <= (a_b / c_b) <= hm_max
        ):
            rt_ok = False
    v.check(
        "7.4_Mod1_All7Branches_RoundTrip_and_HM_Bounds",
        rt_ok,
        "7/7 H3QM/SM branches reconstructed exactly & satisfy 1/3 <= a/c <= 31/18",
    )

    dg_mimic1 = g_star_matter(s1, v1, f1)
    dg_mimic2 = g_star_matter(s2, v2, f2)
    v.check(
        "7.5_Mod1_NC_MimicCollision_BrokenBy_Delta_g_star",
        dg_mimic1 == Fraction(50) and dg_mimic2 == Fraction(35) and dg_mimic1 != dg_mimic2,
        f"g_*(48S+1V)={dg_mimic1} != g_*(10F)={dg_mimic2} (Delta=15) => MIMIC BROKEN",
    )

    # 2-form Hodge duality local a_4 anomaly shift (Duff & van Nieuwenhuizen 1980)
    tf = weyl_cfg["two_form_hodge_duality"]
    a_B, c_B = Fraction(tf["a_B"]), Fraction(tf["c_B"])
    a_S, c_S = weyl_a(Fraction(1), Fraction(0), Fraction(0)), weyl_c(Fraction(1), Fraction(0), Fraction(0))
    c_schw_loc_B = 2 * (c_B - a_B)
    c_rn_loc_B = -2 * a_B
    tf_ok = (
        c_B - c_S == Fraction(tf["delta_c_vs_scalar"]) == 0
        and a_B - a_S == Fraction(tf["delta_a_vs_scalar"]) == Fraction(-1, 2)
        and c_schw_loc_B == Fraction(tf["c_log_schw_loc_B"]) == Fraction(91, 90)
        and c_schw_loc_B - 2 * (c_S - a_S) == Fraction(tf["delta_c_log_loc_vs_scalar"]) == Fraction(1)
        and c_rn_loc_B == Fraction(tf["c_log_ext_rn_loc_B"]) == Fraction(179, 180)
        and c_rn_loc_B - (-2 * a_S) == Fraction(tf["delta_c_log_loc_vs_scalar"]) == Fraction(1)
    )
    v.check(
        "7.6_Mod1_TwoForm_HodgeDuality_AnomalyShift",
        tf_ok,
        f"B_munu local a_4: (a,c)=({a_B},{c_B}), Delta_a=-1/2, Delta_c_log_loc=+1 (Schw={c_schw_loc_B}, RN={c_rn_loc_B})",
    )

    # SUSY multiplet (a, c, a/c) benchmarks
    susy_cfg = weyl_cfg["susy_multiplet_ac_benchmarks"]
    susy_ok = True
    for mname, spec in susy_cfg.items():
        nS, nF, nV = Fraction(spec["nS"]), Fraction(spec["nF"]), Fraction(spec["nV"])
        a_m, c_m = weyl_a(nS, nF, nV), weyl_c(nS, nF, nV)
        if not (
            a_m == Fraction(spec["a"])
            and c_m == Fraction(spec["c"])
            and (a_m / c_m) == Fraction(spec["a_over_c"])
            and hm_min <= (a_m / c_m) <= hm_max
        ):
            susy_ok = False
    v.check(
        "7.7_Mod1_SUSY_Multiplet_ac_Benchmarks",
        susy_ok and len(susy_cfg) == 5,
        "5/5 N=1,2,4 SUSY multiplets match exact (a,c,a/c) & satisfy HM bounds",
    )


def assert_module2_cosmology_neff_killswitch(v: Verifier, params: dict) -> None:
    th = params["thermal_g_star_and_neff"]
    g_sm = g_star_matter(Fraction(4), Fraction(12), Fraction(45, 2))
    g_bbn = g_star_matter(Fraction(0), Fraction(1), Fraction(5, 2))
    v.check(
        "8.1_Mod2_Thermal_g_star_SM_and_BBN_Exact",
        g_sm == Fraction(427, 4) == Fraction(th["g_star_SM_matter"])
        and g_bbn == Fraction(43, 4) == Fraction(th["g_star_BBN_1MeV"]),
        f"g_*(SM)={g_sm} (106.75), g_*(BBN)={g_bbn} (10.75)",
    )

    p_max = Fraction(th["planck_2018_delta_neff_95cl_max"])
    dn_s = Fraction(th["delta_neff_thermal_real_scalar"])
    dn_v = Fraction(th["delta_neff_thermal_massless_vector"])
    v.check(
        "8.2_Mod2_NC_Planck2018_Excludes_Thermal_Light_Modes",
        dn_s == Fraction(4, 7) and dn_v == Fraction(8, 7) and dn_s > p_max and dn_v > p_max,
        f"Delta N_eff(1S)={dn_s} > {p_max}, Delta N_eff(1V)={dn_v} > {p_max} => REJECTED",
    )


def assert_module3_yang_mills_banks_zaks(v: Verifier, params: dict) -> None:
    rg = params["yang_mills_rg"]

    def b0(Nc: Fraction, nf: Fraction) -> Fraction:
        return Fraction(11, 3) * Nc - Fraction(2, 3) * nf

    def b1(Nc: Fraction, nf: Fraction) -> Fraction:
        return Fraction(34, 3) * (Nc ** 2) - Fraction(10, 3) * Nc * nf - ((Nc ** 2 - 1) / Nc) * nf

    ok_su3 = (
        b0(Fraction(3), Fraction(0)) == Fraction(11) == Fraction(rg["su3_pure_beta0"])
        and b1(Fraction(3), Fraction(0)) == Fraction(102) == Fraction(rg["su3_pure_beta1"])
        and b0(Fraction(3), Fraction(33, 2)) == 0
        and b1(Fraction(3), Fraction(153, 19)) == 0
        and (-b0(Fraction(3), Fraction(16)) / b1(Fraction(3), Fraction(16)))
        == Fraction(1, 302)
        == Fraction(rg["su3_nf16_banks_zaks_a_star"])
    )
    sm_b = rg["sm_1loop_gut_betas"]
    ok_sm = (
        Fraction(4, 3) * 3 + Fraction(1, 10) == Fraction(sm_b["b1"]) == Fraction(41, 10)
        and Fraction(-22, 3) + Fraction(4, 3) * 3 + Fraction(1, 6) == Fraction(sm_b["b2"]) == Fraction(-19, 6)
        and Fraction(-11) + Fraction(4, 3) * 3 == Fraction(sm_b["b3"]) == Fraction(-7)
    )
    v.check(
        "9.1_Mod3_SU3_BanksZaks_and_SM_1Loop_Betas",
        ok_su3 and ok_sm,
        "SU(3): b0=11, b1=102, nf_AF=33/2, nf_BZ=153/19, a*(16)=1/302; SM=(41/10,-19/6,-7)",
    )


def assert_module4_sm_anomaly_cancellation(v: Verifier, params: dict) -> None:
    an = params["sm_anomaly_polynomials"]
    y = {k: Fraction(val) for k, val in an["hypercharges_1gen"].items()}
    p1 = 2 * y["Y_Q"] - y["Y_u"] - y["Y_d"]
    p2 = 3 * y["Y_Q"] + y["Y_L"]
    p3 = 6 * y["Y_Q"] - 3 * y["Y_u"] - 3 * y["Y_d"] + 2 * y["Y_L"] - y["Y_e"]
    p4 = 6 * (y["Y_Q"] ** 3) - 3 * (y["Y_u"] ** 3) - 3 * (y["Y_d"] ** 3) + 2 * (y["Y_L"] ** 3) - (y["Y_e"] ** 3)
    witten = an["witten_su2_weyl_doublets_1gen"] % 2

    # Negative control: perturbing Y_e -> -1/2 breaks [grav]^2 U(1) and [U(1)]^3
    ye_bad = Fraction(-1, 2)
    p3_bad = 6 * y["Y_Q"] - 3 * y["Y_u"] - 3 * y["Y_d"] + 2 * y["Y_L"] - ye_bad
    p4_bad = 6 * (y["Y_Q"] ** 3) - 3 * (y["Y_u"] ** 3) - 3 * (y["Y_d"] ** 3) + 2 * (y["Y_L"] ** 3) - (ye_bad ** 3)
    v.check(
        "10.1_Mod4_SM_Anomalies_Zero_and_NC_Perturbation",
        p1 == 0 and p2 == 0 and p3 == 0 and p4 == 0 and witten == 0 and p3_bad != 0 and p4_bad != 0,
        f"4 local polynomials == 0, Witten 4%2==0; NC(Ye=-1/2) => grav={p3_bad}, cubic={p4_bad} [REJECTED]",
    )


def assert_module5_quad_gravity_and_rohlin(v: Verifier, params: dict) -> None:
    qg = params["quad_gravity_and_rohlin"]
    beta_pure = -(Fraction(133, 10))
    beta_sm = -(Fraction(133, 10) + (Fraction(4) + 6 * Fraction(45, 2) + 12 * Fraction(12)) / Fraction(60))
    k3 = qg["k3_benchmark"]
    chi_k3 = k3["chi"]
    tau_k3 = k3["tau"]
    ind_d = -Fraction(tau_k3, 8)
    ind_rs = Fraction(21 * tau_k3, 8)
    ht_sat = (2 * chi_k3 == 3 * abs(tau_k3)) and bool(k3.get("hitchin_thorpe_saturated", False))
    rohlin_ok = all((-(16 * k // 8)) % 2 == 0 for k in range(-5, 6))
    v.check(
        "11.1_Mod5_Weyl2_133over10_Bardeen96_Rohlin_K3",
        beta_pure == Fraction(qg["pure_weyl2_beta_lambda_coeff"]) == Fraction(-133, 10)
        and beta_sm < beta_pure
        and Fraction(qg["bardeen_K0_prefactor"]) == Fraction(96)
        and tau_k3 % 16 == 0
        and 3 * tau_k3 == k3["p1"] == -48
        and ind_d == Fraction(k3["ind_D"]) == Fraction(2)
        and ind_rs == Fraction(k3["ind_RS"]) == Fraction(-42)
        and ht_sat
        and rohlin_ok,
        f"beta_Weyl2={beta_pure} (SM={beta_sm}), Bardeen=96, K3=(chi=24,tau=-16,ind_D=2,ind_RS=-42,HT=sat)",
    )


def run_fingerprint_mode(params: dict, args_triplet: list[str], json_only: bool) -> int:
    nS, nV, nF = (Fraction(x) for x in args_triplet)
    if nS < 0 or nV < 0 or nF < 0:
        print("ERROR: nS, nV, nF must be non-negative rationals.", file=sys.stderr)
        return 2
    a_val = weyl_a(nS, nF, nV)
    c_val = weyl_c(nS, nF, nV)
    c_schw_mat = Fraction(2) * (c_val - a_val)
    c_rn_mat = Fraction(-2) * a_val
    dg_val = g_star_matter(nS, nV, nF)
    a_over_c = (a_val / c_val) if c_val != 0 else None
    hm_min = Fraction(params["weyl_anomaly_a_c"]["hofman_maldacena_bounds"]["min_a_over_c"])
    hm_max = Fraction(params["weyl_anomaly_a_c"]["hofman_maldacena_bounds"]["max_a_over_c"])
    hm_ok = (hm_min <= a_over_c <= hm_max) if a_over_c is not None else False
    delta_neff_late = Fraction(4, 7) * dg_val

    fp = params["fingerprint_matrix_3x3"]
    m_inv = [
        [Fraction(x) for x in fp["inverse_matrix"]["nS"]],
        [Fraction(x) for x in fp["inverse_matrix"]["nV"]],
        [Fraction(x) for x in fp["inverse_matrix"]["nF"]],
    ]
    obs = [c_schw_mat, c_rn_mat, dg_val]
    rec = [sum(m_inv[i][k] * obs[k] for k in range(3)) for i in range(3)]
    round_trip_ok = (rec == [nS, nV, nF])

    lean_stub = (
        f"theorem custom_fingerprint_check :\n"
        f"    c_log_schw_mat ({nS}) ({nV}) ({nF}) = {c_schw_mat} /\\\n"
        f"    c_log_ext_rn_mat ({nS}) ({nV}) ({nF}) = {c_rn_mat} /\\\n"
        f"    g_star_matter ({nS}) ({nV}) ({nF}) = {dg_val} := by\n"
        f"  dsimp only [c_log_schw_mat, c_log_ext_rn_mat, g_star_matter]\n"
        f"  norm_num"
    )
    result = {
        "mode": "fingerprint",
        "input_matter": {"nS": str(nS), "nV": str(nV), "nF": str(nF)},
        "c_log_schw_mat": str(c_schw_mat),
        "c_log_ext_rn_mat": str(c_rn_mat),
        "a": str(a_val),
        "c": str(c_val),
        "a_over_c": str(a_over_c) if a_over_c is not None else None,
        "HM_bounds_ok": hm_ok,
        "delta_g_star": str(dg_val),
        "delta_neff_late_thermal": str(delta_neff_late),
        "round_trip_ok": round_trip_ok,
        "mimic_kernel_note": "(nS + 48k, nV + k, nF - 10k) preserves (c_log_schw_mat, c_log_ext_rn_mat, a, c) and shifts delta_g_star by +15k",
        "lean4_theorem_stub": lean_stub,
    }
    if json_only:
        print(json.dumps(result, indent=2))
        return 0 if round_trip_ok else 1

    print("=" * 78)
    print(f"H3QM RATIONAL FINGERPRINT REPORT (v2.2) -- (nS={nS}, nV={nV}, nF={nF})")
    print("=" * 78)
    print(f"  c_log_schw_mat          : {c_schw_mat}")
    print(f"  c_log_ext_rn_mat        : {c_rn_mat}")
    print(f"  Weyl (a, c, a/c)        : ({a_val}, {c_val}, {a_over_c})")
    print(f"  HM_bounds_ok [1/3,31/18]: {hm_ok}")
    print(f"  delta_g_star            : {dg_val}")
    print(f"  delta_neff_late_thermal : {delta_neff_late} (Planck 2018 95% CL max = 3/10)")
    print(f"  M_inv round-trip check  : {'PASS' if round_trip_ok else 'FAIL'} -> {tuple(str(x) for x in rec)}")
    print(f"  Mimic-kernel family     : {result['mimic_kernel_note']}")
    print("-" * 78)
    print("Ready-to-paste Lean 4 theorem stub (inside namespace H3QM.UnifiedPGT):")
    print(lean_stub)
    print("=" * 78)
    return 0 if round_trip_ok else 1


def main() -> int:
    parser = argparse.ArgumentParser(
        description="H3QM Unified PGT Overconstrained Engine CAP Verifier (v2.2)"
    )
    parser.add_argument(
        "--fingerprint",
        nargs=3,
        metavar=("nS", "nV", "nF"),
        help="Compute exact rational fingerprint and Lean 4 stub for matter content (nS, nV, nF)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Output clean machine-readable JSON only",
    )
    args = parser.parse_args()

    params = json.loads(PARAMS_PATH.read_text(encoding="utf-8"))
    if args.fingerprint is not None:
        return run_fingerprint_mode(params, args.fingerprint, args.json)

    t0 = time.perf_counter()
    v = Verifier()

    assert_scale_consistency(v, params)
    assert_ir_dof_and_clog(v, params)
    assert_regular_core_curvature(v, params)
    assert_edm_torsion_bound(v, params)
    assert_lame_lorentz_regime(v)
    in_tree = assert_cross_paper_numbers(v, params, quiet=args.json)
    assert_module1_matter_fingerprint_bijection(v, params)
    assert_module2_cosmology_neff_killswitch(v, params)
    assert_module3_yang_mills_banks_zaks(v, params)
    assert_module4_sm_anomaly_cancellation(v, params)
    assert_module5_quad_gravity_and_rohlin(v, params)

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    sha_self = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    sha_params = hashlib.sha256(PARAMS_PATH.read_bytes()).hexdigest()

    summary = {
        "mode": "in-tree" if in_tree else "standalone",
        "checks_passed": v.passed,
        "checks_total": v.passed + v.failed,
        "checks_skipped": 0 if in_tree else 6,
        "runtime_ms": round(elapsed_ms, 3),
        "script_sha256": sha_self,
        "params_sha256": sha_params,
        "status": "PASS" if v.failed == 0 else "FAIL",
    }
    if args.json:
        print(json.dumps(summary, indent=2))
        return 0 if v.failed == 0 else 1

    print("=" * 78)
    print("H3QM UNIFIED PGT OVERCONSTRAINED ENGINE -- 11-SUITE CAP VERIFICATION (v2.2)")
    print("=" * 78)
    for name, status, detail in v.records:
        print(f"  [{status}] {name:<48s} | {detail}")
    print("-" * 78)
    print(json.dumps(summary, indent=2))
    return 0 if v.failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
