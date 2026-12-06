#!/usr/bin/env python3
"""
Generate publication-grade 3-panel Computer Modern figure for ARR-2026-6XG0C8JXNX9C18EY.
Panel (a): Quadratic spectral gap p(z)(1-p(z)) <= 2*eta_0 (q >= 4) & p(z)(1-2*eta_0-p(z)) <= 2*eta_0 (q = 3),
           showing forbidden middle band (r_-, r_+) and closure thresholds 1/15 and (sqrt(2)-1)/4.
Panel (b): >2,000x cumulative slashing of exact lambda*_q(d,1) = c_q(d,0) threshold q_0:
           320,000 ([8]) -> 7,396/4,900 ([9]) -> 157 (Theorem 2).
Panel (c): Universal O(1)-constant Theta(q^{-2}) breaking across all q >= 3:
           1/(8000 q^2) [8] -> 1/(400 q^2) / 1/(80 q^2) [9] -> 1/(9 q^2) (q>=11 all d>=2) & 1/(8 q^2) (all q>=3 asymp) [Thm 3].
"""
import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
})

fig, axes = plt.subplots(1, 3, figsize=(13.6, 4.15), dpi=220)
plt.subplots_adjust(left=0.055, right=0.985, top=0.88, bottom=0.14, wspace=0.28)

# ------------------------------------------------------------------
# Panel (a): Affine-line closure spectral gap & forbidden band
# ------------------------------------------------------------------
ax = axes[0]
eta_vals = np.linspace(0.001, 0.125, 400)
rp4 = (1 + np.sqrt(1 - 8 * eta_vals)) / 2
rm4 = (1 - np.sqrt(1 - 8 * eta_vals)) / 2
eta_max4 = (math.sqrt(2) - 1) / 4

mask4 = eta_vals <= eta_max4
ax.fill_between(eta_vals[mask4], rm4[mask4], rp4[mask4], color="#1f4e79", alpha=0.14,
                label=r"Forbidden band $(r_-, r_+)$ ($q \geq 4$)")
ax.plot(eta_vals, rp4, color="#1f4e79", lw=2.0, label=r"$r_\pm(\eta_0)$ ($q \geq 4$, $p(1-p)\leq 2\eta_0$)")
ax.plot(eta_vals, rm4, color="#1f4e79", lw=2.0)

# q = 3 branch up to 1/15
eta3 = np.linspace(0.001, 1.0 / 15.0, 200)
rp3 = (1 - 2 * eta3 + np.sqrt(1 - 12 * eta3 + 4 * eta3 ** 2)) / 2
rm3 = (1 - 2 * eta3 - np.sqrt(1 - 12 * eta3 + 4 * eta3 ** 2)) / 2
ax.plot(eta3, rp3, color="#b22222", lw=1.6, ls="--", label=r"$\tilde{r}_\pm(\eta_0)$ ($q = 3$, $\eta_0 < 1/15$)")
ax.plot(eta3, rm3, color="#b22222", lw=1.6, ls="--")

ax.axvline(eta_max4, color="#1f4e79", lw=1.2, ls=":")
ax.axvline(1.0 / 15.0, color="#b22222", lw=1.2, ls=":")
ax.axvline(1.0 / 66.0, color="#666666", lw=1.1, ls="-.", label=r"Prior [9] $\eta_0 = 1/66$ (odd $q$)")

ax.annotate(r"$\frac{\sqrt{2}-1}{4} \approx 0.1036$", xy=(eta_max4, 0.44), xytext=(0.068, 0.37),
            fontsize=7.6, color="#1f4e79",
            arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=0.8))
ax.annotate(r"$\frac{1}{15}$", xy=(1/15, 0.27), xytext=(0.044, 0.25),
            fontsize=8.0, color="#b22222",
            arrowprops=dict(arrowstyle="->", color="#b22222", lw=0.8))

ax.set_xlim(0, 0.128)
ax.set_ylim(0, 1.02)
ax.set_xlabel(r"Line-defect parameter $\eta_0$")
ax.set_ylabel(r"Coverage score $p(z)$")
ax.set_title(r"(a) Spectral Gap & Closure (Thm. 1)")
ax.grid(True, ls=":", alpha=0.45)
ax.legend(loc="center left", bbox_to_anchor=(0.015, 0.56), frameon=True, framealpha=0.92, fontsize=6.5)

# ------------------------------------------------------------------
# Panel (b): >2,000x Slashing of Exact q_0 (all d >= 2)
# ------------------------------------------------------------------
ax = axes[1]
q_grid = np.logspace(np.log10(60), np.log10(450000), 500)

def case2_ratio(q, eta0, t_val, sharp_targ=True):
    s = np.sqrt(q)
    baer = (q - 1) / (q * (q + 1) * (s + 1))
    A = baer / (s + 1)
    B = (q - 1) * (q - 2) / (q * (3 * q - 2))
    targ = (1 / (q ** 2) + 1 / (q ** 4)) if sharp_targ else (1 / (q ** 2) + 1 / (q ** 3))
    denom_a = q * (q - 1) + (1 - 1 / (q ** 2)) * (q + t_val)
    pbad_a = 1 - (1 - eta0) * ((q + t_val) ** 2) / denom_a
    drop_a = pbad_a * baer
    xstar = A * (t_val ** 2 + q + t_val) / (2 * B)
    drop_b = np.where(xstar <= t_val, A * t_val - A * A * (t_val ** 2 + q + t_val) / (4 * B),
                      B * t_val ** 2 / (t_val ** 2 + q + t_val))
    return np.minimum(drop_a, drop_b) / targ

r_new103 = case2_ratio(q_grid, 103/1000, 1.2, True)
r_new10 = case2_ratio(q_grid, 1/10, 1.2, True)
r_prior9_odd = case2_ratio(q_grid, 1/66, 1.1, False)
r_prior9_all = case2_ratio(q_grid, 1/82, 1.1, False)
# Prior [8] Paley-Zygmund threshold curve (eta0=1/450, beta=1/12000, cliff 9/(10 q sqrt(q)))
s_g = np.sqrt(q_grid)
beta8 = 1.0 / 12000.0
r_prior8 = np.minimum((1.0 / 487.0), (beta8 ** 2 * q_grid) / (beta8 ** 2 * q_grid + 1.0 + beta8)) * (0.9 / (q_grid * s_g)) / (1.0 / (q_grid ** 2) + 1.0 / (q_grid ** 3))

ax.loglog(q_grid, r_new103, color="#1a6b2e", lw=2.1, label=r"Thm. 2 ($\eta_0=\frac{103}{1000}$, $q_0=157$)")
ax.loglog(q_grid, r_new10, color="#1f4e79", lw=1.7, ls="--", label=r"Thm. 2 ($\eta_0=\frac{1}{10}$, $q_0=163$)")
ax.loglog(q_grid, r_prior9_odd, color="#8b4513", lw=1.4, ls="-.", label=r"Prior [9] odd $q$ ($q_0=4{,}900$)")
ax.loglog(q_grid, r_prior9_all, color="#999999", lw=1.2, ls=":", label=r"Prior [9] all $q$ ($q_0=7{,}396$)")
ax.loglog(q_grid, r_prior8, color="#555555", lw=1.3, ls=(0, (3, 1, 1, 1)), label=r"Prior [8] ($q_0=320{,}000$)")
ax.axhline(1.0, color="#b22222", lw=1.1, ls="--")

# Mark crossover points
for q_pt, col in [(157, "#1a6b2e"), (4900, "#8b4513"), (320000, "#555555")]:
    ax.plot(q_pt, 1.0, "o", color=col, ms=5.5, zorder=5)
ax.annotate(r"$q_0 = 157$" + "\n" + r"($>2{,}000\times$ drop)", xy=(157, 1.0), xytext=(95, 2.7),
            fontsize=7.8, color="#1a6b2e",
            arrowprops=dict(arrowstyle="->", color="#1a6b2e", lw=0.9))
ax.annotate(r"$q_0 = 320{,}000$ [8]", xy=(320000, 1.0), xytext=(15000, 2.7),
            fontsize=7.6, color="#555555",
            arrowprops=dict(arrowstyle="->", color="#555555", lw=0.85))

ax.set_xlim(60, 450000)
ax.set_ylim(0.18, 12.0)
ax.set_xlabel(r"Prime power $q$ (all finite $d \geq 2$)")
ax.set_ylabel(r"Case 2 drop / exactness gap")
ax.set_title(r"(b) $>2{,}000\times$ Slashing of $q_0$ (Thm. 2)")
ax.grid(True, which="major", ls=":", alpha=0.45)
ax.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=6.4)

# ------------------------------------------------------------------
# Panel (c): Universal O(1)-Constant Theta(q^{-2}) Breaking (Thm. 3)
# ------------------------------------------------------------------
ax = axes[2]
qs = np.logspace(np.log10(3), np.log10(200), 300)
ax.loglog(qs, 1.0 / (qs ** 2), color="#1a6b2e", lw=1.7, label=r"Subspace gap $\approx q^{-2}$")
ax.loglog(qs, 1.0 / (8.0 * qs ** 2), color="#1f4e79", lw=2.0, label=r"Thm. 3(a) asymp. $\frac{1}{8 q^2}$ ($10\times$)")
qs11 = np.logspace(np.log10(11), np.log10(200), 200)
ax.loglog(qs11, 1.0 / (9.0 * qs11 ** 2), color="#d95f02", lw=1.9, ls="--",
          label=r"Thm. 3(b) $q \geq 11$, $d \geq 2$: $\frac{1}{9 q^2}$ ($44\times$)")
ax.loglog(qs, 1.0 / (36.0 * qs ** 2), color="#7570b3", lw=1.4, ls="-.",
          label=r"Thm. 3(c) all $q \geq 3, d \geq 2$: $\frac{1}{36 q^2}$")
ax.loglog(qs, 1.0 / (400.0 * qs ** 2), color="#888888", lw=1.1, ls=":",
          label=r"Prior [9] all-$d \geq 2$: $\frac{1}{400 q^2}$")

# Exact published all-d>=2 certificate margins for q = 3..9 ([7] Thm 5(a) & [8] Table 1)
prior_all_pts = [(3, 2/3 - 809/1250), (4, 3/4 - 74699/100000), (5, 4/5 - 79773/100000),
                 (7, 6/7 - 85629/100000), (8, 7/8 - 43723/50000), (9, 8/9 - 44427/50000)]
ax.scatter([p[0] for p in prior_all_pts], [p[1] for p in prior_all_pts],
           marker="s", s=24, color="#7570b3", zorder=5, label=r"Small-$q$ certs ($q \leq 9$)")

# Exact analytic all-d>=2 margins computed directly from the Theorem 2-3 formulas
def analytic_d2_margin(q_val, dmin_val, A_val, B_val, t_val, eta0_val=0.1):
    denom_a = q_val * (q_val - 1) + (1 - 1 / (q_val ** 2)) * (q_val + t_val)
    pbad_a = 1 - (1 - eta0_val) * ((q_val + t_val) ** 2) / denom_a
    drop_a = pbad_a * dmin_val
    drop_b = A_val * t_val - (A_val ** 2) * (t_val ** 2 + q_val + t_val) / (4 * B_val)
    exc_d2 = (q_val - 1) / (q_val * (q_val ** 3 - 1))
    return min(drop_a, drop_b) - exc_d2

analytic_pts = [
    (11, analytic_d2_margin(11, 18/407, 18/2035, 90/341, 1/3)),
    (13, analytic_d2_margin(13, 84/3133, 84/15665, 132/481, 1/3)),
]
for q_v in [16, 25, 49]:
    s_v = math.sqrt(q_v)
    baer_v = (q_v - 1) / (q_v * (q_v + 1) * (s_v + 1))
    analytic_pts.append((q_v, analytic_d2_margin(q_v, baer_v, baer_v / (s_v + 1),
                                                 (q_v - 1) * (q_v - 2) / (q_v * (3 * q_v - 2)), s_v / 12.0)))
# At q = 157, exact determination gives subspace margin (1 - 1/q) - c_q(2,0) = 1/q^2 - 1/q^3
analytic_pts.append((157, 1.0 / (157 ** 2) - 1.0 / (157 ** 3)))

ax.scatter([p[0] for p in analytic_pts], [p[1] for p in analytic_pts],
           marker="^", s=28, color="#d95f02", zorder=6, label="Thm. 2–3 analytic ($q \\geq 11$)")

ax.set_xlim(2.7, 210)
ax.set_ylim(3e-8, 0.25)
ax.set_xlabel(r"Prime power $q$")
ax.set_ylabel(r"Margin strictly below $1 - 1/q$")
ax.set_title(r"(c) $O(1)$-Constant $\Theta(q^{-2})$ Break (Thm. 3)")
ax.grid(True, which="major", ls=":", alpha=0.45)
ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=6.5)

out_dir = pathlib.Path("figures")
out_dir.mkdir(exist_ok=True)
fig.savefig(out_dir / "fig_closure_rigidity.pdf")
fig.savefig(out_dir / "fig_closure_rigidity.png", dpi=220)
print("Saved figures/fig_closure_rigidity.pdf and .png")
