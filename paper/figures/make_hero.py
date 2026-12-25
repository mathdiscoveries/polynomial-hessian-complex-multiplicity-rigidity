"""Generate Page-1 hero figure: (n, s) admissibility phase diagram and polar Hessian profiles."""

# Standard Library
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


OUT = Path(__file__).resolve().parent / 'hero_multiplicity_rigidity.png'


def main():
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 9.5,
        'axes.titlesize': 10.5,
        'axes.titleweight': 'bold',
        'axes.labelsize': 9.5,
        'xtick.labelsize': 8.5,
        'ytick.labelsize': 8.5,
        'legend.fontsize': 8.0,
        'mathtext.fontset': 'dejavusans',
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.4, 2.50), gridspec_kw={'width_ratios': [1.08, 1.0]}
    )
    fig.patch.set_facecolor('white')

    # --- Left panel: (n, s) admissibility phase diagram ---
    n_grid = np.linspace(2.0, 27.5, 400)
    s_bound = (n_grid - np.sqrt(n_grid)) / 2.0
    s_half = n_grid / 2.0

    ax1.fill_between(n_grid, s_bound, s_half, color='#FADBD8', alpha=0.55,
                     label='Forbidden ($n > (n-2s)^2$)')
    ax1.fill_between(n_grid, 0.0, s_bound, color='#D6EAF8', alpha=0.45,
                     label='Strict interior ($n < (n-2s)^2$)')
    ax1.plot(n_grid, s_bound, color='#9A7D0A', lw=2.0,
             label='Rigid curve $n = (n-2s)^2$')
    ax1.plot(n_grid, s_half, color='#7F8C8D', lw=1.1, ls='--',
             label='Conjugate ceiling $2s = n$')

    strict_n, strict_s = [], []
    rigid_n, rigid_s = [], []
    forb_n, forb_s = [], []
    for n in range(2, 27):
        for s in range(1, n // 2 + 1):
            m = n - 2 * s
            if n < m * m:
                strict_n.append(n)
                strict_s.append(s)
            elif n == m * m:
                rigid_n.append(n)
                rigid_s.append(s)
            else:
                forb_n.append(n)
                forb_s.append(s)

    ax1.scatter(forb_n, forb_s, s=16, c='#C0392B', marker='x', lw=1.0,
                alpha=0.72, zorder=3)
    ax1.scatter(strict_n, strict_s, s=18, c='#1B4F72', marker='o',
                alpha=0.80, zorder=3)
    ax1.scatter(rigid_n, rigid_s, s=95, c='#F1C40F', edgecolors='#7D6608',
                lw=1.1, marker='*', zorder=5,
                label='Rigid endpoints $(m^2, m(m-1)/2)$')

    # Label the four rigid endpoints cleanly with crisp white pill backgrounds
    offsets = {
        (4, 1): (0.9, 1.45),
        (9, 3): (1.3, -1.05),
        (16, 6): (1.4, -1.25),
        (25, 10): (-4.8, 1.65),
    }
    for (rn, rs) in zip(rigid_n, rigid_s):
        dx, dy = offsets[(rn, rs)]
        ax1.annotate(
            f'({rn},{rs})',
            xy=(rn, rs), xytext=(rn + dx, rs + dy),
            fontsize=8.0, fontweight='bold', color='#5D4904',
            bbox={'boxstyle': 'round,pad=0.14', 'fc': 'white', 'ec': '#D4AC0D',
                  'lw': 0.6, 'alpha': 0.92},
            arrowprops={'arrowstyle': '-', 'color': '#9A7D0A', 'lw': 0.85},
            zorder=6,
        )

    ax1.set_xlim(1.5, 27.0)
    ax1.set_ylim(0.0, 13.8)
    ax1.set_xlabel('Polynomial degree $n$')
    ax1.set_ylabel('Multiplicity $s$')
    ax1.set_title('Admissibility Phase Diagram for $D_P \\geq 0$')
    ax1.grid(True, ls=':', alpha=0.4)
    ax1.legend(loc='upper left', frameon=True, framealpha=0.92,
               edgecolor='#CCCCCC', fontsize=7.2, borderpad=0.28, labelspacing=0.18)

    # --- Right panel: Polar Hessian profile for Arnold family at m = 3 ---
    theta = np.linspace(0.0, math.pi, 600)
    m = 3

    def norm_hess(n_val):
        # (det Hess F)/(n-1) on unit circle divided by m^2
        return (n_val * (n_val - m * m) * (np.cos(m * theta) ** 2)
                - (n_val - 1) * (m * m) * (np.sin(m * theta) ** 2)) / (m * m)

    y_forb = norm_hess(11)   # s = 4, n = 11 > 9
    y_rigid = norm_hess(9)   # s = 3, n = 9 = 9
    y_strict = norm_hess(7)  # s = 2, n = 7 < 9

    ax2.axhline(0.0, color='#2C3E50', lw=1.0, ls='-')
    ax2.axhspan(0.0, 3.8, color='#FADBD8', alpha=0.40)

    ax2.plot(theta, y_forb, color='#C0392B', lw=1.9, ls='--',
             label='$n = 11, s = 4$ (forbidden: crosses $> 0$)')
    ax2.plot(theta, y_rigid, color='#B7950B', lw=2.2,
             label='$n = 9, s = 3$ (rigid: touches $0$ at $m=3$ dirs)')
    ax2.plot(theta, y_strict, color='#1B4F72', lw=2.0,
             label='$n = 7, s = 2$ (strict: $< 0$ everywhere)')

    # Mark the m = 3 vanishing projective directions on [0, pi)
    zero_thetas = [0.0, math.pi / 3.0, 2.0 * math.pi / 3.0]
    ax2.scatter(zero_thetas, [0.0, 0.0, 0.0], s=44, c='#F1C40F',
                edgecolors='#7D6608', lw=1.0, zorder=5)

    ax2.annotate(
        'Positive Hessian ($> 0$)',
        xy=(math.pi / 3.0, 2.48), xytext=(0.50 * math.pi, 2.45),
        ha='center', va='center',
        fontsize=7.4, color='#922B21', fontweight='bold',
        bbox={'boxstyle': 'round,pad=0.15', 'fc': 'white', 'ec': '#E6B0AA',
              'lw': 0.7, 'alpha': 0.94},
        arrowprops={'arrowstyle': '->', 'color': '#C0392B', 'lw': 0.85},
        zorder=6,
    )

    ax2.set_xlim(0.0, math.pi)
    ax2.set_ylim(-15.6, 3.8)
    ax2.set_xticks([0, math.pi / 3, 2 * math.pi / 3, math.pi])
    ax2.set_xticklabels(['$0$', '$\\pi/3$', '$2\\pi/3$', '$\\pi$'])
    ax2.set_xlabel('Polar angle $\\theta$ on unit circle ($m = 3$)')
    ax2.set_ylabel('$\\det\\,\\mathrm{Hess}\\,F / ((n-1)m^2)$')
    ax2.set_title('Polar Hessian of Arnold Form $(X^2+Y^2)^s\\mathrm{Re}((X+iY)^3)$')
    ax2.grid(True, ls=':', alpha=0.4)
    ax2.legend(loc='lower right', frameon=True, framealpha=0.95,
               edgecolor='#CCCCCC', fontsize=7.0, borderpad=0.25, labelspacing=0.16)

    fig.tight_layout(pad=0.7, w_pad=1.6)
    fig.savefig(OUT, dpi=300, bbox_inches='tight')
    plt.close(fig)
    print(f'Wrote {OUT}')


if __name__ == '__main__':
    main()
