"""Generate Figure 3: Cayley disk cluster exclusion zone and dispersed-root scaling."""

# Standard Library
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


OUT = Path(__file__).resolve().parent / 'cluster_repulsion_disk.png'


def rho_min(delta):
    return 2.0 * delta / (1.0 + 2.0 * delta + math.sqrt(1.0 + 4.0 * delta))


def main():
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 9.5,
        'axes.titlesize': 10.2,
        'axes.titleweight': 'bold',
        'axes.labelsize': 9.5,
        'xtick.labelsize': 8.5,
        'ytick.labelsize': 8.5,
        'legend.fontsize': 8.0,
        'mathtext.fontset': 'dejavusans',
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.4, 2.95), gridspec_kw={'width_ratios': [0.95, 1.15]}
    )
    fig.patch.set_facecolor('white')

    # --- Left panel: Cayley disk |u| < 1 for g_6(x,1) = (x^2 - 1)(x^4 + 1) ---
    phi = np.linspace(0.0, 2.0 * math.pi, 400)
    ax1.plot(np.cos(phi), np.sin(phi), color='#2C3E50', lw=1.4,
             label='Unit circle $|u|=1$')
    ax1.axhline(0.0, color='#BDC3C7', lw=0.7, ls=':')
    ax1.axvline(0.0, color='#BDC3C7', lw=0.7, ls=':')

    # Forbidden disk for n = 6, s = 2 (m = 2): delta = (6-4)/16 = 1/8
    r_exc = rho_min(1.0 / 8.0)
    ax1.fill(r_exc * np.cos(phi), r_exc * np.sin(phi),
             color='#E74C3C', alpha=0.28, zorder=2)
    ax1.plot(r_exc * np.cos(phi), r_exc * np.sin(phi),
             color='#C0392B', lw=1.8, ls='--', zorder=3,
             label=f'Cannot hold all $S$ ($\\rho_{{\\min}}\\approx{r_exc:.4f}$)')

    # Actual roots of g_6(x, 1) = (x^2 - 1)(x^4 + 1): z = exp(i*pi/4), exp(3i*pi/4)
    us_k2 = []
    for ang in (math.pi / 4.0, 3.0 * math.pi / 4.0):
        z = complex(math.cos(ang), math.sin(ang))
        u = (z - 1j) / (z + 1j)
        us_k2.append(u)
    r_act = abs(us_k2[0])
    ax1.plot(r_act * np.cos(phi), r_act * np.sin(phi),
             color='#1B4F72', lw=1.0, ls=':', alpha=0.8)
    ax1.scatter([u.real for u in us_k2], [u.imag for u in us_k2],
                s=70, c='#1B4F72', edgecolors='white', lw=1.0, zorder=5,
                label=f'$g_6$ roots ($|u_j|\\approx{r_act:.4f}$)')

    # Also plot g_10 (k = 4, n = 10, s = 4) roots
    us_k4 = []
    for j in range(1, 5):
        ang = math.pi * (2 * j - 1) / 8.0
        z = complex(math.cos(ang), math.sin(ang))
        us_k4.append((z - 1j) / (z + 1j))
    ax1.scatter([u.real for u in us_k4], [u.imag for u in us_k4],
                s=40, c='#117864', marker='D', alpha=0.88, zorder=4,
                label='$g_{10}$ roots ($k=4$)')

    ax1.scatter([0.0], [0.0], s=32, c='#7F8C8D', marker='+', lw=1.4, zorder=4)
    ax1.annotate(
        'center $a = i$\n($u = 0$)',
        xy=(-0.03, 0.03), xytext=(-0.82, 0.80),
        ha='center', va='center', fontsize=6.9, color='#34495E',
        bbox={'boxstyle': 'round,pad=0.12', 'fc': 'white', 'ec': '#D5D8DC',
              'lw': 0.6, 'alpha': 0.96},
        arrowprops={'arrowstyle': '->', 'color': '#7F8C8D', 'lw': 0.8},
        zorder=6,
    )
    ax1.annotate(
        '$z = e^{3i\\pi/4}$',
        xy=(us_k2[1].real + 0.03, us_k2[1].imag), xytext=(0.50, 0.44),
        ha='center', va='center', fontsize=7.6, color='#1B4F72',
        bbox={'boxstyle': 'round,pad=0.14', 'fc': 'white', 'ec': '#AED6F1',
              'lw': 0.6, 'alpha': 0.92},
        arrowprops={'arrowstyle': '->', 'color': '#1B4F72', 'lw': 0.85},
        zorder=6,
    )
    ax1.annotate(
        '$z = e^{i\\pi/4}$',
        xy=(us_k2[0].real + 0.03, us_k2[0].imag), xytext=(0.50, -0.42),
        ha='center', va='center', fontsize=7.6, color='#1B4F72',
        bbox={'boxstyle': 'round,pad=0.14', 'fc': 'white', 'ec': '#AED6F1',
              'lw': 0.6, 'alpha': 0.92},
        arrowprops={'arrowstyle': '->', 'color': '#1B4F72', 'lw': 0.85},
        zorder=6,
    )

    ax1.set_aspect('equal')
    ax1.set_xlim(-1.30, 1.30)
    ax1.set_ylim(-1.16, 1.16)
    ax1.set_xlabel('$\\mathrm{Re}(u)$')
    ax1.set_ylabel('$\\mathrm{Im}(u)$')
    ax1.set_title('Cayley Disk $u = (z - i)/(z + i)$ ($n=6, s=2$)')
    ax1.legend(loc='upper center', bbox_to_anchor=(0.5, -0.25),
               ncol=2, frameon=True, framealpha=0.95, edgecolor='#CCCCCC',
               fontsize=6.8, borderpad=0.22, labelspacing=0.15,
               columnspacing=0.75, handletextpad=0.35)

    # --- Right panel: Separation bound vs actual max radius for g_{2k+2} ---
    ks = list(range(2, 11))
    rmins = []
    rmaxs = []
    for k in ks:
        n = 2 * k + 2
        delta = (n - 4.0) / (8.0 * k)
        rmins.append(rho_min(delta))
        rhos = []
        for j in range(1, k + 1):
            ang = math.pi * (2 * j - 1) / (2 * k)
            z = complex(math.cos(ang), math.sin(ang))
            rhos.append(abs((z - 1j) / (z + 1j)))
        rmaxs.append(max(rhos))

    r_lim = rho_min(0.25)
    ax2.fill_between(ks, 0.0, rmins, color='#FADBD8', alpha=0.50,
                     label='Cannot hold all $S$ (Cor. 5)')
    ax2.plot(ks, rmins, color='#C0392B', lw=2.0, marker='s', ms=5,
             label='Guaranteed $\\rho_{\\min}(\\delta)$ (Cor. 5)')
    ax2.axhline(r_lim, color='#922B21', lw=1.1, ls=':',
                label=f'Limiting guaranteed radius $3-2\\sqrt{{2}} \\approx {r_lim:.4f}$')
    ax2.plot(ks, rmaxs, color='#1B4F72', lw=2.1, marker='o', ms=5.5,
             label='Actual $\\max_j \\rho(z_j, i)$ for $g_{2k+2}$')

    ax2.set_xlim(1.7, 10.3)
    ax2.set_ylim(0.0, 0.96)
    ax2.set_xticks(ks)
    ax2.set_xlabel('Dispersed-pair count $k$ (degree $n = 2k + 2$, $m = 2$)')
    ax2.set_ylabel('Pseudohyperbolic radius $\\rho(z, i)$')
    ax2.set_title('Mandatory Dispersion for $g_{2k+2}(x,1) = (x^2-1)(x^{2k}+1)$')
    ax2.grid(True, ls=':', alpha=0.4)
    ax2.legend(loc='center right', bbox_to_anchor=(0.99, 0.44),
               frameon=True, framealpha=0.93, edgecolor='#CCCCCC',
               fontsize=7.4, borderpad=0.28, labelspacing=0.18)

    fig.tight_layout(pad=0.65, w_pad=1.5)
    fig.savefig(OUT, dpi=300, bbox_inches='tight')
    plt.close(fig)
    print(f'Wrote {OUT}')


if __name__ == '__main__':
    main()
