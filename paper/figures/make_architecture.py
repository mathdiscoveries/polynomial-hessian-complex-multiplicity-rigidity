"""Generate proof architecture diagram mapping sections to Lean 4 theorems C1-C8."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch


OUT = Path(__file__).resolve().parent / 'proof_architecture.png'


def draw_box(ax, x, y, w, h, title, body, fc, ec, title_color='#102A43'):
    patch = FancyBboxPatch(
        (x, y), w, h,
        boxstyle='round,pad=0.008,rounding_size=0.022',
        facecolor=fc, edgecolor=ec, linewidth=1.4, zorder=3,
    )
    ax.add_patch(patch)
    ax.text(
        x + w / 2, y + h - 0.04, title,
        ha='center', va='top', fontsize=7.8, fontweight='bold',
        color=title_color, zorder=4,
    )
    ax.text(
        x + w / 2, y + h - 0.135, body,
        ha='center', va='top', fontsize=6.9, color='#243B53',
        linespacing=1.18, zorder=4,
    )


def arrow(ax, x1, y1, x2, y2, color='#334E68'):
    arr = FancyArrowPatch(
        (x1, y1), (x2, y2),
        arrowstyle='-|>,head_length=5.5,head_width=3.2',
        color=color, linewidth=1.45, zorder=5,
        connectionstyle='arc3,rad=0.0',
    )
    ax.add_patch(arr)


def main():
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
    })

    fig, ax = plt.subplots(figsize=(10.4, 2.45))
    fig.patch.set_facecolor('white')
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis('off')

    ax.text(
        0.5, 0.98,
        'Proof Architecture and Lean 4 Verification Map (HessianRigidity: 8 of 8 Compared Declarations)',
        ha='center', va='top', fontsize=9.8, fontweight='bold', color='#102A43',
    )

    # Top row: analytical chain (4 boxes with visible gaps for arrows)
    top_y = 0.56
    bh = 0.34
    bw = 0.205
    gap = 0.042
    xs = [0.025 + i * (bw + gap) for i in range(4)]

    draw_box(
        ax, xs[0], top_y, bw, bh,
        '1. Homogenization (Prop. 1)',
        '$F(X,Y) = Y^n P(X/Y)$\n'
        '$\\det\\,\\mathrm{Hess}\\,F(x,1) = -(n{-}1)D_P(x)$\n'
        '$D_P \\geq 0 \\Leftrightarrow \\det\\,\\mathrm{Hess}\\,F \\leq 0$',
        fc='#EBF5FB', ec='#1B4F72',
    )
    draw_box(
        ax, xs[1], top_y, bw, bh,
        '2. Polar Log-Hessian',
        '$f(\\theta) = F(\\cos\\theta, \\sin\\theta)$\n'
        '$n^2 + n(\\log|f|)^{\'\'} + ((\\log|f|)\')^2 \\leq 0$\n'
        'Affine norm $a \\mapsto i$ preserves $\\rho$',
        fc='#EBF5FB', ec='#1B4F72',
    )
    draw_box(
        ax, xs[2], top_y, bw, bh,
        '3. Cayley Factorization',
        '$f = B\\,g$, $\\deg g \\leq m = n - 2s$\n'
        '$B(\\theta) = C\\prod |1 - u_j e^{2i\\theta}|^2$\n'
        '$(\\log B)^{\'\'} \\geq -8\\sum \\rho_j/(1{-}\\rho_j)^2$',
        fc='#E8F8F5', ec='#117864',
    )
    draw_box(
        ax, xs[3], top_y, bw, bh,
        '4. Chebyshev-Lobatto',
        '$h(t) = g(\\theta_0{+}t)/g(\\theta_0)$, $|h| \\leq 1$\n'
        '$-h^{\'\'}(0) = R\'(1) \\leq T_m\'(1) = m^2$\n'
        'Equality $\\Rightarrow h(t) \\equiv \\cos(mt)$',
        fc='#E8F8F5', ec='#117864',
    )

    for i in range(3):
        arrow(ax, xs[i] + bw + 0.011, top_y + bh / 2,
              xs[i + 1] - 0.011, top_y + bh / 2)

    # Bottom row: main theorem outputs (3 boxes with visible gaps)
    bot_y = 0.04
    bw_bot = 0.285
    gap_bot = 0.047
    xs_bot = [0.025 + i * (bw_bot + gap_bot) for i in range(3)]

    draw_box(
        ax, xs_bot[0], bot_y, bw_bot, bh,
        '5. Cluster & Multiplicity (Thm. 2\u20133, Cor. 5)',
        'Evaluate at $\\max |g|$, drop $((\\log|f|)\')^2 \\geq 0$:\n'
        'Thm. 2 ($n \\leq m^2 + 8\\sum \\rho_j/(1{-}\\rho_j)^2$) $\\to$ invert: Cor. 5\n'
        'Repeated root $z_j \\equiv a$ ($B \\equiv 1$) $\\Rightarrow n \\leq m^2$ (Thm. 3)',
        fc='#FEF9E7', ec='#9A7D0A',
    )
    draw_box(
        ax, xs_bot[1], bot_y, bw_bot, bh,
        '6. Endpoint Rigidity & Strict (Thm. 4, Prop. 6)',
        'All $z_j = a$ ($B \\equiv 1$) and $n = m^2$: $g(\\theta) = c\\cos(m(\\theta{-}\\theta_0))$\n'
        '$\\Rightarrow c(X^2{+}Y^2)^s\\mathrm{Re}((X{+}iY)^m)$ uniquely (Thm. 4)\n'
        '$m \\geq 2$ vanishing rays $\\Rightarrow$ no strict $D_P > 0$ (Prop. 6)',
        fc='#FEF9E7', ec='#9A7D0A',
    )
    draw_box(
        ax, xs_bot[2], bot_y, bw_bot, bh,
        '7. Sharp Positive Existence (Thm. 7\u20138)',
        'Dehomogenize $A_{s,m}$ at $Y = 1$, shift $x \\mapsto x{+}L$\n'
        '$\\exists\\,P$ ($P_k{>}0$, mult. $s$): $D_P \\geq 0 \\Leftrightarrow n \\leq m^2$\n'
        'and strict $D_P > 0 \\Leftrightarrow n < m^2$ (Thm. 7\u20138)',
        fc='#F5EEF8', ec='#6C3483',
    )

    # Clean crossing-free orthogonal routing:
    # Stage 3 -> Stage 5 (upper track y = 0.50), Stage 4 -> Stage 5 & Stage 6 (lower track y = 0.445)
    y_hi = 0.50
    y_lo = 0.445
    x_b5_left = xs_bot[0] + bw_bot * 0.40
    x_b5_right = xs_bot[0] + bw_bot * 0.72
    x_b6_in = xs_bot[1] + bw_bot * 0.55

    ax.plot([xs[2] + bw / 2, xs[2] + bw / 2, x_b5_left],
            [top_y - 0.011, y_hi, y_hi], color='#117864', lw=1.35, zorder=4)
    arrow(ax, x_b5_left, y_hi, x_b5_left, bot_y + bh + 0.011, color='#117864')

    ax.plot([xs[3] + bw / 2, xs[3] + bw / 2, x_b5_right],
            [top_y - 0.011, y_lo, y_lo], color='#117864', lw=1.35, zorder=4)
    arrow(ax, x_b5_right, y_lo, x_b5_right, bot_y + bh + 0.011, color='#117864')
    arrow(ax, x_b6_in, y_lo, x_b6_in, bot_y + bh + 0.011, color='#117864')

    arrow(ax, xs_bot[0] + bw_bot + 0.011, bot_y + bh / 2,
          xs_bot[1] - 0.011, bot_y + bh / 2, color='#9A7D0A')
    arrow(ax, xs_bot[1] + bw_bot + 0.011, bot_y + bh / 2,
          xs_bot[2] - 0.011, bot_y + bh / 2, color='#6C3483')

    fig.tight_layout(pad=0.18)
    fig.savefig(OUT, dpi=300, bbox_inches='tight')
    plt.close(fig)
    print(f'Wrote {OUT}')


if __name__ == '__main__':
    main()
