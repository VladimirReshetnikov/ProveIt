#!/usr/bin/env python3
"""Create two scientific figures accompanying convex_inverse_stability.tex.

No randomness is used. Figures illustrate the theorem and its analytic
near-disk construction; they do not supply numerical proofs.
Requires NumPy and Matplotlib. Default output is beside this script.
"""
from pathlib import Path
import argparse
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from verify_convex_stability import entropy_envelope, smooth_likelihood


def clean(ax):
    ax.spines[["top", "right"]].set_visible(False)
    ax.grid(alpha=.17, linewidth=.6)
    ax.tick_params(labelsize=9)


def save(fig, directory, name):
    fig.savefig(directory / (name + ".pdf"), bbox_inches="tight")
    fig.savefig(directory / (name + ".png"), dpi=190, bbox_inches="tight")
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parent / "figures")
    out = parser.parse_args().output
    out.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.labelsize": 10, "axes.titlesize": 11,
                         "pdf.fonttype": 42, "ps.fonttype": 42})
    blue, orange, purple = "#136F8A", "#BC6331", "#6E559C"

    delta = np.linspace(0, 6, 601)
    tv = np.tanh(delta / 4)
    kl = np.array([entropy_envelope(float(x)) for x in delta])
    fig, axes = plt.subplots(1, 2, figsize=(8.8, 3.5), constrained_layout=True)
    axes[0].plot(delta, tv, color=blue, lw=2.3,
                 label=r"$T(\delta)=\tanh(\delta/4)$")
    axes[0].set(xlim=(0, 6), ylim=(0, 1), xlabel=r"Data log-oscillation $\delta$",
                ylabel="Maximum total variation", title="Probability displacement")
    axes[0].legend(frameon=False, loc="lower right", fontsize=10)
    axes[1].plot(delta, delta * tv, color=orange, lw=2.3,
                 label=r"Jeffreys: $\delta\tanh(\delta/4)$")
    axes[1].plot(delta, kl, color=purple, lw=2.3,
                 label=r"Either directed KL: $H(\delta)$")
    axes[1].set(xlim=(0, 6), ylim=(0, 6), xlabel=r"Data log-oscillation $\delta$",
                ylabel="Maximum divergence (nats)", title="Information displacement")
    axes[1].legend(frameon=False, loc="upper left", fontsize=9)
    for ax in axes:
        clean(ax)
    fig.suptitle("Exact stability envelopes for normalized cone-volume measures",
                 fontsize=13, fontweight="semibold")
    save(fig, out, "convex_sharp_moduli")

    size, frequency, p, target_delta, steepness = 65536, 16, .3, 2., 64.
    theta = 2 * np.pi * np.arange(size) / size
    base_rho = smooth_likelihood(target_delta, steepness, size, "tv_jeffreys")
    rho = base_rho[(frequency * np.arange(size)) % size]
    modes = np.fft.fftfreq(size, d=1 / size)
    denom = 1 - modes**2
    resonant = np.abs(modes) == 1
    denom[resonant] = 1
    coefficients = np.fft.fft(rho) / denom
    coefficients[resonant] = 0
    h = np.fft.ifft(coefficients).real
    hp = np.fft.ifft(1j * modes * coefficients).real
    x, y = h * np.cos(theta) - hp * np.sin(theta), h * np.sin(theta) + hp * np.cos(theta)
    q = h * rho
    q /= q.mean()
    f = h**(1-p) * rho
    actual_delta = float(np.ptp(np.log(f)))
    actual_tv = float(np.mean(np.abs(q-1)) / 2)
    hausdorff = float(np.max(np.abs(h-1)))
    fig = plt.figure(figsize=(9.3, 4.3), constrained_layout=True)
    grid = fig.add_gridspec(2, 2, width_ratios=(1, 1.4))
    ax_shape = fig.add_subplot(grid[:, 0])
    ax_support = fig.add_subplot(grid[0, 1])
    ax_density = fig.add_subplot(grid[1, 1])
    ax_shape.plot(np.cos(theta), np.sin(theta), color="#9EA4A8", lw=2.4,
                  label="Unit disk")
    ax_shape.plot(x, y, color=blue, lw=.9, label="Constructed body")
    ax_shape.set_aspect("equal")
    ax_shape.set(xlim=(-1.13, 1.13), ylim=(-1.13, 1.13), xlabel="$x$", ylabel="$y$",
                 title="Almost indistinguishable boundaries")
    ax_shape.legend(frameon=False, loc="upper center", bbox_to_anchor=(.5, -.20),
                    fontsize=9, ncol=2)
    ax_shape.text(.03, .04,
                  "Hausdorff distance = " + f"{hausdorff:.4f}" + "\n"
                  "Total variation = " + f"{actual_tv:.4f}",
                  transform=ax_shape.transAxes, fontsize=9,
                  bbox=dict(boxstyle="round,pad=.4", fc="white", ec="#DDDDDD"))
    # Display two normal-angle periods. Geometry uses the full circle.
    selected = theta <= 4 * np.pi / frequency
    period = theta[selected] * frequency / (2*np.pi)
    ax_support.plot(period, 1000 * (h[selected] - 1), color=blue, lw=1.7)
    ax_support.axhline(0, color="#A7ADB1", lw=.7)
    ax_support.set(xlim=(0, 2), ylabel=r"$10^3(h-1)$", title="Tiny support perturbation")
    ax_support.tick_params(labelbottom=False)
    ax_density.plot(period, q[selected], color=orange, lw=1.7,
                    label=r"Cone-volume density $dQ/dP$")
    ax_density.axhline(1, color="#8E969B", lw=1, linestyle="--", label="Disk density")
    ax_density.set(xlim=(0, 2), xlabel=r"Normal angle in periods: $k\theta/(2\pi)$",
                    ylabel="Probability density", title="Persistent information contrast")
    ax_density.legend(frameon=True, facecolor="white", edgecolor="white",
                      framealpha=.94, fontsize=8, loc="upper right")
    for ax in [ax_shape, ax_support, ax_density]:
        clean(ax)
    fig.suptitle("Smooth, centrally symmetric near-disk sharpness construction",
                 fontsize=13, fontweight="semibold")
    save(fig, out, "convex_near_disk")
    metadata = dict(frequency=frequency, p=p, target_log_oscillation=target_delta,
                    smooth_transition_steepness=steepness, grid_size=size,
                    actual_log_oscillation=actual_delta, actual_tv=actual_tv,
                    tv_bound=float(np.tanh(actual_delta / 4)),
                    hausdorff_distance=hausdorff,
                    note="Illustration, not a proof. Bounds and convergence proved in manuscript.")
    (out / "convex_figure_metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(json.dumps(metadata, indent=2))


if __name__ == "__main__":
    main()
