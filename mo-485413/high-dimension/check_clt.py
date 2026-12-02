"""Independent full-product spot check for the s=1 martingale CLT.

For independent uniform normals v_1,...,v_d in R^d, form the actual matrix
A=(I-v_d v_d^T)...(I-v_1 v_1^T) using rank-one matrix updates. No moment ODE,
free-probability approximation, eigenvalue surrogate, or Gaussian proxy is used
to generate D=tr(A)-||A||_F^2.

Prediction: D converges to N(0, sigma2), sigma2=exp(-2)*(e-5/2).
The standardized variance should approach 1, and P(D<0) should approach 1/2.
This script is empirical evidence, not a proof of either convergence.

The BLAS thread environment is capped before importing NumPy; threadpoolctl is
also used when available. Batched einsum contractions do not call BLAS GEMM.
Use --output to save the diagnostics as JSON.
"""
from __future__ import annotations

import argparse
from contextlib import nullcontext
import json
import math
import os
from pathlib import Path
import time

for _thread_variable in (
    "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
    "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS",
):
    os.environ[_thread_variable] = "1"

import numpy as np

try:
    from threadpoolctl import threadpool_limits, threadpool_info
except ImportError:
    threadpool_limits = None
    threadpool_info = lambda: []


SIGMA2 = math.exp(-2) * (math.e - 2.5)
SIGMA = math.sqrt(SIGMA2)


def full_product_samples(d: int, samples: int, batch: int, rng):
    """Return trace and squared Frobenius norm of independently sampled A."""
    traces = np.empty(samples)
    norms = np.empty(samples)
    for start in range(0, samples, batch):
        count = min(batch, samples - start)
        matrices = np.broadcast_to(np.eye(d), (count, d, d)).copy()
        for _ in range(d):
            normals = rng.normal(size=(count, d))
            normals /= np.sqrt(np.sum(normals * normals, axis=1))[:, None]
            rows = np.einsum("bi,bij->bj", normals, matrices, optimize=False)
            matrices -= normals[:, :, None] * rows[:, None, :]
        traces[start:start + count] = np.trace(matrices, axis1=1, axis2=2)
        norms[start:start + count] = np.einsum(
            "bij,bij->b", matrices, matrices, optimize=False)
    return traces, norms


def normal_cdf(x: float) -> float:
    return 0.5 * math.erfc(-x / math.sqrt(2))


def summarize(d: int, trace, norm, seconds: float):
    difference = trace - norm
    z = difference / SIGMA
    centered = z - np.mean(z)
    variance = float(np.var(z, ddof=1))
    second = float(np.mean(centered ** 2))
    ordered = np.sort(z)
    cdf = np.fromiter((normal_cdf(float(x)) for x in ordered), float)
    count = len(z)
    ranks = np.arange(1, count + 1) / count
    ks = max(float(np.max(ranks - cdf)), float(np.max(cdf - (ranks - 1 / count))))
    probability = float(np.mean(difference < 0))
    return {
        "dimension": d,
        "samples": count,
        "seconds": seconds,
        "mean_standardized": float(np.mean(z)),
        "variance_standardized": variance,
        "raw_variance": float(np.var(difference, ddof=1)),
        "failure_probability": probability,
        "failure_standard_error": math.sqrt(probability * (1 - probability) / count),
        "ks_distance_to_standard_normal": ks,
        "skewness": float(np.mean(centered ** 3) / second ** 1.5),
        "excess_kurtosis": float(np.mean(centered ** 4) / second ** 2 - 3),
        "standardized_quantiles_025_25_50_75_975": [
            float(x) for x in np.quantile(z, [0.025, 0.25, 0.5, 0.75, 0.975])],
        "mean_trace": float(np.mean(trace)),
        "mean_frobenius_squared": float(np.mean(norm)),
        "exact_expected_trace_and_frobenius_squared": d * (1 - 1 / d) ** d,
    }


def check_original_update():
    """Compare one rank-one product to direct multiplication of all factors."""
    rng = np.random.default_rng(231485413)
    rank_one = np.eye(4)
    direct = np.eye(4)
    for _ in range(4):
        v = rng.normal(size=4)
        v /= np.linalg.norm(v)
        rank_one -= np.outer(v, v @ rank_one)
        direct = (np.eye(4) - np.outer(v, v)) @ direct
    error = float(np.max(np.abs(rank_one - direct)))
    if error > 1e-13:
        raise AssertionError(f"Rank-one product does not match direct product: {error}")
    return error


def sphere_fourth_check():
    """Diagnostic for the exact centered quadratic-form fourth-moment formula."""
    eigenvalues = np.array([-2.0, -1.0, 0.0, 1.0, 2.0])
    d = len(eigenvalues)
    trace_b2 = float(np.sum(eigenvalues ** 2))
    trace_b4 = float(np.sum(eigenvalues ** 4))
    exact = (12 * trace_b2 ** 2 + 48 * trace_b4) / (d * (d + 2) * (d + 4) * (d + 6))
    rng = np.random.default_rng(418548531)
    vectors = rng.normal(size=(30000, d))
    vectors /= np.sqrt(np.sum(vectors * vectors, axis=1))[:, None]
    values = np.sum(vectors * vectors * eigenvalues[None, :], axis=1) ** 4
    return {
        "dimension": d,
        "samples": len(values),
        "exact_fourth_moment": exact,
        "sample_fourth_moment": float(np.mean(values)),
        "sample_standard_error": float(np.std(values, ddof=1) / math.sqrt(len(values))),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimensions", nargs="+", type=int, default=[24, 48, 96, 160])
    parser.add_argument("--samples", type=int, default=400)
    parser.add_argument("--batch", type=int, default=16)
    parser.add_argument("--seed", type=int, default=485413)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if min(args.dimensions) < 3 or args.samples < 10 or args.batch < 1:
        parser.error("Use dimensions >= 3, samples >= 10, and batch >= 1.")
    output_path = args.output
    limiter = threadpool_limits(limits=1) if threadpool_limits else nullcontext()
    with limiter:
        report = {
            "model": "original d-factor real uniform-sphere projection product",
            "diagnostic_only": True,
            "seed": args.seed,
            "batch": args.batch,
            "predicted_variance": SIGMA2,
            "predicted_standard_deviation": SIGMA,
            "rank_one_direct_product_max_error": check_original_update(),
            "spherical_fourth_moment_check": sphere_fourth_check(),
            "threadpools": [
                {key: pool[key] for key in ("user_api", "internal_api", "num_threads", "version")}
                for pool in threadpool_info()
            ],
            "results": [],
        }
        seeds = np.random.SeedSequence(args.seed).spawn(len(args.dimensions))
        print(f"Predicted variance = {SIGMA2:.12g}; SD = {SIGMA:.12g}", flush=True)
        print("d   samples    mean Z      var Z    failure   SE(failure)   KS(N01)   seconds", flush=True)
        for d, seed in zip(args.dimensions, seeds):
            started = time.perf_counter()
            trace, norm = full_product_samples(d, args.samples, args.batch, np.random.default_rng(seed))
            item = summarize(d, trace, norm, time.perf_counter() - started)
            report["results"].append(item)
            print(f"{d:3d} {args.samples:7d} {item['mean_standardized']:10.4f} "
                  f"{item['variance_standardized']:10.4f} {item['failure_probability']:10.4f} "
                  f"{item['failure_standard_error']:11.4f} {item['ks_distance_to_standard_normal']:10.4f} "
                  f"{item['seconds']:9.2f}", flush=True)
        if output_path:
            output_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            print(f"Saved {output_path}", flush=True)


if __name__ == "__main__":
    main()
