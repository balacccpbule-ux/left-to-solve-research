"""Check exact projection identities and estimate the 3D limiting failure rate.

Run with Python 3, NumPy and SymPy. The probability estimate uses independent
spherical normals through the exact joint sampling law for their dot products.
"""

import math

import numpy as np
import sympy as sp


def exact_checks():
    x, y, z, t = sp.symbols("x y z t")
    gram = sp.Matrix([[1, x, y], [x, 1, z], [y, z, 1]])
    identity = sp.eye(3)
    product = identity
    for i in range(3):
        projection = identity - identity[:, i] * gram[i, :]
        assert projection**2 == projection
        assert projection.T * gram == gram * projection
        product = projection * product
    tau = x**2 + y**2 + z**2 - x*y*z
    delta = x*y*z
    assert sp.expand(product.charpoly(t).as_expr() - t*(t**2-tau*t+delta)) == 0
    quarter = sp.Rational(1, 4)
    equiangular = product.subs({x: quarter, y: quarter, z: quarter})
    assert (equiangular**2).trace() == -sp.Rational(7, 4096)

    euclidean = identity
    for i in range(3):
        normal = sp.Matrix([-7 if j == i else 30 for j in range(3)]) / 43
        assert normal.dot(normal) == 1
        euclidean = (identity - normal * normal.T) * euclidean
    assert (euclidean**2).trace() == -sp.Rational(35275682635776000, 39959630797262576401)
    print("Exact checks passed: general characteristic polynomial and two negative traces.")


def estimate_limit(samples=8_000_000, batch=100_000, seed=485413):
    rng = np.random.Generator(np.random.PCG64(seed))
    complex_pairs = 0
    for start in range(0, samples, batch):
        size = min(batch, samples - start)
        x, y = rng.uniform(-1, 1, (2, size))
        azimuth = rng.uniform(0, 2 * math.pi, size)
        z = x*y + np.sqrt((1-x*x)*(1-y*y)) * np.cos(azimuth)
        delta = x*y*z
        tau = x*x + y*y + z*z - delta
        complex_pairs += int(np.count_nonzero(tau*tau < 4*delta))
    frequency = complex_pairs / samples
    standard_error = math.sqrt(frequency*(1-frequency)/samples) / 2
    print(f"Complex pairs: {complex_pairs:,} / {samples:,}, PCG64 seed {seed}")
    print(f"Estimated limiting failure probability: {frequency/2:.8f}")
    print(f"Estimated Monte Carlo standard error: {standard_error:.8f}")


def direct_matrix_check():
    """Power actual Euclidean projection matrices with logarithmic rescaling."""
    rng = np.random.Generator(np.random.PCG64(140853))
    samples = 100_000
    batch = 5000
    powers = (2, 8, 256, 16384)
    failures = dict.fromkeys(powers, 0)
    for _ in range(samples // batch):
        normals = rng.normal(size=(batch, 3, 3))
        normals /= np.linalg.norm(normals, axis=2, keepdims=True)
        projections = np.eye(3) - normals[:, :, :, None] * normals[:, :, None, :]
        scaled = projections[:, 2] @ projections[:, 1] @ projections[:, 0]
        log_scale = np.zeros(batch)
        for exponent in range(1, max(powers).bit_length()):
            scaled = scaled @ scaled
            factor = np.linalg.norm(scaled, axis=(1, 2))
            scaled /= factor[:, None, None]
            log_scale = 2 * log_scale + np.log(factor)
            power = 2**exponent
            if power in failures:
                trace = np.trace(scaled, axis1=1, axis2=2)
                # Actual A^power = exp(log_scale) * scaled, with ||scaled||_F = 1.
                positive = trace > 0
                count = np.count_nonzero(~positive)
                count += np.count_nonzero(log_scale[positive] > np.log(trace[positive]))
                failures[power] += int(count)
    for power, count in failures.items():
        print(f"Direct matrix check: s={power}, {count}/{samples} failures")


if __name__ == "__main__":
    exact_checks()
    estimate_limit()
    direct_matrix_check()
