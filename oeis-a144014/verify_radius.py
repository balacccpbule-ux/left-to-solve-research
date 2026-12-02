"""Certify the blow-up radius for A'=1+x*A^4 using only integer arithmetic.

For v=1-1/A, dx/dv=(1-v)^2/(x+(1-v)^4). Each piecewise dyadic polynomial
is accompanied by a uniform, exactly recomputed residual bound. Error does
not amplify along the real ODE because the right-hand side decreases in x.
"""
from math import comb
import argparse
import json


def certificate(steps_power=7, degree=18, bits=160):
    steps = 1 << steps_power
    scale = 1 << bits
    if bits < 4*steps_power or degree < 4:
        raise ValueError("insufficient scaling or Taylor degree")
    x = 0
    error = 0
    least_denominator = None
    for i in range(steps):
        u = steps - i
        # U(t)=(u-t)/steps and dt spans [0,1].
        fourth = [(-1)**j * comb(4,j) * u**(4-j) * (scale//steps**4) for j in range(5)]
        rhs = [(-1)**j * comb(2,j) * u**(2-j) * (scale//steps**3) for j in range(3)]
        coefficients = [x]
        for k in range(1,degree+1):
            target = scale * (rhs[k-1] if k <= 3 else 0)
            for j in range(1,k):
                den_j = coefficients[j] + (fourth[j] if j <= 4 else 0)
                target -= den_j * (k-j) * coefficients[k-j]
            den = k * (x + fourth[0])
            if den <= 0:
                raise ArithmeticError("Taylor recurrence denominator")
            coefficients.append((2*target+den)//(2*den))
        denominator = coefficients[:]
        for j, val in enumerate(fourth):
            denominator[j] += val
        defect = [0]*(2*degree)
        for j,dj in enumerate(denominator):
            for k in range(1,degree+1):
                defect[j+k-1] += dj*k*coefficients[k]
        for j,val in enumerate(rhs):
            defect[j] -= scale*val
        lower_den = x - sum(abs(c) for c in coefficients[1:]) + (u-1)**4*(scale//steps**4)
        if lower_den <= 0:
            raise ArithmeticError("uniform denominator bound")
        least_denominator = lower_den if least_denominator is None else min(least_denominator,lower_den)
        error += (sum(abs(v) for v in defect)+lower_den-1)//lower_den
        x = sum(coefficients)
    if not (52731343741213*scale <= (x-error)*10**14
            and (x+error)*10**14 < 52731343741214*scale):
        raise ArithmeticError("OEIS radius bracket not certified")
    return {"steps":steps,"degree":degree,"binary_scale_bits":bits,
            "center_numerator":str(x),"error_numerator":str(error),
            "minimum_denominator_numerator":str(least_denominator),
            "lower_decimal_30": (x-error)*10**30//scale,
            "upper_decimal_30": ((x+error)*10**30+scale-1)//scale}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps-power",type=int,default=7)
    parser.add_argument("--degree",type=int,default=18)
    parser.add_argument("--bits",type=int,default=160)
    args=parser.parse_args()
    print(json.dumps(certificate(args.steps_power,args.degree,args.bits),indent=2))
