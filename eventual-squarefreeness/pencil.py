"""Common single-thread setup and truncated heat matrix for the paper-seven checks."""
import ctypes
import os
from math import comb, factorial
from time import monotonic

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')
if os.name == 'nt':
    k = ctypes.windll.kernel32
    k.GetCurrentProcess.restype = ctypes.c_void_p
    k.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_ulong]
    assert k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)
else:
    os.nice(5)
from flint import ctx, fmpz_mat, nmod_mat
ctx.threads = 1


def labels(n):
    return [(i, j) for j in range(n - 1) for i in range(j + 1)]


def columns(n, t, b, weights=None):
    idx = {v: k for k, v in enumerate(labels(n))}
    w = [b*i for i in range(n-1)] if weights is None else weights
    for i, j in idx:
        col = []
        if j < n-2:
            col.append((idx[i, j+1], 1))
        if i < j:
            col.append((idx[i+1, j], 1))
        if i:
            col.append((idx[i-1, j-1], -w[i]))
        for k in range((j-i)//2):
            col.append((idx[i+k, j-2-k], w[j-k] - w[i+k+1]))
        for k in range((j-i+1)//2):
            col.append((idx[i+k, j-1-k], t*(j-i-2*k)))
        yield col


def matrix(n, t, b):
    N = comb(n, 2)
    A = fmpz_mat(N, N)
    for j, col in enumerate(columns(n, t, b)):
        for i, w in col:
            A[i, j] = w
    return A
