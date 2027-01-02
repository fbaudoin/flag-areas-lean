"""Numerical checks of displayed formulas, independent of the Lean proofs.

    python3 checks/formulas.py        (needs numpy and scipy)

The generators of §§4.2 and 5 are compared with half the sum of the second
derivatives along right-invariant directions at a random unitary matrix.
The transform of §4.3 is compared with a Galerkin solution of its
Feynman–Kac equation for n = 2. This script is not part of verify.sh.
"""

import numpy as np
from numpy.polynomial import legendre as L
from scipy.linalg import expm
from scipy.special import eval_jacobi, gammaln

rng = np.random.default_rng(1)


def report(name, x, y, tol):
    err = abs(x - y) / max(1, abs(y))
    print(f"{name:42s} {x: .10f} {y: .10f}  relative error {err:.1e}")
    if not err < tol:
        raise SystemExit(f"Mismatch in {name}")


def unitary(n):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


def directions(n, c=None):
    """Horizontal directions, then i c_j E_jj when speeds are given."""
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            for a, b in ((1, -1), (1j, 1j)):
                m = np.zeros((n, n), complex)
                m[i, j], m[j, i] = a, b
                out.append(m)
    for i in range(n if c is not None else 0):
        m = np.zeros((n, n), complex)
        m[i, i] = 1j * c[i]
        out.append(m)
    return out


def second(g, h):
    return (-g(2*h) + 16*g(h) - 30*g(0) + 16*g(-h) - g(-2*h)) / (12*h*h)


def half_squares(G, U, dirs, h=2e-3):
    return sum(second(lambda s: G(U @ expm(s*A)), h) for A in dirs) / 2


def generators(n=3):
    U, r = unitary(n), n - 1
    c = np.array([0.3, 1.7, 2.4])
    a, b, d = rng.normal(size=(3, n))
    th0 = np.angle(U[r])
    mass = lambda V: abs(V[r])**2
    angle = lambda V: th0 + np.angle(V[r] * np.exp(-1j*th0))
    lam, th = mass(U), angle(U)

    # Masses and angles with speeds c. Exact derivatives of e^{a·λ} cos(b·θ + d·λ).
    f = lambda V: (np.exp((a + 1j*d) @ mass(V) + 1j*b @ angle(V))).real
    E, p = np.exp((a + 1j*d) @ lam + 1j*b @ th), a + 1j*d
    val = 0
    for j in range(n):
        val += 2*lam[j]*(1 - lam[j])*p[j]**2 + 2*(1 - n*lam[j])*p[j]
        val += ((1 - lam[j])/(2*lam[j]) + c[j]**2/2) * (1j*b[j])**2
        for k in range(n):
            if k != j:
                val += -2*lam[j]*lam[k]*p[j]*p[k] + (1j*b[j])*(1j*b[k])/2
    report("§5 masses and angles, unequal speeds",
           half_squares(f, U, directions(n, c)), (val*E).real, 1e-6)

    # Sphere generator: difference from speed √2.
    M = rng.normal(size=(2*n, 2*n)); M = M + M.T
    v = rng.normal(size=2*n)
    F = lambda z: (lambda x: np.sin(v @ x) + x @ M @ x)(np.r_[z.real, z.imag])
    G = lambda V: F(V[r])
    turn = lambda i, s: F(U[r] * np.exp(1j*s*(np.arange(n) == i)))
    diff = half_squares(G, U, directions(n, c)) - half_squares(G, U, directions(n, [2**.5]*n))
    report("§5 sphere generator minus speed √2", diff,
           sum((c[i]**2 - 2)/2 * second(lambda s: turn(i, s), 2e-3) for i in range(n)), 1e-6)

    # Affine coordinates and angles (§4.2).
    K = rng.normal(size=(r, n)) + 1j*rng.normal(size=(r, n))
    g = lambda V: np.exp(.3*np.sum((K*V[:r]/V[r]).real)) * np.cos(b @ angle(V))
    w = U[:r]/U[r]
    R = np.sum(abs(w)**2, axis=0)
    e0, C, S = np.exp(.3*np.sum((K*w).real)), np.cos(b @ th), -np.sin(b @ th)
    dz, db = .15*K, .15*K.conj()
    lap = 0
    for k in range(r):
        for j in range(n):
            for m in range(r):
                for q in range(n):
                    A = (w[k, q] - w[k, j]) * (w[m, j] - w[m, q])
                    B = (1 + R[j])*((k == m) + w[k, j]*w[m, j].conj()) if j == q else 0
                    lap += 4*B*dz[k, j]*db[m, q] - 2*A*dz[k, j]*dz[m, q] \
                        - 2*np.conj(A)*db[k, j]*db[m, q]
    val = (lap/2 - sum((R[j] if j == k else 1)*b[j]*b[k] for j in range(n) for k in range(n))/2) * C
    for j in range(n):
        for k in range(r):
            for m in range(n):
                co = -1j*(1 + R[j])*w[k, j] if m == j else 1j*(w[k, j] - w[k, m])
                val += S*b[j]*(co*dz[k, m] + np.conj(co)*db[k, m])
    report("§4.2 affine coordinates and angles",
           half_squares(g, U, directions(n)), (e0*val).real, 1e-6)


def transform():
    """∫ g(y) F(u; x, y) q(x, y) dy for the §4.3 transform F, against the PDE
    ∂v = 2x(1-x)v'' + 2(1-2x)v' - V v, V = (u₁²(1-x)/x + u₂² x/(1-x))/2 + u₁u₂."""
    s, ws = L.leggauss(400)
    s = (s + 1)/2
    ws = ws/2 * 140*s**3*(1 - s)**3
    xs = np.clip(s**4*(35 - 84*s + 70*s**2 - 20*s**3), 1e-14, 1 - 1e-12)

    def W(k1, k2, y):
        return np.exp(gammaln(k1+k2+1) - gammaln(k1+.5) - gammaln(k2+.5)) * y**(k1-.5)*(1-y)**(k2-.5)

    def q(k1, k2, t, x, y, N=60):
        tot = 0
        for m in range(N):
            P = lambda z: eval_jacobi(m, k2-.5, k1-.5, 2*z - 1)
            tot = tot + np.exp(-m*(m+k1+k2)*t)*P(x)*P(y)/np.sum(ws*W(k1, k2, xs)*P(xs)**2)
        return tot

    g = lambda y: 1 + y - 2*y**3
    x, t, N = .35, .3, 40
    for u in ([.7, 1.3], [.7, -1.3], [2., .4]):
        a = np.abs(u)
        head = np.exp(-t*a.sum() - t*(u[0]*u[1] + a[0]*a[1]))
        F = head*(x/xs)**(a[0]/2)*((1-x)/(1-xs))**(a[1]/2) \
            * q(.5+a[0], .5+a[1], 2*t, x, xs)*W(.5+a[0], .5+a[1], xs)
        left = np.sum(ws*g(xs)*F)
        V = (u[0]**2*(1-xs)/xs + u[1]**2*xs/(1-xs))/2 + u[0]*u[1]
        w0 = xs**(a[0]/2)*(1-xs)**(a[1]/2)
        basis = [[0]*m + [1] for m in range(N)]
        B = np.array([L.legval(2*xs-1, e) for e in basis])
        dB = np.array([2*L.legval(2*xs-1, L.legder(e)) if len(e) > 1 else 0*xs for e in basis])
        phi = B*w0
        dphi = dB*w0 + phi*(a[0]/2/xs - a[1]/2/(1-xs))
        mass = (phi*ws) @ phi.T
        stiff = -(dphi*2*xs*(1-xs)*ws) @ dphi.T - (phi*V*ws) @ phi.T
        coef = expm(t*np.linalg.solve(mass, stiff)) @ np.linalg.solve(mass, (phi*ws) @ g(xs))
        at = np.array([L.legval(2*x-1, e) for e in basis])*x**(a[0]/2)*(1-x)**(a[1]/2)
        report(f"§4.3 transform, n = 2, u = {u}", left, coef @ at, 1e-5)


if __name__ == "__main__":
    generators()
    transform()
    print("All formulas agree.")
