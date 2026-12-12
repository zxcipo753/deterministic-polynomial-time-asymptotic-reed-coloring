"""Constructive midpoint colouring. Pure Python 3.8+, standard library only.

Call solve(graph(n, edges)) for deterministic colouring, or pass SystemRandom()
as rng for Las Vegas colouring. A zero in a partial colouring denotes a hole.
The test driver also calls the very same routines with smaller trial budgets.
"""
import ast
from collections import Counter, defaultdict, namedtuple
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
from random import Random, SystemRandom


def need(ok, why):
    if not ok:
        raise ValueError(why)


def graph(n, edges):
    a = [set() for _ in range(n)]
    for x, y in edges:
        need(0 <= x < n and 0 <= y < n and x != y, "simple graph")
        a[x].add(y)
        a[y].add(x)
    return tuple(map(frozenset, a))


def clique(a, vertices):
    return all(y in a[x] for x, y in combinations(vertices, 2))


def proper(a, f):
    return len(a) == len(f) and all(
        not c or all(y < x or f[y] != c for y in a[x]) for x, c in enumerate(f))


def holes(f):
    return tuple(x for x, c in enumerate(f) if not c)


def degree_bound(a):
    return 1 + max(map(len, a), default=-1)


def greedy(a, f, first, last, stats):
    g = list(f)
    for x in holes(f):
        seen = {g[y] for y in a[x]}
        c = next((c for c in range(first, last+1) if c not in seen), 0)
        g[x] = c
        stats["greedy"] += bool(c)
    need(proper(a, g), "greedy")
    return tuple(g)


def arrows(a, f):
    out = []
    for row in a:
        cnt = Counter(f[x] for x in row)
        out.append(tuple(sorted(x for x in row if f[x] and cnt[f[x]] == 1)))
    return out


def rainbow(f, path, out):
    return (not f[path[0]] and len(set(f[y] for y in path[1:])) == len(path)-1
            and all(y in out[x] for x, y in zip(path, path[1:])))


def edits(f, path):
    return tuple((x, f[y]) for x, y in zip(path, path[1:]))


def shift(a, f, paths, gain=0):
    g = list(f)
    for path in paths:
        g[path[-1]] = 0
        for x, c in edits(f, path):
            g[x] = c
    need(proper(a, g) and g.count(0) == f.count(0)-gain, "shift")
    return tuple(g)


def clash(a, f, u, v):
    return (not set(u).isdisjoint(v) or
            any(c == d and y in a[x] for x, c in edits(f, u) for y, d in edits(f, v)))


def counts(a, f):
    return tuple(sum(not f[y] for y in row) for row in a)


def advance(before, after, b):
    return after < b or after < before


def parameters(D, w):
    ell = (D-1).bit_length()
    u = isqrt(isqrt(D**3))
    b = 128*ell*(u + (u**4 < D**3))
    k = (D+w+1)//2 + b
    R = w+b
    T = (R*ell+b-1)//b if b else 1
    p = F(1, isqrt(D-1)+1)
    return k, b, R, T, p


Result = namedtuple("Result", "kind value")


class Flow:
    """Sparse distribution. A packet is a rainbow prefix with integer mass."""
    def __init__(self, a, f, k, w, R, T, stats):
        self.a, self.f, self.k, self.w = a, f, k, w
        self.R, self.T, self.stats = R, T, stats
        self.out = arrows(a, f)
        self.L, self.unit = 4*T*T, R**T
        self.bound = [self.unit*F(4*T*w, (4*T-1)*R)**i for i in range(T+1)]
        self.inc, self.mass, self.live = [{}], [{}], [set(holes(f))]
        self.law = {h: [] for h in holes(f)}

    def route(self, packets):
        f, R, stats = self.f, self.R, self.stats
        arrivals, inc = defaultdict(list), defaultdict(Counter)
        for x in sorted(packets):
            supply = sum(z for path, z in packets[x])
            need(supply % R == 0, "packet denominator")
            cap = {y: supply//R for y in self.out[x]}
            for path, z in packets[x]:
                used = {f[y] for y in path[1:]}
                choices = [y for y in self.out[x] if f[y] not in used]
                if len(choices) < R:
                    g = list(shift(self.a, f, (path,)))
                    seen = {g[y] for y in self.a[x]}
                    c = next((i for i in range(1, self.k+1) if i not in seen), 0)
                    if not c:
                        return Result("shortage", path)
                    g[x] = c
                    stats["single"] += 1
                    stats["shift_length"] += len(path)-1
                    return Result("augment", tuple(g))
                for y in choices:
                    if cap[y]:
                        q = min(z, cap[y])
                        arrivals[y].append((path+(y,), q))
                        inc[y][x] += q
                        cap[y] -= q
                        z -= q
                        stats["pieces"] += 1
                        if not z:
                            break
                need(z == 0, "capacity exhaustion")
        self.inc.append(dict(inc))
        self.mass.append({y: sum(row.values()) for y, row in inc.items()})
        self.live.append(set())
        return Result("arrivals", arrivals)

    def prefix(self, j, x, banned, avoid):
        rev = [x]
        banned = set(banned)
        while j:
            need(x in self.live[j] and self.f[x] not in banned, "unsafe prefix")
            banned.add(self.f[x])
            pred = sorted(self.inc[j][x])
            if j == 1:
                x = next(h for h in pred if h != avoid)
            else:
                x = next(y for y in pred if self.f[y] not in banned)
            rev.append(x)
            j -= 1
        return tuple(reversed(rev))

    def obstruction(self, i, tails):
        """One representative per eligible colour (per hole at level zero)."""
        a, f, st = self.a, self.f, self.stats
        reps = tuple(sorted(tails))
        pair = next(((x, y) for x, y in combinations(reps, 2) if y not in a[x]), None)
        if pair is None:
            if len(reps) > self.w:
                st["clique"] += 1
                return Result("clique", reps[:self.w+1])
            return None
        x, y = pair
        u, v = tails[x], tails[y]
        need(u[-1] == v[-1] and tuple(f[z] for z in u[1:]) == tuple(f[z] for z in v[1:]),
             "suffix mismatch")
        if i:
            s = {f[z] for z in u[1:]}
            left = self.prefix(i, x, s | {f[y]}, None)
            right = self.prefix(i, y, s | {f[z] for z in left[1:]}, left[0])
        else:
            left, right = (x,), (y,)
        m = next(t for t in range(1, len(u)) if u[t] == v[t])
        P, Q = left+u[1:m+1], right+v[1:m+1]
        need(rainbow(f, P, self.out) and rainbow(f, Q, self.out), "fork path")
        need(set(P).intersection(Q) == {P[-1]}, "first meeting")
        st["double"] += 1
        st["replaced"] += int(i > 0)
        st["tail_steps"] += m
        return Result("augment", shift(a, f, (P, Q), 1))

    def trace(self, j, tails):
        """Follow one excessive bucket. The tails include their initial vertex."""
        f, st, w = self.f, self.stats, self.w
        while j >= 1:
            st["trace"] += 1
            need(sum(self.mass[j][x] for x in tails) > self.bound[j], "trace invariant")
            forbidden = {f[z] for z in next(iter(tails.values()))}
            groups = defaultdict(dict)
            for x in sorted(tails):
                for y in sorted(self.inc[j][x]):
                    if j == 1 or f[y] not in forbidden:
                        groups[y if j == 1 else f[y]][y] = (y,) + tails[x]
            if len(groups) > w:
                reps = {min(g): g[min(g)] for g in groups.values()}
                result = self.obstruction(j-1, reps)
                need(result is not None, "no obstruction")
                return result
            need(j > 1, "overweight starts")
            tails = next(g for g in groups.values()
                         if sum(self.mass[j-1][y] for y in g) > self.bound[j-1])
            j -= 1
        raise ValueError("empty trace")

    def decide(self, j, x):
        """Continue iff the final transition is sufficiently spread out."""
        inc = self.inc[j][x]
        if self.mass[j][x] > self.bound[j]:
            return self.trace(j, {x: (x,)})
        if j == self.T:
            return Result("stop", None)
        if j == 1:
            return Result("live" if len(inc) >= 2 else "stop", None)
        buckets = Counter()
        for y, q in inc.items():
            buckets[self.f[y]] += q
        b = max(buckets, key=buckets.get)
        if self.L*buckets[b] <= self.mass[j][x]:
            return Result("live", None)
        if self.R*buckets[b] > self.bound[j-1]:
            return self.trace(j-1, {y: (y, x) for y in inc if self.f[y] == b})
        return Result("stop", None)

    def build(self):
        st, n = self.stats, len(self.f)
        packets = {h: [((h,), self.unit)] for h in self.law}
        done = 0
        for j in range(1, self.T+1):
            batch = self.route(packets)
            if batch.kind != "arrivals":
                return batch
            packets = {}
            for x, rows in sorted(batch.value.items()):
                dec = self.decide(j, x)
                if dec.kind == "live":
                    self.live[j].add(x)
                    packets[x] = rows
                    st["live"] += 1
                elif dec.kind == "stop":
                    for path, z in rows:
                        self.law[path[0]].append((path, F(z, self.unit)))
                    done += len(rows)
                    st["early"] += int(j < self.T)
                else:
                    return dec
            st["layers"] += 1
            need(done+sum(map(len, packets.values())) <= n+j*n*n, "support bound")
            if not packets:
                break
        need(all(sum(q for path, q in rows) == 1 for rows in self.law.values()), "unit law")
        return Result("law", self.law)


def ball(a, v, r):
    seen, fringe = {v}, {v}
    for _ in range(r):
        fringe = {y for x in fringe for y in a[x]} - seen
        if not fringe:
            break
        seen.update(fringe)
    return seen


def sample(options, rng, stats):
    # All denominators divide the product. Use the lcm incrementally.
    total = 1
    for path, q in options:
        total = (total//gcd(total, q.denominator))*q.denominator
    if total == 1:
        return options[0][0]
    while True:
        t = rng.getrandbits((total-1).bit_length())
        stats["draws"] += 1
        if t < total:
            break
    for path, q in options:
        t -= q.numerator * (total//q.denominator)
        if t < 0:
            return path
    raise ValueError("deficient law")


class Round:
    def __init__(self, a, f, law, b, p, T, stats):
        self.a, self.f, self.b, self.p, self.T, self.st = a, f, b, p, T, stats
        self.H, self.n, self.before = holes(f), len(f), counts(a, f)
        need(tuple(sorted(law)) == self.H and 0 < p <= 1, "round variables")
        self.options = {}
        for h in self.H:
            choices = [(path, p*q) for path, q in law[h]]
            if p < 1:
                choices.insert(0, (None, 1-p))
            need(all(q > 0 for path, q in choices) and
                 sum(q for path, q in choices) == 1, "proposal distribution")
            self.options[h] = tuple(choices)
        self.scope = {}
        for v in range(self.n):
            if len(a[v]) < b:
                continue
            scope = tuple(sorted(set(self.H) & ball(a, v, 3*T+2)))
            if scope:
                self.scope[v] = scope
        self.scale = F(1, 2**((p*b)//64))

    def clear(self, path, previous):
        return path is not None and all(
            prev is None or not clash(self.a, self.f, path, prev) for prev in previous)

    def outcome(self, proposals):
        prev, kept = [], []
        for h in self.H:
            path = proposals[h]
            if self.clear(path, prev):
                kept.append(path)
            prev.append(path)
        g = shift(self.a, self.f, kept)
        after = counts(self.a, g)
        bad = tuple(v for v in range(self.n)
                    if not advance(self.before[v], after[v], self.b))
        need(all(v in self.scope for v in bad), "event locality")
        self.st["evaluations"] += 1
        return g, bad, kept

    def finite_scale(self):
        """Optional pilot only. Refuse to expand more than n squared outcomes."""
        size = 1
        for h in self.H:
            size *= len(self.options[h])
            if size > self.n*self.n:
                return False
        self.scale = F(1)
        lower = F(64*self.n**4)
        for pattern in product(*(self.options[h] for h in self.H)):
            draws = {h: item[0] for h, item in zip(self.H, pattern)}
            _, bad, _ = self.outcome(draws)
            for v in bad:
                value = self.estimate(v, tuple(draws[h] for h in self.scope[v]))
                lower = min(lower, value)
            self.st["leaves"] += 1
        # The largest power of two <= lower is a certified divisor.
        if lower < 1:
            return False
        self.scale = F(1, 1 << ((lower//1).bit_length()-1))
        return True

    def run(self, rng=None, limit=None):
        pos = Counter()
        table = None
        if rng is None:
            if limit is not None and not self.finite_scale():
                return None
            table = deterministic_table(self, limit is not None)
            if table is None:
                return None

        def choose(h):
            if table is None:
                return sample(self.options[h], rng, self.st)
            return table[h, pos[h]]

        draws = {h: choose(h) for h in self.H}
        steps = 0
        while True:
            g, bad, kept = self.outcome(draws)
            if not bad:
                self.st["rounds"] += 1
                self.st["kept"] += len(kept)
                self.st["parallel"] += int(len(kept) >= 2)
                return g
            if limit is not None and steps == limit:
                return None
            for h in self.scope[bad[0]]:
                if table is not None:
                    pos[h] += 1
                draws[h] = choose(h)
                self.st["refreshed"] += 1
            self.st["resampled"] += 1
            steps += 1

    def cost(self, v, h, path):
        if path is None:
            return F(0)
        return sum((q for x in self.scope[v] if x > h and x in self.a[v]
                    for other, q in self.options[x]
                    if other is not None and clash(self.a, self.f, path, other)), F(0))

    def estimate(self, v, prefix):
        # Products of three normalized one-step factors, in increasing hole order.
        end, blocked, saved = F(1), F(1), F(1)
        crowded = 2*self.before[v] >= self.b
        previous = []
        for h, chosen in zip(self.scope[v], prefix):
            choices = self.options[h]
            row = self.a[v]
            ey = sum((q for path, q in choices if path and path[-1] in row), F(0))
            end *= F(1+int(bool(chosen and chosen[-1] in row)), 1+ey)
            if crowded:
                eu = sum(q*self.cost(v, h, path) for path, q in choices)
                blocked *= F(1+self.cost(v, h, chosen), 1+eu)
                if h in row:
                    qh = sum((q for path, q in choices if self.clear(path, previous)), F(0))
                    saved *= F(2-int(self.clear(chosen, previous)), 2-qh)
            previous.append(chosen)
        return self.scale*(end+blocked+saved)


def witness_size(n, d):
    r, power = 1, 4*d
    while power < 2*n:
        r += 1
        power *= 4*d
    return r


def witnesses(rd, r):
    """Depth-first words. Each tree has an untested auxiliary root."""
    scopes = {v: set(row) for v, row in rd.scope.items()}
    adj = {v: tuple(w for w in scopes if not row.isdisjoint(scopes[w]))
           for v, row in scopes.items()}
    forest = []
    for root in adj:
        stack = [((), (root,))]
        while stack:
            nodes, spine = stack.pop()
            if len(nodes) >= r:
                # Deeper uses of a variable read earlier columns of its table.
                pos = Counter()
                desc = []
                for depth, v in sorted(nodes, reverse=True):
                    keys = tuple((h, pos[h]) for h in rd.scope[v])
                    desc.append((v, keys))
                    pos.update(rd.scope[v])
                forest.append(tuple(desc))
            if len(nodes) < 2*r-1:
                for dep in range(1, len(spine)+1):
                    for v in adj[spine[dep-1]]:
                        if all(d != dep or scopes[v].isdisjoint(scopes[u])
                               for d, u in nodes):
                            stack.append((nodes+((dep, v),), spine[:dep]+(v,)))
    return forest


def potential(rd, forest, table):
    total = F(0)
    for tree in forest:
        value = F(1)
        for v, keys in tree:
            prefix = []
            for key in keys:
                if key not in table:
                    break
                prefix.append(table[key])
            value *= rd.estimate(v, prefix)
        total += value
    return total


def deterministic_table(rd, trial=False):
    scopes = [set(row) for row in rd.scope.values()]
    d = max((sum(not s.isdisjoint(t) for t in scopes) for s in scopes), default=1)
    r = witness_size(rd.n, d)
    forest = witnesses(rd, r)
    rd.st["trees"] += len(forest)
    table = {}
    value = potential(rd, forest, table)
    if trial and value >= 1:
        return None
    need(value < 1, "insufficient deterministic slack")
    for h in rd.H:
        for i in range(2*r):
            best, choice = None, None
            for path, q in rd.options[h]:
                table[h, i] = path
                score = potential(rd, forest, table)
                if best is None or score < best:
                    best, choice = score, path
            table[h, i] = choice
            need(best <= value, "martingale order")
            value = best
            rd.st["cells"] += 1
    need(all(key in table for tree in forest for v, keys in tree for key in keys),
         "tree requests unassigned column")
    return table


def phase(a, k, b, w, R, T, p, stats, rng=None, limit=None, initial=None):
    """One fixed clique guess. limit is only for off-theorem small tests."""
    n = len(a)
    f = greedy(a, (0,)*n, 1, k, stats) if initial is None else initial
    need(proper(a, f) and all(0 <= c <= k for c in f), "initial colouring")
    steps = 0
    while max(counts(a, f), default=0) >= b:
        law = Flow(a, f, k, w, R, T, stats).build()
        if law.kind == "augment":
            need(valid_gain(a, f, law.value, k), "invalid gain")
            f = law.value
        elif law.kind == "clique":
            need(len(law.value) > w and clique(a, law.value), "invalid obstruction")
            return law
        elif law.kind == "shortage":
            need(limit is not None, "forward proof violated")
            return law
        else:
            rd = Round(a, f, law.value, b, p, T, stats)
            f = rd.run(rng, limit)
            if f is None:
                return Result("timeout", None)
        steps += 1
        need(steps <= n+(n+1)*n, "phase bound")
    result = greedy(a, f, k+1, k+b, stats)
    need(not holes(result), "fresh palette")
    return Result("colour", result)


def valid_gain(a, old, new, k):
    return (proper(a, new) and new.count(0)+1 == old.count(0)
            and all(0 <= c <= k for c in new))


def candidate(a, K, stats=None, rng=None):
    """Either colour within K or give a clique witnessing K below the guarantee."""
    if stats is None:
        stats = Counter()
    D = degree_bound(a)
    if K >= D:
        return Result("colour", greedy(a, (0,)*len(a), 1, D, stats))
    b = parameters(D, 1)[1]
    w = 2*(K-2*b)-D
    if w < 1:
        return Result("clique", (0,))
    k, b, R, T, p = parameters(D, w)
    need(k+b == K, "palette inversion")
    return phase(a, k, b, w, R, T, p, stats, rng)


def solve(a, rng=None, stats=None, trial=None):
    """Full algorithm. No clique-number input or exact clique subroutine."""
    if stats is None:
        stats = Counter()
    D = degree_bound(a)
    if D <= 1:
        return (1,)*len(a)
    b = parameters(D, 1)[1]
    K = min(D, (D+2)//2+2*b)
    if trial is not None:
        # Optional tighter attempt. Its failure never certifies a lower bound.
        k0, b0, R0, T0, p0 = trial
        need(1 <= k0 and 1 <= b0 and k0+b0 <= K
             and 1 <= R0 <= D and 1 <= T0 <= D and 0 < p0 <= 1, "trial budget")
        ans = phase(a, k0, b0, D, R0, T0, p0, stats, rng, limit=len(a))
        if ans.kind == "colour":
            stats["trial_success"] += 1
            return ans.value
    while True:
        stats["attempts"] += 1
        ans = candidate(a, K, stats, rng)
        if ans.kind == "colour":
            return ans.value
        need(ans.kind == "clique" and clique(a, ans.value), "witness")
        nxt = min(D, (D+len(ans.value)+1)//2+2*b)
        need(nxt > K, "strict palette increase")
        K = nxt


# The remainder is the finite test driver. The main theorem branch never
# enumerates joint outcomes. A pilot may use the capped finite_scale routine.
def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    allowed = {"ast", "collections", "fractions", "itertools", "math", "pathlib", "random"}
    banned = {"eval", "exec", "compile", "float", "complex", "import_module", "__import__"}
    for node in ast.walk(tree):
        need(not isinstance(node, (ast.Assert, ast.Try, ast.Div)), "unsafe syntax")
        if isinstance(node, ast.Constant):
            need(type(node.value).__name__ not in ("float", "complex"), "inexact literal")
        if isinstance(node, (ast.Name, ast.Attribute)):
            name = node.id if isinstance(node, ast.Name) else node.attr
            need(name not in banned, "dynamic operation")
        if isinstance(node, ast.Import):
            need(all(x.name in allowed for x in node.names), "external dependency")
        if isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module in allowed, "relative or external import")


def parameter_checks():
    need(F(4, 3)*(F(128, 256)+F(512, 4096*128**2)) < 1, "endpoint constant")
    need(F(4, 3)*F(5, 4096) < F(1, 512), "collision constant")
    need(F(1, 32)-F(1, 128) >= F(1, 64), "terminal exponent")
    need(F(1, 8)-F(1, 512) >= F(2, 64), "prior costs")
    need(F(3, 8)-F(1, 4) >= F(2, 64), "accepted exponent")
    need(F(1, 8)-F(1, 16) > 0 and F(1, 2)+F(1, 16) < 1, "progress")
    need(256*(64-40) > 64*12 and 3 < 2**2, "exponent slack")
    pairs = active = small = 0
    for e in range(1, 205):
        for D in ((1 << e)-1, 1 << e, (1 << e)+1):
            if D == 1:
                continue
            ell = (D-1).bit_length()
            need((1 << (ell-1)) < D <= (1 << ell), "binary logarithm")
            b = parameters(D, 1)[1]
            c = b//(128*ell)
            need((c-1)**4 < D**3 <= c**4, "fourth root")
            for w in sorted({1, 2, D//5, D//2, D-4*b-2, D-4*b-1, D-4*b, D-1, D}):
                if not 1 <= w <= D:
                    continue
                pairs += 1
                k, b, R, T, p = parameters(D, w)
                need(k-b == D-(D-w)//2, "integer ceiling")
                if k+b >= D:
                    continue
                active += 1
                need(w+4*b < D and w < R < D and D > 256**4, "nontrivial regime")
                need(2*k-D+1-T >= R and T <= b, "branch")
                need((T-1)*b < R*ell <= T*b and (64*T)**4 <= D, "depth")
                need(4096**2*T**4*D <= R*R, "scale")
                need(p*p*D <= 1 <= 4*p*p*D, "rational probability")
                lam = F(4, 3)*p*((T+1)**2+F(T*T*D, R))
                need(lam <= F(1, 512), "conditional conflict")
                need(128*D*F(4, 3)*(F(1, D)+F(4*T*T, b)) <= b, "load")
                need((p*b)//64 >= 10+40*T*ell, "tree exponent")
                need(1 <= T <= R <= D and (T+1)**2 <= 4*T*T, "operation count")
    need(active > 1000, "large degrees")
    for w in range(1, 12):
        for R in range(w+1, w+9):
            for T in range(1, 19):
                rho = F(4*T, 4*T-1)
                need((1-F(T, 4*T*T))*rho == 1 and rho**T <= F(4, 3), "bucket loss")
                v = sum((rho*F(w, R))**i for i in range(T-1))
                need(v <= F(4*R, 3*(R-w)), "geometric early mass")
                small += 1
    for n in range(1, 61):
        for d in range(1, n+1):
            A = 4*d
            r = witness_size(n, d)
            need(A**(r-1) < 2*n <= A**r and r <= n, "tree range")
            need(n*sum(A**s for s in range(r, 2*r)) <= 32*n**4, "enumeration")
            need(n*sum(F(1, A**(3*s)) for s in range(r, 2*r)) < 1, "potential")
            need(F(n, A**4-A) <= n, "resampling")
    for D in range(2, 32):
        for B in range(0, D):
            for K in range(1, D):
                w = 2*(K-2*B)-D
                for W in range(1, D+1):
                    need((K < min(D, (D+W+1)//2+2*B)) == (w < W), "inverse")
    return pairs, active, small


def certify(a, f):
    D = degree_bound(a)
    # Even the bound from the singleton lower bound suffices in these examples.
    limit = min(D, (D+2)//2+2*parameters(D, 1)[1]) if D else 0
    need(proper(a, f) and all(1 <= c <= limit for c in f), "colour certificate")
    return len(set(f))


def inspect_flow(flow):
    a, f, w, T, R = flow.a, flow.f, flow.w, flow.T, flow.R
    visit, assign, end, flow_edges = Counter(), Counter(), Counter(), Counter()
    for h, paths in flow.law.items():
        need(sum(q for path, q in paths) == 1, "normalization")
        for path, q in paths:
            need(h == path[0] and 1 <= len(path)-1 <= T and q > 0, "support")
            need(rainbow(f, path, flow.out), "support path")
            end[path[-1]] += q
            for i, x in enumerate(path):
                visit[i, x] += q
                if i+1 < len(path):
                    y = path[i+1]
                    flow_edges[i+1, x, y] += q
                    assign[i, x, f[y]] += q
    for (i, x), q in visit.items():
        need(q <= F(flow.bound[i], flow.unit), "visit")
        if i:
            need(q*flow.unit == flow.mass[i][x], "mass projection")
    for (i, x, y), q in flow_edges.items():
        need(q*flow.unit == flow.inc[i][y][x] and R*q <= visit[i-1, x], "edge cap")
    for (i, x, c), q in assign.items():
        need(R*q <= visit[i, x], "assignment")
    total = flow.bound[T] + sum(F(flow.L, R)*v for v in flow.bound[:T-1])
    need(all(q*flow.unit <= total for q in end.values()), "endpoint sum")
    for j in range(1, len(flow.live)):
        for x in flow.live[j]:
            inc = flow.inc[j][x]
            if j == 1:
                need(len(inc) >= 2, "alternative source")
            else:
                buckets = Counter()
                for y in inc:
                    buckets[f[y]] += inc[y]
                need(flow.L*max(buckets.values()) <= flow.mass[j][x], "alternative colour")
            banned = set(c for c in range(1, min(2*T, flow.k)+1) if c != f[x])
            row = flow.prefix(j, x, banned, holes(f)[0])
            need(row[0] != holes(f)[0] and rainbow(f, row, flow.out)
                 and not banned.intersection(f[y] for y in row[1:]), "replacement")
    return sum(map(len, flow.law.values()))


def sweep():
    stats = Counter()
    for n in range(1, 6):
        edges = tuple(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            a = graph(n, (e for i, e in enumerate(edges) if mask & (1 << i)))
            certify(a, solve(a))
            D = degree_bound(a)
            stats["graphs"] += 1
            for k in range(1, D):
                f = greedy(a, (0,)*n, 1, k, stats)
                if not holes(f):
                    continue
                R = max(1, 2*k-D)
                for w in sorted({1, D}):
                    flow = Flow(a, f, k, w, R, 2, stats)
                    res = flow.build()
                    stats["cases"] += 1
                    if res.kind == "law":
                        stats["packets"] += inspect_flow(flow)
                    elif res.kind == "augment":
                        need(valid_gain(a, f, res.value, k), "sweep gain")
                    elif res.kind == "clique":
                        need(len(res.value) > w and clique(a, res.value), "sweep clique")
                    else:
                        need(res.kind == "shortage" and 2*k-D+1-1 < R, "sweep shortage")
    need(stats["graphs"] == 1099, "complete sweep")
    return stats


def stress():
    """Random partial colourings, also probing the boundary of Lemma 1."""
    rng, st = Random(9502134), Counter()
    for _ in range(3500):
        n = rng.randrange(3, 19)
        k = rng.randrange(1, n)
        T = rng.randrange(1, min(n, 6))
        cutoff = rng.randrange(2, 11)
        a = graph(n, (e for e in combinations(range(n), 2) if rng.randrange(12) < cutoff))
        f = greedy(a, (0,)*n, 1, k, st)
        f = tuple(x if rng.randrange(5) else 0 for x in f)
        if not holes(f):
            continue
        D = degree_bound(a)
        R = rng.randrange(1, max(2, 2*k-D+3-T))
        w = rng.randrange(1, D+1)
        flow = Flow(a, f, k, w, R, T, st)
        ans = flow.build()
        st["case_"+ans.kind] += 1
        if ans.kind == "law":
            inspect_flow(flow)
            rd = Round(a, f, ans.value, rng.randrange(1, n), F(2, 5), T, st)
            proposals = {h: sample(rd.options[h], rng, st) for h in rd.H}
            _, bad, _ = rd.outcome(proposals)
            for v, scope in rd.scope.items():
                restricted = {h: proposals[h] if h in scope else None for h in rd.H}
                need((v in rd.outcome(restricted)[1]) == (v in bad), "event scope")
                st["scope_checks"] += 1
        elif ans.kind == "augment":
            need(valid_gain(a, f, ans.value, k), "stress gain")
        elif ans.kind == "clique":
            need(clique(a, ans.value) and len(ans.value) > w, "stress clique")
        else:
            j = len(ans.value)-1
            need(ans.kind == "shortage" and j < T and R > 2*k-D+1-j,
                 "shortage inside proved range")
    need(st["case_shortage"] and st["scope_checks"] > 0, "boundary probes")
    return st


def fork_instance(case):
    if case == 0:
        a = graph(8, [(h, x) for h in range(2) for x in range(2, 5)] +
                  [(x, y) for x in range(2, 5) for y in range(5, 8)])
        return a, (0, 0, 1, 2, 3, 4, 5, 6), 3, 2
    m = 3 if case == 1 else 2
    a = graph(3*m+1, [(h, 2*m+h//2) for h in range(2*m)] +
              [(2*i, 2*i+1) for i in range(m)] + [(x, 3*m) for x in range(2*m, 3*m)])
    return a, (0,)*(2*m)+(1,)*m+(2,), 1, 2 if m == 3 else 3


def structure_checks():
    stats = Counter()
    for case in range(3):
        a, f, R, T = fork_instance(case)
        ans = Flow(a, f, max(f), 2, R, T, stats).build()
        need(ans.kind == "augment" and valid_gain(a, f, ans.value, max(f)), "fork")
    need(stats["trace"] == 4 and stats["replaced"] == 1 and stats["double"] == 3
         and stats["tail_steps"] == 5, "three trace mechanisms")
    for n, T, R in [(44, 3, 40), (78, 4, 72)]:
        a = graph(n, combinations(range(n), 2))
        f = (0, 0)+tuple(range(1, n-1))
        flow = Flow(a, f, n-2, n, R, T, stats)
        need(flow.build().kind == "law" and flow.live[T-1], "deep live sets")
        stats["packets"] += inspect_flow(flow)
    # Two holes, 41 first-layer vertices, 40 second-layer vertices.
    # The third step can reuse the first layer, but never the path colour.
    X, Y = range(2, 43), range(43, 83)
    a = graph(123, list(product((0, 1), X))+list(product(X, Y))+
              [(0, v) for v in range(83, 123)]+[(0, 1)])
    f = (0, 0)+tuple(range(1, 82))+tuple(range(42, 82))
    flow = Flow(a, f, 81, 14, 40, 3, stats)
    need(proper(a, f) and flow.build().kind == "law" and flow.R > flow.w,
         "surplus routing")
    stats["surplus_packets"] = inspect_flow(flow)
    need(stats["surplus_packets"] == 1600 and
         [F(max(row.values()), flow.unit) for row in flow.mass[1:]] == [F(1, 20)]*3,
         "surplus peaks")
    return stats


def table_logs():
    # Compute ancestry directly from time indices, independently of the
    # backwards tree generator. Test a branching cone and a partial root.
    scope = {0: (0,), 1: (0, 1), 2: (1, 2), 3: (2,)}
    shape = namedtuple("Shape", "scope")(scope)
    r = 2
    trees = witnesses(shape, r)
    codes = {tuple(sorted(row)) for row in trees}
    seen = branching = partial = 0
    for log in product(scope, repeat=5):
        latest, uses, past = {}, Counter(), []
        for v in log:
            sets = [past[latest[h]][0] for h in scope[v] if h in latest]
            full = set().union(*sets)
            if len(full) >= r:
                chosen = set()
                for block in sets:
                    chosen.update(block)
                    if len(chosen) >= r:
                        break
                need(r <= len(chosen) < 2*r, "partial size")
                code = tuple(sorted(past[j][1] for j in chosen))
                need(code in codes, "missing table indices")
                seen += 1
                branching += int(len(chosen) > max(map(len, sets)))
                partial += int(len(chosen) < len(full))
                break
            j = len(past)
            keys = tuple((h, uses[h]) for h in scope[v])
            past.append((full | {j}, (v, keys)))
            for h in scope[v]:
                latest[h] = j
                uses[h] += 1
    need(branching and partial, "log diversity")
    return len(trees), seen, branching, partial


def verify_prefixes(rd):
    checks = 0
    for v, scope in rd.scope.items():
        prefixes = [()]
        for h in scope:
            following = []
            for pre in prefixes:
                avg = F(0)
                for path, q in rd.options[h]:
                    row = pre+(path,)
                    avg += q*rd.estimate(v, row)
                    following.append(row)
                need(avg == rd.estimate(v, pre), "one-cell expectation")
                checks += 1
            prefixes = following
    return checks


def round_checks():
    # On the path of three starts the middle proposal is rejected, yet it
    # blocks the third. Independent private leaves all have colour one.
    st = Counter()
    a = graph(6, [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5)])
    f = (0, 0, 0, 1, 1, 1)
    law = Flow(a, f, 1, 3, 1, 1, st).build()
    rd = Round(a, f, law.value, 2, F(1, 4), 1, st)
    need(rd.outcome({h: (h, h+3) for h in range(3)})[2] == [(0, 3)], "blocker order")
    checks = verify_prefixes(rd)
    # A second graph tests nonconstant endpoint indicators and a multivalued law.
    a = graph(6, [(0, 1), (0, 2), (1, 3), (0, 4), (1, 5), (2, 5), (3, 4)])
    f = (0, 0, 1, 1, 2, 2)
    law = Flow(a, f, 2, 3, 2, 1, st).build()
    rd = Round(a, f, law.value, 1, F(2, 5), 1, st)
    checks += verify_prefixes(rd)
    # A small deterministic round with slack certified by all 64 leaves.
    # The only possible bad event is at the common neighbour. The general
    # asymptotic scale would be 1, so the scale here is verified separately.
    m = 6
    z = m+1
    a = graph(2*m+2, [(i, z+1+i) for i in range(m)]+[(z+1+i, z) for i in range(m)]+[(m, z)])
    st = Counter()
    f = greedy(a, (0,)*len(a), 1, 2, st)
    law = Flow(a, f, 2, m+2, 1, 1, st).build()
    rd = Round(a, f, law.value, m, F(7, 8), 1, st)
    need(set(rd.scope) == {z} and rd.finite_scale() and rd.scale == F(1, 32),
         "unique possible event and finite scale")
    checks += verify_prefixes(rd)
    mass, bad_mass, leaves = F(0), F(0), 0
    for options in product(*(rd.options[h] for h in rd.H)):
        paths = tuple(path for path, q in options)
        q = F(1)
        for path, weight in options:
            q *= weight
        mass += q
        g, bad, kept = rd.outcome(dict(zip(rd.H, paths)))
        need(rd.estimate(z, paths) >= int(bool(bad)), "finite envelope")
        bad_mass += q*int(bool(bad))
        leaves += 1
    need(mass == 1 and bad_mass == F(1, 8**m) and leaves == 64, "finite failure")
    st = Counter()
    g = solve(a, None, st, (2, m, 1, 1, F(7, 8)))
    need(st["trial_success"] and st["trees"] == 3 and st["cells"] == 36
         and st["kept"] > 0 and st["leaves"] == 64, "table work")
    st["colours"] = certify(a, g)
    st["vertices"], st["degree"] = len(a), degree_bound(a)
    need(st["colours"] == 3, "deterministic finish")
    return checks, leaves, st


def controls():
    # A one-edge shift frees a colour at the new hole.
    a = graph(3, [(0, 1), (0, 2)])
    f = (0, 1, 2)
    good = Flow(a, f, 2, 2, 2, 2, Counter())
    # A single start would stop, so force the forward subroutine at the prefix.
    step = good.route({1: [((0, 1), good.unit)]})
    need(step.kind == "augment" and valid_gain(a, f, step.value, 2), "single gain")
    disabled = shift(a, f, ((0, 1),))
    need(not valid_gain(a, f, disabled, 2), "disabled fill was accepted")
    a, f, R, T = fork_instance(0)
    class NoFork(Flow):
        def obstruction(self, i, tails):
            return Result("augment", self.f)

    real = Flow(a, f, max(f), 2, R, T, Counter()).build()
    stalled = NoFork(a, f, max(f), 2, R, T, Counter()).build()
    need(real.kind == stalled.kind == "augment" and valid_gain(a, f, real.value, max(f))
         and not valid_gain(a, f, stalled.value, max(f)), "disabled fork")
    # Mutate the decision at a singleton source and ask for a prefix avoiding it.
    a = graph(3, [(0, 1), (1, 2)])
    f = (0, 1, 2)
    class AlwaysLive(Flow):
        def decide(self, j, x):
            if j == 1:
                return Result("live", None)
            return super().decide(j, x)

    flow = Flow(a, f, 2, 2, 1, 2, Counter())
    broken = AlwaysLive(a, f, 2, 2, 1, 2, Counter())
    need(flow.build().kind == broken.build().kind == "law" and not flow.live[1],
         "forced stop")
    need(1 in broken.live[1] and not (set(broken.inc[1][1])-{0}) and
         len(broken.law[0][0][0]) > len(flow.law[0][0][0]), "broken continuation missed")
    # Too few colours. This witness even exceeds the entire trial palette.
    a = graph(12, combinations(range(12), 2))
    ans = phase(a, 4, 1, 5, 3, 2, F(1, 2), Counter())
    need(ans.kind == "clique" and len(ans.value) == 6 and clique(a, ans.value), "too few")
    # An insufficient guarantee can coexist with a valid K-colouring.
    a = graph(3, [(0, 1), (1, 2)])
    cert = candidate(a, 2, Counter())
    need(cert.kind == "clique" and clique(a, cert.value) and proper(a, (1, 2, 1)),
         "misinterpreted lower bound")
    # Disjoint paths can still assign the same colour to adjacent recipients.
    a = graph(4, [(0, 1), (0, 2), (1, 3)])
    need(clash(a, (0, 0, 1, 1), (0, 2), (1, 3)) and not proper(a, (1, 1, 0, 0)),
         "unfiltered shifts")
    # Reuse of a cell instead of a fresh column cannot occur in a witness.
    shape = namedtuple("Shape", "scope")({0: (0,)})
    codes = witnesses(shape, 2)
    need(all(len({keys[0] for v, keys in row}) == len(row) for row in codes)
         and ((0, ((0, 0),)), (0, ((0, 0),))) not in codes, "reused cell")
    return 7


def blow(t):
    return graph(5*t, ((x, y) for x, y in combinations(range(5*t), 2)
                       if (x//t-y//t) % 5 in (0, 1, 4)))


def example(n, seed, mixed=False):
    rng = Random(seed)
    edges = []
    for x, y in combinations(range(n), 2):
        if mixed:
            take = rng.randrange(8) < (7 if y < n//2 else 2)
        else:
            take = rng.randrange(2)
        if take:
            edges.append((x, y))
    return graph(n, edges)


def demos():
    cases = [
        ("C5[K3]", blow(3), 1, (6, 3, 4, 2)),
        ("C5[K5]", blow(5), 1, (10, 4, 6, 2)),
        ("random", example(14, 4), 4, (3, 5, 1, 1)),
        ("mixture", example(14, 7, True), 7, (3, 5, 1, 1)),
        ("augmentation", example(14, 33), 33, (6, 1, 3, 2)),
    ]
    for a in [(), graph(1, []), graph(8, []), graph(8, combinations(range(8), 2))]:
        certify(a, solve(a))
    for name, a, seed, spec in cases:
        base = Counter()
        x = certify(a, solve(a, stats=base))
        need(x == certify(a, solve(a, Random(seed))), "greedy branch")
        stats = Counter()
        f = solve(a, Random(seed), stats, spec+(F(1, 2),))
        used = certify(a, f)
        need(stats["trial_success"] and used <= sum(spec[:2]), "trial missed")
        if name == "augmentation":
            need(stats["single"] == 2 and stats["shift_length"] > 0, "shift coverage")
        else:
            need(stats["resampled"] and stats["parallel"], "MT coverage")
        if name.startswith("C5"):
            need(used == (len(a)+1)//2, "odd cycle lower bound")
        print(name, "n", len(a), "D", degree_bound(a), "default", x, "trial", used,
              "seed", seed, "k,b,R,T", spec, " ".join(
                  key+"="+str(stats[key]) for key in
                  ("greedy", "single", "pieces", "layers", "live", "early", "rounds",
                   "kept", "resampled", "refreshed", "draws", "evaluations")))


def main():
    audit()
    print("AST 0/0/0/0: dynamic calls, assertions, try blocks, inexact operations")
    print("negative controls", controls())
    print("parameter pairs, active, geometric sums", parameter_checks())
    s = sweep()
    print("sweep", " ".join(key+"="+str(s[key]) for key in
                           ("graphs", "cases", "packets", "single", "double", "clique")))
    extra = stress()
    print("partial-state probes", " ".join(key+"="+str(extra[key]) for key in
          ("case_law", "case_augment", "case_clique", "scope_checks")),
          "outside-branch-budget rejections", extra["case_shortage"])
    deep = structure_checks()
    print("structured", " ".join(key+"="+str(deep[key]) for key in
                                ("packets", "trace", "double", "replaced", "tail_steps", "surplus_packets")))
    print("witness trees, covered logs, branching, partial", table_logs())
    checks, leaves, st = round_checks()
    print("martingale identities", checks, "finite envelope leaves", leaves,
          "deterministic trees", st["trees"], "cells", st["cells"], "kept", st["kept"],
          "n", st["vertices"], "D", st["degree"], "colours", st["colours"],
          "rounds", st["rounds"], "resampled", st["resampled"])
    demos()
    print("PASS")


if __name__ == "__main__":
    main()
