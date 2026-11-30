"""Independent checks for census_fast.cpp; run from repository root."""
import csv
from math import log
from pathlib import Path

root = Path("verification")
g = log(2) / log(3)
with (root / "walk80_census.csv").open() as f:
    rows = list(csv.DictReader(f))
primes = bytearray([1]) * 1000001
for i in range(2, 1001):
    if primes[i]:
        primes[i*i::i] = bytes(len(primes[i*i::i]))
expected = [p for p in range(5, 1000001) if primes[p]]
assert [int(r["p"]) for r in rows] == expected
assert all(0 < int(r["t75"]) <= int(r["t25"]) <= int(r["t05"]) for r in rows)
for r in rows[:100]:
    p = int(r["p"])
    inv2 = pow(2, -1, p)
    mu = [1.] + [0.] * (p-1)
    observed = {}
    for n in range(1, int(r["t05"])+1):
        following = [0.] * p
        for x, mass in enumerate(mu):
            following[x*inv2 % p] += (1-g)*mass
            following[(3*x+1)*inv2 % p] += g*mass
        mu = following
        tv = sum(abs(mass-1/p) for mass in mu)/2
        for name, level in [('t75', .75), ('t25', .25), ('t05', .05)]:
            if tv <= level:
                observed.setdefault(name, n)
    assert all(observed[name] == int(r[name]) for name in ('t75','t25','t05'))

with (root / "walk80_window.csv").open() as f:
    fair = [r for r in csv.DictReader(f) if r['gamma']=='0.5' and int(r['p']) <= 10007]
for row in fair:
    p = int(row['p'])
    mass = [1]+[0]*(p-1)
    observed = {}
    for n in range(1,int(row['t05'])+1):
        new = [0]*p
        for x, value in enumerate(mass):
            new[x*pow(2,-1,p)%p] += value
            new[(3*x+1)*pow(2,-1,p)%p] += value
        mass = new
        dist = sum(abs(p*v-2**n) for v in mass)
        for name,a,b in [('t75',3,4),('t25',1,4),('t05',1,20)]:
            if b*dist <= a*2*p*2**n:
                observed.setdefault(name,n)
    assert all(observed[name] == int(row[name]) for name in ('t75','t25','t05'))
print('OK:',len(rows),'prime rows; 100 forward-recurrence checks;',len(fair),'exact fair profiles')
