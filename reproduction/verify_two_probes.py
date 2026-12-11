"""Exact shared-randomness RAC with binary XOR of one or two stored bits per query.
Run with Python >=3.8. Uses two independent algorithms on a finite group.
"""
from collections import Counter, deque
from fractions import Fraction as F
from math import sqrt

def run(v,chords,verbose=True):
    m=v-1
    n=m+len(chords)
    k=len(chords)
    # Encode vertex bits with the zeroth fixed. Query bits occupy graph edges.
    # For each supplied chord, xor labels along its unique fundamental cycle.
    # Those k cycles form a basis, since on the chord coordinates the matrix is I.
    H = [sum(1<<i for i,(a,b) in enumerate(chords) if a<=u<b) for u in range(m)]
    H += [1<<i for i in range(k)]
    # Algorithm 1: bounded subset decoder, multiplying (1 + z^h) in min-plus.
    d=[n+1]*(1<<k); d[0]=0
    for h in H:
        d=[min(d[s],1+d[s^h]) for s in range(1<<k)]
    # Algorithm 2: unconstrained shortest path in syndrome Cayley graph.
    dd=[None]*(1<<k); dd[0]=0
    todo=deque([0])
    while todo:
        s=todo.popleft()
        for h in H:
            if dd[s^h] is None:
                dd[s^h]=1+dd[s]
                todo.append(s^h)
    assert d==dd
    p=F(1)-F(sum(d),n*(1<<k))
    threshold=(1+sqrt(m/n))/2
    if verbose:
        print('v,m,n,k:',v,m,n,k,'distance histogram:',sorted(Counter(d).items()))
        print('sum:',sum(d),'p:',p,float(p),'p_sqrt:',threshold)
        print('s^2 - m/n:',(2*p-1)**2-F(m,n))
    return p

if __name__=='__main__':
    run(24,[(0,23),(15,23),(3,14),(2,8),(9,17),(13,18),(1,5),(4,10),(6,22),(16,20),(7,12),(11,21),(0,19)])
    d=[12,7,-7];v=24
    c=[(i,(i+d[i%3])%v) for i in range(v) if i<(i+d[i%3])%v]
    run(v,[(0,v-1)]+c)
