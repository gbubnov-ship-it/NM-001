"""Reproduce the two independent checks. Python >= 3.10, standard library only."""
import itertools as it
import math
from decimal import Decimal as D, getcontext

def count(n):
    return sum(math.comb(n,k)*math.comb(k,k//2) for k in range(n+1))

def check_direct(p,q,n=6):
    # All integers -6..6 at every position. Prune only by the original equation.
    states=[((),0,0)]
    visited=0
    for _ in range(n):
        live=[]
        for a,s,r in states:
            for x in range(-n,n+1):
                visited+=1
                if s+x>=0 and r+x**p==(s+x)**q:
                    live.append((a+(x,),s+x,r+x**p))
        states=live
    return {a for a,s,r in states},visited

def paths(n):
    for steps in it.product([-1,0,1],repeat=n):
        hs=list(it.accumulate(steps,initial=0))
        if min(hs)>=0:
            yield hs

def audit():
    # Build predicted paths by the reciprocal-variable construction.
    getcontext().prec=220
    pp=list(paths(8))
    assert len(pp)==count(8)==2123
    pairs=[(p,q) for p in range(3,18,2) for q in range(2,p)]
    cases=tested=0
    worst=D(0)
    for p,q in pairs:
        u=[D(0),D(1)]
        for _ in range(7):
            s=u[-1]
            lo,hi=D(0),D(1)
            for _ in range(610):
                y=(lo+hi)/2
                if y**(p-q)*((1+s*y)**q-(s*y)**q)<1:
                    lo=y
                else:
                    hi=y
            u.append(s+2/(lo+hi))
        assert all(t>s for s,t in zip(u,u[1:]))
        values=set()
        for hs in pp:
            xs=tuple(u[b]-u[a] for a,b in zip(hs,hs[1:]))
            values.add(xs)
            s=r=D(0)
            for x in xs:
                s+=x
                r+=x**p
                worst=max(worst,abs(r-s**q)/(1+abs(s**q)))
                assert s>=D('-1e-68')
                tested+=1
        assert len(values)==len(pp)
        brute,trials=check_direct(p,q)
        cases+=trials
        if (p,q)==(3,2):
            model={tuple((b*(b+1)-a*(a+1))//2 for a,b in zip(hs,hs[1:])) for hs in paths(6)}
        else:
            model={tuple(b-a for a,b in zip(hs,hs[1:])) for hs in paths(6) if max(hs)<=1}
        assert brute==model,(p,q)
    assert worst<D('1e-50'),worst
    print('Exponent pairs:',len(pairs))
    print('All predicted length-8 paths:',len(pairs)*len(pp))
    print('Numerical prefix checks:',tested,'max scaled residual:',format(worst,'.4E'))
    print('Exact integer extensions tested with pruning:',cases)
    print('N(0)..N(12):',[count(n) for n in range(13)])
    print('N(20):',count(20))
    assert (-1)**5==(-1)**3 and 1+(-1)**4!=0**2 and 2**3!=2**2 and 2**3+1==3**2
    print('Boundary counterexamples: OK')
if __name__=='__main__': audit()
