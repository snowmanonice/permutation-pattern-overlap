# SPDX-License-Identifier: Apache-2.0
"""Reproducible integer tests and deterministic scaled tests of the accompanying paper.
The scaled samples test decoding and order isomorphisms, not asymptotic claims.
Run with Python 3 and NumPy, without -O.  No downloads or network access.
"""
from itertools import permutations, combinations
from math import prod
import sys


def numerics():
    a = 64
    g = a - (a.bit_length()-1) + 10
    q = 16*(a+48)
    s = q*q//4
    m = 4*s*(g+538)
    n = 2*m
    p = (4*s+q-1)//q
    L = 4*s-2
    D = 2*p*q-2
    e = 268*D-2
    k = n-e-1
    assert p >= q and 2*L <= D and s >= 4*(a+4)
    assert e+L+4*s*g+1 <= m <= n and k >= e+L and n <= 2**a*p
    assert n*10**12 < 211 * 2**a
    assert 3*10**3671 < (a+48)**p < 3*10**3672
    assert 8*7**16 < 8**16 and 2**8*3**69 <= 2**118 and 2**5*3**132 <= 2**215
    print('finite arithmetic only',dict(n=n,m=m,a=a,L=L,p=p,q=q,s=s,g=g,D=D,e=e,k=k))
    print('density loss < 211/10^12, R > 10^3671')


def parity():
    # Exact check on every ordering of n<=7 with increasing bottom L.
    tests = 0
    for n in range(2,8):
        for w in permutations(range(n)):
            if w.index(0)>w.index(1):
                continue
            words = set()
            for t in range(n+1):
                for z in combinations(w,t):
                    words.add(tuple(sorted(range(t),key=z.__getitem__)))
            for L in range(2,n+1):
                if w.index(L-2)>w.index(L-1):
                    break
                for b in range(2):
                    widths = [1+w.index(i+1)-w.index(i) for i in range(b,L-1,2)]
                    assert len(words) <= 2**(n-sum(widths))*prod(2**d-1 for d in widths)
                    tests += 1
    print('exact tests of parity product bound', tests)


def scaled():
    import numpy as np
    from numpy import arange, concatenate as cat
    seed = 371823
    rng = np.random.default_rng(seed)
    p,q,s,g = 28,24,100,7
    D,d,L = 2*p*q-2,p*q-2,4*s-2
    e = 268*D-2
    high_count = (e//s+3)*s+s//2+1
    k = high_count+L
    n = k+e+1
    assert k >= e+L and 2*L <= D
    print('scaled test only',dict(seed=seed,p=p,q=q,s=s,g=g,L=L,D=D,e=e,k=k,n=n))
    def randbits(h):
        return rng.integers(0,2,h,dtype=np.int8).astype(bool)
    def pat(vals):
        # Input is always a sequence of distinct numbers in [1,n+1].
        table = np.zeros(n+2,dtype=np.int32)
        table[vals] = 1
        np.cumsum(table,out=table)
        return table[vals]-1
    def order(x):
        z = np.empty_like(x)
        z[np.argsort(x)] = arange(len(x))
        return z
    def axis(v):
        # v consists of ranks from 0 to len(v)-1.
        z = np.empty(len(v),dtype=int)
        z[v] = arange(len(v))
        return z
    def board(h,role='plain'):
        holes = arange(1,h*q-1)
        i,b = divmod(holes,q)
        z = i%2
        if role=='V':
            key = 3*(b*p+i//2)+2-2*z
        elif role=='R':
            key = 3*(b*p+i//2)+2*z
        elif h==p:
            key = 3*(b*p+i)+1
        else:
            key = b*h+i
        return key
    def group(t):
        return [board(2*p) for _ in range(t)]
    F,G,T,Q = group(68), group(64),group(68),group(65)
    P,C,R,V = board(p),board(p),board(2*p,'R'),board(2*p,'V')
    U = F+[P]+G+[R]+T
    boards = U+[V]+Q+[C]
    i0 = L+1
    for cluster in [[a] for a in F]+[[P,V]]+[[a] for a in G]+[[R,C]]+[[a] for a in T+Q]:
        labels = order(cat(cluster))+i0
        for a in cluster:
            a[:] = labels[:len(a)]
            labels = labels[len(a):]
            i0 += len(a)
    assert i0==L+e+1 and np.array_equal(np.sort(cat(boards)),arange(1+L,i0))

    def gridmask(h):
        # Condition on the four edge tests. Never use the observed
        # acceptance rate of this sampler as an estimate of density.
        while True:
            a = randbits((h,q))
            a[0,0]=a[-1,-1]=False
            if (a[:,:q//3].any(1).all() and a[:,-(q//3):].any(1).all()
                and a[:h//3].any(0).all() and a[-(h//3):].any(0).all()):
                return a
    masks = {id(a):gridmask(p if len(a)==d else 2*p) for a in boards}
    for a,b in [(P,C)]+[(w[j],w[j+1]) for w in (T,Q) for j in range(0,64,2)]:
        # Repair failed quota rows by adding a fixed set of interior points.
        x,y = masks[id(a)],masks[id(b)]
        row = (x[:,1:-1] & y[:,1:-1]).sum(1)<q//8
        x[row,1:1+q//8]=True
        y[row,1:1+q//8]=True
        assert ((x[:,1:-1] & y[:,1:-1]).sum(1)>=q//8).all()
    def chosen(a):
        return a[masks[id(a)].ravel()[1:-1]]
    def series(blocks):
        return cat([chosen(a) for a in blocks])
    us,vs,qs,cs = series(U),chosen(V),series(Q),chosen(C)
    es = cat([us,vs,qs,cs])
    def griddecode(z,h):
        # Column boundaries computed using pattern order only.
        rows = np.cumsum(np.r_[0,np.diff(z)<0])
        byrank = axis(order(z))
        cols = np.cumsum(np.r_[0,np.diff(rows[byrank])<=-2])
        cell = rows*q + cols[order(z)]
        assert rows[-1]==h-1 and cols[-1]==q-1
        return cell
    def direct(z):
        # Direct-sum boundaries are the proper prefixes with interval [0,i].
        o = order(z)
        stops = np.flatnonzero(np.maximum.accumulate(o)==arange(len(o)))+1
        return np.split(z,stops[:-1])
    def decode_E(z):
        # position - rank = number of earlier larger terms minus later smaller.
        # For V,C all later smaller terms are in the same grid.
        hit = arange(len(z))-z>2*D
        stops = np.flatnonzero(np.diff(hit))+1
        assert len(stops)==3 and not hit[0] and hit[-1]
        a,b,c,d0 = np.split(z,stops)
        rec = direct(a)+[b]+direct(c)+[d0]
        assert len(rec)==len(boards)
        for code,orig in zip(rec,boards):
            co = griddecode(code,p if len(orig)==d else 2*p)
            assert np.array_equal(co,np.flatnonzero(masks[id(orig)]))
    def make_K(low):
        # Public layout is fixed before selecting any points.
        y = arange(high_count)
        r,c = y%s,y//s
        slot = 4*r + np.minimum(c//g,3)
        # Sort row-major; low markers have secondary key 0 within each slot.
        off = high_count+5
        key = cat([slot*off+c+1,arange(1,4*s-1)*off])
        raw = cat([y+i0,low])[np.argsort(key)]
        assert len(raw)==k and len(np.unique(raw))==k
        return raw

    def subset_K(raw,count,edge=False,partial=False):
        w,v = divmod(count,s)
        assert w>=4*g
        sel = randbits((s,w))
        for seg in [sel[:,g*j:g*(j+1)] for j in range(3)]+[sel[:,3*g:]]:
            seg[~seg.any(1),0]=True
        for band in [sel[:,:w//3],sel[:,-(w//3):]]:
            band[~band.any(1),0]=True
        for band in [sel[:s//3,:],sel[-(s//3):,:]]:
            band[0,~band.any(0)]=True
        last = randbits(v)
        if partial and v:
            last[-1]=True
        elif v<=s//2:
            last[:]=False
        if v>s//2:
            last[0]=True
        if edge:
            assert not v
            sel[-2,:]=True
            sel[-1,3*g:]=False
            sel[-1,-1]=True # only the global maximum in the last segment
        assert sel[-(s//3):,:].any(0).all()
        choose = np.zeros(n+1,dtype=bool)
        choose[1:L+1] = randbits(L)
        choose[i0:i0+count] = cat([sel.T.ravel(),last])
        return raw[choose[raw]]

    def decode_K(z,threshold,low):
        high = z>threshold
        h = z[high]
        rows = np.cumsum(np.r_[0,np.diff(h)<0])
        ii = order(h)
        cols = np.cumsum(np.r_[0,np.diff(rows[axis(ii)])<0])[ii]
        assert rows[-1]==s-1
        rec = np.empty(len(z),dtype=int)
        rec[high] = i0+cols*s+rows
        slots = 4*rows+np.minimum(3,cols//g)
        assert np.array_equal(np.unique(slots),arange(4*s))
        lowloc = np.flatnonzero(~high)
        assert high[lowloc+1].all()
        marker = slots[np.cumsum(high)[lowloc]]
        assert ((1<=marker)&(marker<4*s-1)).all()
        rec[lowloc] = low[marker-1]
        return rec
    def split(z):
        rev = z[::-1]
        good = np.maximum.accumulate(rev)-np.minimum.accumulate(rev)==arange(len(rev))
        return len(z)-1-np.flatnonzero(good[:-1])[-1]
    def recover(x,low):
        j = int(x.argmax())
        z = np.delete(x,j)
        b = split(z)
        pk = j>b
        e0 = z[b:]
        rec = decode_K(z[:b] if pk else x[:b+1],e0[0],low)
        return rec,pk,order(e0)
    histories = 0
    orders = [arange(1,L+1),arange(L,0,-1),rng.permutation(arange(1,L+1))]
    for low in orders:
        raw = make_K(low)
        full = cat([raw,cat(U),[n],V,cat(Q),C])
        assert np.array_equal(np.sort(full),arange(1,n+1))
        assert np.array_equal(full[full<=L],low)
        cases = [(4*g*s+v,False,u) for v in (0,1,s//2,s//2+1,s-1)
                 for u in ([False,True] if 0<v<=s//2 else [False])]
        cases.extend([(high_count,False,True),(high_count,True,False)])
        for count,peak,partial in cases:
            kk = subset_K(raw,count,edge=count==4*g*s,partial=partial)
            z = cat([kk,us,np.array([n] if peak else [],dtype=int),vs,qs,cs])
            # Check it really is a subword after restricting labels.
            keep = np.zeros(n+1,dtype=bool)
            keep[z] = True
            assert np.array_equal(full[keep[full]],z) and int(max(z))<=i0-1+count+int(peak)
            back,present,rest = recover(pat(z),low)
            assert present==peak and np.array_equal(kk,back)
            assert np.array_equal(rest,order(es))
            decode_E(rest)
            histories+=1
    print('full recovery',histories,'scaled words including all 269 grids each')

    # For these explicit witnesses, choose the whole header on purpose.
    # Any prefix of an alleged occurrence in X, before its maximum,
    # has length at most k if the maximum is from K. If from E, only
    # the L low letters of K and E can occur, giving bound e+L.
    kk = raw
    assert np.array_equal(kk[kk<=L],low)
    assert ((kk<=L) | (kk>L+e)).all() and (kk<=L).sum()==L
    assert all(a.min()>L and a.max()<=L+e for a in boards)
    assert len(kk)+len(us)>max(k,e+L)
    common = masks[id(P)] & masks[id(C)]
    counts = common.sum(1)
    def lift(code,source,t):
        i,b = np.nonzero(masks[id(source)])
        j = (2*i+(b>=t[i]))*q+b-1
        assert (np.diff(j)>0).all() and j.min()>=0 and j.max()<D
        return code[j]
    def copied():
        return cat([target[masks[id(source)].ravel()[1:-1]]
                    for source,target in zip(G+[R]+T,T+Q,strict=True)])
    static = copied()
    oldpre = cat([kk,us,[n]])
    newpre = cat([kk,series(F)])
    witness = set()
    prefix_code = pat(oldpre[:-1])
    b = split(prefix_code)
    assert b==len(kk) and np.array_equal(decode_K(prefix_code[:b],prefix_code[b],low),kk)
    # Four rows, three genuinely distinguishable choices per row.
    from itertools import product
    for digits in product(range(3),repeat=4):
        t = np.zeros(p,dtype=int)
        for i,num in enumerate(digits):
            if num:
                t[i] = np.flatnonzero(common[i])[num-1]+1
        old = cat([oldpre,lift(V,C,t)])
        new = cat([newpre,lift(R,P,t),static,[n+1],cs])
        assert len(old)==len(new)
        a1,a2 = pat(old),pat(new)
        assert np.array_equal(a1,a2)
        assert int(a1.argmax())==len(kk)+len(us)>max(k,e+L)
        assert len(np.unique(old))==len(old)==len(np.unique(new))
        # Check the two selected words against their full hosts as well.
        if not any(digits):
            new_host = cat([raw,cat(U),V,cat(Q),[n+1],C])
        for host,sel in ((full,old),(new_host,new)):
            present = np.zeros(n+2,dtype=bool)
            present[sel] = True
            assert np.array_equal(host[present[host]],sel)
        # Recover the four cut positions using comparisons in the pattern.
        ps = len(kk)+len(series(F))
        iP = np.cumsum(masks[id(P)].ravel()).reshape((p,q))
        iC = np.cumsum(masks[id(C)].ravel()).reshape((p,q))
        signature = []
        for i in range(4):
            cells = np.flatnonzero(common[i])
            v1 = a1[ps+iP[i,cells]-1]
            v2 = a1[len(oldpre)+iC[i,cells]-1]
            signature.append(int((v1<v2).sum()))
        assert tuple(signature)==digits
        witness.add(tuple(signature))
    assert len(witness)==81
    print('distinct matching witnesses',len(witness),'length',len(old))
    print('exact product of row choices in this sample (not enumerated)',prod(int(c)+1 for c in counts))
    print('All 81 fresh by prefix length',len(kk)+len(us),'>',max(k,e+L),'(not exhaustive in X).')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    numerics()
    parity()
    if '--arithmetic-only' not in sys.argv:
        scaled()
