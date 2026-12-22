"""Delay three, four paths. No third-party packages.
The deepest uncovered vertex fixes the center for each chosen radius.
The large-order induction uses only t=10. The smaller deadlines are
checked by testing every way to join the paths into a tree.
"""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter


def capacities(t):
    return tuple(2*(i//3)+1 for i in range(t))


def partitions(n, p, start=1):
    if p == 1:
        if n >= start:
            yield (n,)
        return
    for x in range(start, n//p+1):
        for rest in partitions(n-x, p-1, x):
            yield (x,)+rest


def sums(caps, bins):
    states = {(0,)*bins}
    for d in caps:
        states = {a[:i]+(a[i]+d,)+a[i+1:] for a in states for i in range(bins)}
    return states


def basis():
    caps = capacities(10)
    C = sum(caps)
    ordinary = sums(caps,4)
    tested = sorted(a for a in partitions(C,4,0) if 2 not in a)
    assert all(a in ordinary for a in tested)
    # The three residual bins are two other paths and the remaining
    # single vertex of the assisted two-path. One unit of slack is allowed.
    good = set()
    for choices in product(*(range(caps.count(x)+1) for x in sorted(set(caps)))):
        host = tuple(x for x,c in zip(sorted(set(caps)),choices) for _ in range(c))
        if not host or max(host)<3:
            continue
        D = max(host)
        if host.count(D)>1 and sum(x for x in host if x<D)<2:
            continue
        remain = tuple((Counter(caps)-Counter(host)).elements())
        for i,j,k in sums(remain,3):
            if k==1:
                good.add((sum(host)-1,i,j))
                if i: good.add((sum(host),i-1,j))
                if j: good.add((sum(host),i,j-1))
            if k==2:
                good.add((sum(host),i,j))
    req={(L,i,C-2-L-i) for L in range(3,C-1) for i in range((C-2-L)//2+1)}
    assert req<=good, sorted(req-good)
    print('t=10, capacity',C,'ordinary profiles',len(tested),'assisted profiles',len(req))


def solves(parts,links,t):
    n=sum(parts)
    adj=[[] for _ in range(n)]
    def link(i,j):
        adj[i].append(j)
        adj[j].append(i)
    base=0
    for p in parts:
        for i in range(base,base+p-1):
            link(i,i+1)
        base+=p
    for i,j in links:
        link(i,j)

    # Root each tree of the forest. Nodes in the search bit mask
    # are numbered in order of nondecreasing depth.
    parent=[-1]*n
    depth=[0]*n
    for i in range(n):
        if parent[i]>=0: continue
        parent[i]=i
        stack=[i]
        while stack:
            u=stack.pop()
            for v in adj[u]:
                if parent[v]<0:
                    parent[v]=u
                    depth[v]=depth[u]+1
                    stack.append(v)
                else:
                    assert v==parent[u]
    order=sorted(range(n),key=depth.__getitem__)
    masks=[1<<order.index(i) for i in range(n)]
    centers=order[:]
    cover=[]
    sizes=[]
    for r in range((t-1)//3+1):
        sizes.append(min(3,t-3*r))
        cover.append([masks[i] for i in centers])
        centers=[parent[i] for i in centers]
        masks=[mask | merge_neighbors(adj[i],masks) for i,mask in enumerate(masks)]

    @lru_cache(None)
    def go(mask,remaining):
        if bin(mask).count("1")<=remaining[0]: return True
        bit=mask.bit_length()-1
        for r in range(len(remaining)-1,-1,-1):
            if remaining[r]:
                rest=remaining[:r]+(remaining[r]-1,)+remaining[r+1:]
                if go(mask & ~cover[r][bit],rest):return True
        return False
    result=go((1<<n)-1,tuple(sizes))
    go.cache_clear()
    return result


def merge_neighbors(vertices, masks):
    result=0
    for i in vertices:
        result |= masks[i]
    return result


def connected(p,edges):
    seen={0}
    for _ in range(p):
        for i,j in edges:
            if i in seen or j in seen:
                seen.update([i,j])
    return len(seen)==p


def small(t):
    n=t*t//3
    caps=capacities(t)
    per=Counter()
    for p in range(1,min(n,4)+1):
        pack={tuple(sorted(a)) for a in sums(caps,p)}
        for parts in partitions(n,p):
            per['profiles']+=1
            if any(all(x<=y for x,y in zip(parts,a)) for a in pack):
                continue
            per['hard']+=1
            starts=[sum(parts[:i]) for i in range(p)]
            failures={}
            for i,j in combinations(range(p),2):
                bad=[]
                for x in range(starts[i],starts[i]+parts[i]):
                    for y in range(starts[j],starts[j]+parts[j]):
                        per['one']+=1
                        if not solves(parts,[(x,y)],t):
                            bad.append((x,y))
                if bad:failures[i,j]=bad
            for tree in combinations(failures,p-1):
                if not connected(p,tree):continue
                for links in product(*(failures[e] for e in tree)):
                    per['tree']+=1
                    assert solves(parts,links,t),(parts,links,t)
    print('t=',t,'n=',n,dict(per),flush=True)

if __name__=='__main__':
    basis()
    for deadline in range(2,10):
        small(deadline)
