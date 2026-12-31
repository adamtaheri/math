"""A second certificate of the exact threshold, using only the literal graph."""
from functools import cache
from collections import Counter

def check(value,message):
    if not value:
        raise ArithmeticError(message)

def edges_from(lines):
    edges=[tuple(map(int,line.split())) for line in lines]
    check(len(set(edges))==len(edges)==795,'size')
    check(all(0<=a<b<267 for a,b in edges),'range')
    return set(edges)

def cap11(edges,vertices,longest=12):
    """For every 12-set prove cycle containment by branching on explicit cycles."""
    n=len(vertices)
    labels=sorted(vertices)
    adj=[set() for _ in labels]
    for a,b in edges:
        i,j=labels.index(a),labels.index(b)
        check(i!=j,'loop')
        adj[i].add(j); adj[j].add(i)
    cycles=[]
    def grow(path):
        if len(path)>=3 and path[0] in adj[path[-1]]:
            if path[1]<path[-1]:
                cycles.append(path)
            return
        if len(path)>=longest:
            return
        for v in sorted(adj[path[-1]]):
            if v>path[0] and v not in path and adj[v].isdisjoint(path[1:-1]):
                grow(path+[v])
    for v in range(n): grow([v])
    freq=Counter(len(c) for c in cycles)
    cycles.sort(key=lambda x:(len(x),x))
    tests=[]
    for c in cycles:
        check(len(c)==len(set(c))>=3,'simple cycle')
        check(all(c[j-1] in adj[c[j]] for j in range(len(c))),'actual cycle')
        tests.append((sum(1<<v for v in c),[1<<v for v in c]))
    branches=Counter()
    missed=[]
    @cache
    def prove(S):
        if S.bit_count()<12: return
        for C,choices in tests:
            if C&S==C:
                branches[len(choices)]+=1
                for t in choices:
                    prove(S^t)
                return
        missed.append([labels[j] for j in range(n) if (S>>j)&1])
    prove((1<<n)-1)
    print('vertices',n,'cycle menu',sorted(freq.items()),'nodes',prove.cache_info().currsize,
          'branches',sorted(branches.items()),'unresolved',len(missed),missed[:1])
    return missed

def main():
    with open('G267.edges') as stream: E=edges_from(stream)
    # labels 5..26 in H map to global labels 3..24
    V=set(range(5,27))
    H={(i+2,j+2) for i,j in E if 3<=i<j<=24}
    check(len(H)==57,'H edges')
    hits=set()
    for r in range(6):
        a,b=r//2,(r//2+1)%3
        t={0:a,1:b}
        for j in (0,1):
            for v in V:
                t[v+30*j]=3+r*44+22*j+(v-5)
                check(t[v+30*j] not in hits,'overlap')
                hits.add(t[v+30*j])
        check((min(a,b),max(a,b)) not in E,'adjacent poles')
        def actual(i,k):
            check(tuple(sorted((t[i],t[k]))) in E,(r,i,k))
        for i,k in H:
            actual(i,k)
            actual(i+30,k+30)
        for i,s in [(0,[6,7,8,10,36,37]),(1,[5,6,11,38,40,41]),(11,[35,36,41])]:
            for k in s: actual(i,k)
    check(hits==set(range(3,267)),'partition')
    print('All private vertices partitioned. All required H and contact edges present.')
    W=V-{6,11}
    K={(i,j) for i,j in H if i in W and j in W}|{(0,j) for j in [5,7,8,10]}
    failed=cap11(H,V)
    failed+=cap11(K,W|{0})
    check(not failed,'12-vertex superset without a covering cycle')
    print('H and K both exclude induced forests of order 12')
if __name__=='__main__':main()
