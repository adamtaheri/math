// replay.cpp   Standalone, standard C++17.  No data files or search libraries.
// c++ -std=c++17 -O3 replay.cpp -o replay && ./replay
//
// Work with a labeled partial subgraph, which need NOT be induced.  Test every
// possible additional edge in parallel by walking from the first vertex of
// each potential forbidden path, allowing ONE hypothetical step.  The colors
// at that step are represented by a bit set.  The test never assumes a bound
// on the final order or palette. Reaching a storage limit is a hard FAILURE.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = std::uint32_t;
constexpr int K = 26;
constexpr Mask bit(int i) { return Mask(1) << i; }
int size(Mask x) {
    int n = 0;
    for (; x; x &= x-1) ++n;
    return n;
}
using Row = std::array<Mask,K>;
using Table = std::array<Row,K>;

struct Link { int end; Mask color; };

struct Graph {
    int n=0, m=0; // vertices 0..n-1 and colors 0..m-1 are named
    Row nbr{}, used{};
    std::array<std::vector<Link>,K> adj;

    int degree(int x) const { return int(adj[x].size()); }

    void add(int x,int y,int c) {
        if (x>=n || y>n || c>m || x==y || (nbr[x]&bit(y)) ||
            ((used[x]|used[y])&bit(c)))
            throw std::logic_error("illegal edge");
        if (y==n) ++n;
        if (c==m) ++m;
        if (n>=K || m>=K) throw std::overflow_error("storage limit");
        nbr[x]|=bit(y); nbr[y]|=bit(x);
        used[x]|=bit(c); used[y]|=bit(c);
        adj[x].push_back({y,bit(c)}); adj[y].push_back({x,bit(c)});
    }
};

struct Census {
    long long calls=0, path=0, small=0, cut=0, split=0;
    int vertices=0, colors=0;
};

struct Search {
    char mode;
    int root, special, length;
    Census stat;
    explicit Search(char kind) : mode(kind), root(kind=='C'?1:0),
        special(kind=='A'?-1:kind=='B'?4:kind=='C'?0:1),
        length(kind=='A'?6:kind=='D'?4:5) {}

    int need(int x) const { return x==root ? 7 : x==special ? 6 : 4; }

    // Try every continuation left-to-right.  If no gap has yet been taken,
    // gap == nullptr. Otherwise *gap is the current possible color set for
    // the hypothetical edge, also shared with other walks using that gap.
    // Return false ONLY for an already realized forbidden path.
    bool walk(const Graph& g, Table& t, int v, int remaining, Mask vertices,
              Mask colors, Mask* gap=nullptr) const {
        if (gap && !(*gap & ~colors)) return true;
        if (!remaining) {
            if (!gap) return false;
            *gap &= colors; // every other color completes this forbidden path
            return true;
        }
        for (Link e : g.adj[v]) {
            if ((vertices & bit(e.end)) || (colors & e.color)) continue;
            if (!walk(g,t,e.end,remaining-1,vertices|bit(e.end),
                      colors|e.color,gap)) return false;
        }
        if (!gap) {
            // An unseen vertex has no realized incident edges. It suffices to
            // put it last, since the unrooted obstruction can be reversed.
            const int last = (remaining==1 ? g.n : g.n-1);
            for (int z=0;z<=last;++z) {
                if ((vertices&bit(z)) || !(t[v][z]&~colors)) continue;
                if (remaining==1) t[v][z]&=colors;
                else if (!walk(g,t,z,remaining-1,vertices|bit(z),colors,&t[v][z]))
                    throw std::logic_error("walk invariant");
                t[z][v]=t[v][z];
            }
        }
        return true;
    }

    // If no anonymous target is available, all further edges require
    // different named targets. Likewise for colors. Each restriction
    // separately gives a valid upper bound on the final degree.
    static int cap(const Graph& g,int x,const Row& r) {
        // 1000 encodes infinity. Such a vertex cannot fail the degree
        // test and is always peeled before testing any subset (K < 1000).
        int extra=1000, targets=0;
        Mask colors=0;
        for (int y=0;y<=g.n;++y) {
            targets+=r[y]!=0;
            colors|=r[y];
        }
        if (!r[g.n]) extra=targets;
        if (!(colors&bit(g.m))) extra=std::min(extra,size(colors));
        return g.degree(x)+extra;
    }

    // cost(S) = sum_{x in S} (cap(x)-3) - realized edges in S.
    // Any nonempty set with nonpositive cost contradicts minimality.
    static bool testSubsets(const Graph& g,const std::array<int,K>& cost,
                            Mask pool,Mask chosen,int balance) {
        if (chosen && balance<=0) return true;
        for (int x=0;pool;++x) if (pool&bit(x)) {
            pool^=bit(x);
            if (testSubsets(g,cost,pool,chosen|bit(x),
                            balance+cost[x]-size(chosen&g.nbr[x]))) return true;
        }
        return false;
    }
    static bool badCut(const Graph& g,const std::array<int,K>& cost) {
        Mask pool=bit(g.n)-1, before;
        // Every singleton has positive cost. Peeling a vertex whose cost
        // dominates all remaining incident edges preserves any violation.
        do {
            before=pool;
            for (int x=0;x<g.n;++x)
                if (cost[x]>=size(pool&g.nbr[x])) pool&=~bit(x);
        } while (pool!=before);
        return testSubsets(g,cost,pool,0,0);
    }

    void visit(const Graph& g) {
        Table choices{};
        ++stat.calls;
        stat.vertices=std::max(stat.vertices,g.n);
        stat.colors=std::max(stat.colors,g.m);
        for (int i=0;i<g.n;++i) for (int j=i+1;j<=g.n;++j) {
            Mask ok = g.nbr[i]&bit(j) ? 0 : ~(g.used[i]|g.used[j]);
            choices[j][i]=choices[i][j]=ok&(bit(g.m+1)-1);
        }
        // In B,C we use A at the designated high vertex. In D only a
        // rooted four-edge obstruction is needed in addition to length six.
        for (int i=0;i<g.n;++i)
            if (!walk(g,choices,i,i==root?length:6,bit(i),0)) {
                ++stat.path; return;
            }

        int branch=-1, best=100000;
        std::array<int,K> cost{};
        for (int x=0;x<g.n;++x) {
            const int upper=cap(g,x,choices[x]);
            if (upper<need(x)) { ++stat.small; return; }
            cost[x]=upper-3;
            if (g.degree(x)>=need(x)) continue;
            int score=0;
            for (int y=0;y<=g.n;++y) score+=size(choices[x][y]);
            if (mode=='D' && x==root) score+=1000;
            if (score<best) { branch=x; best=score; }
        }
        if (badCut(g,cost)) { ++stat.cut; return; }
        if (branch<0) {
            std::cerr<<"Unresolved "<<mode<<" state n="<<g.n<<", m="<<g.m<<'\n';
            for (int i=0;i<g.n;++i) for (auto e:g.adj[i]) if (i<e.end)
                std::cerr<<i<<" "<<e.end<<" colorbit="<<e.color<<'\n';
            throw std::runtime_error("unresolved branch");
        }

        // At least d further edges are necessary at this vertex. Omit
        // all choices using up to d-1 particular named colors at this
        // split only. By properness some edge remains to be exposed.
        // The heuristic picks colors with the most available targets.
        Row& row=choices[branch];
        for (int i=1;i<need(branch)-g.degree(branch);++i) {
            int largest=0;
            Mask color=0;
            for (int c=0;c<g.m;++c) {
                int s=0;
                for (int y=0;y<=g.n;++y) if (row[y]&bit(c)) ++s;
                if (s>largest) { largest=s; color=bit(c); }
            }
            for (int y=0;y<=g.n;++y) row[y]&=~color;
        }
        // Index n represents any not-yet-seen target, and index m
        // represents any not-yet-seen color, independently.
        if (std::all_of(row.begin(),row.end(),[](Mask x){return x==0;}))
            throw std::logic_error("empty split");
        ++stat.split;
        for (int y=0;y<=g.n;++y) for (int c=0;c<=g.m;++c) {
            if (!(choices[branch][y]&bit(c))) continue;
            Graph child=g;
            child.add(branch,y,c);
            visit(child);
        }
    }

    void run() {
        Graph path; path.n=(mode=='B'?5:mode=='D'?7:6);
        if (mode=='D') {
            // A degree-six-or-higher neighbor of h=0 has a six-edge
            // substar centered at 1 and containing h.
            path.add(1,0,0);
            for (int i=2;i<=6;++i) path.add(1,i,i-1);
            visit(path);
        } else {
            for (int i=0;i+1<path.n;++i) path.add(i,i+1,i);
            // Every new color at the selected endpoint must point back
            // into the path. Otherwise it yields a forbidden extension.
            // Choose two such chords in A,B and one in C. Renaming their
            // distinct fresh colors gives the displayed seeds.
            if (mode=='C') {
                for (int j=2;j<=5;++j) {
                    Graph g=path; g.add(0,j,5); visit(g);
                }
            } else {
                const int v=(mode=='B'?4:0);
                for (int i=0;i<path.n;++i) for (int j=i+1;j<path.n;++j) {
                    if (std::abs(i-v)<2 || std::abs(j-v)<2) continue;
                    Graph g=path; g.add(v,i,path.m); g.add(v,j,path.m+1); visit(g);
                }
            }
        }
        std::cout<<mode<<" "<<stat.calls<<" "<<stat.path<<" "<<stat.small
                 <<" "<<stat.cut<<" "<<stat.split<<" "<<stat.vertices
                 <<" "<<stat.colors<<std::endl;
    }
};
}
int main() {
    try {
        std::cout<<"case calls forbidden degree deletion splits maxV maxC"<<std::endl;
        for (char c:std::string("ABCD")) Search(c).run();
        std::cout<<"Every seed closed."<<std::endl;
    } catch (const std::exception& e) {
        std::cerr<<"REPLAY FAILED: "<<e.what()<<std::endl;
        return 1;
    }
}

