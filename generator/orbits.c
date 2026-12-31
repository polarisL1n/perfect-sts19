/* Automorphisms of ordered triples of perfect matchings, m <= 32.
   Count four separate triangle / equal-open-neighbourhood cells.
   The fixed A+B is the alternating cycle 0,1,...,m-1.
   See research/ORBIT_COUNTS.md.  Compile as C11. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

enum { MAX = 32 };
typedef struct { uint64_t count[4]; } Tally;
static int m, A[MAX], B[MAX], C[MAX], h[MAX];
static int g[MAX], inverse[MAX], trail[MAX], used;
static Tally totals, direct[6];
static const int order[6][3] = {{0,1,2},{1,0,2},{0,2,1},{2,1,0},{1,2,0},{2,0,1}};

static void need(int ok) {
    if (!ok) { fputs("inconsistent matching or permutation\n",stderr); exit(2); }
}
static void report(const char *operation, int reflection, int k, int times, Tally t) {
    printf("%d %s %d %d %d",m,operation,reflection,k,times);
    for (int i=0;i<4;i++) printf(" %" PRIu64,t.count[i]);
    putchar('\n');
}
static int hamiltonian(const int *mate) {
    int v=0, steps=0;
    do { v=mate[C[v]]; steps++; } while (v && steps<=m/2);
    return v==0 && steps==m/2;
}
static int cell(void) {
    int triangle=0, twin=0;
    for (int i=0;i<m;i++) {
        triangle |= C[i]==(i+2)%m;
        twin |= C[i]==(i+3)%m && C[(i+1)%m]==(i+4)%m;
    }
    return 2*triangle+twin;
}

/* Independent audit for small sizes. Enumerate all changes of frame
   and determine both local obstructions directly from neighbour sets. */
static void audit(int bin) {
    uint32_t v[MAX];
    int tri=0, twin=0;
    for (int i=0;i<m;i++) {
        v[i]=(UINT32_C(1)<<A[i]) | (UINT32_C(1)<<B[i]) | (UINT32_C(1)<<C[i]);
        for (int j=0;j<i;j++) {
            tri |= (v[i]&(UINT32_C(1)<<j)) && (v[i]&v[j]);
            twin |= v[i]==v[j];
        }
    }
    need(bin==2*tri+twin);
    const int *mates[3]={A,B,C};
    for (int p=0;p<6;p++) {
        const int *X=mates[order[p][0]], *Y=mates[order[p][1]], *Z=mates[order[p][2]];
        for (int start=0;start<m;start++) {
            g[0]=start;
            int ok=1;
            for (int j=1;j<m;j++) {
                g[j]=(j&1 ? X : Y)[g[j-1]];
                if (C[j]<j && g[C[j]]!=Z[g[j]]) { ok=0; break; }
            }
            direct[p].count[bin]+=ok;
        }
    }
}

/* Add a whole h-orbit of a chord, tracking only fresh assignments.
   Orbit closure, including internal antipodal chords, is automatic. */
static void invariant(int first,int exhaustive) {
    int i=first;
    while (i<m && C[i]>=0) i++;
    if (i==m) {
        if (!hamiltonian(A) || !hamiltonian(B)) return;
        int bin=cell();
        totals.count[bin]++;
        if (exhaustive) audit(bin);
        return;
    }
    for (int j=i+1;j<m;j++) {
        if (C[j]>=0 || j==A[i] || j==B[i]) continue;
        int mark=used, x=i,y=j;
        while (C[x]<0 && C[y]<0) {
            C[x]=y; C[y]=x; trail[used++]=x;
            x=h[x]; y=h[y];
        }
        if (C[x]==y) invariant(i+1,exhaustive);
        while (used>mark) {
            x=trail[--used]; C[C[x]]=-1; C[x]=-1;
        }
    }
}

/* Partial bijection for g A = B g and g^3 = h.
   Every assignment forces its A-mate, all h-translates and a third
   edge after either possible adjacent edge along a directed g-path. */
static int impose(int x,int y) {
    if (g[x]>=0) return g[x]==y;
    if (inverse[y]>=0) return 0;
    g[x]=y; inverse[y]=x; trail[used++]=x;
    if (!impose(A[x],B[y]) || !impose(h[x],h[y])) return 0;
    if (g[y]>=0 && !impose(g[y],h[x])) return 0;
    if (inverse[x]>=0 && !impose(y,h[inverse[x]])) return 0;
    return 1;
}
static void roots(void) {
    if (used==m) {
        for (int i=0;i<m;i++) {
            need(g[g[g[i]]]==h[i] && g[A[i]]==B[g[i]]);
            C[g[i]]=g[B[i]];
        }
        need(hamiltonian(A) && hamiltonian(B));
        totals.count[cell()]++;
        return;
    }
    int x=-1;
    for (int i=0;i<m;i++) if (g[i]<0) {
        if (x<0) x=i;
        if (inverse[i]>=0) { x=i; break; }
    }
    need(x>=0);
    for (int y=0;y<m;y++) if (inverse[y]<0) {
        int mark=used;
        if (impose(x,y)) roots();
        while (used>mark) {
            int j=trail[--used]; inverse[g[j]]=-1; g[j]=-1;
        }
    }
}

static void reset(int reflection,int k) {
    totals=(Tally){{0,0,0,0}}; used=0;
    for(int i=0;i<m;i++) {
        h[i]=(k+(reflection ? m-i : i))%m;
        C[i]=g[i]=inverse[i]=-1;
    }
}
static void run(int exhaustive) {
    for(int i=0;i<m;i++) {
        A[i]=i^1;
        B[i]=(i+((i&1)?1:m-1))%m;
    }
    if (exhaustive) {
        memset(direct,0,sizeof(direct));
        reset(0,0);
        invariant(0,1);
        report("all",0,0,1,totals);
        for(int i=0;i<6;i++) report("frames",0,i,1,direct[i]);
    }
    /* Opposite rotations are inverses. Reflections are conjugate by
       rotations within each parity of k. These conjugacies can swap A,B. */
    for (int reflect=0;reflect<=1;reflect++)
        for (int k=reflect ? 0 : 1; k<=(reflect ? 1 : m/2);k++) {
            reset(reflect,k);
            int weight=reflect ? m/2 : (2*k==m ? 1 : 2);
            int keeps=A[h[0]]==h[A[0]];
            invariant(0,0);
            report(keeps ? "keeps":"swaps",reflect,k,weight,totals);
        }
    /* Count each h separately here, including h = identity. */
    for (int reflect=0;reflect<=1;reflect++)
        for (int k=0;k<m;k++) {
            reset(reflect,k);
            if (A[h[0]]!=h[A[0]]) continue;
            roots();
            report("cycles",reflect,k,1,totals);
        }
    fflush(stdout);
}

int main(int argc,char **argv) {
    if(argc!=3) { fputs("usage: orbits MAX_EVEN_M AUDIT_THROUGH\n",stderr); return 1; }
    int last=atoi(argv[1]), audit_to=atoi(argv[2]);
    if(last<8 || last>MAX || (last&1) || audit_to>18 || audit_to<0) return 1;
    for(m=8;m<=last;m+=2) run(m<=audit_to);
    return 0;
}
