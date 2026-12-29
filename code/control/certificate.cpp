// Binary-tree audit with probability and interpolation helpers for controlled.cpp.

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <vector>
namespace {
constexpr int MAXB=64;
// a[b][y] is the probability of real bit y and b ones among all m+1 bits.
void mass(double p,double q,int m,double a[][2]) {
    double w[MAXB+2]={1.};
    for(int i=0;i<m;i++) {
        for(int j=i+1;j>0;j--) w[j]=w[j]*(1.-q)+w[j-1]*q;
        w[0]*=1.-q;
    }
    for(int b=0;b<=m+1;b++) {
        a[b][0]=(1.-p)*w[b];
        a[b][1]=b?p*w[b-1]:0.;
    }
}
double at(const double *a,int ticks,int cost,int G) {
    assert(0<=ticks && ticks<=cost*G && cost>0);
    int x=ticks/cost;
    if(ticks==x*cost) return a[x];
    return a[x]+(a[x+1]-a[x])*double(ticks-x*cost)/cost;
}
struct Audit {
    int S,m,G,k;
    const double *p,*q,*actualP,*actualQ;
    std::vector<double> utility, deployed;
    std::vector<uint16_t> choice;
    Audit(int s,int b,int g,const double *r,const double *t,const double *P,const double *Q):
        S(s),m(b),G(g),k(b+1),p(r),q(t),actualP(P),actualQ(Q),
        utility(2*s*(g+1)),deployed(2*s*(g+1)),choice(s*(g+1)*(b+2)) {
            assert(b>0 && b<=MAXB && b*g<65536);
            for(int h=S;h<2*S;h++) for(int j=0;j<=G;j++)
                utility[h*(G+1)+j]=deployed[h*(G+1)+j]=double(j)/G;
    }
    int solve(double *out) {
        int d=G+1;
        for(int h=S-1;h;h--) {
            double w[MAXB+2][2],v[MAXB+2][2];
            mass(p[h],q[h],m,w);
            mass(actualP[h],actualQ[h],m,v);
            double *val=utility.data()+h*d, *x=utility.data()+2*h*d, *y=x+d;
            double *real=deployed.data()+h*d, *u=deployed.data()+2*h*d, *z=u+d;
            for(int i=1;i<=G;i++) {
                val[i]=w[0][0]*x[i]+w[k][1]*y[i];
                real[i]=v[0][0]*u[i]+v[k][1]*z[i];
            }
            for(int b=1;b<k;b++) {
                int c=k-b;
                auto *act=choice.data()+(h*(k+1)+b)*d;
                int i=0,j=0;
                for(int a=1;a<=G;a++) {
                    int need=a*k-i-j;
                    while(need>0) {
                        const int l=i/c,r=j/b;
                        // Compare gain per tick. A step costs b ticks for one and c for zero.
                        bool chooseOne=l==G || (r<G &&
                             (y[r+1]-y[r])*w[b][1]*c > (x[l+1]-x[l])*w[b][0]*b);
                        int move=std::min(need,chooseOne?(r+1)*b-j:(l+1)*c-i);
                        assert(move>0);
                        if(chooseOne) j+=move; else i+=move;
                        need-=move;
                    }
                    assert(i+j==a*k && i<=c*G && j<=b*G);
                    act[a]=static_cast<uint16_t>(j);
                    val[a]+=w[b][0]*at(x,i,c,G)+w[b][1]*at(y,j,b,G);
                    real[a]+=v[b][0]*at(u,i,c,G)+v[b][1]*at(z,j,b,G);
                }
            }
            for(int i=1;i<G;i++) {
                assert(val[i]-val[i-1]+1.e-10>=val[i+1]-val[i]);
                assert(val[i]+1.e-10>=double(i)/G);
            }
            assert(std::abs(val[G]-1.)<1.e-10 && std::abs(real[G]-1.)<1.e-10);
        }
        int best=0;
        for(int i=1;i<=G;i++)
            if(utility[d+i]-double(i)/G>utility[d+best]-double(best)/G+1.e-13) best=i;
        out[0]=double(best)/G;
        out[1]=utility[d+best]-out[0];
        out[2]=deployed[d+best]-out[0];
        return best;
    }
    double trial(int start,const int *nodes,const int *y,const int *hits,const double *coins,int J) {
        int a=start;
        for(int t=0;t<J;t++) {
            if(a==0 || a==G) break;
            int b=y[t]+hits[t];
            if(b==0 || b==k) continue;
            int j=choice[(nodes[t]*(k+1)+b)*(G+1)+a];
            int ticks=y[t]?j:k*a-j;
            int cost=y[t]?b:k-b;
            // Randomized rounding preserves the expected stake between grid points.
            a=ticks/cost+int(coins[t]<(ticks%cost)/double(cost));
            assert(a>=0 && a<=G);
        }
        return double(a)/G;
    }
};
}
extern "C" void fit_eval(int J,int m,int G,int n,const double* p,const double* q,
                           const double* P,const double* Q,const int* nodes,const int* y,
                           const int* hits,const double* coins,double* out) {
    Audit a(1<<J,m,G,p,q,P,Q);
    int start=a.solve(out);
    for(int t=0;t<n;t++)
        out[3+t]=a.trial(start,nodes+t*J,y+t*J,hits+t*J,coins+t*J,J);
}
