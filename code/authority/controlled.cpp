// Score paths on the robot history tree under different levels of controller access.

#include "../control/certificate.cpp"

namespace {
using Curve = std::vector<double>;
struct Operator {
    int g,k;
    Curve identity;
    std::vector<int> work;
    Operator(int g,int k):g(g),k(k),identity(g+1),work(2*g){
        for(int j=0;j<=g;j++)identity[j]=j/double(g);
    }
    void check(const Curve& a){
        assert(std::abs(a[0])<1.e-8 && std::abs(a[g]-1)<1.e-7);
        for(int j=1;j<g;j++)
            assert(a[j]*2+1.e-7>=a[j-1]+a[j+1] && a[j]+1.e-8>=identity[j]);
    }
    void known(int count,const double *prob,const double *cost,const Curve **curves,Curve &v,double **positions=nullptr){
        int col[4]={};
        double credit=0.,pwr=0.;
        int j=1;
        v[0]=0.;
        while(j<=g){
            int best=-1; double slope=-1.e15;
            for(int i=0;i<count;i++){
                if(cost[i]==0) { assert(prob[i]==0); continue; }
                if(col[i]>=g)continue;
                const auto& z=*curves[i];
                double r=prob[i]*(z[col[i]+1]-z[col[i]])/cost[i];
                if(r>slope){best=i;slope=r;}
            }
            if(best<0){assert(j==g && std::abs(pwr-1)<1.e-8);break;}
            if(positions)positions[best][col[best]]=credit;
            double end=credit+cost[best];
            while(j<=g && j<=end){
                v[j]=pwr+slope*(j-credit);
                j++;
            }
            col[best]++;
            credit=end; pwr+=slope*cost[best];
        }
        v[g]=1.;
    }

    void emit(const Curve& x,const Curve& z,double p,double q,
              Curve &v, std::vector<uint16_t>* loc){
        if(k==0){
            double prob[]={1-p,p},cost[]={1-q,q};
            const Curve* next[]={&x,&z};
            known(2,prob,cost,next,v);
            return;
        }
        double w[MAXB+2][2];
        mass(p,q,k-1,w);
        if(loc)loc->resize((k-1)*2*g);
        for(int a=0;a<=g;a++) v[a]=w[0][0]*x[a]+w[k][1]*z[a];
        for(int b=1;b<k;b++){
            int c=k-b,i=0,j=0;
            for(int a=1;a<=g;a++){
                int rem=a*k-i-j;
                while(rem>0){
                    int l=i/c,r=j/b;
                    bool one=l==g||(r<g&&(z[r+1]-z[r])*w[b][1]*c>
                                           (x[l+1]-x[l])*w[b][0]*b);
                    if(loc && one && j==r*b)(*loc)[(2*b-1)*g+r]=i+j;
                    if(loc && !one && i==l*c)(*loc)[(2*b-2)*g+l]=i+j;
                    int take=std::min(rem,one?(r+1)*b-j:(l+1)*c-i);
                    if(one) j+=take; else i+=take;
                    rem-=take;
                }
                v[a]+=w[b][0]*at(x.data(),i,c,g)+w[b][1]*at(z.data(),j,b,g);
            }
        }
    }
    void action(int scheme,const double* mu,const Curve** child,Curve& v,Curve& tmp,std::vector<double>* store){
        if(scheme==2){
            double* data[4]={};
            if(store){
                store->resize(4*g);
                for(int i=0;i<4;i++)data[i]=store->data()+i*g;
            }
            known(4,mu,mu,child,v,store?data:nullptr);return;
        }
        if(store && scheme==1)store->resize(16*g);
        std::fill(v.begin(),v.end(),0.);
        for(int i=0;i<4;i++){
            if(mu[i]==0) continue;
            double wt=scheme==0?mu[i]:mu[i]*mu[i];
            for(int j=0;j<=g;j++)v[j]+=wt*(*child[i])[j];

            if(scheme==1)for(int l=0;l<i;l++){
                if(mu[l]==0)continue;
                double u[]={.5,.5};
                const Curve* z[]={child[l],child[i]};
                double* data[2]={};
                if(store){
                    data[0]=store->data()+(4*l+i)*g;
                    data[1]=store->data()+(4*i+l)*g;
                }
                known(2,u,u,z,tmp,store?data:nullptr);
                double a=2*mu[l]*mu[i];
                for(int j=0;j<=g;j++)v[j]+=a*tmp[j];
            }
        }
    }
};
}

// m = -1 gives exact model probabilities. Otherwise m counts sampled model replies.
// scheme_at selects no policy reply (0), one sampled action (1) or the full row (2).
extern "C" void replay(int J,int m,int G,int d,int scheme,int n,
                       const double* p,const double* q,const double* mu,
                       const int* active,const int* scheme_at,const int* other,const int* rows,const int* y,const int* hits,
                       const double* leaf,double* out){
    int k=m+1;
    assert(m==-1||(m>=1&&m<=MAXB));
    assert(J>0 && d>=0 && d<J && scheme>=0 && scheme<=2 && G>=2);
    assert(n==0 || (G*k<65536 && k>1));
    int cap=1<<(3*d);
    Operator op(G,k);
    Curve one(G+1),two(G+1),three(G+1),four(G+1),tmp(G+1);
    const Curve* children[]={&one,&two,&three,&four};
    Curve* options[]={&one,&two,&three,&four};
    std::vector<Curve> next;
    if(n)std::copy(leaf,leaf+n,out+4);
    for(int t=J-1;t>=0;t--){
        int size=1<<(3*t),base=(size-1)/7;
        int count=std::min(size,cap);
        std::vector<Curve> now(count);
        std::vector<std::vector<uint16_t>> maps(n?4*count:0);
        std::vector<std::vector<double>> actionmap(n?count:0);
        for(int h=0;h<count;h++){
            int r=4*(base+h);
            if(!active[base+h])continue;
            for(int a=0;a<4;a++){
                if(mu[r+a]==0)continue;

                int x=(8*h+2*a)%cap,z=(x+1)%cap;
                const auto& left=next.empty()||next[x].empty()?op.identity:next[x];
                const auto& right=next.empty()||next[z].empty()?op.identity:next[z];
                op.emit(left,right,p[r+a],q[r+a],*options[a],n?&maps[4*h+a]:nullptr);
            }
            now[h].resize(G+1);
            int code=scheme_at[base+h];
            op.action(code,mu+r,children,now[h],tmp,n?&actionmap[h]:nullptr);
            op.check(now[h]);
        }
        for(int i=0;i<n;i++){
            int slot=J*i+t,bit=y[slot],b=bit+hits[slot];
            if(!b||b==k)continue;
            int rr=(rows[slot]-4*base)%(4*cap);
            const auto& pos=maps.at(rr);
            if(pos.empty()) continue;
            double &u=out[4+i];
            int j=std::min(G-1,int(G*u));
            u=(pos[(2*(b-1)+bit)*G+j]+(bit?b:k-b)*(G*u-j))/(k*G);
            assert(u>=0 && u<=1.);
        }
        for(int i=0;i<n;i++){
            int slot=J*i+t;
            int rr=(rows[slot]-4*base)%(4*cap),a=rr%4,h=rr/4;
            int code=scheme_at[base+h];
            if(!code)continue;
            double &u=out[4+i];
            int j=std::min(G-1,int(G*u)),idx=0;
            double cost=.5;
            if(code==2){
                cost=mu[rows[slot]];
                idx=a*G+j;
            }else{
                int b=other[slot];
                if(b<0||a==b)continue;
                assert(b<4 && mu[rows[slot]-a+b]>0.);
                idx=(4*a+b)*G+j;
            }
            assert(cost>0. && mu[rows[slot]]>0.);
            u=(actionmap[h].at(idx)+cost*(G*u-j))/G;
            assert(u>=-1.e-9 && u<=1.+1.e-9);
            u=std::clamp(u,0.,1.);
        }
        now.swap(next);
    }
    const Curve& a=next[0];
    int best=0;
    for(int j=1;j<=G;j++) if(a[j]-a[best]>(j-best)/double(G)+1.e-12)best=j;
    out[0]=double(best)/G; out[1]=a[best]-out[0];
    out[2]=at(a.data(),G,10,G);out[3]=at(a.data(),G,2,G);
}
