// Exact interval exclusions for the mixed Pell branch. See pell-range.md.
// g++ -std=c++17 -O3 pell_range.cpp -lgmpxx -lgmp -o pell_range
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <gmpxx.h>

using Z = mpz_class;
using Row = std::array<Z,3>;
using Table = std::array<Row,3>;
using I = int64_t;

static Z det(const Table& a) {
    return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
         + a[0][1]*(a[1][2]*a[2][0]-a[1][0]*a[2][2])
         + a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);
}
static Z value(const Row& a, const Row& b) {
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}

static Z residue(const Z& a,I bits) {
    Z r;
    mpz_fdiv_r_2exp(r.get_mpz_t(),a.get_mpz_t(),bits);
    return r;
}

static I bits(const Z& a) {return mpz_sizeinbase(a.get_mpz_t(),2);}

// Only proposes small rows. The proof checks the full integers separately.
static void shorten(Table& a) {
    using V=std::array<double,3>;
    V v[3];
    I s=0;
    for (const Row& r:a) for (const Z& z:r) s=std::max(s,bits(z));
    auto set=[&](int i) {
        for(int j=0;j<3;++j) {
            long e=0;
            double f=mpz_get_d_2exp(&e,a[i][j].get_mpz_t());
            v[i][j]=(f==0 ? 0 : std::ldexp(f,int(e-s)));
        }
    };
    auto dot=[](const V& x,const V& y) {
        return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];
    };
    auto norm=[&](int i){return dot(v[i],v[i]);};
    auto swap=[&](int i,int j) {
        std::swap(v[i],v[j]); std::swap(a[i],a[j]);
    };
    auto reduce=[&](int i,int k,double ratio) {
        if(!std::isfinite(ratio) || std::abs(ratio)>1e15)
            throw std::runtime_error("proposal needs more precision");
        if(std::abs(ratio)<=0.500001) return false;
        long m=std::lround(ratio);
        for(int j=0;j<3;++j) a[i][j]-=m*a[k][j];
        set(i);
        return true;
    };
    for(int i=0;i<3;++i) set(i);
    for(int it=0;it<200;++it) {
        if(norm(1)<norm(0))swap(0,1);
        if(norm(2)<norm(1))swap(1,2);
        if(norm(1)<norm(0))swap(0,1);
        double r=dot(v[1],v[0])/norm(0);
        if(reduce(1,0,r)) continue;
        V e;
        for(int j=0;j<3;++j)e[j]=v[1][j]-r*v[0][j];
        bool changed=reduce(2,1,dot(v[2],e)/dot(e,e));
        if(!reduce(2,0,dot(v[2],v[0])/norm(0)) && !changed)return;
    }
    throw std::runtime_error("proposal did not settle");
}

// Produce three independent relations modulo 2^l. The low bits are handled
// first, then the carries. Every use of this routine is in dimension three.
static Table propose(const Row& r,I l) {
    Table t;
    if(l<=24) {
        int k=0;
        while(k<3 && mpz_even_p(r[k].get_mpz_t()))++k;
        if(k==3)throw std::runtime_error("missing odd coefficient");
        Z p=Z(1)<<l, inv;
        mpz_invert(inv.get_mpz_t(),r[k].get_mpz_t(),p.get_mpz_t());
        for(int i=0;i<3;++i) {
            t[i][i]=1;
            if(i==k)t[i][i]=p;
            else t[i][k]=residue(-r[i]*inv,l);
        }
    } else {
        I m=l/2;
        Row h;
        for(int i=0;i<3;++i)h[i]=residue(r[i],m);
        Table a=propose(h,m);
        for(int i=0;i<3;++i)h[i]=residue(value(a[i],r)>>m,l-m);
        Table b=propose(h,l-m);
        for(int i=0;i<3;++i)for(int j=0;j<3;++j)
            t[i][j]=b[i][0]*a[0][j]+b[i][1]*a[1][j]+b[i][2]*a[2][j];
    }
    shorten(t);
    return t;
}

static bool check(const Row& r,const Table& t,I l,I h) {
    if(r[2]!=1 || abs(det(t))!=(Z(1)<<l))return false;
    I s=0;
    for(const Row& a:t) {
        if(residue(value(a,r),l)!=0)return false;
        for(const Z& z:a)s=std::max(s,bits(z));
    }
    return 3+h+2*s<=l;
}

static std::pair<Z,Z> pell(I j) {
    if(j==0)return {1,0};
    auto [a,b]=pell(j/2);
    b=2*a*b;
    a=2*a*a-1;
    if(j%2)return {2*a+3*b,a+2*b};
    return {a,b};
}
static Row coefficients(I center,I m,I l) {
    auto [a,b]=pell(center);
    Z M;
    mpz_ui_pow_ui(M.get_mpz_t(),3,m);
    return {residue((a<<l)/M,l),residue(((3*b)<<l)/M,l),Z(1)};
}

struct Bounds { I alpha,r,e; };
// One row for each range of log_w(R^2), then the marked subcase.
// Each entry is in thousandths. There is an additive 3 for log_2(J).
constexpr Bounds rows[]={
    {774,44,640}, {842,57,671}, {894,68,704},
    {938,78,734}, {978,91,751}, {1030,112,713}, {949,12,590}
};
static constexpr I cut=5000, full=100000000, special=1000000000;
static I ceildiv(I a,I b) {return (a+b-1)/b;}
struct Block {
    I lo,hi,i,c,m,l,h;
    Block(I lo_,I hi_,I i_) :lo(lo_),hi(hi_),i(i_) {
        auto [alpha,r,e]=rows[i];
        c=(lo+hi)/2;
        m=1899*alpha*lo/1585000;
        h=ceildiv(1900*r*hi+1900000*(hi-c),1000000)+6;
        l=3*h+52;
    }
    bool fits() const {
        return 1000000*(l+13-h)+1900*rows[i].e*hi<=1584000*m;
    }
    void verify() const {
        if(!fits())throw std::runtime_error("interval bound");
        Row r=coefficients(c,m,l);
        Table t=propose(r,l);
        if(!check(r,t,l,h))throw std::runtime_error("integer certificate");
    }
};
static Block next(I lo,I last,I i) {
    I a=lo,b=std::min(last,lo+lo/(i==6?10:15));
    while(a<b) {
        I mid=(a+b+1)/2;
        if(Block(lo,mid,i).fits()) a=mid; else b=mid-1;
    }
    return Block(lo,a,i);
}
static void small() {
    auto fails=[](const Z& n) {
        for(long a:{2,3,5,7,11,13}) {
            if(n<=a)return false;
            Z z, m=n-1;
            mpz_powm(z.get_mpz_t(),Z(a).get_mpz_t(),m.get_mpz_t(),n.get_mpz_t());
            if(z!=1)return true;
        }
        return false;
    };
    Z floor=8;
    for(int i=0;i<26;++i) floor*=3;
    for(int j=5;j<cut;j+=4) {
        bool prime=true;
        for(int i=2;i*i<=j;++i)if(j%i==0)prime=false;
        if(!prime)continue;
        auto [a,b]=pell(j);
        if(a/2<=floor || fails((3*b-1)/2) || fails(a/2))continue;
        throw std::runtime_error("unresolved small index "+std::to_string(j));
    }
    std::cout<<"small,1,"<<cut-1<<",ok"<<std::endl;
}
int main(int argc,char** argv) {
    try {
        if(argc==2 && std::string(argv[1])=="small") {small(); return 0;}
        if(argc!=5) {
            std::cerr<<"Use 'small' or 'list|run row first last'. Rows 0..5 general, 6 marked.\n";
            return 2;
        }
        std::string mode=argv[1];
        I i=std::stoll(argv[2]),lo=std::stoll(argv[3]),last=std::stoll(argv[4]);
        if((mode!="list" && mode!="run") || i<0 || i>6 || lo<cut || lo>last
           || last>(i==6?special:full) || (i==6 && lo<=full))return 2;
        while(lo<=last) {
            auto b=next(lo,last,i);
            if(!b.fits())throw std::runtime_error("invalid endpoints");
            if(mode=="run")b.verify();
            std::cout<<i<<','<<b.lo<<','<<b.hi<<','<<b.c<<','<<b.m<<','<<b.l<<','<<b.h
                     <<(mode=="run"?",ok":"")<<std::endl;
            lo=b.hi+1;
        }
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
    return 0;
}
