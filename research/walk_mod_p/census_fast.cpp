// g++ -O3 -march=native -fopenmp -std=c++17 census_fast.cpp -o census
// census PRIME_LIMIT GAMMA [sample] ; sample uses the listed primes only.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

struct Result { int p; std::array<int,3> times{}; double margin=1; };
Result measure(int p, double gamma) {
    // Store the law of beta_n, a permutation of the walk law.
    std::vector<double> a(p), b(p);
    a[0]=1;
    int shift=1, hits=0;
    Result out{p};
    constexpr std::array<double,3> levels{.75,.25,.05};
    for(int n=1; hits<3 && n<=10000; ++n) {
        // b[y]=(1-gamma)*a[y]+gamma*a[(y-shift)/3 mod p].
        // For y=3j+r the second index increments by one without division.
        double dist=0;
        for(int r=0;r<3;++r) {
            int start=r-shift;
            while(start<0 || start%3) start+=p;
            int source=start/3;
            const int count=(p+2-r)/3;
            for(int j=0;j<count;) {
                int len=std::min(count-j,p-source);
                for(int i=0;i<len;++i) {
                    int y=3*(j+i)+r;
                    double v=(1-gamma)*a[y]+gamma*a[source+i];
                    b[y]=v;
                    dist+=std::abs(v-1.0/p);
                }
                j+=len; source=0;
            }
        }
        dist*=.5;
        for(int i=0;i<3;++i) {
            out.margin=std::min(out.margin,std::abs(dist-levels[i]));
            if(!out.times[i] && dist<=levels[i]) {out.times[i]=n;++hits;}
        }
        shift=(2*shift)%p;
        a.swap(b);
    }
    return out;
}
int main(int argc,char**argv) {
    if(argc<3) return 2;
    int limit=std::atoi(argv[1]);
    double gamma=std::stod(argv[2]);
    if(limit<5 || limit>5000000 || !(gamma>0 && gamma<1)) return 2;
    std::vector<bool> prime(limit+1,true);
    for(int i=2;i*i<=limit;++i) if(prime[i])
        for(int j=i*i;j<=limit;j+=i) prime[j]=false;
    std::vector<int> ps;
    if(argc==4 && std::string(argv[3])=="sample") {
        for(int p:{101,1009,10007,100003,1000003}) if(p<=limit && prime[p]) ps.push_back(p);
    } else if(argc==3) {
        for(int p=5;p<=limit;++p) if(prime[p]) ps.push_back(p);
    } else return 2;
    std::printf("p,t75,t25,t05,min_distance_to_threshold\n");
    // Batches retain a restartable, sorted partial table during long runs.
    for(size_t first=0;first<ps.size();first+=256) {
        int count=std::min<size_t>(256,ps.size()-first);
        std::vector<Result> rows(count);
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<count;++i) rows[i]=measure(ps[first+i],gamma);
        for(auto v:rows) std::printf("%d,%d,%d,%d,%.12g\n",v.p,v.times[0],v.times[1],v.times[2],v.margin);
        std::fflush(stdout);
    }
}
