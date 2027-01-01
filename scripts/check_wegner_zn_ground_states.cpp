// connected components of nonzero Z_N cycles on the periodic cubic lattice under allowed plaquette moves
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u; typedef unsigned long long ull;
int L[3],N,V; int sid(int x,int y,int z){return ((x+L[0])%L[0])+L[0]*(((y+L[1])%L[1])+L[1]*((z+L[2])%L[2]));}
struct H{size_t operator()(const string&s)const{return hash<string>()(s);}};
int main(int c,char**a){N=atoi(a[1]);for(int i=0;i<3;i++)L[i]=atoi(a[2+i]);V=L[0]*L[1]*L[2];
 auto lk=[&](int x,int y,int z,int d){return 3*sid(x,y,z)+d;};
 struct P{vector<pair<int,int>> b; vector<int> perp;}; vector<P> ps;
 for(int z=0;z<L[2];z++)for(int y=0;y<L[1];y++)for(int x=0;x<L[0];x++)for(int d=0;d<3;d++){int e=(d+1)%3,f=(d+2)%3;int r[3]={x,y,z};
  auto at=[&](int i,int j,int k){int q[3]={r[0],r[1],r[2]};q[e]+=i;q[f]+=j;q[d]+=k;return array<int,3>{q[0],q[1],q[2]};};
  auto K=[&](array<int,3>q,int dd){return lk(q[0],q[1],q[2],dd);};P p;map<int,int>m;
  m[K(at(0,0,0),e)]++;m[K(at(1,0,0),f)]++;m[K(at(0,1,0),e)]--;m[K(at(0,0,0),f)]--;
  for(auto&t:m)if(((t.second%N)+N)%N)p.b.push_back({t.first,((t.second%N)+N)%N});
  set<int>s;for(int i=0;i<2;i++)for(int j=0;j<2;j++){s.insert(K(at(i,j,0),d));s.insert(K(at(i,j,-1),d));}
  p.perp.assign(s.begin(),s.end());ps.push_back(p);}
 double full=pow(N,2*V-2);bool ok=true;string res;
 for(int h=0;h<N*N*N;h++){string s(3*V,0);int hh[3]={h%N,h/N%N,h/N/N};
  for(int d=0;d<3;d++)for(int t=0;t<L[d];t++){int q[3]={0,0,0};q[d]=t;s[lk(q[0],q[1],q[2],d)]+=hh[d];}
  if(h==0)for(auto&t:ps[2].b)s[t.first]=(s[t.first]+t.second)%N;
  if(count(s.begin(),s.end(),0)==(long)s.size()){printf("no loop\n");return 0;}
  unordered_set<string,H> seen;vector<string>st;seen.insert(s);st.push_back(s);
  while(!st.empty()){string t=st.back();st.pop_back();for(auto&p:ps){bool al=false;for(int l:p.perp)if(t[l]){al=true;break;}if(!al)continue;
    for(int k=1;k<2;k++){string w=t;for(auto&b:p.b)w[b.first]=(w[b.first]+b.second)%N;if(seen.insert(w).second)st.push_back(w);}}}
  double want=full-(h==0);if((double)seen.size()!=want){ok=false;res+=" class "+to_string(h)+": "+to_string(seen.size())+" of "+to_string((long long)want);} if(full>1e6&&h>=1)break;}
 printf("N=%d L=%d%d%d classes connected: %s%s\n",N,L[0],L[1],L[2],ok?"yes":"NO",res.substr(0,300).c_str());}
