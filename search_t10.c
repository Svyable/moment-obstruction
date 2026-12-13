/* search_t10.c -- simulated-annealing shot at a 32-word trifferent code.
 *
 * HEURISTIC ONLY: a run that finds nothing proves nothing.  The exact
 * neighbourhood exclusions live in check_t10_neighborhood.py; the
 * constructions found here are certified in TrifferenceT10.lean.
 *
 * Objective: minimise the number of bad (non-triffering) triples in a
 * 32-word set.  Moves swap one word for a sampled candidate (uniform or
 * a digitwise mutation of a current word), chosen by bad-pair count
 * against the remaining 31, with tabu tenure and a cooling schedule.
 * Restarts cycle through starts: seed31 + best extra word, its 2-for-2
 * plateau neighbour + best extra, a uniform random 32-set, a greedy
 * build, and new31 + best extra; later restarts perturb the base start.
 *
 * Build: gcc -O3 -march=native -o search_t10 search_t10.c -lm
 * Usage: ./search_t10 SEED BUDGET_SECONDS MODE   (MODE -1 = cycle starts)
 * Recorded runs (13 Dec 2026): seeds 11/22, 180 s each, best bad = 3/6;
 * seeds 101/202/303, 240 s each, best bad = 3/4/6; ~2.2M annealing
 * steps total across completed runs.  No 32-word code found.  The
 * bad=3 set (seed 11) minus word 4424 is the second 31-code new31.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
static unsigned char dig[59049][10];
static unsigned int enc[59049];
static unsigned long long rngs;
static unsigned long long rnd(void){rngs^=rngs<<13;rngs^=rngs>>7;rngs^=rngs<<17;return rngs;}
static int triff(int a,int b,int c){for(int i=0;i<10;i++){int x=dig[a][i],y=dig[b][i],z=dig[c][i];if(x!=y&&y!=z&&x!=z)return 1;}return 0;}
static int bad_triples(int*code,int n,int*invol){
  int tot=0; if(invol)memset(invol,0,n*sizeof(int));
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
    if(!triff(code[i],code[j],code[k])){tot++;if(invol){invol[i]++;invol[j]++;invol[k]++;}}
  return tot;
}
static unsigned int pat[496], dlow[496];
static int build_pairs(int*code,int n,int skip){
  int p=0;
  for(int i=0;i<n;i++)if(i!=skip)for(int j=i+1;j<n;j++)if(j!=skip){
    unsigned int pp=0,dd=0;
    for(int t=0;t<10;t++){int A=dig[code[i]][t],B=dig[code[j]][t];if(A!=B){pp|=(unsigned)(3-A-B)<<(2*t);dd|=1u<<(2*t);}}
    pat[p]=pp;dlow[p]=dd;p++;
  }
  return p;
}
static inline int bad_pairs_lim(int x,int np,int lim){
  unsigned int ex=enc[x]; int bad=0;
  for(int p=0;p<np;p++){
    unsigned int y=ex^pat[p]; unsigned int t=y|(y>>1);
    if(!(~t & dlow[p])){bad++; if(bad>lim)return bad;}
  }
  return bad;
}
int seed31[]={0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,21680,22233,25650,27413,28920,32735,33605,35229,38926,40405,41241,42471,44466,47434,49394,50424,54571,55747,57111};
int alt31[]={0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,21680,22233,27413,28920,32735,33605,35229,38926,40405,41241,44466,47434,49394,50424,54571,55747,57111,24976,43148};
int new31[]={0,2500,4067,5692,7038,10312,12776,13725,17449,18401,20760,21680,22233,24976,27413,28920,31897,33605,35229,38926,40405,42419,44466,47434,48404,49502,50424,54571,54606,55747,57111};
static double now_s(struct timespec*a){struct timespec ts;clock_gettime(CLOCK_MONOTONIC,&ts);return ts.tv_sec-a->tv_sec+(ts.tv_nsec-a->tv_nsec)/1e9;}
int main(int argc,char**argv){
  for(int w=0;w<59049;w++){int v=w;for(int j=0;j<10;j++){dig[w][j]=v%3;enc[w]|=(unsigned)(v%3)<<(2*j);v/=3;}}
  long seed=atol(argv[1]); double budget=atof(argv[2]); int mode=atoi(argv[3]);
  rngs=seed*2654435761ULL+12345;
  struct timespec ts0;clock_gettime(CLOCK_MONOTONIC,&ts0);
  int globalbest=1000000; int globalcode[32]={0};
  long restarts=0, steps_total=0;
  while(now_s(&ts0)<budget){
    restarts++;
    int code[32]; static int incode[59049]; memset(incode,0,sizeof incode);
    int startmode = (mode>=0? mode : (int)((restarts-1)%5));
    if(startmode==0||startmode==1||startmode==4){
      int*base=startmode==0?seed31:(startmode==1?alt31:new31);
      for(int i=0;i<31;i++){code[i]=base[i];incode[code[i]]=1;}
      int np=build_pairs(code,31,-1); int bestx=-1,bestv=1e9;
      for(int x=0;x<59049;x++)if(!incode[x]){int v=bad_pairs_lim(x,np,bestv-1);if(v<bestv){bestv=v;bestx=x;}}
      code[31]=bestx;incode[bestx]=1;
      if(restarts<=4)printf("startmode %d best extra %d badpairs %d\n",startmode,bestx,bestv),fflush(stdout);
      if(restarts>4){int pert=1+rnd()%8;for(int q=0;q<pert;q++){int r=rnd()%32;incode[code[r]]=0;int x;do{x=rnd()%59049;}while(incode[x]);code[r]=x;incode[x]=1;}}
    }else if(startmode==2){
      for(int i=0;i<32;i++){int x;do{x=rnd()%59049;}while(incode[x]);code[i]=x;incode[x]=1;}
    }else{
      int n=0;
      while(n<32){
        int np=build_pairs(code,n,-1);int bestx=-1,bestv=1e9;
        for(int s=0;s<6000;s++){int x=rnd()%59049;if(incode[x])continue;int v=bad_pairs_lim(x,np,bestv-1);if(v<bestv){bestv=v;bestx=x;}}
        code[n++]=bestx;incode[bestx]=1;
      }
    }
    int invol[32]; int cur=bad_triples(code,32,invol);
    int best=cur; int bestcode[32]; memcpy(bestcode,code,sizeof code);
    if(best<globalbest){globalbest=best;memcpy(globalcode,bestcode,sizeof code);
      printf("NEWBEST bad=%d restart=%ld iter=-1 code=",best,restarts);
      for(int i=0;i<32;i++)printf("%d%s",bestcode[i],i<31?",":"\n");fflush(stdout);}
    static int tabu[59049]; memset(tabu,0,sizeof tabu);
    int maxiter=4000;
    for(int iter=0;iter<maxiter && cur>0;iter++){
      steps_total++;
      double frac=(double)iter/maxiter; double T=1.5*(1-frac)+0.03;
      int totw=0;for(int i=0;i<32;i++)totw+=invol[i]+1;
      int pick=rnd()%totw,r=0;while(pick>=invol[r]+1){pick-=invol[r]+1;r++;}
      int np=build_pairs(code,32,r);
      int bestx=-1,bestdelta=1000000;
      int K=120;
      for(int s=0;s<K;s++){
        int x;
        if(s%3==0){ /* mutate a code word digitwise */
          int base=code[rnd()%32]; x=0; int mult=1;
          for(int t=0;t<10;t++){int d=dig[base][t]; if(rnd()%4==0)d=rnd()%3; x+=d*mult; mult*=3;}
        }else x=rnd()%59049;
        if(incode[x])continue;
        int v=bad_pairs_lim(x,np,bestdelta+invol[r]); int delta=v-invol[r];
        if(tabu[x]>iter && cur+delta>=best) continue;
        if(delta<bestdelta){bestdelta=delta;bestx=x;if(delta==-invol[r])break;}
      }
      if(bestx<0)continue;
      int accept = bestdelta<=0 || (rnd()%1000000)/1e6 < exp(-bestdelta/T);
      if(!accept)continue;
      tabu[code[r]]=iter+40+rnd()%60;
      incode[code[r]]=0;code[r]=bestx;incode[bestx]=1;
      cur=bad_triples(code,32,invol);
      if(cur<best){best=cur;memcpy(bestcode,code,sizeof code);
        if(best<globalbest){globalbest=best;memcpy(globalcode,bestcode,sizeof code);
          printf("NEWBEST bad=%d restart=%ld iter=%d code=",best,restarts,iter);
          for(int i=0;i<32;i++)printf("%d%s",bestcode[i],i<31?",":"\n");fflush(stdout);
          if(best==0){printf("FOUND32\n");return 0;}
        }
      }
    }
  }
  printf("DONE seed=%ld mode=%d restarts=%ld steps=%ld globalbest=%d code=",seed,mode,restarts,steps_total,globalbest);
  for(int i=0;i<32;i++)printf("%d%s",globalcode[i],i<31?",":"\n");
  return 0;
}
