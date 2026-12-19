function expertEngine(input){
 'use strict';
 // This function is deliberately self-contained: it also runs in a Web Worker.
 // Positive pieces belong to the AI, negative pieces to the player. Its inputs
 // contain public hypotheses, never the player's actual concealed piece types.
 const now=()=>performance.now(),start=now();
 const {goal,promotion,reuse,pending,publicVisits}=input;
 const worlds=(input.worlds||[]).map(w=>w.h&&w.h.length===6?{a:w.a,h:[0,w.h[1],w.h[2],0,0,0,0,w.h[4],w.h[5],0,0,0]}:w);
 const rows=input.rows===6?6:5,N=rows*5,lastRow=rows-1,dropBase=N-1,STRIDE=input.handStride===11||worlds[0]?.h?.length===22?11:input.handStride===8||worlds[0]?.h?.length===16?8:6,MAX_TYPE=STRIDE-1,RANGE=STRIDE>=8,OPT=STRIDE===11,DROP_TYPES=RANGE?[1,2,5,6,7]:[1,2,5],FLAG=N*(N+MAX_TYPE),moveRange=FLAG*(OPT?2:1),ENC=2*MAX_TYPE+1;
 const level=[1,2,3].includes(input.level)?input.level:3;
 const publicAI=input.publicAI||[];
 if(!worlds||!worlds.length)return {move:null,depth:0,nodes:0,worlds:0,elapsed:0};
 if(worlds.some(w=>!w.a||w.a.length!==N||!w.h||w.h.length!==2*STRIDE))throw new Error('Invalid board or hand dimensions');
 const rawWeights=worlds.map((w,i)=>Number.isFinite(input.weights?.[i])&&input.weights[i]>0?input.weights[i]:0);
 const weightSum=rawWeights.reduce((sum,w)=>sum+w,0);
 const weights=rawWeights.map(w=>weightSum>0?w/weightSum:1/worlds.length);
 // A captured promoted pawn returns to the pawn hand. Up to ten pawns may collect on one side.
 const handLimit=Math.max(2*(input.pawnCount||5),4)+1;
 const budget=Number.isFinite(input.budget)?Math.max(10,input.budget):({1:350,2:2300,3:11000}[level]),deadline=start+budget;
 const MATE=30000,INF=32000,TIME={},FULL=(1<<N)-1;
 const B=Array.from({length:N},(_,i)=>1<<i),row=Array.from({length:N},(_,i)=>i/5|0),col=Array.from({length:N},(_,i)=>i%5);
 const pop=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
 const ix=x=>31-Math.clz32(x&-x),base=t=>t===4?1:t===8?5:t===9?6:t===10?7:t,up=t=>t===1?4:t===5?8:t===6?9:t===7?10:t;
 const from=m=>(m%FLAG)/N|0, to=m=>m%N, promoted=m=>m>=FLAG,decode=m=>promoted(m)?[from(m),to(m),1]:[from(m),to(m)];
 const adj=Array.from({length:2},()=>Array.from({length:STRIDE},()=>new Int32Array(N))),rev=Array.from({length:2},()=>Array.from({length:STRIDE},()=>new Int32Array(N)));
 for(let s=0;s<2;s++)for(let t=1;t<=5;t++)for(let i=0;i<N;i++)for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){
  let f=s?1:-1,x=col[i]+dx,y=row[i]+dy;if((!dx&&!dy)||x<0||x>=5||y<0||y>=rows)continue;
  if(t===1&&(dx!==0||dy!==f)||(t===2||t===4)&&dy===-f&&dx!==0||t===5&&(dy===0||dy===-f&&dx===0))continue;
  let j=y*5+x;adj[s][t][i]|=B[j];rev[s][t][j]|=B[i];
 }
 if(RANGE)for(let s=0;s<2;s++)for(let i=0;i<N;i++){
  const f=s?1:-1,y=row[i]+2*f;
  if(y>=0&&y<rows)for(let dx of [-1,1]){let x=col[i]+dx;if(x>=0&&x<5){let j=y*5+x;adj[s][6][i]|=B[j];rev[s][6][j]|=B[i];}}
  for(let j=i+5*f;j>=0&&j<N;j+=5*f){adj[s][7][i]|=B[j];rev[s][7][j]|=B[i];}
 }
 if(OPT)for(let s=0;s<2;s++)for(let t=8;t<=10;t++){adj[s][t].set(adj[s][2]);rev[s][t].set(rev[s][2]);}
 const target=[31,31<<(lastRow*5)],pz=[1023,1023<<((rows-2)*5)],dz=[[0,FULL&~target[0],FULL,0,0,FULL],[0,FULL&~target[1],FULL,0,0,FULL]];
 if(RANGE)for(let s=0;s<2;s++)dz[s].push(FULL&~pz[s],FULL&~target[s]);
 let seed=0x12345678;function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed|0}
 const Z=Array.from({length:ENC},()=>Int32Array.from({length:N},rng)),Z2=Array.from({length:ENC},()=>Int32Array.from({length:N},rng)),HZ=Array.from({length:2*STRIDE},()=>Int32Array.from({length:handLimit},rng)),HZ2=Array.from({length:2*STRIDE},()=>Int32Array.from({length:handLimit},rng)),sideZ=rng(),pendZ=rng(),sideZ2=rng(),pendZ2=rng();
 const TTN=1<<18,mask=TTN-1,tk=new Int32Array(TTN),tl=new Int32Array(TTN),tv=new Int16Array(TTN),td=new Int8Array(TTN),tf=new Uint8Array(TTN),tm=new Uint16Array(TTN);
 const hx=v=>v+MAX_TYPE,ss=v=>v>0?1:0,kindex=(s,t)=>s*STRIDE+t;
 const a=new Int8Array(N),bb=new Int32Array(2*STRIDE),occ=new Int32Array(2),hand=new Int8Array(2*STRIDE);let hash=0,lock=0,nodes=0,stop=deadline;
 // Eight possible steps per square plus two drop choices per empty square is
 // a conservative upper bound; unlike the old 110-entry list it cannot truncate
 // positions with many captured and re-dropped pieces.
 const list=Array.from({length:32},()=>new Int16Array(N*((OPT?16:8)+DROP_TYPES.length))),orders=Array.from({length:32},()=>new Int32Array(N*((OPT?16:8)+DROP_TYPES.length))),hist=new Int32Array(moveRange*2),kill=new Uint16Array(32);
 function init(src){a.set(src.a);hand.fill(0);if(src.h.length===6){hand[1]=src.h[1];hand[2]=src.h[2];hand[7]=src.h[4];hand[8]=src.h[5];}else hand.set(src.h);bb.fill(0);occ.fill(0);hash=lock=0;for(let i=0;i<N;i++){let v=a[i];if(v){let s=ss(v);bb[kindex(s,Math.abs(v))]|=B[i];occ[s]|=B[i];hash^=Z[hx(v)][i];lock^=Z2[hx(v)][i];}}if(reuse)for(let k=0;k<2*STRIDE;k++){hash^=HZ[k][hand[k]];lock^=HZ2[k][hand[k]]}}
 function setSquare(i,v){let c=a[i];if(c===v)return;if(c){let s=ss(c);bb[kindex(s,Math.abs(c))]^=B[i];occ[s]^=B[i];hash^=Z[hx(c)][i];lock^=Z2[hx(c)][i];}if(v){let s=ss(v);bb[kindex(s,Math.abs(v))]^=B[i];occ[s]^=B[i];hash^=Z[hx(v)][i];lock^=Z2[hx(v)][i];}a[i]=v}
 function changeHand(s,t,d){let k=s*STRIDE+t,old=hand[k],n=old+d;hash^=HZ[k][old]^HZ[k][n];lock^=HZ2[k][old]^HZ2[k][n];hand[k]=n}
 function doMove(s,i,j,p=false){let v=i<N?a[i]:0,c=a[j];if(i>=N){let t=i-dropBase;changeHand(s,t,-1);setSquare(j,s?t:-t);}else{setSquare(i,0);let t=Math.abs(v);if(OPT?p&&promotion&&up(t)!==t&&!!(pz[s]&(B[i]|B[j])):promotion&&t===1&&(pz[s]&B[j]))v=(s?1:-1)*up(t);setSquare(j,v);if(reuse&&c&&Math.abs(c)!==3)changeHand(s,base(Math.abs(c)),1);}}
 // A compact undo record preserves the original (pre-promotion) mover and captured type.
 function apply(s,i,j,p=false){let v=i<N?a[i]:0,c=a[j],u=(v+MAX_TYPE)*ENC+c+MAX_TYPE;doMove(s,i,j,p);return u}
 function undo(s,i,j,u){let v=(u/ENC|0)-MAX_TYPE,c=u%ENC-MAX_TYPE;if(i>=N){setSquare(j,0);changeHand(s,i-dropBase,1);}else{setSquare(j,c);setSquare(i,v);if(reuse&&c&&Math.abs(c)!==3)changeHand(s,base(Math.abs(c)),-1);}}
 function snapshot(){return {a:Array.from(a),h:Array.from(hand)}}
 function reachMask(s,t,i,occupied=occ[0]|occ[1]){
  let q=adj[s][t][i];if(t===7){let blockers=q&occupied;if(blockers){let hit=s?ix(blockers):31-Math.clz32(blockers);q&=~adj[s][7][hit];}}return q;
 }
 function attacked(s,i){if(i<0)return false;let k=s*STRIDE;
  if((bb[k+1]&rev[s][1][i])||(bb[k+2]&rev[s][2][i])||(bb[k+3]&rev[s][3][i])||(bb[k+4]&rev[s][4][i])||(bb[k+5]&rev[s][5][i]))return true;
  if(OPT&&((bb[k+8]|bb[k+9]|bb[k+10])&rev[s][2][i]))return true;
  if(!RANGE)return false;
  if(bb[k+6]&rev[s][6][i])return true;
  let blockers=rev[s][7][i]&(occ[0]|occ[1]);if(!blockers)return false;
  const hit=s?31-Math.clz32(blockers):ix(blockers);return !!(bb[k+7]&B[hit]);
 }
 function attackMask(s){let out=0;for(let t=1;t<=MAX_TYPE;t++){let q=bb[s*STRIDE+t];while(q){let i=ix(q);q&=q-1;out|=reachMask(s,t,i);}}return out;}
 function canMove(s){for(let t=1;t<=MAX_TYPE;t++){let q=bb[s*STRIDE+t];while(q){let i=ix(q);q&=q-1;if(reachMask(s,t,i)&~occ[s])return true;}}let empty=FULL&~(occ[0]|occ[1]);return !!(reuse&&DROP_TYPES.some(t=>hand[s*STRIDE+t]&&(dz[s][t]&empty)));}

 function generate(s,ply,capturesOnly=false,checks=false){
  let out=list[ply],n=0;
  for(let t=MAX_TYPE;t>=1;t--){let q=bb[s*STRIDE+t];
   while(q){let i=ix(q);q&=q-1;let m=reachMask(s,t,i)&~occ[s];
    const eligible=OPT&&promotion&&up(t)!==t;
    let tactical=occ[1-s]|(goal&&t===3?target[s]:0)|(promotion&&t===1&&!OPT?pz[s]:0)|(checks?rev[s][t][ix(bb[(1-s)*STRIDE+3])]:0);
    while(m){let j=ix(m);m&=m-1;
     const can=eligible&&!!(pz[s]&(B[i]|B[j]));
     if(!capturesOnly||(tactical&B[j]))out[n++]=i*N+j;
     if(can)out[n++]=FLAG+i*N+j;
    }
   }
  }
  if(reuse&&(!capturesOnly||checks))for(let t of DROP_TYPES)if(hand[s*STRIDE+t]){let q=dz[s][t]&~(occ[0]|occ[1]);if(capturesOnly)q&=rev[s][t][ix(bb[(1-s)*STRIDE+3])];while(q){let j=ix(q);q&=q-1;out[n++]=(dropBase+t)*N+j;}}
  return n;
 }
 const val=[0,100,330,0,320,300,240,210,330,330,330];
 function evalPos(s){
  const attacks=[attackMask(0),attackMask(1)];let total=0;
  const population=pop(occ[0]|occ[1]);
  for(let k=0;k<2;k++){
   const own=attacks[k],enemy=attacks[1-k],ki=ix(bb[k*STRIDE+3]),ei=ix(bb[(1-k)*STRIDE+3]);
   if(ki<0||ei<0)return ki<0?(k===s?-MATE:MATE):(k===s?MATE:-MATE);
   const advance=k?row[ki]:lastRow-row[ki],near=adj[k][3][ki],safe=near&~enemy&~occ[k];
   let score=pop(safe)*9+pop(near&own)*7;
   // Advancing an unsupported king used to be worth approximately a gold.
   // Progress is useful only with cover or once the board has opened up.
   if(goal){
    const cover=pop(near&own),open=population<=6;
    score+=advance*(open?18:7)+Math.min(3,cover)*advance*4;
    const ahead=safe&(k?FULL&~((1<<((row[ki]+1)*5))-1):(1<<(row[ki]*5))-1);
    score+=pop(ahead)*8;
    if(advance===lastRow-1&&safe&target[k])score+=55;
   }
   if(enemy&B[ki])score-=180;
   for(let t=1;t<=MAX_TYPE;t++){
    if(t===3)continue;let q=bb[k*STRIDE+t];
    while(q){
     const i=ix(q);q&=q-1;
     const ap=k?row[i]:lastRow-row[i],reach=reachMask(k,t,i),mob=reach&~occ[k],safeMob=mob&~enemy;
     let worth=val[t];
     if(t===1){
      if(ap===lastRow)worth=8;
      else {worth+=ap*(promotion?12:3);if(promotion&&ap===rows-3&&mob)worth+=38;if(!mob)worth-=16;}
     }else if((t===6&&ap>=lastRow-1)||(t===7&&ap===lastRow)){worth=8;}else{
      worth+=pop(mob)*4+pop(safeMob)*3+ap*5+(2-Math.abs(col[i]-2))*5;
      const distance=Math.max(Math.abs(col[i]-col[ei]),Math.abs(row[i]-row[ei]));
      worth+=Math.max(0,4-distance)*9;
     }
     if(own&B[i])worth+=t===1?7:15;
     if(enemy&B[i]&&!(own&B[i]))worth-=Math.round(val[t]*(k===s?.18:.38));
     if(reach&near)worth+=t===1?5:12;
     score+=worth;
    }
   }
   if(reuse)score+=hand[k*STRIDE+1]*(promotion?125:95)+hand[k*STRIDE+2]*315+hand[k*STRIDE+5]*290+(RANGE?hand[k*STRIDE+6]*230+hand[k*STRIDE+7]*205:0);
   score+=pop(own&~occ[k])*2;
   total+=(k?1:-1)*score;
  }
  return (s?1:-1)*total;
 }
 function check(){if((++nodes&255)===0&&now()>stop)throw TIME;}
 function orderMoves(s,ply,n,tt){let ls=list[ply],os=orders[ply];for(let k=0;k<n;k++){let m=ls[k],i=from(m),j=to(m),t=i>=N?i-dropBase:Math.abs(a[i]),c=Math.abs(a[j]);let o=m===tt?1000000:c===3?900000:c?20000+val[c]*12-val[t]:m===kill[ply]-1?10000:hist[s*moveRange+m];if(goal&&t===3&&B[j]&target[s])o+=50000;else if(t===3)o+=goal?30*(s?row[j]-row[i]:row[i]-row[j]):0;if(promoted(m)||(!OPT&&promotion&&t===1&&i<N&&(pz[s]&B[j])))o+=6500;if(i>=N){let e=ix(bb[(1-s)*STRIDE+3]),ki=ix(bb[s*STRIDE+3]);o+=100+pop(reachMask(s,t,j))*8+(reachMask(s,t,j)&B[e]?6000:0)+(reachMask(s,t,j)&B[ki]?100:0);}os[k]=o;}}
 function pickMove(ply,k,n){let ls=list[ply],os=orders[ply],best=k;for(let z=k+1;z<n;z++)if(os[z]>os[best])best=z;let m=ls[best];ls[best]=ls[k];ls[k]=m;let v=os[best];os[best]=os[k];os[k]=v;return m;}
 function normStore(v,ply){return v>29000?v+ply:v<-29000?v-ply:v;}function normRead(v,ply){return v>29000?v-ply:v<-29000?v+ply:v;}
 const pathHash=new Int32Array(40),pathLock=new Int32Array(40);let repeatCounter=0;
 function neg(s,d,pend,alpha,beta,ply,qleft=3){
  check();let ek=ix(bb[(1-s)*STRIDE+3]);if(ek<0)return MATE-ply;if(!bb[s*STRIDE+3])return -MATE+ply;if(attacked(s,ek))return MATE-ply-1;if(pend)return -MATE+ply+1;
  if(goal){let ki=ix(bb[s*STRIDE+3]),q=adj[s][3][ki]&target[s]&~occ[s];while(q){let j=ix(q);q&=q-1;let safe;if(RANGE){const u=apply(s,ki,j);safe=!attacked(1-s,j);undo(s,ki,j,u);}else safe=!attacked(1-s,j);if(safe)return MATE-ply-2;}}
  const pathH=hash^(s?sideZ:0)^(pend?pendZ:0),pathL=lock^(s?sideZ2:0)^(pend?pendZ2:0);
  for(let back=ply-2;back>=0;back-=2)if(pathHash[back]===pathH&&pathLock[back]===pathL){repeatCounter++;return 0;}
  pathHash[ply]=pathH;pathLock[ply]=pathL;
  if(ply>=28)return evalPos(s);
  if(d<=0){if(!canMove(s))return -MATE+ply;let stand=evalPos(s),danger=attacked(1-s,ix(bb[s*STRIDE+3]));if(qleft<=0&&!danger)return stand;if(!danger&&stand>=beta)return stand;if(!danger&&stand>alpha)alpha=stand;
   let n=generate(s,ply,!danger,qleft>1);orderMoves(s,ply,n,-1);let best=danger?-INF:stand;for(let k=0;k<n;k++){let m=pickMove(ply,k,n),i=from(m),j=to(m),king=i<N&&Math.abs(a[i])===3,u=apply(s,i,j,promoted(m)),p=goal&&king&&!!(B[j]&target[s]);let v=-neg(1-s,0,p,-beta,-alpha,ply+1,qleft-1);undo(s,i,j,u);if(v>best)best=v;if(v>alpha)alpha=v;if(alpha>=beta)break;}return best;
  }
  let h=hash^(s?sideZ:0)^(pend?pendZ:0),l=lock^(s?sideZ2:0)^(pend?pendZ2:0),slot=(h^(h>>>16))&mask,tt=-1,orig=alpha,repeatStart=repeatCounter;
  if(tf[slot]&&tk[slot]===h&&tl[slot]===l){tt=tm[slot]-1;if(td[slot]>=d){let v=normRead(tv[slot],ply),f=tf[slot];if(f===1||f===2&&v>=beta||f===3&&v<=alpha)return v;}}
  let n=generate(s,ply),best=-INF,bm=-1;if(!n)return -MATE+ply;orderMoves(s,ply,n,tt);
  for(let k=0;k<n;k++){let m=pickMove(ply,k,n),i=from(m),j=to(m),t=i<N?Math.abs(a[i]):i-dropBase,c=a[j],u=apply(s,i,j,promoted(m)),p=goal&&t===3&&!!(B[j]&target[s]);let v;
   if(k===0)v=-neg(1-s,d-1,p,-beta,-alpha,ply+1);else{v=-neg(1-s,d-1,p,-alpha-1,-alpha,ply+1);if(v>alpha&&v<beta)v=-neg(1-s,d-1,p,-beta,-alpha,ply+1);}undo(s,i,j,u);if(v>best){best=v;bm=m;}if(v>alpha)alpha=v;if(alpha>=beta){if(!c){kill[ply]=m+1;hist[s*moveRange+m]=Math.min(9000,hist[s*moveRange+m]+d*d*4);}break;}
  }
  if(repeatCounter===repeatStart){tk[slot]=h;tl[slot]=l;td[slot]=d;tv[slot]=normStore(best,ply);tf[slot]=best<=orig?3:best>=beta?2:1;tm[slot]=bm+1;}return best;
 }
 function moveValue(s,m,d,pend,ply=0,qleft=3){let i=from(m),j=to(m),t=i<N?Math.abs(a[i]):i-dropBase;if(Math.abs(a[j])===3)return MATE-ply-1;if(pend)return -MATE+ply+1;pathHash[ply]=hash^(s?sideZ:0)^(pend?pendZ:0);pathLock[ply]=lock^(s?sideZ2:0)^(pend?pendZ2:0);let u=apply(s,i,j,promoted(m)),p=goal&&t===3&&!!(B[j]&target[s]);let v=-neg(1-s,d-1,p,-INF,INF,ply+1,qleft);undo(s,i,j,u);return v;}
 function all(s){let n=generate(s,0);return Array.from(list[0].subarray(0,n));}
 const util=v=>v>29000?1-.0015*(MATE-v):v<-29000?-1+.0015*(MATE+v):.86*Math.tanh(v/(reuse?680:500));
 init(worlds[0]);const roots=all(1);if(!roots.length)return {move:null};
 function sampleWorlds(limit){
  if(worlds.length<=limit)return worlds.map((w,i)=>({w,wt:weights[i]}));
  let out=new Map(),acc=weights[0],k=0;
  for(let j=0;j<limit;j++){let x=(j+.5)/limit;while(acc<x&&k<weights.length-1)acc+=weights[++k];out.set(k,(out.get(k)||0)+1/limit);}
  return [...out].map(([i,wt])=>({w:worlds[i],wt}));
 }
 // Stratify by the possible king square. A plausible but low-weight location
 // must not disappear just because hypotheses happen to be stored together.
 function kingSample(limit){
  if(worlds.length<=limit)return worlds.map((w,i)=>({w,wt:weights[i]}));
  const groups=new Map();
  for(let i=0;i<worlds.length;i++){
   const key=worlds[i].a.indexOf(-3);let group=groups.get(key);
   if(!group){group={ids:[],mass:0,n:1};groups.set(key,group);}
   group.ids.push(i);group.mass+=weights[i];
  }
  const gs=[...groups.values()];limit=Math.max(limit,gs.length);
  let spare=limit-gs.length;
  for(let g of gs){const n=Math.floor(spare*g.mass);g.n+=n;}
  let assigned=gs.reduce((n,g)=>n+g.n,0);
  while(assigned<limit){let best=gs[0];for(let g of gs)if(g.mass/g.n>best.mass/best.n)best=g;best.n++;assigned++;}
  const chosen=new Map();
  for(let g of gs){
   let at=0,acc=weights[g.ids[0]],mass=g.mass||1;
   for(let j=0;j<g.n;j++){
    const quantile=(j+.5)*mass/g.n;
    while(acc<quantile&&at<g.ids.length-1)acc+=weights[g.ids[++at]];
    const i=g.ids[at];chosen.set(i,(chosen.get(i)||0)+g.mass/g.n);
   }
  }
  return [...chosen].map(([i,wt])=>({w:worlds[i],wt}));
 }
 let rank=roots.map(m=>({m,extra:0,gap:0,v:0,mean:0,immediate:0,instantWin:0,anyLoss:false,allWin:true,rep:publicVisits&&publicVisits[m%FLAG]||0}));
 let completed=0,checked=0,safetyMass=0;
 const ownKing=worlds[0].a.indexOf(3);
 const safety=worlds.length<=12000?worlds.map((w,i)=>({w,wt:weights[i]})):kingSample(12000);
 for(let k=safety.length-1;k>0;k--){const j=(rng()>>>0)%(k+1);[safety[k],safety[j]]=[safety[j],safety[k]];}
 // Legacy pieces are short-range, so subtract the captured attacker. For
 // lance positions apply/undo each move to account for newly opened rays.
 const quickStop=start+Math.min(600,Math.max(20,budget*.18));
 for(let q of safety){
  const attacks=new Uint8Array(N),src=q.w.a;if(RANGE)init(q.w);
  if(!RANGE)for(let i=0;i<N;i++)if(src[i]<0){let mask=adj[0][-src[i]][i];while(mask){const j=ix(mask);mask&=mask-1;attacks[j]++;}}
  for(let r of rank){
   const i=from(r.m),j=to(r.m),c=src[j],king=i<N&&src[i]===3,k=king?j:ownKing;
   if(c===-3){r.instantWin+=q.wt;continue;}
   if(pending){r.allWin=false;r.anyLoss=true;r.immediate+=q.wt;continue;}
   let danger;if(RANGE){const u=apply(1,i,j,promoted(r.m));danger=!!attacked(0,k);undo(1,i,j,u);}else danger=attacks[k]-(c<0&&adj[0][-c][j]&B[k]?1:0)>0;
   if(danger){r.anyLoss=true;r.allWin=false;r.immediate+=q.wt;}
   else if(goal&&king&&(B[j]&target[1]))r.instantWin+=q.wt;
   else r.allWin=false;
  }
  checked++;safetyMass+=q.wt;
  if(checked>=Math.min(8,safety.length)&&now()>quickStop)break;
 }
 const safetyExact=checked===worlds.length&&worlds.length<=12000;
 for(let r of rank){r.immediate/=safetyMass||1;r.instantWin/=safetyMass||1;}
 function output(best,reason){
  const answer={move:decode(best.m),depth:completed,nodes,worlds:worlds.length,safetyWorlds:checked,safetyExact,
   elapsed:Math.round(now()-start),risk:best.immediate,informationSearch:informationComplete};
  if(reason)answer.reason=reason;
  if(input.diagnostics)answer.diagnostics={sampleWorlds:sample.length,informationWorlds:informationWorldCount,
   roots:rank.map(r=>({move:decode(r.m),score:r.v,mean:r.mean,risk:r.immediate,instantWin:r.instantWin,
    anyLoss:r.anyLoss,fusionGap:r.gap,commonValue:r.commonValue,scoutGain:r.scoutGain||0,depth:r.depth||0,bound:!!r.bound,repeat:r.rep}))};
  return answer;
 }
 let informationComplete=false,informationWorldCount=0;
 const sample=kingSample(level===3?40:level===2?24:12);
 const proven=rank.find(r=>safetyExact&&r.allWin);
 if(proven)return output(proven,'forced win');
 if(pending){rank.sort((a,b)=>b.instantWin-a.instantWin);return output(rank[0]);}

 // Public-information terms break close positional ties. A material gain or a
 // king-saving move cannot be outweighed merely by hiding a piece's identity.
 let ownView=publicAI;
 if(publicAI.length>512){
  const sum=publicAI.reduce((a,h)=>a+h.w,0)||1;let k=0,acc=publicAI[0].w/sum,out=new Map();
  for(let j=0;j<512;j++){const x=(j+.5)/512;while(acc<x&&k<publicAI.length-1)acc+=publicAI[++k].w/sum;out.set(k,(out.get(k)||0)+1/512);}
  ownView=[...out].map(([i,w])=>({a:publicAI[i].a,w}));
 }
 function entropyKing(hs){
  const counts=new Float64Array(N);let mass=0,value=0;
  for(let h of hs){const k=h.a.indexOf(3);if(k>=0){counts[k]+=h.w;mass+=h.w;}}
  if(mass)for(let n of counts)if(n)value-=n/mass*Math.log2(n/mass);
  return value;
 }
 const entropy=entropyKing(ownView),infoSample=kingSample(96);
 // Revealed neighbour identities are observations, not hidden truth. Work out
 // their expected joint information (and king-location information), conditional
 // on the captured type already being learned. The same destination gives the
 // same reconnaissance for every legal mover or drop, so cache per square.
 const scoutEnabled=input.scout===true,scoutCache=new Map();
 function scoutSignature(board,j){
  if(!scoutEnabled)return '';
  let out='',q=adj[1][3][j];
  while(q){const k=ix(q);q&=q-1;if(board[k]<0)out+=k+':'+(-board[k])+',';}
  return out;
 }
 function uncertainty(masses){let total=0;for(const w of masses.values())total+=w;let h=0;
  if(total>0)for(const w of masses.values())if(w>0)h-=w*Math.log2(w/total);return h;
 }
 function scoutValue(j){
  if(!scoutEnabled)return 0;
  if(scoutCache.has(j))return scoutCache.get(j);
  const captures=new Map(),observations=new Map(),captureKings=new Map(),observationKings=new Map();
  const add=(m,k,w)=>m.set(k,(m.get(k)||0)+w);
  const nested=(m,k,king,w)=>{if(!m.has(k))m.set(k,new Map());add(m.get(k),king,w);};
  for(const q of infoSample){
   const board=q.w.a,c=Math.min(0,board[j]),key=c+'|'+scoutSignature(board,j),king=board.indexOf(-3);
   add(captures,c,q.wt);add(observations,key,q.wt);
   nested(captureKings,c,king,q.wt);nested(observationKings,key,king,q.wt);
  }
  let gain=Math.max(0,uncertainty(observations)-uncertainty(captures)),kingGain=0;
  for(const m of captureKings.values())kingGain+=uncertainty(m);
  for(const m of observationKings.values())kingGain-=uncertainty(m);
  // A modest heuristic, bounded so learning a type cannot by itself justify
  // throwing away a healthy king or a major piece. Known identities give zero.
  const value=Math.min(.12,(level===3?.035:.025)*Math.max(0,kingGain)+(level===3?.012:.009)*gain);
  scoutCache.set(j,value);return value;
 }
 for(let r of rank){
  const i=from(r.m),j=to(r.m);let conceal=0,info=0;
  if(i<N&&ownView.length){
   const after=ownView.filter(h=>h.a[i]&&(adj[1][h.a[i]][i]&B[j])&&(!goal||row[j]!==lastRow||(h.a[i]===3)===(worlds[0].a[i]===3)));
   if(after.length)conceal=entropyKing(after)-entropy;
  }
  if(worlds[0].a[j]<0){
   const probabilities=Array(STRIDE).fill(0);for(let q of infoSample)probabilities[-q.w.a[j]]+=q.wt;
   for(let p of probabilities)if(p)info-=p*Math.log2(p);
  }
  r.scoutGain=scoutValue(j);
  r.extra=(level===3?.012:.005)*conceal+(level===3?.008:.003)*info+r.scoutGain;
 }
 function rootScore(mean,r,loss=0){
  // Repetition is a useful resource while defending. Penalize it only when the
  // estimated continuation is favorable; never turn a saving draw into a loss.
  const repetition=r.rep?Math.max(0,mean-.03)*Math.min(.25,.045*r.rep):0;
  return mean+r.extra-r.gap-(level===3?.32:.18)*r.immediate-.035*loss-repetition;
 }
 // Always produce a legal, reasonably evaluated fallback before deeper work.
 const fallback=kingSample(level===1?8:12);
 for(let r of rank){
  let mean=0;
  for(let q of fallback){
   init(q.w);const i=from(r.m),j=to(r.m),t=i<N?Math.abs(a[i]):i-dropBase;
   if(a[j]===-3){mean+=q.wt;continue;}
   apply(1,i,j,promoted(r.m));
   if(attacked(0,ix(bb[STRIDE+3])))mean-=q.wt;
   else if(goal&&t===3&&(B[j]&target[1])||!canMove(0))mean+=q.wt;
   else mean+=q.wt*util(evalPos(1));
  }
  r.mean=mean;r.v=rootScore(mean,r);r.depth=0;
 }
 rank.sort((a,b)=>b.v-a.v);

 // Information-set continuation: after the same observed opposing move and
 // capture, all compatible worlds must use ONE common AI response. The gap
 // from choosing a different response in each world measures clairvoyance.
 // This bounded round runs for every root, before spending time on deeper
 // deterministic searches, instead of a late correction to just three roots.
 function informationRound(){
  const selected=kingSample(Math.max(8,Math.min(20,Math.floor(360/roots.length))));
  const results=[];
  for(let root of rank){
   if(now()>stop)throw TIME;
   const groups=new Map();let terminal=0;
   for(let q of selected){
    init(q.w);const i=from(root.m),j=to(root.m),c=a[j],type=i<N?Math.abs(a[i]):i-dropBase;
    if(c===-3){terminal+=q.wt;continue;}
    apply(1,i,j,promoted(root.m));const arrival=goal&&type===3&&!!(B[j]&target[1]);
    const seen=scoutSignature(a,j);
    const position=snapshot(),replies=all(0);
    if(!replies.length){terminal+=q.wt;continue;}
    const ranked=[];
    for(let move of replies){
     if(now()>stop)throw TIME;
     init(position);ranked.push({move,value:util(moveValue(0,move,1,arrival,0,0))});
    }
    ranked.sort((a,b)=>b.value-a.value);
    const plausible=ranked.slice(0,3),probs=plausible.map(z=>Math.exp(7*(z.value-plausible[0].value))),normal=probs.reduce((a,b)=>a+b,0);
    for(let k=0;k<plausible.length;k++){
     init(position);const move=plausible[k].move,srcFrom=from(move),srcTo=to(move),w=q.wt*probs[k]/normal;
     if(a[srcTo]===3){terminal-=w;continue;}
     if(arrival){terminal+=w;continue;}
     const king=srcFrom<N&&a[srcFrom]===-3;apply(0,srcFrom,srcTo,promoted(move));
     const pend=goal&&king&&!!(B[srcTo]&target[0]);
     // Drop type and promotion stay secret; only destination/movement,
     // captured type and a king's actual arrival are observable.
     const checkSignal=input.checkNotice?(':'+Number(!!attacked(0,ix(bb[STRIDE+3])))):'';
     const key=c+':'+(srcFrom>=N?'d'+srcTo:move%FLAG)+':'+Number(pend)+'|'+seen+checkSignal;
     let group=groups.get(key);if(!group){group=[];groups.set(key,group);}
     group.push({src:snapshot(),w,pend});
    }
   }
   let clair=terminal,common=terminal;
   for(let group of groups.values()){
    init(group[0].src);const actions=all(1);
    if(!actions.length){const mass=group.reduce((n,x)=>n+x.w,0);clair-=mass;common-=mass;continue;}
    const totals=new Float64Array(actions.length);
    for(let q of group){
     let best=-Infinity;
     for(let k=0;k<actions.length;k++){
      if(now()>stop)throw TIME;
      init(q.src);const value=util(moveValue(1,actions[k],1,q.pend,0,0));
      totals[k]+=q.w*value;best=Math.max(best,value);
     }
     clair+=q.w*best;
    }
    common+=Math.max(...totals);
   }
   results.push({m:root.m,gap:Math.max(0,clair-common),commonValue:common});
  }
  for(let r of rank){const result=results.find(x=>x.m===r.m);r.gap=result.gap;r.commonValue=result.commonValue;r.v=rootScore(r.mean,r,r.loss||0);}
  informationComplete=true;informationWorldCount=selected.length;
  rank.sort((a,b)=>b.v-a.v);
 }
 function aggregate(r,d,bestScore){
  let mean=0,loss=0,win=0,mass=0;
  for(let q of sample){
   init(q.w);const value=moveValue(1,r.m,d,false);mean+=q.wt*util(value);mass+=q.wt;
   if(value<-29000)loss+=q.wt;if(value>29000)win+=q.wt;
   // A genuine probability bound, not a beam: even wins in every remaining
   // world cannot catch the incumbent. This move returns at the next depth.
   const upper=rootScore(mean+Math.max(0,1-mass),r,loss);
   if(mass<1-1e-12&&upper<bestScore-1e-9)return {...r,v:upper,mean:mean+Math.max(0,1-mass),loss,win,depth:d,bound:true};
  }
  return {...r,v:rootScore(mean,r,loss),mean,loss,win,depth:d,bound:false};
 }
 let informationTried=false;
 const maxDepth=Number.isInteger(input.maxDepth)?Math.max(1,Math.min(16,input.maxDepth)):(level===3?12:level===2?8:4);
 stop=deadline;
 for(let d=1;d<=maxDepth;d++){
  const next=[];let bestScore=-Infinity,bestSafe=-Infinity;
  try{
   for(let r of rank){if(now()>stop)throw TIME;const evaluated=aggregate(r,d,r.anyLoss?bestScore:bestSafe);next.push(evaluated);if(!evaluated.bound){bestScore=Math.max(bestScore,evaluated.v);if(!r.anyLoss)bestSafe=Math.max(bestSafe,evaluated.v);}}
  }catch(e){if(e!==TIME)throw e;break;}
  next.sort((a,b)=>b.v-a.v);rank=next;completed=d;
  if(level===3&&worlds.length>1&&!informationTried&&d>=2&&now()<start+budget*.55){
   informationTried=true;const infoStop=Math.min(deadline-15,Math.max(now()+10,start+budget*.52));
   stop=infoStop;
   try{informationRound();}catch(e){if(e!==TIME)throw e;}
   stop=deadline;
  }
  if(worlds.length===1&&rank[0].win>1-1e-10&&d>=4)break;
 }
 // An avoidable immediate loss is not a fair price for a small positional
 // gain. Preserve genuine high-probability capture gambles, and do not forbid
 // risks when every safe line is already evaluated as losing.
 // Bound-only values are ordering hints, never actionable scores. A completed
 // information round can change score order, so select among exact roots.
 let best=rank.find(r=>!r.bound)||rank[0];
 if(level===3&&best.anyLoss&&best.instantWin<Math.max(.60,3*best.immediate)){
  const safe=rank.find(r=>!r.anyLoss&&!r.bound);
  if(safe&&safe.mean>-.82)best=safe;
 }
 return output(best);
}

if (typeof module !== 'undefined' && module.exports) module.exports = {expertEngine};
