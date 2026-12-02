import*as f from'node:fs';
const{trunc:tr,min,max,sign,floor,round}=Math,D=Date,EP=D.UTC(1899,11,30);
const ER=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'],E=i=>({E:ER[i]}),K=i=>{throw E(i)};
const q=v=>v===null?'z':(typeof v)[0],X=v=>{if(q(v)=='o')throw v;return v};
const id=(c,r)=>String.fromCharCode(65+c)+r,up=s=>s.toUpperCase(),lo=s=>s.toLowerCase();
const pRef=s=>{const m=/^\$?([A-Za-z])\$?(\d+)$/.exec(s);return m&&+m[2]>=1&&+m[2]<=999?[up(m[1]).charCodeAt(0)-65,+m[2]]:null};
function parseF(src){
const tk=[],d=[];
for(const m of src.matchAll(/\s+|("(?:""|[^"])*")|(\d+(?:\.\d+)?)|(<=|>=|<>|[=<>+\-*/^%&(),:])|([A-Za-z0-9_.$]+)/g))
m[1]!==undefined?tk.push({s:m[1].slice(1,-1).replace(/""/g,'"')}):m[2]?tk.push(+m[2]):tk.push(m[3]||m[4]);
let p=0;const pk=()=>tk[p],nx=()=>tk[p++],addD=r=>{for(let y=r[1];y<=r[3];y++)for(let x=r[0];x<=r[2];x++)d.push(id(x,y))};
const pPrim=()=>{
const t=nx();if(t=='('){const e=pCmp();pk()==')'&&nx();return e}
if(typeof t=='number')return['v',t];if(t.s!==undefined)return['v',t.s];
const u=up(t);
if(pk()=='('){nx();const a=[];for(;pk()!=')';pk()==','&&nx())a.push(pCmp());nx();return['c',u,a]}
if(u=='TRUE')return['v',true];if(u=='FALSE')return['v',false];
const a=pRef(t);if(!a)return['v',E(3)];
if(pk()==':'){nx();const b=pRef(nx());if(!b)return['v',E(3)];const r=[min(a[0],b[0]),min(a[1],b[1]),max(a[0],b[0]),max(a[1],b[1]),1];addD(r);return['r',r]}
const r=[a[0],a[1],a[0],a[1],0];addD(r);return['r',r];
};
const pPct=()=>{let e=pPrim();while(pk()=='%'){nx();e=['u','%',e]}return e};
const pSgn=()=>pk()=='+'||pk()=='-'?['u','u'+nx(),pSgn()]:pPct();
const b=(o,s)=>()=>{let e=s();while(o.includes(pk()))e=['b',nx(),e,s()];return e};
const pCmp=b('= <> < > <= >='.split(' '),b(['&'],b(['+','-'],b(['*','/'],b(['^'],pSgn)))));
return{ast:pCmp(),deps:d};
}
const N=v=>{
X(v);const t=q(v);if(t=='n')return v;if(t=='b')return+v;if(t=='z')return 0;
const s=v.trim();if(!/^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?%?$/.test(s))K(1);
const p=s.endsWith('%'),x=+(p?s.slice(0,-1):s)/(p?100:1);return isFinite(x)?(x||0):K(5);
};
const S=v=>(X(v),q(v)=='s'?v:v===null?'':q(v)=='b'?up(''+v):v===0?'0':String(Number(v.toPrecision(15))));
const B=v=>(X(v),q(v)=='b'?v:v===null?false:q(v)=='n'?v!==0:up(v)=='TRUE'?true:up(v)=='FALSE'?false:K(1));
const rk=t=>t=='n'?0:t=='s'?1:2,df=t=>t=='n'?0:t=='s'?'':false;
const cmp=(a,b)=>{
if(a===b)return 0;if(a===null)a=df(q(b));else if(b===null)b=df(q(a));
const ta=rk(q(a)),tb=rk(q(b));if(ta!=tb)return ta-tb;
if(!ta)return a-b;if(ta==2)return+a-+b;a=lo(a);b=lo(b);return a<b?-1:+(a>b);
};
function evalBook(txt){
const W=new Map(),F=[],P=new Map();
for(const l of txt.split('\n')){if(!l)continue;const t=l.indexOf('\t'),r=l.slice(0,t),b=l.slice(t+1);W.set(r,b);b[0]=='='&&(F.push(r),P.set(r,parseF(b.slice(1))))}
let i0=0;const ix=new Map(),lw=new Map(),on=new Set(),st=[],C=new Set();
const scc=v=>{
ix.set(v,i0);lw.set(v,i0++);st.push(v);on.add(v);
for(const w of P.get(v).deps){if(!P.has(w))continue;w==v&&C.add(v);if(!ix.has(w)){scc(w);lw.set(v,min(lw.get(v),lw.get(w)))}else if(on.has(w))lw.set(v,min(lw.get(v),ix.get(w)))}
if(lw.get(v)==ix.get(v)){const c=[];for(;;){const w=st.pop();on.delete(w);c.push(w);if(w==v)break}if(c.length>1)for(const w of c)C.add(w)}
};
for(const r of F)ix.has(r)||scc(r);
const M=new Map();
const G=r=>{
if(M.has(r))return M.get(r);if(C.has(r)){const v=E(6);M.set(r,v);return v}
const b=W.get(r);if(b===undefined)return null;
const v=b[0]=='='?V(P.get(r).ast):b[0]=="'"?b.slice(1):b=='TRUE'?true:b=='FALSE'?false:/^-?\d+(?:\.\d+)?$/.test(b)?(+b||0):b;
M.set(r,v);return v;
};
const R=r=>{const o=[];for(let y=r[1];y<=r[3];y++)for(let x=r[0];x<=r[2];x++)o.push(G(id(x,y)));return o};
const L=(t,cs,tp)=>{
const tk=q(t);if(!tp)return cs.findIndex(c=>q(c)==tk&&cmp(c,t)==0);
let b=-1;for(let i=0;i<cs.length;i++){const c=cs[i];if(q(c)!=tk)continue;if(tp>0?cmp(c,t)<=0:cmp(c,t)>=0)b=i;else break}return b;
};
const V=a=>{try{return V0(a)}catch(e){if(q(e)=='o')return e;throw e}};
const V0=a=>{
const k=a[0];
if(k=='v')return X(a[1]);
if(k=='r')return a[1][4]?K(1):X(G(id(a[1][0],a[1][1])));
if(k=='u'){const v=V0(a[2]);return a[1]=='u+'?v:(a[1]=='%'?N(v)/100:-N(v))||0}
if(k=='b'){
const o=a[1],lv=V0(a[2]),rv=V0(a[3]);
if(o=='&')return S(lv)+S(rv);
if('=<>'.includes(o[0])){const c=cmp(lv,rv);return o=='='?!c:o=='<>'?!!c:o=='<'?c<0:o=='>'?c>0:o=='<='?c<=0:c>=0}
const x=N(lv),y=N(rv);
if((o=='/'&&!y)||(o=='^'&&!x&&y<0))K(0);if(o=='^'&&!x&&!y)K(5);
const r=o=='+'?x+y:o=='-'?x-y:o=='*'?x*y:o=='/'?x/y:x**y;return isFinite(r)?(r||0):K(5);
}
const fn=a[1],ag=a[2],n=ag.length,g=i=>V0(ag[i]),gi=i=>tr(N(g(i)));
if(fn=='IF')return n<2||n>3?K(1):B(g(0))?g(1):n==3?g(2):false;
if(/^(SUM|AVERAGE|MIN|MAX)$/.test(fn)){
if(n<1)K(1);let s=0,c=0,mn=1/0,mx=-1/0,add=x=>{s+=x;isFinite(s)||K(5);x<mn&&(mn=x);x>mx&&(mx=x);c++};
for(const x of ag)if(x[0]=='r')for(const z of R(x[1])){X(z);q(z)=='n'&&add(z)}else add(N(V0(x)));
return fn=='SUM'?s||0:fn=='AVERAGE'?c?s/c:K(0):c?fn=='MIN'?mn:mx:0;
}
if(fn=='COUNT'){if(n<1)K(1);let c=0;for(const x of ag)if(x[0]=='r')for(const z of R(x[1]))q(z)=='n'&&c++;else{const v=V(x),t=q(v);if(t=='n'||t=='b'||(t=='s'&&(()=>{try{return N(v),1}catch{return 0}})()))c++}return c}
if(fn=='VLOOKUP'){if(n<3||n>4)K(1);const v=g(0);v===null&&K(4);ag[1][0]!='r'&&K(1);const ci=gi(2),ap=n==4?B(g(3)):true,[c1,r1,c2,r2]=ag[1][1];ci<1&&K(1);ci>c2-c1+1&&K(2);const i=L(v,R([c1,r1,c1,r2]),ap?1:0);return i<0?K(4):G(id(c1+ci-1,r1+i))}
if(fn=='INDEX'){if(n<2||n>3||ag[0][0]!='r')K(1);const[c1,r1,c2,r2]=ag[0][1],h=r2-r1+1,w=c2-c1+1;let r=gi(1),c=n==3?gi(2):1;n==2&&h==1&&w>1&&(c=r,r=1);(r<1||c<1)&&K(1);(r>h||c>w)&&K(2);return G(id(c1+c-1,r1+r-1))}
if(fn=='MATCH'){if(n<2||n>3)K(1);const v=g(0);v===null&&K(4);ag[1][0]!='r'&&K(1);const tp=n==3?sign(gi(2)):1,[c1,r1,c2,r2]=ag[1][1];r2-r1+1>1&&c2-c1+1>1&&K(4);const i=L(v,R(ag[1][1]),tp);return i<0?K(4):i+1}
if(fn=='CONCAT'){if(n<1)K(1);let s='';for(const x of ag)for(const c of x[0]=='r'?R(x[1]):[V0(x)])s+=S(c);return s}
if(fn=='LEFT'||fn=='RIGHT'){if(n<1||n>2)K(1);const s=S(g(0)),c=n==2?gi(1):1;c<0&&K(1);return fn=='LEFT'?s.slice(0,c):c?s.slice(-c):''}
if(fn=='LEN')return n==1?S(g(0)).length:K(1);
if(fn=='DATE'){if(n!=3)K(1);const y=gi(0),m=gi(1),d=gi(2);(y<1900||y>9999)&&K(5);const s=round((D.UTC(y,m-1,d)-EP)/864e5);return s<61||s>2958465?K(5):s}
if(/^(YEAR|MONTH|DAY)$/.test(fn)){if(n!=1)K(1);const s=floor(N(g(0)));(s<61||s>2958465)&&K(5);const dt=new D(EP+s*864e5);return fn[0]=='Y'?dt.getUTCFullYear():fn[0]=='M'?dt.getUTCMonth()+1:dt.getUTCDate()}
K(3);
};
return F.map(r=>{const v=G(r),t=q(v);return`${r}\t${t=='z'?'0':t=='o'?v.E:t=='n'?v||0:t=='b'?up(''+v):JSON.stringify(v)}\n`}).join('');
}
const e=process.env,I0=e.MAKEFUN_INPUT_DIR??'/input',O0=e.MAKEFUN_OUTPUT_DIR??'/output';
f.readdirSync(I0).sort().map(d=>{f.mkdirSync(`${O0}/${d}`,{recursive:true});f.writeFileSync(`${O0}/${d}/values.txt`,evalBook(f.readFileSync(`${I0}/${d}/workbook.txt`,'utf8')))});
