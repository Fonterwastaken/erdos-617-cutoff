// V67 exact integer max-closure for fixed T and I.
// weights[j] = boundary survivors at j - b_j - touched private vertices at j.
// edges: [i,j,z_ij], where z_ij is the count of surviving internal doubles.
// A positive optimum contradicts V67; a nonempty optimum >=0 at rank <=16
// contradicts the strict form, conditional on V56 balanced-rank rigidity.
// Inputs must come from actual adjacency. Synthetic test success is not a cutoff.

function cutScore(weights, edges, labels) {
  const S=new Set(labels); let z=0;
  for (const i of S) z+=weights[i];
  for (const [i,j,w] of edges) if(S.has(i)&&S.has(j)) z+=w;
  return z;
}

function maximizeCut(weights, edges, required=[], banned=[]) {
  const n=weights.length, s=n+edges.length, t=s+1, N=t+1;
  if(!weights.every(Number.isSafeInteger)||!edges.every(([i,j,w])=>Number.isSafeInteger(i)&&Number.isSafeInteger(j)&&i>=0&&i<n&&j>=0&&j<n&&i!==j&&Number.isSafeInteger(w)&&w>=0)) throw new Error("invalid integer inputs");
  if(required.some(i=>banned.includes(i))) return null;
  const total=weights.reduce((a,b)=>a+Math.abs(b),0)+edges.reduce((a,e)=>a+e[2],0);
  const inf=total+1;
  if(!Number.isSafeInteger(inf)) throw new Error("capacity too large");
  const g=Array.from({length:N},()=>[]);
  function add(u,v,c){const a={to:v,rev:g[v].length,c};const b={to:u,rev:g[u].length,c:0};g[u].push(a);g[v].push(b);}
  let positive=0;
  weights.forEach((w,i)=>{if(w>0){add(s,i,w);positive+=w;}else if(w<0)add(i,t,-w);});
  edges.forEach(([i,j,w],k)=>{if(w){add(s,n+k,w);add(n+k,i,inf);add(n+k,j,inf);positive+=w;}});
  for(const i of required){if(!Number.isInteger(i)||i<0||i>=n) throw new Error("invalid required label");add(s,i,inf);}
  for(const i of banned){if(!Number.isInteger(i)||i<0||i>=n) throw new Error("invalid banned label");add(i,t,inf);}
  let flow=0;
  while(true){
    const pv=Array(N).fill(-1), pe=Array(N).fill(-1), q=[s];pv[s]=s;
    for(let h=0;h<q.length&&pv[t]===-1;h++){const u=q[h];for(let k=0;k<g[u].length;k++){const a=g[u][k];if(a.c>0&&pv[a.to]===-1){pv[a.to]=u;pe[a.to]=k;q.push(a.to);if(a.to===t)break;}}}
    if(pv[t]===-1){
      const labels=Array.from({length:n},(_,i)=>i).filter(i=>pv[i]!==-1);
      const score=cutScore(weights,edges,labels);
      if(score!==positive-flow||required.some(i=>!labels.includes(i))||banned.some(i=>labels.includes(i)))throw new Error("closure identity failed");
      return {labels,score};
    }
    let f=Infinity;
    for(let v=t;v!==s;v=pv[v])f=Math.min(f,g[pv[v]][pe[v]].c);
    for(let v=t;v!==s;v=pv[v]){const a=g[pv[v]][pe[v]];a.c-=f;g[v][a.rev].c+=f;}
    flow+=f;
  }
}

function maximizeSmallNonemptyCut(weights,edges,k) {
  if(!Number.isInteger(k)||k<1)return null;
  let best=null;const n=weights.length;
  for(let root=0;root<n;root++){
    const seen=new Set(), stack=[Array.from({length:root},(_,i)=>i)];
    while(stack.length){
      const banned=stack.pop().sort((a,b)=>a-b),key=banned.join(",");
      if(seen.has(key))continue;seen.add(key);
      const ans=maximizeCut(weights,edges,[root],banned);
      if(!ans||(best&&ans.score<=best.score))continue;
      if(ans.labels.length<=k){best=ans;continue;}
      // Any admissible set must omit at least one of these selected labels.
      for(const i of ans.labels)if(i!==root)stack.push([...banned,i]);
    }
  }
  return best;
}

function selfTest(){
  let seed=617;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  let checked=0;
  for(let trial=0;trial<250;trial++){
    const n=1+rand(9), weights=Array.from({length:n},()=>rand(19)-12),edges=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rand(3)===0)edges.push([i,j,1+rand(7)]);
    const k=1+rand(n); let exact=-Infinity,small=-Infinity;
    for(let mask=0;mask<(1<<n);mask++){
      const S=Array.from({length:n},(_,i)=>i).filter(i=>(mask>>i)&1);
      const a=cutScore(weights,edges,S);exact=Math.max(exact,a);
      if(S.length&&S.length<=k)small=Math.max(small,a);
    }
    if(maximizeCut(weights,edges).score!==exact||maximizeSmallNonemptyCut(weights,edges,k).score!==small)throw new Error("enumeration mismatch "+trial);
    checked+=2;
  }
  return {checked, trials:250};
}

export {cutScore,maximizeCut,maximizeSmallNonemptyCut,selfTest};
if(typeof process!=="undefined"&&process.argv.includes("--self-test"))console.log(selfTest());
