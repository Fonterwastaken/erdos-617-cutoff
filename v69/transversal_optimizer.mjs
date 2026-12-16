// V69 exact separation for weighted private transversal cut certificates.
// Groups partition candidate IDs; weights and symmetric penalties are nonnegative
// safe integers from actual adjacency. A synthetic optimum is not a cutoff.
function optimize(groups,weights,penalty) {
  let best={score:0,chosen:[]}, visits=0;
  function search(i,score,chosen){
    visits++;
    let ub=score;
    for(let k=i;k<groups.length;k++){
      let m=0;
      for(const x of groups[k]){
        let inc=weights[x];for(const y of chosen)inc-=penalty[x][y];
        m=Math.max(m,inc);
      }
      ub+=m;
    }
    if(ub<=best.score)return;
    if(i===groups.length){best={score,chosen:[...chosen]};return;}
    const opts=groups[i].map(x=>[x,weights[x]-chosen.reduce((z,y)=>z+penalty[x][y],0)]).filter(x=>x[1]>0).sort((a,b)=>b[1]-a[1]);
    for(const [x,inc] of opts)search(i+1,score+inc,[...chosen,x]);
    search(i+1,score,chosen);
  }
  search(0,0,[]);
  return {...best,visits};
}
function brute(groups,weights,penalty){
  let best=0;
  function go(i,S,score){
    if(i===groups.length){best=Math.max(best,score);return;}
    go(i+1,S,score);
    for(const x of groups[i])go(i+1,[...S,x],score+weights[x]-S.reduce((a,y)=>a+penalty[x][y],0));
  }
  go(0,[],0);return best;
}
function diagnostic(){
  const b=[180,95,90,...Array(16).fill(37),40],h=b.length;
  const w=Array.from({length:h},()=>Array(h).fill(0));
  for(let i=0;i<h;i++){const js=Array.from({length:h},(_,j)=>j).filter(j=>i!==j);const n=b[i]+(i===0?1:0);for(let k=0;k<js.length;k++){let j=js[k],q=Math.floor(n/(h-1))+(k<n%(h-1)?1:0);w[i][j]+=q;w[j][i]+=q;}}
  let D=0,minSlack=Infinity;for(let i=0;i<h;i++)for(let j=i+1;j<h;j++){D+=w[i][j];minSlack=Math.min(minSlack,b[i]+b[j]-w[i][j]);}
  if(D!==998||minSlack<=31)throw Error("diagnostic mismatch");
  return {h,B:b.reduce((a,z)=>a+z,0),D,minSlack};
}
function selfTest(){
  let seed=61769;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  for(let t=0;t<250;t++){
    const g=1+rand(7),groups=[],weights=[];
    for(let i=0;i<g;i++){let c=1+rand(3);groups.push(Array.from({length:c},()=>{let x=weights.length;weights.push(1+rand(15));return x;}));}
    const n=weights.length,p=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)p[i][j]=p[j][i]=rand(10);
    if(optimize(groups,weights,p).score!==brute(groups,weights,p))throw Error("mismatch "+t);
  }
  return {compared:250,diagnostic:diagnostic()};
}
export {optimize,diagnostic,selfTest};
if(typeof process!=="undefined"&&process.argv.includes("--self-test"))console.log(selfTest());
