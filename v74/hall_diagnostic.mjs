function diagnostic(R=997){
  if(R<5)throw Error("R>=5 required");
  const own=R;
  const cross=(a,b)=>a===1&&b===1?own:(a===1&&b===0)||(a===3&&b===1)?0:(b-a+R)%R;
  const star=a=>a===0?own:a;
  const e=Array(R).fill(0),absA=Array(R).fill(0),absB=Array(R).fill(0);
  let ownCross=0;
  for(let a=0;a<R;a++){
    const seen=new Uint8Array(R);
    for(let b=0;b<R;b++){let k=cross(a,b);if(k===own)ownCross++;else{e[k]++;seen[k]=1;}}
    for(let k=0;k<R;k++)if(!seen[k])absB[k]++;
  }
  for(let b=0;b<R;b++){
    const seen=new Uint8Array(R);
    for(let a=0;a<R;a++){let k=cross(a,b);if(k!==own)seen[k]=1;}
    for(let k=0;k<R;k++)if(!seen[k])absA[k]++;
  }
  const seenX=new Set(Array.from({length:R},(_,a)=>star(a)));
  for(let k=0;k<R;k++)if(!seenX.has(k)){absA[k]++;absB[k]++;}
  // Explicit Hall witness: left {0,1} has one neighbour, both in colour 0.
  const neighbors=new Set();for(const a of [0,1])for(let b=0;b<R;b++)if(cross(a,b)===0)neighbors.add(b);
  if(neighbors.size!==1||Math.max(...absA)!==1||Math.max(...absB)!==1||e[0]!==R+1||ownCross!==1)throw Error("diagnostic failed");
  // A matching of R-1 is the diagonal except (1,1), and the Hall
  // witness above certifies no perfect matching.
  for(let i=0;i<R;i++)if(i!==1&&cross(i,i)!==0)throw Error("matching witness failed");
  return {r:R+1,ownCross,colour0Edges:e[0],maxSingleAnchorAbsentA:Math.max(...absA),maxSingleAnchorAbsentB:Math.max(...absB),hallLeftSize:2,hallNeighbourSize:neighbors.size,matchingSize:R-1,commonMissedColour:0};
}
console.log(diagnostic());
