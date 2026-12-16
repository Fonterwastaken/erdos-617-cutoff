/- Diagnostic only. Uses the public Tilley/Sneiderman arithmetic and unchanged
   literals at commit 31bd462ca22b15e667c15d7122829d04672c424b (Apache-2.0).
   This is not a theorem about the original graph at 998. -/
import LowTry1760Plan
open Private617 Proof1760
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def caps : List Rat := [input0,input1,input2,input3,input4,input5,input6,input7,input8,input9,input10,input11,input12,input13,input14,input15,input16,input17,input18,input19,input20,input21,input22,input23,input24,input25,input26,input27,input28,input29,input30,input31,input32,input33,input34,input35,input36,input37,input38,input39]
def inspect (R : Nat) : IO Unit := do
  IO.println s!"SCALE {R} globalOK={globalOK R}"
  let mut prev := 3
  let mut block := 0
  let mut offset := 0
  let mut rowPass := 0
  let mut fixPass := 0
  let mut bothPass := 0
  let mut blockPass := 0
  for (rows,tail) in schedule.zip caps do
    let mut u : Rat := 0
    let mut i := 0
    let mut a := 0
    let mut b := 0
    let mut c := 0
    for v in rows do
      let p := rowOK v R prev tail
      let q := fixed v R i tail u
      if p then a := a+1
      if q then b := b+1
      if p && q then c := c+1
      if R == 998 && !(p && q) then
        IO.println s!"FAILROW {offset+i} block={block} rank={v.n} index={i} rowOK={p} fixed={q}"
      u := u+v.m
      i := i+1
    let some base := rows.head? | throw (IO.userError "empty schedule block")
    let good := scheduleOK R prev tail base 0 0 rows
    if good then blockPass := blockPass+1
    IO.println s!"BLOCK {block} rank={base.n} price={base.a} row={a}/{i} fixed={b}/{i} both={c}/{i} pass={good}"
    rowPass := rowPass+a
    fixPass := fixPass+b
    bothPass := bothPass+c
    prev := base.keep
    offset := offset+i
    block := block+1
  IO.println s!"TOTAL {R} rows={offset} rowOK={rowPass} fixed={fixPass} both={bothPass} blocks={blockPass}/{block}"

def main : IO Unit := do
  inspect 1760
  inspect 1500
  inspect 1200
  inspect 998
