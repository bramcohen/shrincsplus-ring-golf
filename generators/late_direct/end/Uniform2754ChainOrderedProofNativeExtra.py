"""Extend the checked FastEnd memoization to k+h=29 without touching the old files."""
from Uniform2754ChainOrderedProofNativeTerminal import slots,signed,tail,second,full
from pathlib import Path
import sys
prefix="Uniform2754ChainOrderedProofNativeExtra"
def write(stem,imports,body):
    Path(prefix+stem+".lean").write_text(''.join('import '+(name if name.startswith('Alias29') else prefix+name)+'\n' for name in imports)+"""namespace Alias29.FastEnd.Extra
set_option maxRecDepth 38000
set_option maxHeartbeats 650000000
set_option Elab.async false
"""+body+"\nend Alias29.FastEnd.Extra\n")

def fork(a,f):
    if len(a)==1:return a[0][1]
    j=len(a)//2
    return f'({f} {a[j][0]} {fork(a[:j],f)}\n{fork(a[j:],f)})'
def memo(name,fun,key):
    lines=sorted(((a*32+b)*32+c,f'(.put {a} {b} {c} ({hex(v)}))') for a,b,c,v in key)
    return f"""def {name} : Memo := {fork(lines,'.fork')}
theorem {name}Ok : {name}.test ({fun})=true := by decide +kernel
"""
def buildT():
    body=memo("signs","signF",[(29,d,0,signed(29,d)) for d in range(9)])
    body+='''def readSign : Function3 := fun n d i =>
  if n=29 then signs.use signF n d i else memoSigns.use signF n d i
theorem signEq : readSign = signF := by
  unfold readSign
  rw [signs.sound _ signsOk,memoSigns.sound _ passSigns]
  simp
'''
    for d in range(9):
        body+=memo(f'borderT{d}',"stageT readSign",[(d,i,29-i,tail(d,i,29-i)) for i in range(30)])
    data=[(d*1024,f'borderT{d}') for d in range(9)]
    proof=[(d*1024,f'borderT{d}Ok') for d in range(9)]
    body+=f'''def gridT : Memo := {fork(data,'.fork')}
theorem gridTOk : gridT.test (stageT readSign) = true := {fork(proof,'mergeMemo _ _')}
def readT : Function3 := fun d i l =>
  if i+l=29 then gridT.use (stageT readSign) d i l else tailFn d i l
theorem teq : readT = tailFn := by
  unfold readT tailFn
  rw [gridT.sound _ gridTOk,signEq,tails.sound _ tailPass,memoSigns.sound _ passSigns]
  simp
'''
    write("Tail",["Alias29EndTails"],body)
def row(k):
    j=29-k
    rr=k if k<29 else 28
    body=f"""def edge{k} := row{rr}
theorem valid{k} : edge{k}.valid := rowOk{rr}
"""
    body+=memo(f'b{k}',f'stageB edge{k} readT',[(d,k,j,second(d,k,j)) for d in range(5)])
    body+=f'''theorem certB{k} : b{k}.test (stageB book8 tailFn)=true := by
  rw [backSwap book8 edge{k} bookOk valid{k},←teq]
  exact b{k}Ok
'''
    return body

def back(lo,hi):
    write(f'Back{lo}',["Alias29EndRoot","Tail"],''.join(row(k) for k in range(lo,hi)))
def results():
    body=f"""def gridB : Nat → Memo
{chr(10).join(f'  | {k} => b{k}' for k in range(29))}
  | _ => b29
theorem gridBOk (i : Nat) : (gridB i).test (stageB book8 tailFn) = true := by
  unfold gridB
  split
{chr(10).join(f'  · exact certB{k}' for k in range(30))}
def readB : Function3 := fun d i l =>
  if i+l=29 then (gridB i).use (stageB book8 tailFn) d i l else previous d i l
theorem beq : readB = previous := by
  funext d i l
  unfold readB previous
  rw [(gridB i).sound _ (gridBOk i),memoB.sound _ memoBOk]
  simp
theorem swapOut (A B : Book) (ha : A.valid) (hb : B.valid) (T : Function3) :
    stageF A T = stageF B T := by
  have h : take A=take B := by
    funext k j d i
    simp only [take,Book.readEq _ _ _ A ha,Book.readEq _ _ _ B hb]
  funext z i l
  simp only [stageF,h]
"""
    write("Hub",["Alias29EndFull",*(f'Back{k}' for k in range(0,30,3))],body)
    for lo in range(0,30,6):
        lines=''
        for k in range(lo,lo+6):
            lines+=memo(f'r{k}',f'stageF edge{k} readB',[(k,29-k,0,full(k,29-k))])
            lines+=f"""theorem certF{k} : r{k}.test (stageF book8 previous)=true := by
  rw [swapOut book8 edge{k} bookOk valid{k},←beq]
  exact r{k}Ok
"""
        write(f'Out{lo}',["Hub"],lines)
    body=f"""def gridF : Memo := {fork([(k*1024,f'r{k}') for k in range(30)],'.fork')}
theorem gridFOk : gridF.test (stageF book8 previous) = true :=
  {fork([(k*1024,f'certF{k}') for k in range(30)],'mergeMemo _ _')}
def result (i l : Nat) := if i+l=29 then gridF.use (stageF book8 previous) i l 0 else result8 i l
theorem resultEq (i l : Nat) : result i l = result8 i l := by
  unfold result result8
  rw [gridF.sound _ gridFOk,results.sound _ resultsOk]
  simp
#print axioms resultEq
"""
    write("Full",[f'Out{k}' for k in range(0,30,6)],body)
if __name__=='__main__':
    if 'tail' in sys.argv:buildT()
    if 'back' in sys.argv:back(int(sys.argv[-2]),int(sys.argv[-1]))
    if 'rest' in sys.argv:
        for k in range(3,30,3):back(k,k+3)
        results()
