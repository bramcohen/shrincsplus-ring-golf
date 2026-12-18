import Std

/-! Arithmetic envelopes for Alias29. These theorems have no machine execution
premise or conclusion. Code-specific bounds must be supplied separately. -/
namespace Alias29.Cycles
set_option maxHeartbeats 2000000

def profiles : List (List Nat) :=
  [[7668,1473,966,404,201,112,92],[8298,1534,990,413,206,116,72,63],
   [9318,2294,1193,450,216,120,99],[7183,1492,543,274,134,115,112],
   [6839,1965,1096,157,76]]
def bits : List (List Nat) :=
  [[6,8,9,7,6,5,5],[6,8,9,7,6,5,4,4],[6,9,9,7,6,5,5],
   [19,8,7,6,4,4,4],[6,9,9,4,4]]
def h (i : Nat) := [8,9,8,8,4,5,6].getD i 0
def deep (i : Nat) := [256,480,256,156,16,32,64].getD i 0
def nonce (i : Nat) := [10,9,10,12,422].getD (min 4 i) 0
def cap (i d : Nat) := ((profiles.getD (min 4 i) []).getD d 0)
def mb (i d : Nat) := if d+1 = h i then (if 4 ≤ i then 7 else 0)
  else ((bits.getD (min 4 i) []).getD d 0)
def count (i d : Nat) := if d+1 = h i then deep i / 2 else 2^d
def tips (i : Nat) := 2^(h i-1) + deep i / 2
def entry (i d : Nat) := 2^(d+1)*24*
    (if d+1 = h i then nonce i else max (nonce i) (2*cap i d))
def bucket (i d : Nat) := (if d=0 then 1 else 2)*2^(d+1)*8*2^(mb i d)
def levels (i : Nat) (f : Nat → Nat → Nat) := ((List.range (h i)).map (f i)).sum
def memoryOK (i : Nat) : Bool := decide (levels i entry ≤ 0x58c000 - 0x190000 ∧
    levels i bucket ≤ 0xdd3000 - 0x5b8000 ∧ cap i 0 ≤ 11264) &&
    ((List.range (h i-2)).all fun j => decide (cap i (j+1)*2 ≤ 6144))

def srt (m : Nat) := ((m-1).log2 + 1)*(16*m+21)+36*m
def tail (m u : Nat) := srt m+50*u+60
def hardLevel (i d : Nat) := if d=0 then 0 else count i d * 2 * cap i (d-1)
def hard (i : Nat) := tips i * nonce i + levels i hardLevel

/-- Charge the child z-terms at the parent. At the penultimate
level some parents have two tips instead of two internal children. -/
def auxLevel (i d : Nat) :=
  let k := count i d
  let deepParents := if d+2 = h i then deep i / 4 else k
  let c := if d+1 = h i then nonce i else cap i d
  let n := cap i (d-1)
  let z := 3*(deepParents*(1+2^(mb i d))+(k-deepParents)*2)
  z + if d=0 then 0 else
  k*(130*2*n+110*n+tail (2*n) n+120+15+srt n+28) +
    (110*2+140)*(deepParents*c+(k-deepParents)*nonce i)
def aux (i : Nat) :=
  let r := nonce i
  1377181+126+levels i auxLevel+tips i*(130*r+4*r+tail r r+20+1+srt r+28+74)
    + 76*2*cap i 0 + 43*cap i 0 + 72 + (if i=3 then 3000000 else 4000000)

theorem tables :
    (List.range 7).map hard = [124152,155688,146200,101364,67364,79140,97508] ∧
    (List.range 7).map aux = [78818400,96467182,94139314,66095278,48910041,56643737,69079641] ∧
    (List.range 7).all memoryOK = true ∧ levels 3 bucket = 0xdd3000 - 0x5b8000 :=
  by decide +kernel

def groups (i : Nat) := ([512,992,512,412].getD i 0 + 11)/12
def steps (i : Nat) := if i%2=0 then 21*53 else 22*42
def tree (i : Nat) := groups i * (12*(steps i+3)+13)+hard i
def tc (i : Nat) := groups i * 1098550+1000
def offers := 898520+1064219+1328199
def once := tree 3+1
def hs := 1+offers+tree 0+tree 1+tree 2+(steps 0+16)+(steps 1+16)+(steps 2+16)+5+926
def bg := 812540+hard 6+722181+1
def attempt := steps 0+15+bg+hs
def onceAux := tc 3+aux 3+42000+80000+5000+100000
def hsAux := 62+100*offers+4*300000+tc 0+tc 1+tc 2+46+aux 0+aux 1+aux 2
def attemptAux := 300000+65000000+aux 6+100*722181+hsAux+2000+10000
def keygen := 130*(tree 3+3)+tc 3+aux 3+2300+1000+10000
def sign (n k : Nat) := 130*(once+n+k*attempt)+onceAux+n*120+k*attemptAux
def cutoff := 3744996*101/4
theorem fixed :
    keygen = 168409888 ∧ keygen < 2^36 ∧
    412*(steps 3+3)+35+410+12511+3 = 394883 ∧ 394883 < 395263 ∧
    40*812540+200*46*2049+2000000 ≤ 65000000 ∧
    12+10+14+16+8+10+16+4+20+3+3 ≤ 120 ∧
    attempt = 7431667 ∧ attemptAux = 991986495 ∧
    once = 491160 ∧ onceAux = 104772528 ∧
    sign (2^26) 26 = 67856522658 ∧
    sign (2^26) 26 + 12*2^26 < 2^36 ∧
    cutoff * 4 = 3744996*101 ∧
    146*cutoff+onceAux+130*2^26+26*(attemptAux+25000000)+1000000 < 2^36 :=
  by decide +kernel

theorem retries {n k blocks ordinary : Nat} (hn : n ≤ 2^26) (hk : k ≤ 26)
    (hb : blocks ≤ once+n+k*attempt) (ho : ordinary ≤ onceAux+n*120+k*attemptAux) :
    130*blocks + ordinary ≤ 67856522658 ∧ 130*blocks + ordinary < 2^36 := by
  rw [show attempt = 7431667 by decide +kernel,show once = 491160 by decide +kernel] at hb
  rw [show attemptAux = 991986495 by decide +kernel,show onceAux = 104772528 by decide +kernel] at ho
  omega

def ring := 352+45+147
def verifyAux := 58000+1700+42000+110000+1500+2200+(ring*40+46*230+6*200+500)+64
theorem verification {a b core root ht ordinary : Nat}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : core ≤ ring) (hr : root ≤ 4+a+b)
    (hh : ht ≤ 435+396+435+396+9+(10-a)+9+(9-b)+4+4+3)
    (ho : ordinary ≤ verifyAux) :
    let blocks := 1+core+root+ht
    blocks ≤ 2259 ∧ 5024*blocks ≤ 4121*2755 ∧
    130*blocks+ordinary ≤ 543174 ∧ 130*blocks+ordinary ≤ 200*2755 := by
  unfold verifyAux ring at *
  dsimp
  omega

#print axioms tables
#print axioms fixed
#print axioms retries
#print axioms verification
end Alias29.Cycles
