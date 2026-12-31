import Alias29Cache
import Alias29Eval0200
import Alias29Eval1000
import Alias29Eval1001
import Alias29Eval1002
import Alias29Eval1200
import Alias29Eval1201
import Alias29Eval1202
import Alias29Eval2000
import Alias29Eval2001
import Alias29Eval2002
import Alias29Eval2200
import Alias29Eval2201
import Alias29Eval2202
import Alias29Eval3000
import Alias29Eval3001
import Alias29Eval3002
import Alias29Eval3003
import Alias29Eval3004
import Alias29Eval3005
import Alias29Eval3006
import Alias29Eval3007
import Alias29Eval3200
import Alias29Eval3201
import Alias29Eval3202
import Alias29Eval3203
import Alias29Eval3204
import Alias29Eval3205
import Alias29Eval3206
import Alias29Eval3207
import Alias29Eval4000
import Alias29Eval4001
import Alias29Eval4002
import Alias29Eval4003
import Alias29Eval4004
import Alias29Eval4005
import Alias29Eval4006
import Alias29Eval4007
import Alias29Eval4200
import Alias29Eval4201
import Alias29Eval4202
import Alias29Eval4203
import Alias29Eval4204
import Alias29Eval4205
import Alias29Eval4206
import Alias29Eval4207
import Alias29Eval5000
import Alias29Eval5001
import Alias29Eval5002
import Alias29Eval5003
import Alias29Eval5004
import Alias29Eval5005
import Alias29Eval5006
import Alias29Eval5007
import Alias29Eval5200
import Alias29Eval5201
import Alias29Eval5202
import Alias29Eval5203
import Alias29Eval5204
import Alias29Eval5205
import Alias29Eval5206
import Alias29Eval5207
import Alias29MEval1100
import Alias29MEval1101
import Alias29MEval1200
import Alias29MEval1201
import Alias29MEval1300
import Alias29MEval1301
import Alias29MEval2100
import Alias29MEval2101
import Alias29MEval2200
import Alias29MEval2201
import Alias29MEval2300
import Alias29MEval2301
import Alias29MEval3100
import Alias29MEval3101
import Alias29MEval3102
import Alias29MEval3103
import Alias29MEval3104
import Alias29MEval3105
import Alias29MEval3106
import Alias29MEval3200
import Alias29MEval3201
import Alias29MEval3202
import Alias29MEval3203
import Alias29MEval3204
import Alias29MEval3205
import Alias29MEval3206
import Alias29MEval3300
import Alias29MEval3301
import Alias29MEval3302
import Alias29MEval3303
import Alias29MEval3304
import Alias29MEval3305
import Alias29MEval3306
import Alias29MEval4100
import Alias29MEval4101
import Alias29MEval4102
import Alias29MEval4103
import Alias29MEval4104
import Alias29MEval4105
import Alias29MEval4106
import Alias29MEval4200
import Alias29MEval4201
import Alias29MEval4202
import Alias29MEval4203
import Alias29MEval4204
import Alias29MEval4205
import Alias29MEval4206
import Alias29MEval4300
import Alias29MEval4301
import Alias29MEval4302
import Alias29MEval4303
import Alias29MEval4304
import Alias29MEval4305
import Alias29MEval4306
import Alias29MEval4400
import Alias29MEval4401
import Alias29MEval4402
import Alias29MEval5100
import Alias29MEval5101
import Alias29MEval5102
import Alias29MEval5103
import Alias29MEval5104
import Alias29MEval5105
import Alias29MEval5106
import Alias29MEval5200
import Alias29MEval5201
import Alias29MEval5202
import Alias29MEval5203
import Alias29MEval5204
import Alias29MEval5205
import Alias29MEval5206
import Alias29MEval5300
import Alias29MEval5301
import Alias29MEval5302
import Alias29MEval5303
import Alias29MEval5304
import Alias29MEval5305
import Alias29MEval5306
import Alias29MEval5400
import Alias29MEval5401
import Alias29MEval5402
namespace Alias29.FastRows
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1300000
theorem fromMark (b s m k a c : Nat) {v : Int} (h : markValue b s m k a c base = v) :
    Cache.valid (.entry ⟨true,b,s,m,k,a,c⟩ v) := h
theorem fromGrid (b s m k a c : Nat) {v : Int} (h : code b s m k a c = v) :
    Cache.valid (.entry ⟨false,b,s,m,k,a,c⟩ v) := h
theorem branch (i : Nat) {l r : Cache} (hl : l.valid) (hr : r.valid) :
    Cache.valid (.fork i l r) := ⟨hl,hr⟩

private abbrev Certified := {t : Cache // t.valid}

private def ofGrid {b s m k a c : Nat} {v : Int} (h : code b s m k a c = v) : Certified :=
  ⟨.entry ⟨false,b,s,m,k,a,c⟩ v, fromGrid b s m k a c h⟩

private def ofMark {b s m k a c : Nat} {v : Int}
    (h : markValue b s m k a c base = v) : Certified :=
  ⟨.entry ⟨true,b,s,m,k,a,c⟩ v, fromMark b s m k a c h⟩

private def branchC (i : Nat) (l r : Certified) : Certified :=
  ⟨.fork i l.val r.val, branch i l.property r.property⟩

private theorem certifiedRead (t : Certified) (q : Query) :
    t.val.read q = q.compute := Cache.correct t.val t.property q

#print axioms certifiedRead

private def firstIndex : Cache → Nat
  | .entry k _ => k.index
  | .fork _ l _ => firstIndex l

private def pairC (l r : Certified) : Certified :=
  branchC (firstIndex r.val) l r

private theorem pairC_left (l r : Certified) :
    firstIndex (pairC l r).val = firstIndex l.val := by rfl
#print axioms pairC_left

private theorem pairC_exact (i : Nat) (l r : Certified) (hi : i = firstIndex r.val) :
    (pairC l r).val = Cache.fork i l.val r.val := by
  subst i
  rfl
#print axioms pairC_exact

private def node2 (a b : Certified) : Certified :=
  pairC a b
private def node3 (a b c : Certified) : Certified :=
  pairC a (node2 b c)
private def node4 (a b c d : Certified) : Certified :=
  pairC (node2 a b) (node2 c d)
private def node5 (a b c d e : Certified) : Certified :=
  pairC (node2 a b) (node3 c d e)
private def node6 (a b c d e f : Certified) : Certified :=
  pairC (node3 a b c) (node3 d e f)
private def node9 (a b c d e f g h i : Certified) : Certified :=
  pairC (node4 a b c d) (node5 e f g h i)
private def node12 (a b c d e f g h i j k l : Certified) : Certified :=
  pairC (node6 a b c d e f) (node6 g h i j k l)
private def node18 (a b c d e f g h i j k l m n o p q r : Certified) : Certified :=
  pairC (node9 a b c d e f g h i) (node9 j k l m n o p q r)
private def node24 (a b c d e f g h i j k l m n o p q r s t u v w x : Certified) : Certified :=
  pairC (node12 a b c d e f g h i j k l) (node12 m n o p q r s t u v w x)

private def certified0 : Certified := node24
  (ofGrid eval0200.1) (ofGrid eval0200.2.1) (ofGrid eval0200.2.2.1)
  (ofGrid eval0200.2.2.2.1) (ofGrid eval0200.2.2.2.2.1) (ofGrid eval0200.2.2.2.2.2)
  (ofGrid eval3000.1) (ofGrid eval3000.2.1) (ofGrid eval3000.2.2.1)
  (ofGrid eval3000.2.2.2.1) (ofGrid eval3000.2.2.2.2.1) (ofGrid eval3000.2.2.2.2.2.1)
  (ofGrid eval3000.2.2.2.2.2.2) (ofGrid eval3001.1) (ofGrid eval3001.2.1)
  (ofGrid eval3001.2.2.1) (ofGrid eval3001.2.2.2.1) (ofGrid eval3001.2.2.2.2.1)
  (ofGrid eval3001.2.2.2.2.2.1) (ofGrid eval3001.2.2.2.2.2.2) (ofGrid eval3002.1)
  (ofGrid eval3002.2.1) (ofGrid eval3002.2.2.1) (ofGrid eval3002.2.2.2.1)

def tab0 : Cache := certified0.val
theorem tab0ok : tab0.valid := certified0.property
#print axioms tab0ok
private def certified24 : Certified := node24
  (ofGrid eval3002.2.2.2.2.1) (ofGrid eval3002.2.2.2.2.2.1) (ofGrid eval3002.2.2.2.2.2.2)
  (ofGrid eval3003.1) (ofGrid eval3003.2.1) (ofGrid eval3003.2.2.1)
  (ofGrid eval3003.2.2.2.1) (ofGrid eval3003.2.2.2.2.1) (ofGrid eval3003.2.2.2.2.2.1)
  (ofGrid eval3003.2.2.2.2.2.2) (ofGrid eval3004.1) (ofGrid eval3004.2.1)
  (ofGrid eval3004.2.2.1) (ofGrid eval3004.2.2.2.1) (ofGrid eval3004.2.2.2.2.1)
  (ofGrid eval3004.2.2.2.2.2.1) (ofGrid eval3004.2.2.2.2.2.2) (ofGrid eval3005.1)
  (ofGrid eval3005.2.1) (ofGrid eval3005.2.2.1) (ofGrid eval3005.2.2.2.1)
  (ofGrid eval3005.2.2.2.2.1) (ofGrid eval3005.2.2.2.2.2.1) (ofGrid eval3005.2.2.2.2.2.2)

def tab24 : Cache := certified24.val
theorem tab24ok : tab24.valid := certified24.property
#print axioms tab24ok
private def certified48 : Certified := node24
  (ofGrid eval3006.1) (ofGrid eval3006.2.1) (ofGrid eval3006.2.2.1)
  (ofGrid eval3006.2.2.2.1) (ofGrid eval3006.2.2.2.2.1) (ofGrid eval3006.2.2.2.2.2.1)
  (ofGrid eval3006.2.2.2.2.2.2) (ofGrid eval3007) (ofGrid eval3200.1)
  (ofGrid eval3200.2.1) (ofGrid eval3200.2.2.1) (ofGrid eval3200.2.2.2.1)
  (ofGrid eval3200.2.2.2.2.1) (ofGrid eval3200.2.2.2.2.2.1) (ofGrid eval3200.2.2.2.2.2.2)
  (ofGrid eval3201.1) (ofGrid eval3201.2.1) (ofGrid eval3201.2.2.1)
  (ofGrid eval3201.2.2.2.1) (ofGrid eval3201.2.2.2.2.1) (ofGrid eval3201.2.2.2.2.2.1)
  (ofGrid eval3201.2.2.2.2.2.2) (ofGrid eval3202.1) (ofGrid eval3202.2.1)

def tab48 : Cache := certified48.val
theorem tab48ok : tab48.valid := certified48.property
#print axioms tab48ok
private def certified72 : Certified := node24
  (ofGrid eval3202.2.2.1) (ofGrid eval3202.2.2.2.1) (ofGrid eval3202.2.2.2.2.1)
  (ofGrid eval3202.2.2.2.2.2.1) (ofGrid eval3202.2.2.2.2.2.2) (ofGrid eval3203.1)
  (ofGrid eval3203.2.1) (ofGrid eval3203.2.2.1) (ofGrid eval3203.2.2.2.1)
  (ofGrid eval3203.2.2.2.2.1) (ofGrid eval3203.2.2.2.2.2.1) (ofGrid eval3203.2.2.2.2.2.2)
  (ofGrid eval3204.1) (ofGrid eval3204.2.1) (ofGrid eval3204.2.2.1)
  (ofGrid eval3204.2.2.2.1) (ofGrid eval3204.2.2.2.2.1) (ofGrid eval3204.2.2.2.2.2.1)
  (ofGrid eval3204.2.2.2.2.2.2) (ofGrid eval3205.1) (ofGrid eval3205.2.1)
  (ofGrid eval3205.2.2.1) (ofGrid eval3205.2.2.2.1) (ofGrid eval3205.2.2.2.2.1)

def tab72 : Cache := certified72.val
theorem tab72ok : tab72.valid := certified72.property
#print axioms tab72ok
private def certified96 : Certified := node24
  (ofGrid eval3205.2.2.2.2.2.1) (ofGrid eval3205.2.2.2.2.2.2) (ofGrid eval3206.1)
  (ofGrid eval3206.2.1) (ofGrid eval3206.2.2.1) (ofGrid eval3206.2.2.2.1)
  (ofGrid eval3206.2.2.2.2.1) (ofGrid eval3206.2.2.2.2.2.1) (ofGrid eval3206.2.2.2.2.2.2)
  (ofGrid eval3207.1) (ofGrid eval3207.2.1) (ofGrid eval3207.2.2.1)
  (ofGrid eval3207.2.2.2.1) (ofGrid eval3207.2.2.2.2.1) (ofGrid eval3207.2.2.2.2.2.1)
  (ofGrid eval3207.2.2.2.2.2.2) (ofGrid eval2000.1) (ofGrid eval2000.2.1)
  (ofGrid eval2000.2.2.1) (ofGrid eval2000.2.2.2.1) (ofGrid eval2000.2.2.2.2.1)
  (ofGrid eval2000.2.2.2.2.2.1) (ofGrid eval2000.2.2.2.2.2.2) (ofGrid eval2001.1)

def tab96 : Cache := certified96.val
theorem tab96ok : tab96.valid := certified96.property
#print axioms tab96ok
private def certified120 : Certified := node24
  (ofGrid eval2001.2.1) (ofGrid eval2001.2.2.1) (ofGrid eval2001.2.2.2.1)
  (ofGrid eval2001.2.2.2.2.1) (ofGrid eval2001.2.2.2.2.2.1) (ofGrid eval2001.2.2.2.2.2.2)
  (ofGrid eval2002) (ofGrid eval2200.1) (ofGrid eval2200.2.1)
  (ofGrid eval2200.2.2.1) (ofGrid eval2200.2.2.2.1) (ofGrid eval2200.2.2.2.2.1)
  (ofGrid eval2200.2.2.2.2.2.1) (ofGrid eval2200.2.2.2.2.2.2) (ofGrid eval2201.1)
  (ofGrid eval2201.2.1) (ofGrid eval2201.2.2.1) (ofGrid eval2201.2.2.2.1)
  (ofGrid eval2201.2.2.2.2.1) (ofGrid eval2201.2.2.2.2.2.1) (ofGrid eval2201.2.2.2.2.2.2)
  (ofGrid eval2202.1) (ofGrid eval2202.2.1) (ofGrid eval2202.2.2.1)

def tab120 : Cache := certified120.val
theorem tab120ok : tab120.valid := certified120.property
#print axioms tab120ok
private def certified144 : Certified := node24
  (ofGrid eval2202.2.2.2.1) (ofGrid eval2202.2.2.2.2.1) (ofGrid eval2202.2.2.2.2.2.1)
  (ofGrid eval2202.2.2.2.2.2.2) (ofGrid eval1000.1) (ofGrid eval1000.2.1)
  (ofGrid eval1000.2.2.1) (ofGrid eval1000.2.2.2.1) (ofGrid eval1000.2.2.2.2.1)
  (ofGrid eval1000.2.2.2.2.2.1) (ofGrid eval1000.2.2.2.2.2.2) (ofGrid eval1001.1)
  (ofGrid eval1001.2.1) (ofGrid eval1001.2.2.1) (ofGrid eval1001.2.2.2.1)
  (ofGrid eval1001.2.2.2.2.1) (ofGrid eval1001.2.2.2.2.2.1) (ofGrid eval1001.2.2.2.2.2.2)
  (ofGrid eval1002) (ofGrid eval1200.1) (ofGrid eval1200.2.1)
  (ofGrid eval1200.2.2.1) (ofGrid eval1200.2.2.2.1) (ofGrid eval1200.2.2.2.2.1)

def tab144 : Cache := certified144.val
theorem tab144ok : tab144.valid := certified144.property
#print axioms tab144ok
private def certified168 : Certified := node24
  (ofGrid eval1200.2.2.2.2.2.1) (ofGrid eval1200.2.2.2.2.2.2) (ofGrid eval1201.1)
  (ofGrid eval1201.2.1) (ofGrid eval1201.2.2.1) (ofGrid eval1201.2.2.2.1)
  (ofGrid eval1201.2.2.2.2.1) (ofGrid eval1201.2.2.2.2.2.1) (ofGrid eval1201.2.2.2.2.2.2)
  (ofGrid eval1202.1) (ofGrid eval1202.2.1) (ofGrid eval1202.2.2.1)
  (ofGrid eval1202.2.2.2.1) (ofGrid eval1202.2.2.2.2.1) (ofGrid eval1202.2.2.2.2.2.1)
  (ofGrid eval1202.2.2.2.2.2.2) (ofGrid eval4000.1) (ofGrid eval4000.2.1)
  (ofGrid eval4000.2.2.1) (ofGrid eval4000.2.2.2.1) (ofGrid eval4000.2.2.2.2.1)
  (ofGrid eval4000.2.2.2.2.2.1) (ofGrid eval4000.2.2.2.2.2.2) (ofGrid eval4001.1)

def tab168 : Cache := certified168.val
theorem tab168ok : tab168.valid := certified168.property
#print axioms tab168ok
private def certified192 : Certified := node24
  (ofGrid eval4001.2.1) (ofGrid eval4001.2.2.1) (ofGrid eval4001.2.2.2.1)
  (ofGrid eval4001.2.2.2.2.1) (ofGrid eval4001.2.2.2.2.2.1) (ofGrid eval4001.2.2.2.2.2.2)
  (ofGrid eval4002.1) (ofGrid eval4002.2.1) (ofGrid eval4002.2.2.1)
  (ofGrid eval4002.2.2.2.1) (ofGrid eval4002.2.2.2.2.1) (ofGrid eval4002.2.2.2.2.2.1)
  (ofGrid eval4002.2.2.2.2.2.2) (ofGrid eval4003.1) (ofGrid eval4003.2.1)
  (ofGrid eval4003.2.2.1) (ofGrid eval4003.2.2.2.1) (ofGrid eval4003.2.2.2.2.1)
  (ofGrid eval4003.2.2.2.2.2.1) (ofGrid eval4003.2.2.2.2.2.2) (ofGrid eval4004.1)
  (ofGrid eval4004.2.1) (ofGrid eval4004.2.2.1) (ofGrid eval4004.2.2.2.1)

def tab192 : Cache := certified192.val
theorem tab192ok : tab192.valid := certified192.property
#print axioms tab192ok
private def certified216 : Certified := node24
  (ofGrid eval4004.2.2.2.2.1) (ofGrid eval4004.2.2.2.2.2.1) (ofGrid eval4004.2.2.2.2.2.2)
  (ofGrid eval4005.1) (ofGrid eval4005.2.1) (ofGrid eval4005.2.2.1)
  (ofGrid eval4005.2.2.2.1) (ofGrid eval4005.2.2.2.2.1) (ofGrid eval4005.2.2.2.2.2.1)
  (ofGrid eval4005.2.2.2.2.2.2) (ofGrid eval4006.1) (ofGrid eval4006.2.1)
  (ofGrid eval4006.2.2.1) (ofGrid eval4006.2.2.2.1) (ofGrid eval4006.2.2.2.2.1)
  (ofGrid eval4006.2.2.2.2.2.1) (ofGrid eval4006.2.2.2.2.2.2) (ofGrid eval4007)
  (ofGrid eval4200.1) (ofGrid eval4200.2.1) (ofGrid eval4200.2.2.1)
  (ofGrid eval4200.2.2.2.1) (ofGrid eval4200.2.2.2.2.1) (ofGrid eval4200.2.2.2.2.2.1)

def tab216 : Cache := certified216.val
theorem tab216ok : tab216.valid := certified216.property
#print axioms tab216ok
private def certified240 : Certified := node24
  (ofGrid eval4200.2.2.2.2.2.2) (ofGrid eval4201.1) (ofGrid eval4201.2.1)
  (ofGrid eval4201.2.2.1) (ofGrid eval4201.2.2.2.1) (ofGrid eval4201.2.2.2.2.1)
  (ofGrid eval4201.2.2.2.2.2.1) (ofGrid eval4201.2.2.2.2.2.2) (ofGrid eval4202.1)
  (ofGrid eval4202.2.1) (ofGrid eval4202.2.2.1) (ofGrid eval4202.2.2.2.1)
  (ofGrid eval4202.2.2.2.2.1) (ofGrid eval4202.2.2.2.2.2.1) (ofGrid eval4202.2.2.2.2.2.2)
  (ofGrid eval4203.1) (ofGrid eval4203.2.1) (ofGrid eval4203.2.2.1)
  (ofGrid eval4203.2.2.2.1) (ofGrid eval4203.2.2.2.2.1) (ofGrid eval4203.2.2.2.2.2.1)
  (ofGrid eval4203.2.2.2.2.2.2) (ofGrid eval4204.1) (ofGrid eval4204.2.1)

def tab240 : Cache := certified240.val
theorem tab240ok : tab240.valid := certified240.property
#print axioms tab240ok
private def certified264 : Certified := node24
  (ofGrid eval4204.2.2.1) (ofGrid eval4204.2.2.2.1) (ofGrid eval4204.2.2.2.2.1)
  (ofGrid eval4204.2.2.2.2.2.1) (ofGrid eval4204.2.2.2.2.2.2) (ofGrid eval4205.1)
  (ofGrid eval4205.2.1) (ofGrid eval4205.2.2.1) (ofGrid eval4205.2.2.2.1)
  (ofGrid eval4205.2.2.2.2.1) (ofGrid eval4205.2.2.2.2.2.1) (ofGrid eval4205.2.2.2.2.2.2)
  (ofGrid eval4206.1) (ofGrid eval4206.2.1) (ofGrid eval4206.2.2.1)
  (ofGrid eval4206.2.2.2.1) (ofGrid eval4206.2.2.2.2.1) (ofGrid eval4206.2.2.2.2.2.1)
  (ofGrid eval4206.2.2.2.2.2.2) (ofGrid eval4207.1) (ofGrid eval4207.2.1)
  (ofGrid eval4207.2.2.1) (ofGrid eval4207.2.2.2.1) (ofGrid eval4207.2.2.2.2.1)

def tab264 : Cache := certified264.val
theorem tab264ok : tab264.valid := certified264.property
#print axioms tab264ok
private def certified288 : Certified := node24
  (ofGrid eval4207.2.2.2.2.2.1) (ofGrid eval4207.2.2.2.2.2.2) (ofGrid eval5000.1)
  (ofGrid eval5000.2.1) (ofGrid eval5000.2.2.1) (ofGrid eval5000.2.2.2.1)
  (ofGrid eval5000.2.2.2.2.1) (ofGrid eval5000.2.2.2.2.2.1) (ofGrid eval5000.2.2.2.2.2.2)
  (ofGrid eval5001.1) (ofGrid eval5001.2.1) (ofGrid eval5001.2.2.1)
  (ofGrid eval5001.2.2.2.1) (ofGrid eval5001.2.2.2.2.1) (ofGrid eval5001.2.2.2.2.2.1)
  (ofGrid eval5001.2.2.2.2.2.2) (ofGrid eval5002.1) (ofGrid eval5002.2.1)
  (ofGrid eval5002.2.2.1) (ofGrid eval5002.2.2.2.1) (ofGrid eval5002.2.2.2.2.1)
  (ofGrid eval5002.2.2.2.2.2.1) (ofGrid eval5002.2.2.2.2.2.2) (ofGrid eval5003.1)

def tab288 : Cache := certified288.val
theorem tab288ok : tab288.valid := certified288.property
#print axioms tab288ok
private def certified312 : Certified := node24
  (ofGrid eval5003.2.1) (ofGrid eval5003.2.2.1) (ofGrid eval5003.2.2.2.1)
  (ofGrid eval5003.2.2.2.2.1) (ofGrid eval5003.2.2.2.2.2.1) (ofGrid eval5003.2.2.2.2.2.2)
  (ofGrid eval5004.1) (ofGrid eval5004.2.1) (ofGrid eval5004.2.2.1)
  (ofGrid eval5004.2.2.2.1) (ofGrid eval5004.2.2.2.2.1) (ofGrid eval5004.2.2.2.2.2.1)
  (ofGrid eval5004.2.2.2.2.2.2) (ofGrid eval5005.1) (ofGrid eval5005.2.1)
  (ofGrid eval5005.2.2.1) (ofGrid eval5005.2.2.2.1) (ofGrid eval5005.2.2.2.2.1)
  (ofGrid eval5005.2.2.2.2.2.1) (ofGrid eval5005.2.2.2.2.2.2) (ofGrid eval5006.1)
  (ofGrid eval5006.2.1) (ofGrid eval5006.2.2.1) (ofGrid eval5006.2.2.2.1)

def tab312 : Cache := certified312.val
theorem tab312ok : tab312.valid := certified312.property
#print axioms tab312ok
private def certified336 : Certified := node24
  (ofGrid eval5006.2.2.2.2.1) (ofGrid eval5006.2.2.2.2.2.1) (ofGrid eval5006.2.2.2.2.2.2)
  (ofGrid eval5007) (ofGrid eval5200.1) (ofGrid eval5200.2.1)
  (ofGrid eval5200.2.2.1) (ofGrid eval5200.2.2.2.1) (ofGrid eval5200.2.2.2.2.1)
  (ofGrid eval5200.2.2.2.2.2.1) (ofGrid eval5200.2.2.2.2.2.2) (ofGrid eval5201.1)
  (ofGrid eval5201.2.1) (ofGrid eval5201.2.2.1) (ofGrid eval5201.2.2.2.1)
  (ofGrid eval5201.2.2.2.2.1) (ofGrid eval5201.2.2.2.2.2.1) (ofGrid eval5201.2.2.2.2.2.2)
  (ofGrid eval5202.1) (ofGrid eval5202.2.1) (ofGrid eval5202.2.2.1)
  (ofGrid eval5202.2.2.2.1) (ofGrid eval5202.2.2.2.2.1) (ofGrid eval5202.2.2.2.2.2.1)

def tab336 : Cache := certified336.val
theorem tab336ok : tab336.valid := certified336.property
#print axioms tab336ok
private def certified360 : Certified := node24
  (ofGrid eval5202.2.2.2.2.2.2) (ofGrid eval5203.1) (ofGrid eval5203.2.1)
  (ofGrid eval5203.2.2.1) (ofGrid eval5203.2.2.2.1) (ofGrid eval5203.2.2.2.2.1)
  (ofGrid eval5203.2.2.2.2.2.1) (ofGrid eval5203.2.2.2.2.2.2) (ofGrid eval5204.1)
  (ofGrid eval5204.2.1) (ofGrid eval5204.2.2.1) (ofGrid eval5204.2.2.2.1)
  (ofGrid eval5204.2.2.2.2.1) (ofGrid eval5204.2.2.2.2.2.1) (ofGrid eval5204.2.2.2.2.2.2)
  (ofGrid eval5205.1) (ofGrid eval5205.2.1) (ofGrid eval5205.2.2.1)
  (ofGrid eval5205.2.2.2.1) (ofGrid eval5205.2.2.2.2.1) (ofGrid eval5205.2.2.2.2.2.1)
  (ofGrid eval5205.2.2.2.2.2.2) (ofGrid eval5206.1) (ofGrid eval5206.2.1)

def tab360 : Cache := certified360.val
theorem tab360ok : tab360.valid := certified360.property
#print axioms tab360ok
private def certified384 : Certified := node24
  (ofGrid eval5206.2.2.1) (ofGrid eval5206.2.2.2.1) (ofGrid eval5206.2.2.2.2.1)
  (ofGrid eval5206.2.2.2.2.2.1) (ofGrid eval5206.2.2.2.2.2.2) (ofGrid eval5207.1)
  (ofGrid eval5207.2.1) (ofGrid eval5207.2.2.1) (ofGrid eval5207.2.2.2.1)
  (ofGrid eval5207.2.2.2.2.1) (ofGrid eval5207.2.2.2.2.2.1) (ofGrid eval5207.2.2.2.2.2.2)
  (ofMark meval3100.1) (ofMark meval3100.2.1) (ofMark meval3100.2.2.1)
  (ofMark meval3100.2.2.2.1) (ofMark meval3100.2.2.2.2.1) (ofMark meval3100.2.2.2.2.2.1)
  (ofMark meval3100.2.2.2.2.2.2.1) (ofMark meval3100.2.2.2.2.2.2.2) (ofMark meval3101.1)
  (ofMark meval3101.2.1) (ofMark meval3101.2.2.1) (ofMark meval3101.2.2.2.1)

def tab384 : Cache := certified384.val
theorem tab384ok : tab384.valid := certified384.property
#print axioms tab384ok
private def certified408 : Certified := node24
  (ofMark meval3101.2.2.2.2.1) (ofMark meval3101.2.2.2.2.2.1) (ofMark meval3101.2.2.2.2.2.2.1)
  (ofMark meval3101.2.2.2.2.2.2.2) (ofMark meval3102.1) (ofMark meval3102.2.1)
  (ofMark meval3102.2.2.1) (ofMark meval3102.2.2.2.1) (ofMark meval3102.2.2.2.2.1)
  (ofMark meval3102.2.2.2.2.2.1) (ofMark meval3102.2.2.2.2.2.2.1) (ofMark meval3102.2.2.2.2.2.2.2)
  (ofMark meval3103.1) (ofMark meval3103.2.1) (ofMark meval3103.2.2.1)
  (ofMark meval3103.2.2.2.1) (ofMark meval3103.2.2.2.2.1) (ofMark meval3103.2.2.2.2.2.1)
  (ofMark meval3103.2.2.2.2.2.2.1) (ofMark meval3103.2.2.2.2.2.2.2) (ofMark meval3104.1)
  (ofMark meval3104.2.1) (ofMark meval3104.2.2.1) (ofMark meval3104.2.2.2.1)

def tab408 : Cache := certified408.val
theorem tab408ok : tab408.valid := certified408.property
#print axioms tab408ok
private def certified432 : Certified := node24
  (ofMark meval3104.2.2.2.2.1) (ofMark meval3104.2.2.2.2.2.1) (ofMark meval3104.2.2.2.2.2.2.1)
  (ofMark meval3104.2.2.2.2.2.2.2) (ofMark meval3105.1) (ofMark meval3105.2.1)
  (ofMark meval3105.2.2.1) (ofMark meval3105.2.2.2.1) (ofMark meval3105.2.2.2.2.1)
  (ofMark meval3105.2.2.2.2.2.1) (ofMark meval3105.2.2.2.2.2.2.1) (ofMark meval3105.2.2.2.2.2.2.2)
  (ofMark meval3106.1) (ofMark meval3106.2) (ofMark meval3200.1)
  (ofMark meval3200.2.1) (ofMark meval3200.2.2.1) (ofMark meval3200.2.2.2.1)
  (ofMark meval3200.2.2.2.2.1) (ofMark meval3200.2.2.2.2.2.1) (ofMark meval3200.2.2.2.2.2.2.1)
  (ofMark meval3200.2.2.2.2.2.2.2) (ofMark meval3201.1) (ofMark meval3201.2.1)

def tab432 : Cache := certified432.val
theorem tab432ok : tab432.valid := certified432.property
#print axioms tab432ok
private def certified456 : Certified := node24
  (ofMark meval3201.2.2.1) (ofMark meval3201.2.2.2.1) (ofMark meval3201.2.2.2.2.1)
  (ofMark meval3201.2.2.2.2.2.1) (ofMark meval3201.2.2.2.2.2.2.1) (ofMark meval3201.2.2.2.2.2.2.2)
  (ofMark meval3202.1) (ofMark meval3202.2.1) (ofMark meval3202.2.2.1)
  (ofMark meval3202.2.2.2.1) (ofMark meval3202.2.2.2.2.1) (ofMark meval3202.2.2.2.2.2.1)
  (ofMark meval3202.2.2.2.2.2.2.1) (ofMark meval3202.2.2.2.2.2.2.2) (ofMark meval3203.1)
  (ofMark meval3203.2.1) (ofMark meval3203.2.2.1) (ofMark meval3203.2.2.2.1)
  (ofMark meval3203.2.2.2.2.1) (ofMark meval3203.2.2.2.2.2.1) (ofMark meval3203.2.2.2.2.2.2.1)
  (ofMark meval3203.2.2.2.2.2.2.2) (ofMark meval3204.1) (ofMark meval3204.2.1)

def tab456 : Cache := certified456.val
theorem tab456ok : tab456.valid := certified456.property
#print axioms tab456ok
private def certified480 : Certified := node24
  (ofMark meval3204.2.2.1) (ofMark meval3204.2.2.2.1) (ofMark meval3204.2.2.2.2.1)
  (ofMark meval3204.2.2.2.2.2.1) (ofMark meval3204.2.2.2.2.2.2.1) (ofMark meval3204.2.2.2.2.2.2.2)
  (ofMark meval3205.1) (ofMark meval3205.2.1) (ofMark meval3205.2.2.1)
  (ofMark meval3205.2.2.2.1) (ofMark meval3205.2.2.2.2.1) (ofMark meval3205.2.2.2.2.2.1)
  (ofMark meval3205.2.2.2.2.2.2.1) (ofMark meval3205.2.2.2.2.2.2.2) (ofMark meval3206.1)
  (ofMark meval3206.2) (ofMark meval3300.1) (ofMark meval3300.2.1)
  (ofMark meval3300.2.2.1) (ofMark meval3300.2.2.2.1) (ofMark meval3300.2.2.2.2.1)
  (ofMark meval3300.2.2.2.2.2.1) (ofMark meval3300.2.2.2.2.2.2.1) (ofMark meval3300.2.2.2.2.2.2.2)

def tab480 : Cache := certified480.val
theorem tab480ok : tab480.valid := certified480.property
#print axioms tab480ok
private def certified504 : Certified := node24
  (ofMark meval3301.1) (ofMark meval3301.2.1) (ofMark meval3301.2.2.1)
  (ofMark meval3301.2.2.2.1) (ofMark meval3301.2.2.2.2.1) (ofMark meval3301.2.2.2.2.2.1)
  (ofMark meval3301.2.2.2.2.2.2.1) (ofMark meval3301.2.2.2.2.2.2.2) (ofMark meval3302.1)
  (ofMark meval3302.2.1) (ofMark meval3302.2.2.1) (ofMark meval3302.2.2.2.1)
  (ofMark meval3302.2.2.2.2.1) (ofMark meval3302.2.2.2.2.2.1) (ofMark meval3302.2.2.2.2.2.2.1)
  (ofMark meval3302.2.2.2.2.2.2.2) (ofMark meval3303.1) (ofMark meval3303.2.1)
  (ofMark meval3303.2.2.1) (ofMark meval3303.2.2.2.1) (ofMark meval3303.2.2.2.2.1)
  (ofMark meval3303.2.2.2.2.2.1) (ofMark meval3303.2.2.2.2.2.2.1) (ofMark meval3303.2.2.2.2.2.2.2)

def tab504 : Cache := certified504.val
theorem tab504ok : tab504.valid := certified504.property
#print axioms tab504ok
private def certified528 : Certified := node24
  (ofMark meval3304.1) (ofMark meval3304.2.1) (ofMark meval3304.2.2.1)
  (ofMark meval3304.2.2.2.1) (ofMark meval3304.2.2.2.2.1) (ofMark meval3304.2.2.2.2.2.1)
  (ofMark meval3304.2.2.2.2.2.2.1) (ofMark meval3304.2.2.2.2.2.2.2) (ofMark meval3305.1)
  (ofMark meval3305.2.1) (ofMark meval3305.2.2.1) (ofMark meval3305.2.2.2.1)
  (ofMark meval3305.2.2.2.2.1) (ofMark meval3305.2.2.2.2.2.1) (ofMark meval3305.2.2.2.2.2.2.1)
  (ofMark meval3305.2.2.2.2.2.2.2) (ofMark meval3306.1) (ofMark meval3306.2)
  (ofMark meval2100.1) (ofMark meval2100.2.1) (ofMark meval2100.2.2.1)
  (ofMark meval2100.2.2.2.1) (ofMark meval2100.2.2.2.2.1) (ofMark meval2100.2.2.2.2.2.1)

def tab528 : Cache := certified528.val
theorem tab528ok : tab528.valid := certified528.property
#print axioms tab528ok
private def certified552 : Certified := node24
  (ofMark meval2100.2.2.2.2.2.2.1) (ofMark meval2100.2.2.2.2.2.2.2) (ofMark meval2101.1)
  (ofMark meval2101.2.1) (ofMark meval2101.2.2.1) (ofMark meval2101.2.2.2.1)
  (ofMark meval2101.2.2.2.2.1) (ofMark meval2101.2.2.2.2.2.1) (ofMark meval2101.2.2.2.2.2.2)
  (ofMark meval2200.1) (ofMark meval2200.2.1) (ofMark meval2200.2.2.1)
  (ofMark meval2200.2.2.2.1) (ofMark meval2200.2.2.2.2.1) (ofMark meval2200.2.2.2.2.2.1)
  (ofMark meval2200.2.2.2.2.2.2.1) (ofMark meval2200.2.2.2.2.2.2.2) (ofMark meval2201.1)
  (ofMark meval2201.2.1) (ofMark meval2201.2.2.1) (ofMark meval2201.2.2.2.1)
  (ofMark meval2201.2.2.2.2.1) (ofMark meval2201.2.2.2.2.2.1) (ofMark meval2201.2.2.2.2.2.2)

def tab552 : Cache := certified552.val
theorem tab552ok : tab552.valid := certified552.property
#print axioms tab552ok
private def certified576 : Certified := node24
  (ofMark meval2300.1) (ofMark meval2300.2.1) (ofMark meval2300.2.2.1)
  (ofMark meval2300.2.2.2.1) (ofMark meval2300.2.2.2.2.1) (ofMark meval2300.2.2.2.2.2.1)
  (ofMark meval2300.2.2.2.2.2.2.1) (ofMark meval2300.2.2.2.2.2.2.2) (ofMark meval2301.1)
  (ofMark meval2301.2.1) (ofMark meval2301.2.2.1) (ofMark meval2301.2.2.2.1)
  (ofMark meval2301.2.2.2.2.1) (ofMark meval2301.2.2.2.2.2.1) (ofMark meval2301.2.2.2.2.2.2)
  (ofMark meval1100.1) (ofMark meval1100.2.1) (ofMark meval1100.2.2.1)
  (ofMark meval1100.2.2.2.1) (ofMark meval1100.2.2.2.2.1) (ofMark meval1100.2.2.2.2.2.1)
  (ofMark meval1100.2.2.2.2.2.2.1) (ofMark meval1100.2.2.2.2.2.2.2) (ofMark meval1101.1)

def tab576 : Cache := certified576.val
theorem tab576ok : tab576.valid := certified576.property
#print axioms tab576ok
private def certified600 : Certified := node24
  (ofMark meval1101.2.1) (ofMark meval1101.2.2.1) (ofMark meval1101.2.2.2.1)
  (ofMark meval1101.2.2.2.2.1) (ofMark meval1101.2.2.2.2.2.1) (ofMark meval1101.2.2.2.2.2.2)
  (ofMark meval1200.1) (ofMark meval1200.2.1) (ofMark meval1200.2.2.1)
  (ofMark meval1200.2.2.2.1) (ofMark meval1200.2.2.2.2.1) (ofMark meval1200.2.2.2.2.2.1)
  (ofMark meval1200.2.2.2.2.2.2.1) (ofMark meval1200.2.2.2.2.2.2.2) (ofMark meval1201.1)
  (ofMark meval1201.2.1) (ofMark meval1201.2.2.1) (ofMark meval1201.2.2.2.1)
  (ofMark meval1201.2.2.2.2.1) (ofMark meval1201.2.2.2.2.2.1) (ofMark meval1201.2.2.2.2.2.2)
  (ofMark meval1300.1) (ofMark meval1300.2.1) (ofMark meval1300.2.2.1)

def tab600 : Cache := certified600.val
theorem tab600ok : tab600.valid := certified600.property
#print axioms tab600ok
private def certified624 : Certified := node24
  (ofMark meval1300.2.2.2.1) (ofMark meval1300.2.2.2.2.1) (ofMark meval1300.2.2.2.2.2.1)
  (ofMark meval1300.2.2.2.2.2.2.1) (ofMark meval1300.2.2.2.2.2.2.2) (ofMark meval1301.1)
  (ofMark meval1301.2.1) (ofMark meval1301.2.2.1) (ofMark meval1301.2.2.2.1)
  (ofMark meval1301.2.2.2.2.1) (ofMark meval1301.2.2.2.2.2.1) (ofMark meval1301.2.2.2.2.2.2)
  (ofMark meval4100.1) (ofMark meval4100.2.1) (ofMark meval4100.2.2.1)
  (ofMark meval4100.2.2.2.1) (ofMark meval4100.2.2.2.2.1) (ofMark meval4100.2.2.2.2.2.1)
  (ofMark meval4100.2.2.2.2.2.2.1) (ofMark meval4100.2.2.2.2.2.2.2) (ofMark meval4101.1)
  (ofMark meval4101.2.1) (ofMark meval4101.2.2.1) (ofMark meval4101.2.2.2.1)

def tab624 : Cache := certified624.val
theorem tab624ok : tab624.valid := certified624.property
#print axioms tab624ok
private def certified648 : Certified := node24
  (ofMark meval4101.2.2.2.2.1) (ofMark meval4101.2.2.2.2.2.1) (ofMark meval4101.2.2.2.2.2.2.1)
  (ofMark meval4101.2.2.2.2.2.2.2) (ofMark meval4102.1) (ofMark meval4102.2.1)
  (ofMark meval4102.2.2.1) (ofMark meval4102.2.2.2.1) (ofMark meval4102.2.2.2.2.1)
  (ofMark meval4102.2.2.2.2.2.1) (ofMark meval4102.2.2.2.2.2.2.1) (ofMark meval4102.2.2.2.2.2.2.2)
  (ofMark meval4103.1) (ofMark meval4103.2.1) (ofMark meval4103.2.2.1)
  (ofMark meval4103.2.2.2.1) (ofMark meval4103.2.2.2.2.1) (ofMark meval4103.2.2.2.2.2.1)
  (ofMark meval4103.2.2.2.2.2.2.1) (ofMark meval4103.2.2.2.2.2.2.2) (ofMark meval4104.1)
  (ofMark meval4104.2.1) (ofMark meval4104.2.2.1) (ofMark meval4104.2.2.2.1)

def tab648 : Cache := certified648.val
theorem tab648ok : tab648.valid := certified648.property
#print axioms tab648ok
private def certified672 : Certified := node24
  (ofMark meval4104.2.2.2.2.1) (ofMark meval4104.2.2.2.2.2.1) (ofMark meval4104.2.2.2.2.2.2.1)
  (ofMark meval4104.2.2.2.2.2.2.2) (ofMark meval4105.1) (ofMark meval4105.2.1)
  (ofMark meval4105.2.2.1) (ofMark meval4105.2.2.2.1) (ofMark meval4105.2.2.2.2.1)
  (ofMark meval4105.2.2.2.2.2.1) (ofMark meval4105.2.2.2.2.2.2.1) (ofMark meval4105.2.2.2.2.2.2.2)
  (ofMark meval4106.1) (ofMark meval4106.2) (ofMark meval4200.1)
  (ofMark meval4200.2.1) (ofMark meval4200.2.2.1) (ofMark meval4200.2.2.2.1)
  (ofMark meval4200.2.2.2.2.1) (ofMark meval4200.2.2.2.2.2.1) (ofMark meval4200.2.2.2.2.2.2.1)
  (ofMark meval4200.2.2.2.2.2.2.2) (ofMark meval4201.1) (ofMark meval4201.2.1)

def tab672 : Cache := certified672.val
theorem tab672ok : tab672.valid := certified672.property
#print axioms tab672ok
private def certified696 : Certified := node24
  (ofMark meval4201.2.2.1) (ofMark meval4201.2.2.2.1) (ofMark meval4201.2.2.2.2.1)
  (ofMark meval4201.2.2.2.2.2.1) (ofMark meval4201.2.2.2.2.2.2.1) (ofMark meval4201.2.2.2.2.2.2.2)
  (ofMark meval4202.1) (ofMark meval4202.2.1) (ofMark meval4202.2.2.1)
  (ofMark meval4202.2.2.2.1) (ofMark meval4202.2.2.2.2.1) (ofMark meval4202.2.2.2.2.2.1)
  (ofMark meval4202.2.2.2.2.2.2.1) (ofMark meval4202.2.2.2.2.2.2.2) (ofMark meval4203.1)
  (ofMark meval4203.2.1) (ofMark meval4203.2.2.1) (ofMark meval4203.2.2.2.1)
  (ofMark meval4203.2.2.2.2.1) (ofMark meval4203.2.2.2.2.2.1) (ofMark meval4203.2.2.2.2.2.2.1)
  (ofMark meval4203.2.2.2.2.2.2.2) (ofMark meval4204.1) (ofMark meval4204.2.1)

def tab696 : Cache := certified696.val
theorem tab696ok : tab696.valid := certified696.property
#print axioms tab696ok
private def certified720 : Certified := node24
  (ofMark meval4204.2.2.1) (ofMark meval4204.2.2.2.1) (ofMark meval4204.2.2.2.2.1)
  (ofMark meval4204.2.2.2.2.2.1) (ofMark meval4204.2.2.2.2.2.2.1) (ofMark meval4204.2.2.2.2.2.2.2)
  (ofMark meval4205.1) (ofMark meval4205.2.1) (ofMark meval4205.2.2.1)
  (ofMark meval4205.2.2.2.1) (ofMark meval4205.2.2.2.2.1) (ofMark meval4205.2.2.2.2.2.1)
  (ofMark meval4205.2.2.2.2.2.2.1) (ofMark meval4205.2.2.2.2.2.2.2) (ofMark meval4206.1)
  (ofMark meval4206.2) (ofMark meval4300.1) (ofMark meval4300.2.1)
  (ofMark meval4300.2.2.1) (ofMark meval4300.2.2.2.1) (ofMark meval4300.2.2.2.2.1)
  (ofMark meval4300.2.2.2.2.2.1) (ofMark meval4300.2.2.2.2.2.2.1) (ofMark meval4300.2.2.2.2.2.2.2)

def tab720 : Cache := certified720.val
theorem tab720ok : tab720.valid := certified720.property
#print axioms tab720ok
private def certified744 : Certified := node24
  (ofMark meval4301.1) (ofMark meval4301.2.1) (ofMark meval4301.2.2.1)
  (ofMark meval4301.2.2.2.1) (ofMark meval4301.2.2.2.2.1) (ofMark meval4301.2.2.2.2.2.1)
  (ofMark meval4301.2.2.2.2.2.2.1) (ofMark meval4301.2.2.2.2.2.2.2) (ofMark meval4302.1)
  (ofMark meval4302.2.1) (ofMark meval4302.2.2.1) (ofMark meval4302.2.2.2.1)
  (ofMark meval4302.2.2.2.2.1) (ofMark meval4302.2.2.2.2.2.1) (ofMark meval4302.2.2.2.2.2.2.1)
  (ofMark meval4302.2.2.2.2.2.2.2) (ofMark meval4303.1) (ofMark meval4303.2.1)
  (ofMark meval4303.2.2.1) (ofMark meval4303.2.2.2.1) (ofMark meval4303.2.2.2.2.1)
  (ofMark meval4303.2.2.2.2.2.1) (ofMark meval4303.2.2.2.2.2.2.1) (ofMark meval4303.2.2.2.2.2.2.2)

def tab744 : Cache := certified744.val
theorem tab744ok : tab744.valid := certified744.property
#print axioms tab744ok
private def certified768 : Certified := node24
  (ofMark meval4304.1) (ofMark meval4304.2.1) (ofMark meval4304.2.2.1)
  (ofMark meval4304.2.2.2.1) (ofMark meval4304.2.2.2.2.1) (ofMark meval4304.2.2.2.2.2.1)
  (ofMark meval4304.2.2.2.2.2.2.1) (ofMark meval4304.2.2.2.2.2.2.2) (ofMark meval4305.1)
  (ofMark meval4305.2.1) (ofMark meval4305.2.2.1) (ofMark meval4305.2.2.2.1)
  (ofMark meval4305.2.2.2.2.1) (ofMark meval4305.2.2.2.2.2.1) (ofMark meval4305.2.2.2.2.2.2.1)
  (ofMark meval4305.2.2.2.2.2.2.2) (ofMark meval4306.1) (ofMark meval4306.2)
  (ofMark meval4400.1) (ofMark meval4400.2.1) (ofMark meval4400.2.2.1)
  (ofMark meval4400.2.2.2.1) (ofMark meval4400.2.2.2.2.1) (ofMark meval4400.2.2.2.2.2.1)

def tab768 : Cache := certified768.val
theorem tab768ok : tab768.valid := certified768.property
#print axioms tab768ok
private def certified792 : Certified := node24
  (ofMark meval4400.2.2.2.2.2.2.1) (ofMark meval4400.2.2.2.2.2.2.2) (ofMark meval4401.1)
  (ofMark meval4401.2.1) (ofMark meval4401.2.2.1) (ofMark meval4401.2.2.2.1)
  (ofMark meval4401.2.2.2.2.1) (ofMark meval4401.2.2.2.2.2.1) (ofMark meval4401.2.2.2.2.2.2.1)
  (ofMark meval4401.2.2.2.2.2.2.2) (ofMark meval4402.1) (ofMark meval4402.2.1)
  (ofMark meval4402.2.2.1) (ofMark meval4402.2.2.2.1) (ofMark meval4402.2.2.2.2)
  (ofMark meval5100.1) (ofMark meval5100.2.1) (ofMark meval5100.2.2.1)
  (ofMark meval5100.2.2.2.1) (ofMark meval5100.2.2.2.2.1) (ofMark meval5100.2.2.2.2.2.1)
  (ofMark meval5100.2.2.2.2.2.2.1) (ofMark meval5100.2.2.2.2.2.2.2) (ofMark meval5101.1)

def tab792 : Cache := certified792.val
theorem tab792ok : tab792.valid := certified792.property
#print axioms tab792ok
private def certified816 : Certified := node24
  (ofMark meval5101.2.1) (ofMark meval5101.2.2.1) (ofMark meval5101.2.2.2.1)
  (ofMark meval5101.2.2.2.2.1) (ofMark meval5101.2.2.2.2.2.1) (ofMark meval5101.2.2.2.2.2.2.1)
  (ofMark meval5101.2.2.2.2.2.2.2) (ofMark meval5102.1) (ofMark meval5102.2.1)
  (ofMark meval5102.2.2.1) (ofMark meval5102.2.2.2.1) (ofMark meval5102.2.2.2.2.1)
  (ofMark meval5102.2.2.2.2.2.1) (ofMark meval5102.2.2.2.2.2.2.1) (ofMark meval5102.2.2.2.2.2.2.2)
  (ofMark meval5103.1) (ofMark meval5103.2.1) (ofMark meval5103.2.2.1)
  (ofMark meval5103.2.2.2.1) (ofMark meval5103.2.2.2.2.1) (ofMark meval5103.2.2.2.2.2.1)
  (ofMark meval5103.2.2.2.2.2.2.1) (ofMark meval5103.2.2.2.2.2.2.2) (ofMark meval5104.1)

def tab816 : Cache := certified816.val
theorem tab816ok : tab816.valid := certified816.property
#print axioms tab816ok
private def certified840 : Certified := node24
  (ofMark meval5104.2.1) (ofMark meval5104.2.2.1) (ofMark meval5104.2.2.2.1)
  (ofMark meval5104.2.2.2.2.1) (ofMark meval5104.2.2.2.2.2.1) (ofMark meval5104.2.2.2.2.2.2.1)
  (ofMark meval5104.2.2.2.2.2.2.2) (ofMark meval5105.1) (ofMark meval5105.2.1)
  (ofMark meval5105.2.2.1) (ofMark meval5105.2.2.2.1) (ofMark meval5105.2.2.2.2.1)
  (ofMark meval5105.2.2.2.2.2.1) (ofMark meval5105.2.2.2.2.2.2.1) (ofMark meval5105.2.2.2.2.2.2.2)
  (ofMark meval5106.1) (ofMark meval5106.2) (ofMark meval5200.1)
  (ofMark meval5200.2.1) (ofMark meval5200.2.2.1) (ofMark meval5200.2.2.2.1)
  (ofMark meval5200.2.2.2.2.1) (ofMark meval5200.2.2.2.2.2.1) (ofMark meval5200.2.2.2.2.2.2.1)

def tab840 : Cache := certified840.val
theorem tab840ok : tab840.valid := certified840.property
#print axioms tab840ok
private def certified864 : Certified := node24
  (ofMark meval5200.2.2.2.2.2.2.2) (ofMark meval5201.1) (ofMark meval5201.2.1)
  (ofMark meval5201.2.2.1) (ofMark meval5201.2.2.2.1) (ofMark meval5201.2.2.2.2.1)
  (ofMark meval5201.2.2.2.2.2.1) (ofMark meval5201.2.2.2.2.2.2.1) (ofMark meval5201.2.2.2.2.2.2.2)
  (ofMark meval5202.1) (ofMark meval5202.2.1) (ofMark meval5202.2.2.1)
  (ofMark meval5202.2.2.2.1) (ofMark meval5202.2.2.2.2.1) (ofMark meval5202.2.2.2.2.2.1)
  (ofMark meval5202.2.2.2.2.2.2.1) (ofMark meval5202.2.2.2.2.2.2.2) (ofMark meval5203.1)
  (ofMark meval5203.2.1) (ofMark meval5203.2.2.1) (ofMark meval5203.2.2.2.1)
  (ofMark meval5203.2.2.2.2.1) (ofMark meval5203.2.2.2.2.2.1) (ofMark meval5203.2.2.2.2.2.2.1)

def tab864 : Cache := certified864.val
theorem tab864ok : tab864.valid := certified864.property
#print axioms tab864ok
private def certified888 : Certified := node24
  (ofMark meval5203.2.2.2.2.2.2.2) (ofMark meval5204.1) (ofMark meval5204.2.1)
  (ofMark meval5204.2.2.1) (ofMark meval5204.2.2.2.1) (ofMark meval5204.2.2.2.2.1)
  (ofMark meval5204.2.2.2.2.2.1) (ofMark meval5204.2.2.2.2.2.2.1) (ofMark meval5204.2.2.2.2.2.2.2)
  (ofMark meval5205.1) (ofMark meval5205.2.1) (ofMark meval5205.2.2.1)
  (ofMark meval5205.2.2.2.1) (ofMark meval5205.2.2.2.2.1) (ofMark meval5205.2.2.2.2.2.1)
  (ofMark meval5205.2.2.2.2.2.2.1) (ofMark meval5205.2.2.2.2.2.2.2) (ofMark meval5206.1)
  (ofMark meval5206.2) (ofMark meval5300.1) (ofMark meval5300.2.1)
  (ofMark meval5300.2.2.1) (ofMark meval5300.2.2.2.1) (ofMark meval5300.2.2.2.2.1)

def tab888 : Cache := certified888.val
theorem tab888ok : tab888.valid := certified888.property
#print axioms tab888ok
private def certified912 : Certified := node24
  (ofMark meval5300.2.2.2.2.2.1) (ofMark meval5300.2.2.2.2.2.2.1) (ofMark meval5300.2.2.2.2.2.2.2)
  (ofMark meval5301.1) (ofMark meval5301.2.1) (ofMark meval5301.2.2.1)
  (ofMark meval5301.2.2.2.1) (ofMark meval5301.2.2.2.2.1) (ofMark meval5301.2.2.2.2.2.1)
  (ofMark meval5301.2.2.2.2.2.2.1) (ofMark meval5301.2.2.2.2.2.2.2) (ofMark meval5302.1)
  (ofMark meval5302.2.1) (ofMark meval5302.2.2.1) (ofMark meval5302.2.2.2.1)
  (ofMark meval5302.2.2.2.2.1) (ofMark meval5302.2.2.2.2.2.1) (ofMark meval5302.2.2.2.2.2.2.1)
  (ofMark meval5302.2.2.2.2.2.2.2) (ofMark meval5303.1) (ofMark meval5303.2.1)
  (ofMark meval5303.2.2.1) (ofMark meval5303.2.2.2.1) (ofMark meval5303.2.2.2.2.1)

def tab912 : Cache := certified912.val
theorem tab912ok : tab912.valid := certified912.property
#print axioms tab912ok
private def certified936 : Certified := node24
  (ofMark meval5303.2.2.2.2.2.1) (ofMark meval5303.2.2.2.2.2.2.1) (ofMark meval5303.2.2.2.2.2.2.2)
  (ofMark meval5304.1) (ofMark meval5304.2.1) (ofMark meval5304.2.2.1)
  (ofMark meval5304.2.2.2.1) (ofMark meval5304.2.2.2.2.1) (ofMark meval5304.2.2.2.2.2.1)
  (ofMark meval5304.2.2.2.2.2.2.1) (ofMark meval5304.2.2.2.2.2.2.2) (ofMark meval5305.1)
  (ofMark meval5305.2.1) (ofMark meval5305.2.2.1) (ofMark meval5305.2.2.2.1)
  (ofMark meval5305.2.2.2.2.1) (ofMark meval5305.2.2.2.2.2.1) (ofMark meval5305.2.2.2.2.2.2.1)
  (ofMark meval5305.2.2.2.2.2.2.2) (ofMark meval5306.1) (ofMark meval5306.2)
  (ofMark meval5400.1) (ofMark meval5400.2.1) (ofMark meval5400.2.2.1)

def tab936 : Cache := certified936.val
theorem tab936ok : tab936.valid := certified936.property
#print axioms tab936ok
private def certified960 : Certified := node18
  (ofMark meval5400.2.2.2.1) (ofMark meval5400.2.2.2.2.1) (ofMark meval5400.2.2.2.2.2.1)
  (ofMark meval5400.2.2.2.2.2.2.1) (ofMark meval5400.2.2.2.2.2.2.2) (ofMark meval5401.1)
  (ofMark meval5401.2.1) (ofMark meval5401.2.2.1) (ofMark meval5401.2.2.2.1)
  (ofMark meval5401.2.2.2.2.1) (ofMark meval5401.2.2.2.2.2.1) (ofMark meval5401.2.2.2.2.2.2.1)
  (ofMark meval5401.2.2.2.2.2.2.2) (ofMark meval5402.1) (ofMark meval5402.2.1)
  (ofMark meval5402.2.2.1) (ofMark meval5402.2.2.2.1) (ofMark meval5402.2.2.2.2)

def tab960 : Cache := certified960.val
theorem tab960ok : tab960.valid := certified960.property
#print axioms tab960ok
def known : Cache := (.fork 105449 (.fork 17892 (.fork 12107 (.fork 10458 (.fork 10368 tab0
 tab24)
 (.fork 11047 tab48
 (.fork 11130 tab72
 tab96)))
 (.fork 14460 (.fork 12889 tab120
 tab144)
 (.fork 17209 tab168
 (.fork 17270 tab192
 tab216))))
 (.fork 69370 (.fork 18088 (.fork 17948 tab240
 tab264)
 (.fork 68701 tab288
 (.fork 68804 tab312
 tab336)))
 (.fork 105023 (.fork 69448 tab360
 tab384)
 (.fork 105108 tab408
 (.fork 105364 tab432
 tab456)))))
 (.fork 112309 (.fork 108536 (.fork 105764 (.fork 105703 tab480
 tab504)
 (.fork 106773 tab528
 (.fork 107409 tab552
 tab576)))
 (.fork 111883 (.fork 109127 tab600
 tab624)
 (.fork 111968 tab648
 (.fork 112224 tab672
 tab696))))
 (.fork 163394 (.fork 112624 (.fork 112563 tab720
 tab744)
 (.fork 112861 tab768
 (.fork 163328 tab792
 tab816)))
 (.fork 164010 (.fork 163669 tab840
 (.fork 163730 tab864
 tab888))
 (.fork 164067 tab912
 (.fork 164307 tab936
 tab960))))))
theorem validRows : known.valid := (branch 105449 (branch 17892 (branch 12107 (branch 10458 (branch 10368 tab0ok tab24ok) (branch 11047 tab48ok (branch 11130 tab72ok tab96ok))) (branch 14460 (branch 12889 tab120ok tab144ok) (branch 17209 tab168ok (branch 17270 tab192ok tab216ok)))) (branch 69370 (branch 18088 (branch 17948 tab240ok tab264ok) (branch 68701 tab288ok (branch 68804 tab312ok tab336ok))) (branch 105023 (branch 69448 tab360ok tab384ok) (branch 105108 tab408ok (branch 105364 tab432ok tab456ok))))) (branch 112309 (branch 108536 (branch 105764 (branch 105703 tab480ok tab504ok) (branch 106773 tab528ok (branch 107409 tab552ok tab576ok))) (branch 111883 (branch 109127 tab600ok tab624ok) (branch 111968 tab648ok (branch 112224 tab672ok tab696ok)))) (branch 163394 (branch 112624 (branch 112563 tab720ok tab744ok) (branch 112861 tab768ok (branch 163328 tab792ok tab816ok))) (branch 164010 (branch 163669 tab840ok (branch 163730 tab864ok tab888ok)) (branch 164067 tab912ok (branch 164307 tab936ok tab960ok))))))
theorem readRows (q : Query) : known.read q = q.compute := Cache.correct known validRows q
#print axioms fromGrid
#print axioms fromMark
#print axioms branch
#print axioms validRows
#print axioms readRows
end Alias29.FastRows
