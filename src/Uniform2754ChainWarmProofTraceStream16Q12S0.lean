import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,12,1,590516952251468455727555,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "0DGpP?A^<iYK>gf5JZ1)<;S6$hX2C~(JP0$NPCiVwg.I^L8#yl*=fqSD7>{~:gE%;dJc#vj@LP2=wic,l,1e4/@(~NO>9Oan9-by{^[QM(Yh#%WxAkT6~OZ=$zE{@#,oXYoqUTW]}6/StUC~@[2+:n<Sn7.+n6Nr06/G/7`0@~0ZX}0'-FxjRC[<sS@{5(:cag~'L:`IQ0ZAhaE+Pb$wm|P1GM~$&v0d+z|2}cK.TXIGf'`Jv~2I),D9=LT1]Piar(.Pim~$bJXYlC|]zPXQm7d.&1~-)|UJ2uX*7*qSx%o7~>An?cR_8gwPEW*5"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "55gjtD]mqLu;FW8H_v]~>Q9]HMKi#Bb=dn#coM6~5O<K2lKq=`{4(vurWC=~*<i;tFl;4,@?t;ZOSlm~$qijh2[&8[S}HpQlWp{~@,.;67uW}T[gp0>(`}~&L3:&+,ks@2p7rd&a$~;r^3fhfs{}jQTc<sN~$:|W}QcJ|sjiBFtH7~&:x:{VIJHmH8S:hh~&JQB-+{-o7%[3W2~($N$w(YzZU=FL~&>Q?-@xJsSW"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
