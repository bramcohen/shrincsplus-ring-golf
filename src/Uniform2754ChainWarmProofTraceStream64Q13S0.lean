import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,13,1,49891345432863634314724606,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~3m%<,qXoV)i<l~Hl(|UU$:%6c&3~5MNu8[XtMgxP~.^w..[.Xle"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "&4T,5^y/$V5[Vta>R>*j88Tt+/Xu}~d+((nI[j[/Q.W.mvfK$yn=4(E;.c~$[BnpL0=b_e/BF&@Qafg,Q{3sj{a~}5'PsVZ0e#&rDCkfuD3hXcw*+&~>|P@)?^:N}>W8fDANjH>[aPQY~(4lE17,W'r6{AGI$OUm+w,LQ~bA@ENTn6n}`YcAItE1alxh~(r8a[m3x{7HT]6kQ;]*9s~HTwzehw1Eb;lS)y553y~$qt0Z6sQ9}{th@z6x<~)$|Gt[JeI/%=@_|z~0gDL(w|Z9_Y0,b~~"
def low0 : List Nat := eval% b90List "~~~~~~~(A5OEx?TYf{TxF~0u2OwbM,gsNjK~<^fM2n1w7;*<e~~~~"
def wild1 : List Nat := eval% b90List "$*%&n>xG>l)r8+91MoMz~$O<f+vubl'p)*1q=lN2i~v(hlJ8g5/BEahQ,fH2j~A.D+*|]oHC@Tihahp7^~)l3z;QG]g&`6F)gzkHH~$*EHh#]Hp<TE{yn:b@7~._Dy5m#^V/mr1<M:tM~m7='B/Kxgg7QQ%CTw~&ZkSO*>lthxQJsxdF~,E$_>^RNGShP8yOS~.4V|p37$,LQZ11H~?B9kXU?:,voaZ~Oo1D7o1#+aT~Cm#YOS^O>"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
