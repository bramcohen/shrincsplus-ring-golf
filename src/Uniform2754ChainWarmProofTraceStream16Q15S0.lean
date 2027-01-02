import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,15,1,1615475705646789592847409,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~~&<D%==f-`t+xd~$:uThwIT9%0S"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "5V`$D.fzv<Jw'rO-g3n-nBu<)1/X8~+>qjWlOJ%*Qgl2,LmHQL.%mvvQXF+~M#8^Gpt83o`w6(v5NQ#F-68Z82|x~$(V)O`^_{]0'^@1X|*OG8*O)sH);~$HlH05[V>xNQ9_=vxsV1+Rm:|6H~$<6@(ciPDO_#T]WeK{NBrLF{o{~o(m^H]:I%&;Qy(?lRJNN`P/e~G`8@l/F3@R`BHmtr^wP*Hw9~0a4KSplnSn%O=BeD|Nf-9*~&vq$jdLE)PU>.G+s{)]Q#~qA?s@Ms]H@f|Q]4O#F<~/hGF9jAGX?FZU9:{C9~$S=Gvvyhhfh):?HBw~.NrsEf#`ZaOEH(*~Teggr??zSclvr~"
def low0 : List Nat := eval% b90List "~~~~~~~~~%cAs+)Se/`Gzs~~~~~~"
def wild1 : List Nat := eval% b90List "*-=d_$<+p.JoG%Rr%2W3~-dQE0/3G0%$z3gY(gmmf~*4m&u`;wL*pD^_2*Q/mv~%o]4XS)gj9kan,qOh9/F~e]7%(=Af,|mRI-|M>4q~.K/XR-jn->&2dnV(-m>~$D8j(ZF]yht`jpxzu|y~,x%B[<<eWo1Kkx?P$d~P{-uv-4k5m}xyIEeC~$@yxQeu6H#{1I=QEH~$Ikycq|OcC6Nd,Ns~'|kU%ho3lYI`Nb~/QDZOEG-(L$e~8JCpwPh)#N~9Mzb0AC?~-uC,t."
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
