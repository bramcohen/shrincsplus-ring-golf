import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,17,1,187294221244038542761253051,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~%y#KE:9t|T}%6C~bc:TC7_hq&yxB~-zl]27c7+psc%~$M@JyymG#n;/Y~$0/1l]SVxXLFB9~*g_0zLx*)Z=n?~$420eNxNmkO3u:~(:xWt-[f<Mf5,=~)<v5Ul>isFR[O(~ucgB-Z^spa6HK~%n]j-K<P%#j7~)RMM*-')SG~-Q-4]$aK~-U4P:Z~'|:Y"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "&<$|lE{wYFtjwc+s|ka)V>1c]d)K2~o_+^k{#[5;5/O?`'F$[;B9r$835q~%82JaT<Rq[ZWWHr?Q%k32{z(q&8-~$m]lU-`csk=:[4$OJUlH8A8^:bV~iy3R[n;8`)A}*nS;NgN/t8<A$~6QWPk/>jU5X,Zw6u&0IE;8B9~&vPW<b.$rhR-ppM5m&%Uh&|~XLf;oz.W3HCLHJ.5>pHWa~)=[R79i^SeRmL>bVl38Y~WS)sc>u>}n]-:0A$Ut~&pn])KNC7>0_{89X_~7#d#?YL)U_6k?Po~~~~~~"
def low0 : List Nat := eval% b90List "??UHWWEna=HH:7~>NWc#*I}ZSj`Gv~+F&Diywb.Rc$vB~03Kdtqp)E-tMm[~BG`<[KjI/9{Blk~&8K4;VNAs$Nxox~7yoYE;o{&|WQkJ~$=GdyOW']Uh*70~&EtW-.F}(b9x+]~%9Th(}gY%4mgbx~~~~~~~~"
def wild1 : List Nat := eval% b90List "T?m{>'J?|[f>GIvi'I>R~h2/jT/tPyj_OFNOOJ?c4~Lv=KXYYcnR2]&I:sw5Ux~2,7DtK5Utt;Doq}&Y30t~&SCU0{WFg74CnzMDeu+6~UnvPNncANIk:t+kH*Op~(](z=*%]1:Qb;(%@gEF~Idm^,aH$_k,@.IMs^>~$y9-b:HF{wWbX-PlIm~(0LH5[I:x<9,IPK.*~(ksD&Yv]j$cjYU;5~G0BPFvlNEGEMRs~$wDUgvBZ<0*]d~)|:DV6AF:6K~5P4+}:<jT~Dqp+OSg~I<)RS~70*"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
