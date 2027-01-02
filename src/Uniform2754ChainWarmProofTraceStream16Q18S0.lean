import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,18,1,7925875661574088883918455,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~)(*h5fW3TV7b>~,5s#=<O,JRB5'~.JP4]p_9U*:-V~hz&$mZx$nsG~%tJ|:hFJok~(0zo=/b`"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List ";>Tk;'0A6k}oCmv^}npvu5_}'lf'W~.b,}*V.`yN$FTqT-0*$FT$U=KjO,m~fn(6kp*3`T/empc@us.R/5$?5Xhb~%#J]QexdvAo&?h4Ch-vX[OuA*6ld~&<}Bc7XphF=nvj5r&d]DZHUILfU~&evCET&RW`ex*aXWif4C$xz&B0~&/TAl_3ECr)NQ>$%@frRF?h1G~%&2LqT-])<@%4wWh,q<jw7;m~$&^'DYuL)T7}MN:S-&3(;H=~I9$Udhy$|&|?Gkq_:JP$Q~/TI#G2l$KJd{*pjow6i8~&>b|.fRcXW>P_^1PhQV~b_ASxQ>7nTe'9AR$n~-Fver;r(B$d(j<NF~$@i5Q|$DO2S23e`~~~~"
def low0 : List Nat := eval% b90List "~~~~~~~8Jc|*-<oPI-Ms~'CtS5*nfV2?:0~koPk8:JqQ?R4~~~~~~~~~"
def wild1 : List Nat := eval% b90List "$$yY678>e`ph<5`)rj_?N~$RrX7r?_fPow&z9<`N86K~$%=?mgOZO_A07OA]aKtY`~GAyuRT$v.mpgavG@;uMq~,@.*BX_kSE_)2fzQ?;-O~$[Ec=uRyJn5Xz#d?BT{V~4Sa0dTh@?Vk6]uc7G4W~$HZ:gTWZ+Q>L'k::ST9~)X23_dtt$EMizce;^A~4?Za/iYE<.-:KduB<~5rtsu7o15zNZIiiQ~$/S8rFIJ#XdWcO#~'rZ|hQE2=YVS1~39RK.N{.DYZ~LHU2k9:OJ~r%PVpcp~$/Pi#6~wx#~E"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
