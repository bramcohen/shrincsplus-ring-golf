import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,17,1,4400205352908925007059617,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~~Za4C|YI@Pz<W~%49R^A?;sK5je~+WRPX=$[{_J~3p=FDXW0("
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "BTsEQBb^_]A3S:UCJ6Gm(t7IPhra/~2DwUJNMVG[U9Pwe)C$?RmM6imHwk`~s/Zj88_Q=sJr{B<bId6bC.bMS9@q~%7mY%`l]e_@tPD>KzupA>=h?;Wf2~&F=9Op8/b8rQYH^xliTY>yE3v#W~&T(IhRK{Ojb>W/{|&DJzK2k[VV~%eK+XiIOQ<B[?|C`7itK$soGk~$Yb'Yp%Mq}8*:D:@SU`NzVfq~f^k.Gm'_TdF$xQ1=t5_c4F~;sIlWD<i@H7wLR>5AZ$0*~)tHqts07P+iIWU_$L'_|~$V{]B&8`MGH:zpx9&hp~<|GC@14R%1*;8k1&S~&I4J`Sx+JKr;@)6o~Bn9i18]M=^&o10~~~"
def low0 : List Nat := eval% b90List "~~~~~~~~.csUq1xx+%t/S~)lNNt?3oAj(,>~~~~~~~~"
def wild1 : List Nat := eval% b90List "X4Kjy*iG0j,n`DtB|$Sa~sC|iNtFt(8BSZ'uIkHh+~XQOHc}wYw3vt.fZnuj6^~8bfbx:kYo1$)UZn.Q1FU~(?_T4;U@'%%)x0p_Tu:}~wLi:|>q^CeNOMY5aTEE~,s*Lw=q^oFb{PHL@CFS~l#l/>tO+(i_L7iWUhv~&_|tr(z.Sr}qtIz_;A~,P?Raq[xMa99Otp&S~.4mEn6h==Eg1&<w0~SdB't29%A>RW9d~$xD0UrIQCMxA>~(>v,h[WBE>C~._<7U9jU,~2ok00Dq~0mcq`~(3g"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
