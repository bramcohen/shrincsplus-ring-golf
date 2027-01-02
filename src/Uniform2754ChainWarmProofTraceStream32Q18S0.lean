import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,18,1,9900206370836513681627255,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~)`.Kt=Z_I25vt~G$G0nbCGis+}~'M,DovCC0GW0M~/7&LY$fz1c505~+5o>+/&z^Swe_~_CLJ{'GcVl#]~%nu*s)|v&Eg~+S'Oh&tif~3,]ORH^~1A93W"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "+|Fc.:vL]v{K2Fyx{F2(>s&%UJ}%7~&;|QerOYo#(n)9maA%MT8}cOLqO/=~/[>&p^,Xtz9/[_*TXq[4QRt|a@A=~6Kb%7*E<iinh3ku1uDF0h74N2{4~3|+r:n@/x(F_c'|I>C+pORPX&A~,zU}oRR|I;1aifHFAO,}0?>sx~';U:=E4z)>@M+k&3'}VngOHc~$G4lnh/PT?J;Ti_sD}l&^`g~CQcVqFABezj^e5:XG7`62~)`oUE23j&$w3#<d*_8&#~$+w`(>zk.-pqBP(4H;;~0)6-T*^Oa=#*qd7i{~$DzzOtpPcfSSB2G-~-5G8,or+qe'HU^~~~~~"
def low0 : List Nat := eval% b90List "Dnw9xOGW$5bA]~~~8Tp|#92H&2'X,~$/EsG<SP9_@&=?~MdLdLJ>V%U[&B~Q&+_&n-MXwYcP~/S3u]BB:;Ddr.~>(v}LdG_@hg^;~1y+>zYED11-`'~~~~~~~~~"
def wild1 : List Nat := eval% b90List "YZg5NkH-wjd2?g*v&A+m~z?UXuF;+o|[2yQV)mGyf~`sEE(Q+@|ONHa8f^.xh{~<9}_Qi;q.+MC]7k5wJNJ~)o$7jY%.U`T-BPynUL;:~$:^C4ZPr;13uk?iXV5Rt~1TW8To=]oY0B8uhIVoO~$;Y$gi'|+RQdHr{yv8'~)P?&*hp0?/SfZcb89N~5{#;ZT]49?k]H_UUa~9h/bwsIY|CnW92X1~$_C_E3GhEC:TUg=~+U:?07Lp7]^Z+~E?:$s8BRLnu~$1qmek$/5y~%[1[*f$<~',`EDZ~&}F$~$o"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
