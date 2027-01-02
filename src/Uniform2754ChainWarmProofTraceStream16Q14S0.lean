import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,14,1,1076235633916505472714514,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~~&S;m[D6:BqfEc"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "3iqf'6mOe$9ez|<[7$%jBgH8rR1m]~*=InQ?1`{2)pM@p?wW6/_2P{;P6CC~F6fe:{WE/`vm+Mt)8^.J;7[}bhSu~o#lJ5K/+lUqhtw]@l3q7#0cC2YT~$%Y3h>:>J+o,tKCBV9rJdwjicZf~p4_DNfkh/+.+D*]}W<R6$Kc,8~Ok9@k8]R5esBTPj41(,31U+X~6NJOKRzuf(}So/eIK4].#ei~)D(o@{hxSnYQBy#Dn]({H5~$Uu1f7(-s(ed>d{aw>]v>~<gg<O`B&C9kd>[r5*Q+~&G+^5Oh#<O5XG2)nzv~>_4cPQn:I&nI89}R~$RtX.*[th*Tpzsv~"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "%R*I0i/5o'&`]>$>51j'~&lZ)'4=8wINeY0<U5mdv~%UA-HZYWNrIZ>n{Rc'f0~$#wG.Vtocq(&JX6iSV`&~:AdCfWzaut<TGHV?BL'~'))@PkccqUM/=u&cJ|<~Nfh34TzccN@{T%^xG@~&QiDe4'Kh}?9pOef<r~39VP&x]N_[fgxc?|P~M<&0Uf]w4[S9`},d~P/A<--@+4Y$37zh~$H@oDdwelX5=Uo~%b`92'9yW9c,~&-i9jicO/z~$_=[Rdqv"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
