import Uniform2754ChainWarmProofTraceStream32Q11S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "Y]qe2s7:{3C)B'Hrtw81e0NK~)Et#o(+Nd.@oqG].y4jNJ%'p~4:TSycR.sdhKDq,B7j^b?CI~*,ruf<?Ev.uj5dkp{{@rK;~$KEjI3(2ziLN'gBU.5`gC~32*BTSj]_UNJ|$hq4(;~$0Xk8M^nv6lb&[/Y2?~((;tXxM`m]h'v^x,~2c12FHFS2vo9qq~~~"
def low3 : List Nat := eval% b90List "`1@p{+kQTOkN6~zg46?K_peuz,G~$)74&seS+Z_tKC~%,+QW_U9[e/$TV~$lc:F785^.N;aX~$%+h%cQjyC0iN}~d;T|Tknqh7_h.~:^G10cCJ,xjKv~whYcxxQD%y33~$`oDVh1oy#.~~"
def wild4 : List Nat := eval% b90List "@2II1u55{K,q$%Q6~)xQ@%OLK8fUQL<Rt~F5G_fdsw*tmKeyl~$hs2LX2nr4%(^hi~:[wVpvU/nTockx~&f`]h,n@3QdJQg~zm;%^b#.xltu1~<+u2$El,X_j;k~};c;ZP}R#=*k~1l^Gv[f(i@3~/0(&#*AH^+~.hs0x++u"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
