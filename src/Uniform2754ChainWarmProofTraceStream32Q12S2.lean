import Uniform2754ChainWarmProofTraceStream32Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "+B8pZvLRku=vGXc>1JXbp=>?Bl~yz]cGW;H*H[h@}>+0E-.L3RBp~%IbbyV7t@e]EA|_|>VmNX-ORg~$.iJaSvD,)t$6=Db->&B<'Ql~9I[8>&YG9Mp#3>L]myC{&P~%x8$*U-$4ck,2VRAum]Qd~9W`T+540gz;SjbXBgD^~$?JANDSl6+2{oQYPu&~'hq@PzhR8Ag+MUOa~.R)|Ws^I'zeV/O~~~"
def low2 : List Nat := eval% b90List "FKx'd.1zfGtfq~KoJi?XYZ>=gy0~R:JM+$o7KliOw~a*/P2Lnnw%'_|~$J'JK_v6majZwZ~$a7rY;j%QEZ/M$~h?F+RehSyRL5%~Z-,D|E6ukb2Rt~1C,nE&HAb]-v}~$2_pJi-6>6h+]~~~"
def wild3 : List Nat := eval% b90List "&]5Aw{sxh|U&a8,D@6~$R]g.L6aBFCbj*:V4w~/:U)bdB@04$*L<a2g~$.qgVs#eO|pza'Dl-~2NOY_Z6JP#1:So+0~%%h1Lsg%S_t^@--k~4*D=6be=^g)E9iH~$,rXKMVKtN}z+8r~'Ehv'TsuwERtf/~-ZRbxWg3,W0]V~+n75Zt:PPv[q~47)j^cza,1~2&.=Q;{8"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
