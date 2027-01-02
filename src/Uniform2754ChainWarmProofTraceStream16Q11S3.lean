import Uniform2754ChainWarmProofTraceStream16Q11S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "%_]hRru2[q>g+Z=6NNa%o3u:l~@XVl6Uf5PK^v*.9GmL3fokqp~nXu&L{///9i(tS6*]&S2E0B~EDZ'6<}b7ypuOBvY6chL++~*%o)UaY0m{^enUGm1f(%*~qo)q9DS9%^an0=xRM(k~)$Y:XS[?t93+K3iQSx~?gH2WkHo?QYp=e=,~yX9/.xqVExe=5^~~~"
def low3 : List Nat := eval% b90List ",TGv1aBaIj6.,~2S3l1k)O>jpRq~35/`A)E{Ppagh~9C]9k`vdK/7kt~RibOfeSEwv;48~^NqjIRWzGmfnu~EYrB%b,`9`D*?~1Bm1Ci1(3dmlU~qE7a+TqDyKKK~*p8%,>`LNb`~~"
def wild4 : List Nat := eval% b90List "$Be`aoW3,dq.Cg<oO~A|nz)#8o$Y%Qy?XY~$b.P8nbMK6{m6H<(~*t[8yN?A<y}m;d%~$)}adgkb'u=y4pd~1+A[iM5+Zl]cII~$S{3.Xj#^|tthS~8$9deuKk3%)[x~$0XjAq1/V}_3r~dEKUsSWCY.a~VxyIS1(iM(~UAJXZ^eX"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
