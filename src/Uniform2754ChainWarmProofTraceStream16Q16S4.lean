import Uniform2754ChainWarmProofTraceStream16Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "[l6#@%n8?Hidea+:/wT:^zx~*lb$4I@7<&zY8P7xuxe1w0P~9@|i'n3Ay?Xbx]3OOGk'}Y~1-1II?8d_IxC-]yyi2|tq~'I`q(r>nrf#z6I_yW{qp~qUFyk'^/{:@(y7VM(L~-Ara8Z[26[9&El%W*~}n>Q?G2ZL[{`2zq~)(]P,KV8>1vFr+~~~~~~~~"
def low4 : List Nat := eval% b90List "+xXQ}u[Sw_55n)~-Km?&`Nj?/C)Z,~*en1BCW=qO)Riy~(>-l@Ww_Oos&`t~'qRjPxHhoP9'0`~&@`xodtGzLpuRJ~$bpJ&}%.eTYgv5~[aQMx5NvC30v0~Wx|Cgt[H3L2J~%hy@v0GUIZ[~~~~~~~"
def wild5 : List Nat := eval% b90List "%[C[.VIKHJP*>Sd6D~WYW*)m_t79YiJGRE~%]'f[BOiXnW%qZJ.~+Zz:<GJ6^7DoJ]Z~}lN7Hgt*}x>WLO~18dQWHfH._U23]~%d]CM7W,Ipm66b~b[1nyFIZr1GeC~ok.6C>`q1/1y~Y5f3*/OU:kj~T>Qyz)u7j5~&->aW&*.-~07PrwE%~Kc]h^~yn%~$9~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
