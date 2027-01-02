import Uniform2754ChainWarmProofTraceStream16Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "$m9z[yo|EUs`Vsvu,f{WxJFk?f8~:xQJ_:a4>'bK.S;El#E'Mh6?PO~hlQA8?t?n}1npT6&KB;u@Ckg[~Vn^6{'%k.woic'lnH&'.tqYT~7X8bd?_)m%,d/yfdFG=<RSL~'kX[BM1mbs,/zN|Zebygxc~n7]rT:b[)|ef^,1Gu;iG~,@OTsO{1jQlyY>%qz&;~up#tnIFiG>2>8*4]M~(lpE5{/t&T<Fqg_1~~~~~~~~~~"
def low2 : List Nat := eval% b90List "dW:>c&>AJH_PVI~h8'>H#CW}%Xpwj~^1XReq;<k5>h'u~Owe{s/0am'r?t]~R#`UfX|+7FrB;^~CCtY>N<e1}s{?%~<C1$hZF(zhVN1j~3|aP</}x9D8,K%~+.6JLo+=)vwE`G~%Na5Yrnj8#e3QP~~~~~~~~~~"
def wild3 : List Nat := eval% b90List "&?IC{{'`mi8mDS&F+%9{~$Q2Jj+u6,3a#O,$<{ln:~1M?2TP7&Bg}<Eutj,A/~$Ft8[oEL?U1EN%uvmJf~7*qD+n0cKuZWK*{,@=~%PlMT=J$z450x#l;mu~8q(0bNf:}t+9<JpJf~$C9_5*&@8G|=g?}_'~(1;{}pc<%60,vVc|~/Tq9SzJhV=t5QP=~/.07vu0|,4L{E6~$%817/PGiKB_/~)dH9nm#585R~FrYa3(H=G~$X{c&:Gk~'|S*gI~/Sre~6a~%~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
