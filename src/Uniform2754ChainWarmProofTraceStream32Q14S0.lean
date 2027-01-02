import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,14,1,1973034496424497208821206,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~'c+zf(wMIhHuL~$QCY8DJ1f'dju~$gBUTP}Z)]+"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List ")>xlx>A,O3oD=E.Y%x7DAxgGB>`p2~%&h#L`RgCh-|ykF*1ZGx[hnPpID)5~)mPdTVyG1pYdHBe]V&*P__oFLkz6~+9GPjHlX'^{rBz]Qsd8aehtdYbF~(EuwjQB_a3C{q6eb%W;B7Ns2sZ~%<GJ)1,{vck{l'sHj&YC1u)<^~aEnV(k5XVo[/=SH1@qm9`T<~0Nj'DROE(V@zAxa9;yaBGC~%6ZU;AE'JXO8H/KqW5gsF~;]a%FR9m-mS(<`[K+jb~%:3t^bU$C.#buGM4V)~0JHnKX0rO);'L,e'~Y[uyvBt1;^^'we~~"
def low0 : List Nat := eval% b90List "~~~~~~~~%1)H,%0hyST{'~:DBGU{YGRah_~~~~~"
def wild1 : List Nat := eval% b90List "$Pi^DNy5{AfE#s0RUCd$~%Dp/gKYj6;pPU9YwT{s_~$`<KuC7;_AlP@}*E<{/1~b,,hM;5?7HQe^Qh)qyg~3f2`^9G=P)]QgOkbZ?%~&*0IuzD1ue3TrRzgZ-6~F?yvhiIPkqs>bm9E,5~&)bEY'>xtH]9>IGIHW~2X6uo{#d5^JH&min0~O|qz8H${Bq9`}4pt~WiDYHtRx7;7c+Zx~$|+||zEJo7>Ztg~'O=d_OXKkt>2~)1D6m%qP8+~&q?B8C8I"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
