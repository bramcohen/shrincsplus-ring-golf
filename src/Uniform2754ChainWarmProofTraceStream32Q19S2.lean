import Uniform2754ChainWarmProofTraceStream32Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "HAuZR94,iD%Wc>m/9q.LV(l.d'~((h{f`_UB6Q?<EAr[#OsW`ZgNF~2gUl^Kl,;y*,H#)l7xVL&,k2u~.bkV#{c``bB=>.}NybMrx@?}~&{fX=}:thDEXc`/8k7@/?:{~xFcgy3L/Q5Tpi6<bt4YAn~1jN|]_bKS/m_>IKoss+<~$b;SR}<YL]n|#Sp^+N#~2+L7>,$7Q.Ix*s:G)~{oY={bq2gD&mv*U~~~~~~~~~~"
private def l2 : List Nat := eval% b90List "n#1.k*8agNSco'~kc^<8?'=ovH<D3~hlOe/xP$M+KcO]~c7q20PdKWTJ^Xr~O4Iv*7oRxr8JZh~J]W.,n:x4asv?T~:Zfr(oJQ948awG~5sC2$F6h#l7=dn~*:Hmc0^or.(`>N~n@Dubq&@W+x(h~~~~~~~~~~"
private def z3 : List Nat := eval% b90List "ltkcZIgi&[{[T8&t^vW~CINLDK<wQ@colBKv?'<~&'X3>yKmKKn)7$G'?Bj~?)^&pEj74^X(]2}UCR~'/M>?[ykAQz`:Z|7D`~T1m5(=cnub^@*lT|,~'Q7QKKdIoosFEBq4R~=}{GExnY/t<DfjS)~$.33Bq:<'R[Z)cvM~%P^u>'j#$>E0r)%~%H#C7##^C#Xz`e~7cw+Bv*rg.<e~$Kq9'Hz/j7h~*QH&/m|uG~BS/bX%r~$)8J`0~%N0i~'$~%~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
