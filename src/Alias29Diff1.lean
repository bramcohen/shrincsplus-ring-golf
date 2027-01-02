import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T1
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
private abbrev L := SearchDiffProposal2752.level 18446798701602677395
private abbrev F := full 200
private abbrev C (a b : Nat) (x y z : List Nat) (m : Nat) := lev 18446798701602677395 a b x y z = true ∧ m < (F z).length
def tips := List.replicate 10 S
def v1 : List Nat := eval% L 0 9 63 tips tips []
theorem lev1 : C 0 9 tips tips v1 63 := by decide +kernel
def v2 : List Nat := eval% L 4 63 72 (F v1) (F v1) (ShrinkCostDiff2752.readB89 80 "(2dY9l;*o)_nE3(~cGNjy0W3>N[F:ZOS/W5FRj1A&BxjTR[>}rOcRVh(~n$/<w>%&66U<r'M0'w@'Q$qp|R#al.2kOjAZ*s&8gfjM1wnyoUIpVBptj(OYExLWr=$]v%~z~yxgcv&5DY/j=eDhQbrZtU]obf2UO>e]v(>HVc}u$V+C?9E5w*d4?fE:#7InrKH_epN2)BmRne)rrcmM2%2SHgEGj=Di#Ufk+uT'x1$vM#KI)hOK?bJZ%q.Sz`C6A?cD1YJQ+a$W^Y0)lr/mbnj_EUaDr5d.S17$yxxn'vp=zm8)s7Vs6w6PMC]<$j`a.6sg6H%~NTtb25c1>7tV_4H;R^vXCj/v1i'aXd/U3rk9/HM+6}5U~m:+q{wsR/]_=;EO(P(Q#EKXmkfQVO{AxWn+<rrG[QQTTcKI^]/PE'rXRyFyfnRI}V^@8H%rq7~Y{LBYElWIR$8haYK$xP6n{^8%)8h#P@I`e}K=AM")
theorem lev2 : C 4 63 (F v1) (F v1) v2 72 := by decide +kernel
def v3 : List Nat := eval% L 4 72 116 (F v2) (F v2) (ShrinkCostDiff2752.readB89 80 "]GJI/QjIvCJmzQW;ybu|.Y|wBYL}0{H#>^^uAC*D[9?RewXBl6k|M_p`a[Esj.}$9k0ho+f]JHP+/|~.na}tvaIFg0dy;5>2yOuG[&]?UMZaCV0|0cY5hT[i'k).s~Ur'ql]w?FYL`{^VgfTb:s3U[FS&g*C4~B)o;hjjjSNMZ[}nVa7?7[obc9GoUR^2FFi}dBTv_Rs:+:q'k>PcF=9{df}TMlgqW.E$v>#qY2/WDVy3UIUROc`FJsyN];5&I4>sXw.XvAZUghWy.Z<#cV^(trDRJ)T#kokTX}.nvmrnh+tbSYK@y:H>sGhZg8Vuh6fQ&<|n>3*[x25*J>Zb>V1?o}mhBvoyYvGos>H|KsH4j|)9h&y#yv:E(0^glJ(ipG@<z(*c>}R@@wreH_M'A`JrrL`f[.kc9qrBZ=@paw^_%tj'A?3q0oST67nSo*f&;mR`MP3m@V7@3$y$Fnu40te>_pG*r53+6:<(fc>e&R:D%WZBV8y)CkH<d?79DvZ$1cF>#I.yIG&$lzA9udlf|h1v=P/Jrze2<")
theorem lev3 : C 4 72 (F v2) (F v2) v3 116 := by decide +kernel
def v4 : List Nat := eval% L 5 116 206 (F v3) (F v3) []
theorem lev4 : C 5 116 (F v3) (F v3) v4 206 := by decide +kernel
def v5 : List Nat := eval% L 6 206 407 (F v4) (F v4) []
theorem lev5 : C 6 206 (F v4) (F v4) v5 413 := by decide +kernel
def v6 : List Nat := eval% L 7 413 615 (F v5) (F v5) []
theorem lev6 : C 7 413 (F v5) (F v5) v6 990 := by decide +kernel
def v7 : List Nat := eval% L 9 990 710 (F v6) (F v6) []
theorem lev7 : C 9 990 (F v6) (F v6) v7 1534 := by decide +kernel
def v8 : List Nat := eval% L 8 1534 1060 (F v7) (F v7) []
theorem lev8 : C 8 1534 (F v7) (F v7) v8 8298 := by decide +kernel
def v9 : List Nat := eval% L 0 9 72 tips tips []
theorem lev9 : C 0 9 tips tips v9 72 := by decide +kernel
def v10 : List Nat := eval% L 4 72 116 (F v9) (F v9) (ShrinkCostDiff2752.readB89 80 ">ooN)wED}g}>2l.mT+rQx<K3A_bqN3DNiC7^@bOX#D4Q_~F_X(#SV|k(}Yo)Y*lCpr=w%u+x`xYKP=X+l^uF84_;R7&b;CKM0K9n/TlDuX:t(ud;W%:h0E>j%1ed7j*LmjK?8E%_#p)?i4[$^@/3/TKkg5oFN5H9hC4e|KarKzqt@6.V}CkAmJK&*$+V<A#w9+V<tms&H6//y`oswHf7Jh`n8J(s<{|?N_KuL|3I2]E.jRM7n3|Pd=4J{$X+$1pL`oEG{rZMt=Px4N@+tRz7N;;0flqaPRH~W[XV$djx?BO4W%+r1;q2HZdetaXp?vfZtC+=MaIWmhED[?^K*0{:<DmFm;DV(iKiUQkEqgywjko3{zTpH^/FU9I7}}SjPJtxebqdlX@Wazp5tgIrwzX:5c_25ZDM%m.~2Jxis%j:Fy%@i]32Ti^(<2Fs+^}XAvxe|i1Q~Lr{}5GD5xKxzfY&CU%w)(Q`L4pUt^Etyuzf8=$&$}OJ_OJ;XoVak_W~#XWVL(uHh@mE+|T$%b*GVXR")
theorem lev10 : C 4 72 (F v9) (F v9) v10 116 := by decide +kernel
def v11 : List Nat := eval% L 5 116 206 (F v10) (F v10) []
theorem lev11 : C 5 116 (F v10) (F v10) v11 206 := by decide +kernel
def v12 : List Nat := eval% L 6 206 407 (F v11) (F v11) []
theorem lev12 : C 6 206 (F v11) (F v11) v12 413 := by decide +kernel
def v13 : List Nat := eval% L 7 413 615 (F v5) (F v12) []
theorem lev13 : C 7 413 (F v5) (F v12) v13 990 := by decide +kernel
def v14 : List Nat := eval% L 9 990 710 (F v6) (F v13) []
theorem lev14 : C 9 990 (F v6) (F v13) v14 1534 := by decide +kernel
def v15 : List Nat := eval% L 8 1534 1060 (F v7) (F v14) []
theorem lev15 : C 8 1534 (F v7) (F v14) v15 8298 := by decide +kernel
def J : Jn := ⟨6,8298,406732584240120397706884074318359686830,281814411383153,281814411383178,18446739670360424861,18446744073743187025,20605052599834587222,24599208206534403669⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (F v8) (F v15) = true := by decide +kernel
theorem fee : (24599208206534403669+1099511627777)*10^10 ≤ pwL 18446798701602677371 16 37364 * 11938438556 := by decide +kernel
#print axioms root
#print axioms fee
end Alias29.SearchCost.T1
