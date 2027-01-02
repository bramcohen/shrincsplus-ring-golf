import Uniform2754ChainWarmProofTraceStream16Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "l#.^Myf2lO`eIk0Exw5b{/RS+P~+stTp{<n*91]jR|6N(t*D?AT5X~;nVi6WTtIWMf]5dlH_kC/&V)Q~1>s6NVFM(&}r1iM)XN[#'x5Z~&]0Tlh=lQ#2iMbH]/;fCW8G~YolxJFxlq1O<K*M^AQ'Ke~)&VIF6)__sr(n|zEsea6~NbrW]S$zv_<*l}[?s0~%Ly$V+l^h[nsFsPa.~+xcDw%<vx.fBo?#~~~~~"
private def l2 : List Nat := eval% b90List "%6pBK7sa7Gbr:}~%S9wmv<5@]B9q%~%h5^;6YQ8u$)QZ~%p:GF56[)7<d5.~%AX>OC_HJdQV'g~$Tv1[%w;PI,tZS~$@mbO2p|G_ye&%~dLZOFoGqfJ/ay~K@P#iRmocLw&s~%?n5Iy'+pfXG'~~~~~"
private def z3 : List Nat := eval% b90List "%yOSCbv1jC>=O`71yPJ~$@N,3SC}iqC/*.EXGRt~/.flI/6o1`bb0JyM7}~$+)jP|ULB]FeHaXkTA~2v&rHy;Y[P4PsJtw2~$z,9Yq:0{2*W)Q,Lp~4<G2$U<lN?_#xQZT~$']Vp+sRm`^T_6QE~&}j9''?;UE1RC,X~+s1a:dY5i?{4/<~+=:|4'C?{OU>;~C0ji|Y7|JWf~s_+WVFs)J~$Boxxl.7~xB:ki"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
