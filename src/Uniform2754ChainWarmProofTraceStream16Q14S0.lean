import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,14,1,1076235633916505472714514,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~~'&u&wmpKF8ST4"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List ":xR|Y%{$qYdTq4N>7v_f1j1Y.}ugT~,{WQxX&(VVGI:duFJ]tL+{EQ<Wh,7~S[<<X8Tg4T`dGFNDQ$+qP38jq2zp~$/>8UzW#*0%fI1><V7LvFDB:#q%F~$EKHJkl]NA[j$_q1U[+3kk$t/@G~$.]0ACDH%g##.Wsp+jC7H]U*FQ~^vY#&Y:@t.HZwH1sm/i^gTS3~<v0OA&oMZ&eyqknQ=:/<i0r~+'V%D)[c(bi*q.LJ.&X{0^~$z81vsSyOVm>+$|%_G)5z~COX#??MvJQ5iCdlSnJK~'.$:ZUW>V%0oC52+VW~DcaGZ;[]c6.M>{Jd~$kL?TAp^.'D[n=k~"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "&.`Ze?Juk<'[mKO:w2+D~'cx=6PQ^9brvP/0frpA/~&2^SM$|9%cS=p{%4{Rty~$:49PqSA|J2$_'6|M'j>~@T1SNcg;?JZc{Dh^fbq~'{^T*St0&%{p=M/)NYv~XtE>?|pm2,y7%)tTJ|~':j<qUT11>U]*7c*?I~7JJx6GyNb+8}%;h;q~U}@S,|IUR9PP>i%v~XjHKq<0pWG3xHVp~$]YSoW5f_sd:H_~&'Cdyei_AMic~&L$|];@bL&~$k^^o?{]"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
