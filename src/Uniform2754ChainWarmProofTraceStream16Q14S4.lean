import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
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
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "*_G{%_i[<ZF3MQ7/SPb7#p$}Iyi6~$;V$,=8xA:cm*y4huq[+LD=0}dV?~&)8AsYbR_dInFyJl,`G0(Q=xPB}~$K%0l4$9JG[%*`(q63{'vuzNBN~@i}]*dib:I|0iq#Tp.Sy..eh~&vZZR&0#<22Pv>G@Yd_TqA^~Cq=B.WGnbZvs,k|d}n}?4~%(DXOq;*90zt>%t.n5]t~+Z_GOelE3l/gx[Kyi0~=`beFXS6XSIoKK>Q~~~~~"
private def l1 : List Nat := eval% b90List "%'t&6^(s$a3Ac~~(k:D}GUiFIHo(~3<`Sm(e=1?,(.~9i_ngA'rp;%ZK~,us+Ls|5dycfB~<g[5z1f+$c#t:~=8q9CgIzJ{Qv`~C^Zdv[gKyFIXN~,|`z:lH2Z`Y`Z~~~~~"
private def z2 : List Nat := eval% b90List "sa1g7PaY/Kva25jb:]}~l_{f'{$21cMs[VI`cDV~B}O<iU2(|v,Gs>Ea30$~,+hnZIvW.vj|dMw1c.M~$kLI;kW)TtvB#(KXcN0~9RLUqLJ*c[KNep.^OV~%$mm>,pn<?fL|@K;Zj~/^s(Nxsr%a}DeLp0Y~PA=&(.5W.*vSamnl~$,W|*O]e#mcD0?4Z~$&J$PuU{e;,md`S~&rR`]#Z[j/#ax~,bdoK}.`(sD~2^IiRY=;s~.+li@+y"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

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
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "(fw$VrpZaR^@&y_[}XI>d5^B3~hJC_<uZI{V5egVHCOx7VwOlA~%*IqQCsPSDYmD`)t`'i*3O)^~$66/h/Am9gsD$c,>nnwpP't~B:E'a*:<+g?^yEdiE5^,k~(5{U:z,N2YYSMe<}OyJr~YR{hCgdq8x+FH`xQT?~'EP0t@rq0=]TbM:rQ~;)P}8z}k&{M7xi4~xfZql}yUYgh`q~~~~~"
private def l3 : List Nat := eval% b90List "&(Xrf0tz[3uju<~&9QeaETn6Tto+_~%fVyn$;rO#2#S@~&%USij+cvWiN@9~$kWlp_;B2ko;e(~$W6J3[yw=XFd])~$/Gc'*lLImcRcH~KaZK2l.AHvDmv~.IMuBHRU33>5)~'g,7E2.3Qywf~~~~~"
private def z4 : List Nat := eval% b90List "$K;;sP}z=<>M30NyFJ~Ef_:E#2[9n=|)`&^w~$}w/%hK1Vm5mv4@O`~,nKQ89h'bQ%`Lr<@~$@jn<0I]c(xyIKVT~3CO10lcZ%q,65e3~$K]fpxWD]z}SMKK~+b*[TX?@oNG)2q~Mb'6flTmi$*=D~o&6.hqvX:#<g~eoI_SpG:4o$~%g7Q:CXShl~)xw*<E`(~.Y:B#%~*F0c"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "O>]wm+#1`H?8vCYtXp1muM[~(`$kY*E|I>]Z8LMpdHyMF^1~3IrgB%mu+|S&8mM.W?_XJ1~+Mlifjn?SG*v/IES7%UL<~%:p^K:9pXHL60XFz9z]N~DT.8::w4vPmqsCVp(o~&T0qNiP5Af.[LbydO~<8T@)zG.Eu&&98D~$8hg&1@QyadZVO~~~~~~"
private def l4 : List Nat := eval% b90List "&?M_8i6]dbI8i]~%{nc^[sG]SG)X0~%}I1uH{Lt8yPGr~&,C[nQ|n`/IU#V~$XEb_j_bTO8Vws~$C*]N,y_x<&_g8~c_IN@2:W/igZ2~,ub0;b)p,*WCX~.&(3ekOr:mjA~G8iW.8tjqs~~~~~"
private def z5 : List Nat := eval% b90List "B6TGvEo?hUx5[Gbo~)Ln|]BX$t*TaRwtp~?i^G^N(p{}Bv9*Z~$#PJV%'lF('1T;2~/@^}2Wc6uVAm@%~%Yi@I$,*glP34N~n+)FDq:(W3FHT~.WfET%UMl/Fx%~0Y&N`xV7/zzP~))w&/HAHa,0~(@Hpi:D1D_~7|{(TkJ8~VL>CNw~qndZ~YH"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end WarmCore.Intake.Light.Stream.Stream16Q14
