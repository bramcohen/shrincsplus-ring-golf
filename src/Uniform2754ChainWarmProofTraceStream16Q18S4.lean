import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
def s : Setup := ⟨16,18,1,7925875661574088883918455,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~)wE*S=yLf,vJ%~.S<`XAdH.M*Dw~1*0D6>8[J?GV:~r,VS.DVWd/>~&5kta&&(cp~(W0&J8Cm"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "E8pb2|H@p'NL+T0iR.lPzXxBn[Iyx~3|XAI'{[4,^6DSqttD$]d&7h_M&w}~$$CI<sUcGf7QhT3ZkP:*?(S.)@Y%w~%d;mDBlOt*+Ld[gO{yCv_W=WsZ8D~'GEIy3d;r{5n=;.z}Wr0KJ9MMj`~'x8:awqIWgaR1+[,UAl[SHl9rx~',BNpnX:_ZbFZ<Y>G[a%JhRY9~%]7*zivJ9t|^;RC_{$+l|up?~$AHLl9i*m7I%Cf7*i2MAbk'~Sn*o}&k8B*aK1YbZWs}9O~3R%4Jcmk)LDS.T(B&}Qm~'&{aN,+g0SKBHs76>yy~ow?WQ@d@1pz+8MP2B~0>G#0,+)QgRWxII@~$UOpK])adJhc2?2~~~~"
private def l0 : List Nat := eval% b90List "~~~~~~~<R)e,7GoXP1$+~'}<_@AXi::Jy2~v8nC30gn>'i>~~~~~~~~~"
private def z1 : List Nat := eval% b90List "$<c2_mUK1A`T0@2>*ZK8x~$vNqlq24vm.N''xg2ho)c~$=.eWTdo^[A1YC*K/&+[|~Px[q)7g4cz*1a&k<qkT%~/S'vUAozZOW$l^X%iXE<~%#}^Q>LOoVs?W[#>>DFx~9KvGr{Qq(wp|jQV2NwO~$f?Ov6GLy7A<uk#KbRs~*{=#?sD^U57}Iu|X,P~8d#jpKRL`,(r.,E<5~:@V4VCo*+S1i9iUi~$AVBr'l`>YDi&C2~(V|ZD|M5XMqrS~63:$u.zXf8d~Q=ldQ/ckp~xJ}V,WG~$65:a^~zns~F"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "1$rk8PORBiHLQ1s^&FRfw,fIKi#a~%BjO8zTYa2$[,$d8vj._xDGJcY?p~)8rww.)?d,V+p1#7897|gq6l;C^~&e9sW)EkTD<5Cl:iN}]'EtmI:9~$,{/^?q)GNe#tUb^x4**J<;WU~6S^0G,{+#)H0]/X{O?^7Sg]~%Hy%S2Cus4D6<Ny]_wBB1C~8^&Wt,:T#QVmug;b0a+8~$QF_/Lnbbh55H;&XI,t~*=YxM@@h^G=3JbG:q~~~~~~~~~"
private def l1 : List Nat := eval% b90List ")etbP,+eO>.rBt~*%[lM]4_3*%6Qy~+:0Ml)O>Z1LaZQ~,,YMqg;`9Z#4)5~,ECiCld>Ld&|)[~03//AmxI1$m5KI~,(]W`4+KVb/R:d~)xkVE;gnk@7Y9s~&g?CMu0jG8aojC~$4@)3R7UV.ZvXL~~~~~~~~~"
private def z2 : List Nat := eval% b90List "Hpb<v5vNc+=Z$B$}P?TY~FV`(T'o%uYD*[C:]9lpj~3CLb8W)bizpj[CWIJ2MR~'Se1``p<BIy0_>gr.,(0~tb/H}ApEh3$9a/*^=+z~.irCvbO,9&j3a`|eptk~$$15*CTB_{vERv)NAfN~(pdqUwLxf.X'<j:FXM~:ARF?K=0f0S|a5rPO~V%Y%{_W*gIE1wf'b~T'VFQsFGGe>vCEI~&wX5(ELTv)jwJs~:Jit1986Qs1R~$.UruA5;]PN~&jSc5ezCf~,Hja##1~4<hjK~5N.~."
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "$V5B6Q%K)((UB6CF$S0d?.{W]<]~7Bq)(<6Ehm}g=jg4g_l.pv_I[B~]2lnpdd+:&sIp.:S5fa4(;g*C~L$efA;5,rpbKF]ifE8@P?W_L~2Snj_o9yKNj*U$,8Vdw%8(7~&A^sj'xS:`'Ue@=F{Y9]#K~SIcQuYL7uJ.H22r4;#}&~(X3<94Y}KS/3{gSC@C,~PS,X47WD;YFnZ_L75~%wsWDn<,v#,}R;BW~~~~~~~~~"
private def l2 : List Nat := eval% b90List "I81jd#_Z:1j<Gy~E'giKq8'4#Cea_~>Q{Q<y]TJ'SQ`N~=p?'J2`M19i7'l~;qL=`3tZyJK?b2~2r'=UM`G^u`Fmd~1Y[,N|#2VZh<iM~*h.M#.53rD&vF:~&S?WL,f|4|;iqN~$'UL|PE8*Jnn^w~~~~~~~~~"
private def z3 : List Nat := eval% b90List "$S@fHnM=E>`eIY<#?u0i~bv`V*yiJv2BUts[?fEE~)0zKXUl,oOr]KYY}sz=~]$WJ.C;D@]&QoMfk(@~+[s_KcHx*PSHyF:Q|a~$/e0]DHIM&:^jbb%9H~,Ipt;&bSr(,MDe,Jr~Z@bojqkDu|EX7nGA~%@r[m[>.PZ/GoIP$~(6+W5#/V?m@$RuJ~'|)kc'4}WJthf5~HQ*hzd'fA$?[~%D2pWPQKNDJ~.U|;GLOo(~G|>Q2JC~$$<G's~$iAQ~$x~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "17>|/>eInZ.5o<@WT6*<G+>`P~$wEADH10Vua#4<n7+.'`G}cx|~(dExT>S'5p,p,aZ[#Q.8c79j~'5)(06|.E2UH(22&'pi{[6,~$VJecyFZ6,=xj0|B')D)t#~DpzJ(?TeQQWjqJW5G4>0~(Fr+U];_H^h/pVzy8_(~^|1*{C5f?60$QcbLk~(@YTyV:Wdt);ZqCv~BlV).Hy,5&Vp4z~~~~~~~~~"
private def l3 : List Nat := eval% b90List "E>p;FNgFIq?#AO~CvLDIZIrUQ5UTo~=@88.A+iZjK>'Z~AwHL#c[}h`S/K@~8`,?(C?t3ne&ma~5{{0JOGn||K8R}~+Tnf,j?'(l8^E^~)>0yv9*KSZ`a52~%b$]?7j.^g89W>~%'Y.ik7??%b?*~~~~~~~~~"
private def z4 : List Nat := eval% b90List "np0)qCUzimCm44OwA;~8SAR:N>gb+D6'%Nx;S~$>7JO}TaK*tV@A=_%R~)cRtYLsD[ch;)7yz5~t8()8hK%$O8`WP4_~.=s[FdAf+a,>^6/j~zey8mSm7KuMU_`L~(Zh},$r_nL6OtGO~;k_melt}qV4a6%~U5OZYtW0fGKyY~Q6nr%<|]%F.'~&f'&ttr+N%'~9QL7{*xQ7~$*C4lIwz~&beRu.~,<yI~47~%~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "$?%T|++(8jiQneXyvFmQdb|U~4bVN_Wh<C1Bo/)VAj5k1%RJ~Tu>`fs^=v0Dy.&2/d,D>ku~F0lNbkz82kR/Wl4AY'Qb.~0).Q{UP}K'5$XQqnOa+E~%ajU2'`SiEPSC55*7ks~HwX}Sh<dYMpX)k$;B~'5qUY.)2yOvhy9`g~A[aq%wGVLeWVa.~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "D'JHRm]c4F,W?V~EZ^s}v`Dyh^jXH~Ct?sja8mI2h)nW~;UUWv[d)BpK&je~8's<.UZ[0nD4;6~.=/EB&%)S%w*F<~+/>{O3QE;Yye{3~%CJ8={1'J@X:Wh~&.e6;brdcr3><~5[zyki3Ms7h~~~~~~~~~"
private def z5 : List Nat := eval% b90List "8,.Juwby8(7|9U}Uo~'^*F+&[DuvOy):Xb0~9H%(9GQ57O|g?O[3~l+5,(wc0U6_puUK~*qrYkoB{K#;:RUo~$+:'Cf:&I?z<Y%r~4:veTp?_rS5%p4~%s>jV+LpYyXGVL~(/:wAP^*<y$9]~'a]n1Gn?^6_w~'>i]wnb/#go~CR%p#NaI@~%&@57YYD~,,C>iI~B}Uu~re~&~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end WarmCore.Intake.Light.Stream.Stream16Q18
