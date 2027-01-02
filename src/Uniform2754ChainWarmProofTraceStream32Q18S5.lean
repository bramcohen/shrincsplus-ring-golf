import Uniform2754ChainWarmProofTraceStream32Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "CK_@VV[dhq7s*3xiv[Mn;Y<Z*u~'<ll*aP?rVO@:c)akVJt`5=k@/~08nSw{;f4q?eyEos/K7><5DJ/~+J8_FCdd3@g<0(pDnM2ugK5c~%yiuWkP'.K;'aBtWFFNGMIk~_%U,Jja9'j}(x<ZVzsWgH~+widAt%|a;s'QpJ&0Kq8~$$+Mh0VAY3U#.j+5H,P~*i+0/eswy3uG0'+j*~Onw[ro>Y]n@DeTZ~~~~~~~~~"
private def l2 : List Nat := eval% b90List "Hp}c#<0r#R5`$m~KEHs4)*Vuj6i;*~IyVuh)@F/`n$/y~G^nBtu`>8OEuSj~9S(vZ>svC@k_;4~:v#Ez8OeDF&=.J~0Gc0B`:oVdPM]e~+FFi<y%m{itf6f~('4)sdH}xJvl$t~Bn(f)IS_6Ux1:~~~~~~~~~"
private def z3 : List Nat := eval% b90List "EC:9%@HaeFz;c0%Svbs~2QIJ&i^?|7>{F&OV?FW~$G$mVP5,99TPI$XVB>v~0::b}AW|jU&3&Vfh^+~$r:S)[ECz<BWD_0d]i~9kK_y[;qAbV|]ptSk~%&RS}r{qjMW''Uxyw~/hPAakoKnkIe;9FN~PoIVRjUm6q47Ubg~$/HoT=Y:/41RlOm~$){=;T10wX^5y(~*t^NTx<,$W(9~QEkPPV_LSl~%<^UC#.KZ~*g>LUFK~7GeBU~Ehc~J~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "%tiT5e5rR0/F0@Ygo5xTCS'El~H|1d@}WuJXQ@km.U);.kKnhE~$7KsEj&3:Y[g*UEq`,Hs&6{w~r)_=6RQ8h)T>R)+G)@.#c8~?m@ju&q@3Y&yo>>$fgrw+~)@L'CJAWVnSb1R{s_Bf[~}zrlcok&mlOLPFwMq[~.Cd*#Ue2n}?)B)7?B~vK]tQWnQ&WXJodv~'y%9Le,U`h+b@j~~~~~~~~~"
private def l3 : List Nat := eval% b90List "IzPbZE?@T.W9:^~N58E_:{ZwUihzM~Kp4xa&Q<j`ZsWB~Bn`O5ds?|(k6;h~?<d}y0fXp.C0N%~6o$:x'*:F1`dl4~2j'56<O(FWn0Gm~(ox#Ky&LG5qc2r~$'NrdWITyQ80+N~IrDP^XAb'L_u~~~~~~~~~"
private def z4 : List Nat := eval% b90List "5#zOPf[VIfG*XNOT_d~'_}DX28<@Q8hU?|'py~=f:dP_j`^HCt[Ng3@~$KE/y,*fw8&;}X^h;~4k>/#cN]<V|LYpgs~%4%xvWjHxO3yu#)2~6>>$/plL?XOyST.~$9B=lX{Ci},un])~(RJd^[7Q'ZxH3<~.I%6f25A]}l9K~,Wo*cn^B3vg2~k<3t=SJLAs~'TU{I&F6|~8AIKDUE~j;1%F~$yhs~&I~%~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "<|'ToP@{o)_mB=vPIVKWx`U~&WC#>.*1{0/lD(qO1IM/+q#~.L6+@PLx>|TWAs8^)L'}=0~*;^K`MXlphVs<d0a5/,4W~%UUXlRF#[=fhM?nhG&s,~VDP%n)ZtNC;2k`X#&E~*h7+).UJR}_Nua.[%~s/3&dq@@UispFJQ~(a=YQvG|QSBU=x~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "O3(Ob=NAmZ5#3q~RhRaisrYZnC6iG~FsdTh{%q:++voS~=39s}yxx;()3Vl~;R0t[5gEOZV`f:~4?ekE{&iCT;`MY~*eCu6SNjt+WBcT~$K<B5`iYb$^F`m~_{X1xROj_+;P~&fm]dU|qZel~~~~~~~~~"
private def z5 : List Nat := eval% b90List "'SgXDLSsuW3y,#55x~$&Tiyv)lG)ib;so4`~'hCM,bEf>^Pd]^=x~3]E*QBiPi*3*y%z~$tp17>gu;iu84NG~Fsr(1Mne(,K'6<~,Lv9d7{x&fSRG=~$U=Bk#}pKD|R96~$+,W}B=G,50*u~}{@HAgSei'I~vhmpP8$^Ox~)f&ph7kz?~JdT:7#(~$x|o),~)Zh#~4Y~%~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "%I*UXk&qw6$A+cM7RW>wUJ~BlGlCiTva3wVrC$j=VZm<~$$&+9wBc4m{8]iwoj;SvM~chKG]b^G9Cz'M:*,9P/~:1Ju%C,`.@Ja#%0C4f~'v_m9|iDQ8=[F{c|I~hQ(9a_B?QvL{Y'#~)96:k4v/q_pICW~~~~~~~~~~~"
private def l5 : List Nat := eval% b90List "FV94jw6?%cnk5d~B'#ILgf>kVOyK5~@rO;hkDK6Tq35i~;Q`^KfM=8)z=RS~4(#w_YeK*>2n|J~*<P*58IR3OKm|7~$L9X/&|riKr?zh~g:/HT/hwfD&i~(drI9.l2E;A~D<PRK8LW%~~~~~~~~~"
def wild6 : List Nat := eval% b90List "z)f^@|f|1#;Krko~6G54b@JsX]V5=kX~$3y;;CaPV%7WCEe~=VlSHvzNydK>7z~47f?M>/Qe`f`+?~*>?.5<ESWgKH1W~$LHVeU:?K>Q[>l~h7KXlMgP(o;$~,HZd6>y@lM(~+Z{Xw6SzoA~*vjg[CF|W~_%<d:qE~&gjp}(~4h[u~^)~&~%~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q18
