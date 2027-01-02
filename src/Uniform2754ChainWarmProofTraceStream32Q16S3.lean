import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
def s : Setup := ⟨32,16,1,3914122112914903339345742,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~&NCP,r}hv&BYb~0YR4Iq)K2jDfB~);pu,*bJDANu.~%]Kz*kf),r]?~(SFvObN@f7~(Jfb48T{"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List ".GCiu:AQO/sfw#o&E(5>Y5834uivJ~&XQ`f=$hM:%|[[MiNGW2vSyTQcjY{~0jPaVD(*_Eo2*,q1u@h=<Hd1aVlk~5I,'dS_z;`0b3&<{Zj5+k>oPW8P~11y[LjEI}LhO_A5S<[:6x.bdL4~)WDdaxHx?D1h9(o&^5hXDt{Zo~%Dg]dX^ME==9uK&Ji2]Gz<sS~^,kDA(LchK/@+g&z6WFI%q~/w7a;B8r}Pe=T*3WnfHU9~$xS[zc_rv^xuzB5*P7a+~9r4KGIAaLKv&?xHPnK~%0l<'|tn<?)5Z<_j9~26a[Z)i@$umpl+H~d$,3HQ|zIw4n:~~~"
private def l0 : List Nat := eval% b90List "~~~~~~~2Fp{`#<;Sle>9~&1G`RH[%r6kCp~CP&^]M.nP:RY~~~~~~~"
private def z1 : List Nat := eval% b90List "1D59?HSH4;v@/U#bv]c*~9*l9ptfcEzjhKj$LQ*Fs~2pjcp;rt2brc.*=^NHRI~)1Ivj9HN[vZbq#,CtCzz~$_qzi{gJZ:0uqJrkv4#h~?<F0Ydyab1/#UZ#JCzl~&O2T.0j5`r`q`/qU$1@~?)sXR}:,rzSe9)he*W~$S@[29*2J0&AUdk|hH~'G6%b+eIGTui3)<y?~(2/c>TrDwzUT3VzD~=0k_PVO;JE{6Ar~$%^u{^X${sP%}~%e=vMseG7=e~'x6RVR3h'~(OfiZty~%nw7z"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "%^4)bZbk[Pj<;'KqqHi$uEHm']s}~Gx;b)_Zr?@7<H#|M{xX[)8Is/Be~{ZFtdghP[KOn$cDptO8H/|/$FE~SG3&F4l5.2gF]*a#Q=%|vSw5F~0|oN&ignNV8Q(PBXfGC'a`up~%74J,Iu|s3oOCB(;](6'p;=~;/QLcyFZb|_sZ4Z$]egwY~${1b5hoekP9hkQ+`RTNV~/01*v<'5x}'lj[{wY1~R8a&2YE_CwO(46N&~~~~~~~"
private def l1 : List Nat := eval% b90List "&F/)f+Sa_m:Z6A~&7R,N|`#_IViGx~&;::ikHC'hVFSe~&^5*Hm'NqK^Ar7~&pX=#pz]s]6r$Q~(HZMy;wY7R:J4^~%s/RC933fR7%p=~%Obo2jP5l18^|3~$COEAV'A8:zknC~Q5QLpP7]}z9ea~~~~~~~"
private def z2 : List Nat := eval% b90List "%Z3U<D9_oE9MoZKL5f3o~$y1<K[Arpb+}OAH2v:p&~`9{;qK'y.#d{ozgKpBG~4F$;m9W92G8Sb^<3@%Y~&5sC1N`jp=TExcWxsUJ~JJ_>5*p1g&VZd06OaG~&Z43O;%M8Q<9Ni1V[$~8mL5[eeXFNqdPECwr~t;A+IobVzcH#*|)7~$|k:6(RHRZwI=+a.~$s[>9o6ZLsU<)c)~.Fe?Fg*lAo<QY~No((wBgY<x%~$Jzp_h,ARn~%xz`Se&W~&b|TWU~%1:k"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List ";'6<$<EUTsGwZ8?K}g4;0e?W?h~%|%{c3shJtr]pLbOf.8owkBn8n~+5'A(&E__)S2<|P1=&2P%W}(@~(&REbV^+V.tT:4^(HdrOuaNj~$T`gA7m7bA8FbU^gKY#IK]#~>;?=Y8KRfxBgdnTTmjC,;~&K5F&Q+x,<6*J/Se?1{?~A);lA|u'*FJ3K6YZq[~%(B)DsB6I_Y96b+1q~,K_mQNcB]=m)_vi~~~~~~~"
private def l2 : List Nat := eval% b90List "4NrN]j?[nnOnut~4$eF4W)TZs;@@6~/AvEtJ^vN/4]J?~,cEntVAIIKoh,*~/>^O7)=(4`*VB0~)M,M{H31wf$q|b~(Sh{993,V(*DGk~&0}Q8[z?x%}`F,~$OY`<Vvt,^%?69~Al$`5BZ|M|J+x~~~~~~~"
private def z3 : List Nat := eval% b90List "(vHL8KQaCNa13zm7<+X~%TnYzlm=hT_hl|gY<}[~9<u&u69mgt^?[47]]?~%(D`I(cwf#8pGM:Wca~?yMc)>uVcQY(9PqpM~&`1Hi5#shUW5G4r@4~BQUPlPvbmxukR4{v~${j=/AtvQi8HpWj)~*RlStkYe0rMiHy6~5'oxbaUU8;3_=;~3p)SHi:@8WHOB~||t*3xmW?^]~',),VA+tWp~0AV9Yyd4~=Ggzcz~D+@|~6k"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "$z[Jx?:vhqO@8P/c7HD=dnmT#~;t}>J$o5Ah`QvB(l'p(|5KvI~hYE+kE'|?yRc&Z(?ria56Jf~O#<mlusjLTpPcT6Q{{ug3|~1[s)?,]v'@$p*}r_g{v8<~%aQr6m+dq@*a$vXNuQYG~D3>^8<0+(+q`8;E[|h~&0Y_*.C9wDUT(1%=7~8BJ/NjXV]n(*y)L~fygXa`iCs#=}E~~~~~~~"
private def l3 : List Nat := eval% b90List "4Z/WV=($%#wZ7o~5sSh?|b8X{Cu#u~0tE]+'LykM/,V_~.:NH[W&NK%pJs?~,Wvx;Yb7UIR'#J~(u{/k]lL2hMLn^~'Ao3@W85aR+&Xc~%KO]_=KSo$Vd9Y~4dC%4o|AEvjYu~*2C^`''<1WeY~~~~~~~"
private def z4 : List Nat := eval% b90List "%qVGOF[L}V3:|NWzo{~hv$,t_$jrP>u((?D|~'*bed1X&1kkN5LUaC~7v8nteGv,]}[(b#=~%[owt<rtpCTmKw<y~BKFj|3r]l%&')._~%t,'|Zz3eafNQNd~6l5Wj}B$gBr(6?~su0CmtH(*QQMM~$]Y%VE%/xY>e:~$N4T/Taa(.#.~+5pTdfaEQ=~F*RKw1^Q~$1^q|cp~%Eko:~&$(~&"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end WarmCore.Intake.Light.Stream.Stream32Q16
