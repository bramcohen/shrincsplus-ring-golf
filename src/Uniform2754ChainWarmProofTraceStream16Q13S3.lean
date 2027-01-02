import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
def s : Setup := ⟨16,13,1,768205702724696430747035,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "8VAFC^k2%>;|dyWO'M*zegS_D^L[<~+`(A<_*6iYE@^R/MNn05&Zzq8S2n8~KH)$#'$g+T)sQ>p0>o_Ty'XzI4,7~r8L9wAUjJGVM7_d>Gkd:*'2(9E|~{Cg_HG^6'Lq>y($W|R]RYd3i,M~dQ=,EK_p85Gw6h/d1H|[9V8i7~DuE9L@I,FyhEnLRQgf+B)O{W~0H*0Yrc+T,x&z%#P}s`]6d>~&K932Hi,abN:Kwcosfo(9V~c,SCDf{<v`0lRT?4l&Gt~+|lm=OZMP?[Gl:lIK)H~sF6oQv*vK4'LDxya[~'`gf8P%*WxC3<,)[~/FtZ$nCR2GN't^"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "{,8}/sM/P^zn]LYHk9I~$M)gxO}A/Vn9kUYMOR#C~|Ocq;o<f#d*ZWb_c4O8~FS1lTZ?T=9n>)d+5.O{~+q3L/=B5&P;4|;%k;=s~$T0Cr]'5%v/L1[@Rh?$~4CJ6>Dr53)0xbT{i>X~$?mG@2L=?wHD,M6b^R~({eN^:6gQbhZSQ_bt~3?lN?a4j8j=P6Fxe~4(`T8|7^re}]wWA~Eeb0gg{5sDsm`~NV5rlg'IH12~<P#@4l}Ta"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List ")To|Lz,{SK%tZ8(rRo+jU(kUVk#l~$'w=@;P|)*vWE_Syho;Zfp/0N14f~%P*jEX<2eFXG@d.&fj=;EhqPDA.~$*^Hk>2{mdn['xC.rw9sWRykK[~7tHiGxU;AM8MIXDt`;nX;*(V~%K{]?wsdm'$Wt9DPAjfMlFy~5iYI1lK**3qUmD/wVv*zq~$#hF8Ad(y=;%Vjz:h1.2~&[LGw{mXm4*9da+ERy~,(mPY0eV13_>#x3N~~~~"
private def l1 : List Nat := eval% b90List "~~~&#w4QN/es0_*p~~&^Fuiy'(|RrIH~/S&qc1PS?&@N,~0Hv:IX?8SB{O3~1^%aTy+)lrDH]~'?ej'l+9V8Y{.~~~~"
private def z2 : List Nat := eval% b90List ";<X]J4$0bbrzP.fH//>~8z8'ucj(IM3kWm1j0e;~+{0*cK0/z8RA3),=F2w~%[ch|HzIua'E'ZzgH#u~Q|X:8n@mN>mUm0J&6C~)6,Qp}h}__MQ{obbNR~Wlybh+2DavU_.ehgK~&CY)b]Y9fVv[5<<1x~0h4,@Cd$jhXUq=52~@?_/c'@VEY.Ij5.~>ET^NZ*8tzQE,W~o@<@g(8t&AzS~$Gzmpio+XmI~$)&9|g]zV"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "_Gq6A1p9h9Kaa%ON+Txi1|R>N2~*+I#@aCZa`yMm0z5)9C[qbczW0~6YdB;nwAZpx}>WLrK]4rcj[Mi~,]j2%kzMTnhE27]m=&Bv{:bD~%H?2K>W}G=UgaFpo+gv;DNT~D>&:ROMb.>qZt&?iY[>Ht~&8c95oy4?P+0>F^kH_dC~8(21_x8rcGTJ;8n:Mp~}IxR/O44ci]1?e1;~&&2%&LK13qU$G/A~~~~"
private def l2 : List Nat := eval% b90List "c5QTyhmGlSO}b~Z4M>c[.WxI`=9~gwq9gU|P*q^,P~y*3|>l:*Z$A>7~$B^.^|hi^GFA?2~$4ND^A[`Qg^v>#~X*'|P)&sDaoN@~S3gn0wTgW*Ma4~7cxX5:bp.17A`~(tOPTK{NtPiK+~~~~"
private def z3 : List Nat := eval% b90List "p)jMWfm+>Lt=4;_u<P~EKvIE]Z}<VrT]tW1(W~&/6o2Cgl.3}RO>4&:f~>yJUWd{Cy#{2B;FY`~'/{wy[z|/&k|=*1<<~T<Lhq);Sg4(XIq2p~'QM@=$BC@F2$S[:*~=y&vyUKQn;[tM%2~$,W0}Sx'Hg_YwDD~%QRLHcD>;p6K:H~%<Db@C&8c+?p%~)M6`'j@1'<I~.zbXl%/&;~+HPBY1'"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "'R)uMm7A04B/tW.C^9?Oh?;vI~WZ4]*%w5q)|[KLS(Efu+Qb&g~$U{^58CKr`{R{YZ'NB|dy@5+~ob@l1x`*_qF2d5Z>iPZn57~7@NB|6h2DcEiq:0{(#$;|~&#h$}]XcXh,#7XT_AFw4~?_BJ@QC1%8lK=Vj.gI~$|oIEx[{1ur)&t@i0~,$:d|^SyG>xB7'5~:G|_sw#JTt5=6~~~~"
private def l3 : List Nat := eval% b90List "%<+6}*++:VZ]Fz~%B1+z'VV.)nc.,~%DNo$&7wQ6efY$~$J,,3^co_NdptP~$+T7gb<Wgd47C:~$2aJ[eo%[;){Ya~ei,0tbmYbf)7]~H*TCzUYr`EP=7~&/CCG0N.;w{EO~$O}ZdWwXw'G>~~~~"
private def z4 : List Nat := eval% b90List "Gc.4oh85B@+*gh(|k~,9sYLP1S%M.Rz%)>L~Sy`Pyb<mD__q9o0f~%Z.dAZg?)R+{G:Lv~CE5|Z$ui}7&qKLR~'+nUP{{RI;P$<?a~Fb>LQeaJRaW|y4~%Y?}>>Fis]zBOh~/KD9;k,Gy%x50~7sd=%p(NUPLa~5+_NNN(S#6B~TbvT`zn=O~wh}W0'e~dZu#e"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end WarmCore.Intake.Light.Stream.Stream16Q13
