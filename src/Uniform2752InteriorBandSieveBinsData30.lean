import Uniform2752InteriorBandSieveBinsTab

/-! `bins(30)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 30`. -/

namespace Uniform2752InteriorBandSieveBinsData30
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def mStream0 : String := "I|d#C0|)^Q7z6<h7ytnd8y^7#1_BNk6c_{o4j2;{0s;;h6d3>s4jU936B`m65gP{^2^#<#0UI9z0)hZEHUbVC2OA&&0|WsS83F<m7!())4*?qn8wnc?8xb2691<H78wDE-8w48*8v`2(8v+|30RjR8fdE$v6Bqyu4jdF56C4s8g#cM84I2R)3>ym@3L7B+0RRsH91I){90nW(90?o~926W891<K090VH*8v}p<N&"
private def vStream0 : String := "VB2Nan=4g_z133`v^xLkX+Z_y4xq-11L`!*j(7F9q%OVI!*1v(#t!TS^hSVKG~QZ4WW*4M5q_RjZe}V}Liq9nlr-f-AXo1K`KMpEy;GJuo(n0Yv#A01L-?tErA2?FBD0i|dWinYse|&iR1o<&xlAwVg`oTCA34U@%QgRimRiwHL2Gi*o)z+><+wO65fj63L<%rB{*47%)Vf6s)oNgyuX`r65AFoPhAq?>4)2CVv=Rol8Q)NxV`i3M{{cGOHU%`HcgmxtjN;@gaQB2vHI#mW9M=IfGgXd%58k(s30<EYDu`pKU>q|PFug)Zxkok5F-(T%mcN~DlKJ47ef3njiX$}H4r3w^Y8nU+Wi)rvgaSq=36+bSmn9#!E69)vkS$*S49n>?GH~b^`0_6H5h4O6^$4Jej2442PXtN^qxI#EXIsZ}g0Da34-#i`NaX648!RYTfB_ll02?xeRTbYyP=fQ}CU(vn=vC9}qCd@H4ef0sW;kPCt{GsbJ$R2^3pO+DOd>X?nB3YLTcnr(x_-guTym@NNEnc4am7&g4zFXn`D)Q}#y0`s=Q(xSatBf24oGRzflwiKOBGSL#%Y-W_?{}{_=rj`T*XVp1yq&7g3J<t{-~Pwn=~hwV6WtJaGacLyi>~II|*_S{+`nkH#obZ6$Yd>0uq)hJs6Lop9PEtLQeRMX&Dk~8nXa41XQL@m@t0@=y37CT((=P>{ppr9^3TMc6+-=H8T0fy(L6emAwNDSR(-M(mmHoHcIflgq4Ng0krmmk3&>CgiciJ&sP7jPPV(Q9_YbGcK<7KldrT0kAK%$Cv3o(dME4}dN{gN7TbT)hV<(j($#o@0=xj!En{g$;-mVB7sq!DF+@Fp0xgvQ8=C@1=>lUhU>$A%FC(?hgE>bcEdK+DPy#v~!>1EN1g!zU*M`!RkMUh6Li#8LZc4g5H*k1W-2;^aoLh^Hd}y72n7X?zMRs(??~*_1{IClV(N&uzlM6eS`+Qm<=V0P0Itx=~=FC>KH0R)5!Lji(#|70gRVqka=_=9ySUIdY&Hls1@q<2;Hdme8*8-h7mB||LSxtX47UbJebt<duVUaP|DWe1J=2-z8<+TP0k$!}Krtic$tM5FwUbd&2^(g4QotU1<phe7ax;|n`&J{Q5aps*|Q~Bw>u2OADyh<Zdt($Dp&2WivU)w%~jsyiY9`)=u*RcVIy}sB@iV-9Q%s{r`>@R!T#iVgYS6AJvllxkj0&AE6HkASXwgg5WcNzHm*eOh`uI81LnJdx58Es_lO*Z9BmCG{*Glqn_e=B3_%S?%PiLGx7OEIU;v;RQmFc{c01CAD_axMUlG<2On#P2cz8jV5j!#TDj=+~5<2Box~yxg5cE-XiA?^CZ-uJp?Oc@YxG6EWB_0}stOu&PK*6$CLn@cE&TWTC2!k!g;(@T~240S2tvnx(r#p`)p;43Bnu3aj*B_J07hyM!@@$qA!kSU!pMpj#QKB*^R7$x_ER^ZwioKJE*GLNh}GK(H^ly2?AM?_8zwk@65o?mtC;3SgX4ENGh%um=i`t;Bg`8NV?cLAxrAy<z)s39GRNz6u|l;B|7p*`GPo(=E8nGc@e;#=k%l5I@9iTNs!n$S{mYf+&9xW;^CFT{>|<Jyu4@Ny-wv<c0w>lI49xY`G$nBJK9MJ1EflfDK=FR%)qu7_e{sB74TD)%(@lkCx|-ZmKiqyar(6<(asgt?T@B^c?MXPQ4>Ie2v2pEE7xcys=K~n}=UXM(fKR&$f=|1Ydv5A0*D?kjT|7H&{@xuHFR"

open scoped FastLit in
noncomputable def rows : Rows := eval%
  unpackBinsRows (Alias29.Streams.decode mStream0 (List.replicate 189 1)).toArray (Alias29.Streams.decode vStream0 (List.replicate 1866 1)).toArray

theorem good00 : goodE 30 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 30 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 30 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 30 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 30 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 30 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 30 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 30 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 30 rows 2 2 = true := by decide +kernel

theorem rows_good : good 30 rows := by
  intro eta' he part hp
  rcases (by omega : eta' = 0 ∨ eta' = 1 ∨ eta' = 2) with rfl | rfl | rfl <;>
    rcases (by omega : part = 0 ∨ part = 1 ∨ part = 2) with rfl | rfl | rfl
  · exact good00
  · exact good01
  · exact good02
  · exact good10
  · exact good11
  · exact good12
  · exact good20
  · exact good21
  · exact good22

end Uniform2752InteriorBandSieveBinsData30
