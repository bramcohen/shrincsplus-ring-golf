import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,19,1719,519285224570545157224967746,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "&*dg#qcyd:TMUn~'Urbh6RX]<Q&g_~%b@bS;S{XcQSb?~|'bl(-}Pe%Yk1~9=|I7YD1PKjaX~77}b[$$Afl&w|$~%d85UIe823ob;(~<af&$B(5@SL@j~'iWG?n2XRCehbM~<Ng}V#C1L`|W{~$?odWrg0VQS$n3~%-vn`vE']1[jPS~*FDd}]z:rZTVj^~C9IF7aD+QkCg~$8W5jA7E/M]~&@KMyV-3b~)aG<1^R~,L'mQ~+H1~'"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "&k+J|o6r-/;AWOG0s:^=W+i^mSkWj~$%_5qF})Mr;Dwvs<Yb]5,{L3Cn*h2~%tuU1zi&(:;R)Rg/*J?<{ThS;zw=~%[c;/EN.^vK,E}+HRAW+FoZR(#9~$;uRKOCjgJ}Q(%RhXu5Kc:uMy;~Gs.$&<2?`qiiq?@b+>9tme)U~+Z_6K$VNjVrFE-9@&&}==bh~$Sr*f#=i|pSPcO^d{O%Sm7~6Yb>z`3K0:u9g)Vf9/Kv~%6p`xbUO]>&m9#9y7R$~5?T4E(0gOSlHuE/;G~$C]+3O&3SZ=Q77L$~~~~~~~~"
def low0 : List Nat := eval% b90List "Ac{(ZV|DNH'ux+~7MP5C#g[T[%;nF~Ej0O_*)P>>|w|`~$=DO`Re@)qtXzpx~.yOkaT']p^r:ri~KR[[cn3+`RzIxR~+bEB:0;H4X}esp~FqrW%^)s8.>'&U~<Ib)G%w1MvCdiF~N@?*>nl+{c;?q~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "%Lr#z-fB?(SD9CF:#k^AA~&H':2uNM*rO4LA#riyZYz~%,&;IyXwY$3X@mX`rz&wg~h4s&MxMrCy+Q9Zer+;-:~2}?Ke(.2d68;b_2Eu:1-~%U(<*2sZ2g-qneOynDq.~<R6z_*gdU''BO>5XN.j~$y[NQBw$-J.DJEi6eL`~+pHb/DkH^Rdc:whDfQ~:Ol]]YNa%7$Yj&k0X~=hJRgg-)m,[k%d8x~%CA.=:$;(G85O@v~1y,I1pE7W79P>~o0m+I@<l^,(~&=>.`K1sk*~,zhXfm0a~9C.S(K~F'87~E=~%"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
