import Uniform2754ChainWarmProofTraceStream64Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "f_g%U`HAan*BNoU<#80t+)nK7>$~,MZt(W51^.hJyUS;C:qEU&P5}KB~9z?Y?}<[8^y7vWW<vD_&vr&#p'~0)cXgxIfTsqU*uK],4|VRwL**~&CMbUiT/)l$'Ycff9XL%7G1g~WmZ1GZFx0q*er[xIGiZ/0>~)5iWD75KlXnPPLgS=Wf@$~SzW2gMgNP[yLy]UM+qV~&.Qb:[nNXtm/rO?yP8~18g:D]<S)5VM^^,L~~~~~~~"
def low1 : List Nat := eval% b90List "&@PXvJ>h+.1=m)t~&`'<H&[/`$4bD*s~%ZP5k)IVp:yx<zI~%2b>HZu:niVQlNd~%*J70=GXP0ji5TH~$;fCI+N#SQ@4jNt~$$7xp=jgxg:Oy,@~$*GBYDPb#wEzYcU~EsTq]q^L)68b]x~,U03H^Q.VE^)f%~~~~~~~"
def wild2 : List Nat := eval% b90List "%Ntit)r0O%Bdv(gTI=+:~$Bf8F+Xb:H)=_6fS|XRX~9@:3hHIZOPt'_rBoA}J~'IMq5IY?6JLR+VwS+DU~nSan5.Tyrf[/;+[t%9~,re2Ya,AJ?J:n[36KE~wLC&o&$v@Ir5}]*Wq~(BH3K:xJa6r>i?@Qj~8B)9px70@fw6*$DB~QKDJw<J*NW[E%nC~Nzdq.,LVW0$P2d~%_t6XQaH#[<|I~.{.`CXyh:}6~Dh56aLp4^~h&.P`Rh~y2o?I~Tw/"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
