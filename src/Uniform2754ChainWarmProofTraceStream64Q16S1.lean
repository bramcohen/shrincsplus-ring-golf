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
def kept1 : List Nat := eval% b90List "T,TrAdsgY|T%%Bw<&iBsd%$TJ'^~**:Q&u#s<P@nMvD]R.,F=2zzf;`~3Y[Z'0G5HOP/s]&;][A$)}Vq^(~,80irR/G6e`@@bMm/g4Wm;`2%~%XI((mQJ%M@VZ]f@R}^6zX9s~K|+h&GjY_<K)#7kw)rSq82~'z7u2+gb'(PgiC+*^L`lt~J7.KVkxfLoh:;<$;LT,~%W*OO_fq&&U*6IFlnt~.45(L-yV@PbgWnXN~~~~~~~"
def low1 : List Nat := eval% b90List "%oTR|)iSzh0|)R-~&.{)_en^8_93ZT>~%8(g_X)%;P1%Zk[~$p]Gyxfj]rx6#po~$jCFuD?Tfyq=L09~$*ODPh.A|`Ny{q:~r%BD#H/cEgCCX|~wCm&]hQqE^p?H}~@>1@wePFEBV@sf~+:LW.qDi8u0Ydr~~~~~~~"
def wild2 : List Nat := eval% b90List "%#^cRLAX'XiGj/(QA@<a~$*vf`d7[Kr3{2BVtKfs&~4J%sxlK1JC-#$./*>v'~&ZG.9<r||UvyM&zFk_7~`m=:)&8-uy}<jO9{6r~+1rCb);Ka5s4ek#r({~hy|hTjL+3$=t]tniz~'M'<vp?tv5QEfqaud~44zYK`V5E%k&P1`u~IqW;&xh-hRaH@wb~H0vdeU3MqeEiO?~%@OBzg@T=IH|P~,lf5$9q0(|&~@yrlC.^I-~bayY]x7~tNuGd~Rog"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
