import Uniform2754ChainWarmProofTraceStream64Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$$P]sx,dgHVd'aLX@uz'Otm~.l@+)W_{RGpvkbNVOC{BVd~?Q)bP:$@f}30BS8fJ`QH9~/eZu1XD5t_nGSs$r<i/7~%?bUy?6>iPAp<v):ZZo~;W8[cMW%)YG&{uojT~$e6w75obGD=+_nI<~(OZs93'':C1/kd~~~~"
def low4 : List Nat := eval% b90List "uYt_].</=r/6=i~sesLvj^.HyPQZ[~yeNw/clJFiQR=X~[I,ez0|&'qGe_?~C??<vh=]&6l]8H~2=r5lFMW#LJgUp~&n51g7D4q%FOG#~U{i_J[r7v.ML~$Ys`AcPh:f8~%tY{|n.)$~~"
def wild5 : List Nat := eval% b90List "%ok0>'Y=]Lpl}I{~$ChR]_%1f.LL&^U~|_aurdrb0e*}+S~[V%6R}5rDWe]h&~C@(VoW[79mCq5D~2=wR54jG1wsC@Y~&n5XRoPB)J_lMy~V#7IbjY8}f>=~$d.`%xOpUtC~;:+$Sm?Zj~6b4[>}s@~6&SJ*V"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
