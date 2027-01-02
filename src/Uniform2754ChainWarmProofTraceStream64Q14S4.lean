import Uniform2754ChainWarmProofTraceStream64Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$t%e9H.'Tf>YGmM87u&e:d+~9*O^SdSB?DJ'|`mK0]VKT8~`WMi'd+Z4*dZZQ)$&EsW.~DGyF/5v2=:JYd7i:d/>G~+xf:Xm`S9*8:pd>%E[a~$K{Sa$uDM|.r[mly#H~1?<e59mRZXH_(u&(~$'9h4qq&bh>l4.W~~~~~~~"
def low4 : List Nat := eval% b90List "$f[@W1lnw[;egT(~%#V#*R^shE}7Awj~$u%};#Mi-1}ytHi~$&<x6iBA6VA3R<l~mWG?;&Z$YHURjv~MCa#Q:PcOguWN/~*YTc%vW`xz%D8u~+Yoivz+K+x6O)~NUf;ClNpoS:~$f/19E7m3C~~~~~"
def wild5 : List Nat := eval% b90List "$efkrj;PY`.}7v?w~E6@ce^KP$m^p2#+~&JAV(=Qv{6k46w#~$*sT8(O`xEd/?XT~n(Bp+co?tRB0kj~MI+%,BYT$</a)b~*Z'}Jin/DoW:_`~+]i1Jt8>sUG]q~Yktw-gSj;Ce~=xCef_0Z)l~:qFQ<*d{5~$$^qj=o#~%[O9Y<~'+/H~%w"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
