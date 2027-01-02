import Uniform2754ChainWarmProofTraceStream32Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "/=yo1U]tfBJmMni]-*x7iy>~$aL6dG9&|a@=*y2K1LbVi&5~'l*4CEliq[sB%?{4|u*5{,~&$k=stM;2Ns1E,75NF)%3~xv@/Fxl8A4]twX<yOTZ~3Jywrlinc1O#kwxG],~%3LyCH,nstqbeDO?]~5pf(TGMEcgI13e{~$4)pXaMxY[u;72~~~~~~~~"
def low4 : List Nat := eval% b90List "/fZ;?v;BR(=:tD~.ti9set<SfgsP+~,//mt{i.3};MvX~-n3lKK|LZPgUIA~(OXZ:W<d^or@?3~'>cp42M[Kp0Fu2~$y:i@.Su|+;(Pp~:IB+'Cj<=9wt`~.>2=Ejj?Y<RU~X*MLVkv$,T~~~~~~~"
def wild5 : List Nat := eval% b90List "XL{>z`9]Oa$i]$K_~.m-12bq>,5Rtzh+U~Wp%(PFM.'8s3JuC~$|G/&c0%/3iKv'e~:gY<R^Prx|Gq>|~)^]/W?Ymkwo}:Y~%1|,,9L^#zZ8o-~;c3Q&kcX/7+gt~35nUA]286ka-~.]YLc]`h-d[~-X8.{$Rvj+~`4}w8dr,~%oZyI8X~+fM7.~5Hg~<~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
