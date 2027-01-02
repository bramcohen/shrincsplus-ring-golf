import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,12,1,42623992103307373963026511,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~%OWO$yw}JiQTJ~$3wKw8Nx|I6h"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "%,nZo#{H8DAOk,lXp<5&tS.b}:qBw~KM#|-heIDX$idcA,X3=[]36QWiee~}g:UWx`&J_jCB%jw:5lsSx&-$,7~UsyLXuVPGXV0bXo&HGA8afzBQ8~16jpM<Q/u5-Mgx9?}7z|KJ@rl~%LXCC[V.1L``[Yj4Npx}?}F/~=(pPTo*;l0RFBHvvYsk,.5~%1_`R3ltl^Ij;5FRVa(7)~.Ne54'sP?Lsj,07HI56~M_J-$ElT?,N+;'_N9~$2f=k0v_EsxK#-8s~$e&h=JJAqX{Wka~"
def low0 : List Nat := eval% b90List "~~~~~~~~%Z$NlknG3IY(Ko~$`{N%SL6s5OZM~~~"
def wild1 : List Nat := eval% b90List "6O7/05;bn]Wk2?X>;+L~=mj.-1A,nxjQhu^H/TR~3HWcwT@3prJw/nVdr;w~(t0%#Cr+1)5Pz$7y(5t~$DaxFQ=0Jts/=g=6>t{~6a9Ra?#$jNvK3d%;MW~%2aa9QyrXDUBqf:>RF~1suxdIb-:Ru^`,T<J~f}U;zJtqg}'X6V,8~$y.r^k_d7OV[L$bu~%.9V[x{v}W^,ZRY~&w+S$'RlO;=Ar~&8sC_o_uw[`"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
