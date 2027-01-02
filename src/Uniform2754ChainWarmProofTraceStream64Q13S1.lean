import Uniform2754ChainWarmProofTraceStream64Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "C[hx.+<Zt<nkq?,xa'jkes.2e0+~'F7qZT-tS=T&:2VI}{/RnnVsHM5~,F}1w*t)6ZS|q^a@0{r?:0pm4>~'7<RdJ-w$$%W)pDB1{IG49Jk]~wE12-5TGGCRJJpOf9;(NpTa~.*qsK'LuRMlu<w5h)k@HOy~|L,Jo6K@CVL2`=i'AjsD~(MeLY]Dg}j4_/0>>QfE~8cz(lyOk07Y?h/<&y~`'(|B{_6rR=PY25~~~~"
def low1 : List Nat := eval% b90List "*+2'W@ZvcON5GO~,$z#FYh(85fEfs~.@<NpvY@;kF2[j~0fZ1[l2ya;>iai~5#.8[h1WEhCuh7~@sY$sT<rUGiT{;~9p0vL%iXW<K9EW~6'E+.S[U=riadP~)FX9*:UTZEpS/8~%${(s]r+cw^J9`~~~~"
def wild2 : List Nat := eval% b90List "*0(>t;Y*dj-K=Tn(H%,~&maP/#van*C)vU%B1bk~^U=tIQ@dbRIjcQJdTQ~.tZT].u%jZrC4/0Ii_~%6Ug1J^o'D%,@JjXW3~=hzAWwosilY,V,3+@~%PmI_qzS9emwdB2Zv~1Z3.'uMP'O{qeQ@#~[3lQbJg)d`Y7+sX~$HpQpRbfuPF}dM+~$?FFd-]M0O]Z39~&jhFpxQ(.d/l~)PO/#Zzmg)~((,CxUFG"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
