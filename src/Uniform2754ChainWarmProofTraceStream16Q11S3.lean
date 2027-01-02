import Uniform2754ChainWarmProofTraceStream16Q11S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "%&#zRx{qAJY@J[%3/2nwXjW3;~9-%]Pl0C?E3bJGKc58S7+Y_q~]U%Mfj*G+yL'la;i}86P292~=Evj}n<9dOH3N'Aa_i&GFd~([.R:S=KcL0a6-*]Pq&K>~bo-BY+;etLZOt.M,NJ,~'{vaK_KK(d*9]n3r;F~:Ln)I|HP5;K=+pLR~m0XiTz9*9?0L_[~~~"
def low3 : List Nat := eval% b90List "+B2%xHo>nh;)&~/cZR}esnEk$U_~0<gdU;/#t081K~5`mTj)U'-VwA7~Ku:Pj}$bj/v@J~U;4WC=Is,9}m1~@Ezlm.G7iWN19~.`J:NA54GG(l2~gS]RWrQ:t[iJ~*$IF>>BO|Fv~~"
def wild4 : List Nat := eval% b90List "$.9`Oe+xI}8=)S|z^~<CD=*9-PFfQI0:-g~$IE5MMx(ykcS}SS$~)g[XB?p8}]2Izt.~w$[7P>Q6rtl0hr~.@,`3_WmtK`sx+~$@jA*QXL3}vFES~4P8@,?cS<PC-g~}ounnsSY(/.,~[`n^h^7s]ix~Q):I[q&^ni~PZgH%Pvo"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
