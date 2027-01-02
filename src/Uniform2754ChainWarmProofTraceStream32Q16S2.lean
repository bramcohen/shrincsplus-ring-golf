import Uniform2754ChainWarmProofTraceStream32Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "4Ie|(CFOm[<CkX8ttLr*rpPq(%~%9bK2kG*}4[(F1JmpX:/8'L-ik~):njmUe_h5JE=mC9g_2YsSTCU~&tib5^KmqWU<5$bTi1e*t9qf~$5s&7hlT-XBHFik%d5fXV]W~8#9(eNXF#'w2)E_H).jb2~%jG}MGXCoq0mGF9|-^i$~;&dtjwa[c#_W_1^&R`~$e';Lx,9i4<^q6>M=~+*#WMhg05hz<VYN~~~~~~~"
def low2 : List Nat := eval% b90List "19lg-1.QUh2yra~0pn3[aTszxnVTV~,l?Ld>v=2XaH(L~+F&vpHYjz1M'Ye~,iL6$G:Y?A;z$G~(WxlmuK8P$pB[R~'jwrY?zEQn53Cj~%dqN7;0J[;`N#r~$<zhY*I)g+[w{^~=(>?Fz+w>Ek{.~~~~~~~"
def wild3 : List Nat := eval% b90List "'oAoWV;0Fr:|fUAA3Uc~%*Wm)^Cl'+L`D#yL|lD~4XqHs=T5xhpjNP'ToR~$cBHjWM-&c,{*`e6:L~:D]#7TRi%NR_nX.a3~&(n*s;>e}[g0Z,/;A~<l@ZNc)Nj[VBA'56~$`@7j9<5.);WUbq0~)J9EOy&'Ud<3{CL~1gETKKWg0t+z]J~0p}HBUR_.&JpD~radL/.gA:cV~&cpdA/l=&v~.GF_G(Jb~;$x>oW~B&5F~5W"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
