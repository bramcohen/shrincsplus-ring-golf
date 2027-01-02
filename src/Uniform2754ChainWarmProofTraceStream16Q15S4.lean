import Uniform2754ChainWarmProofTraceStream16Q15S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "O1:NiD+llDg(=-dZeBcX:;U~(w2D=KE*b$9VWxMto)D.){)~3]-qqS[C+u>p:lZZsod|Ho~,s31hn>6'9JBC#l*GN)HH~%sJkC49H4nlRGuk1`V7m~QPJK$=$ccySe=-Mh=L~(_Q9uoVw4nG;uc8q1~OG8FJ(PSEPXV.>D~%c/zYgSQ&v9aQg~~~~~~~"
def low4 : List Nat := eval% b90List "(jwm(Doq4u+m2<~(hTg6yl_NO=PHr~&s{QU_Xc^17{zW~&^0($@0-rw96C'~%^y;ISVJyiA1`i~%0CUd&PuT6g[^{~yeOIEyE-Z}`,9~:*,_GF--2.`)]~9Oh+2yb6^?[)~$&Ezyv2va9x~~~~~~"
def wild5 : List Nat := eval% b90List "v8n}=XD)iJvr[Gwp~4yH>:s`}mFN)PN>8~sKdbbF*[5Sr?OB}~%qvM&w:-X&|l=qO~A})d8N<Fcp1B%=~(kU6}ALP)'bQOL~$=Fj#*p7g(zGHg~<(`aUb*9Y+|@H~A-vug+6._<jg~52N_}>:/EJC~3@$^Xa,?Cr~qo=@-Y07~%z*FrdP~)q[E6~,bg~+"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
