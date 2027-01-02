import Uniform2754ChainWarmProofTraceStream16Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "Dq`aFE`eTi(WIG|Xqc+Ax?5~'IY_lj{-0WT^8e#DEF5|qph~/4y%ApTx(N)v5++r'<q0-v~)i[4#82>@bx1y=s)(3T7U~$n:78W;AYnmsJZRMFWyW~=v#lWqYBdY$p`}R$<d~%zQE(I:w.|f&d{v&E~7d|f&#6;h#>EU]Q~$(|yhe&s,n-o-(~~~~~~"
def low4 : List Nat := eval% b90List "%qQ^>&Cmc0DFD)~%VXjbnHn|m]L%K~%W|s(#n`C%Hl1(~%aa(0yszTc(i'%~$D]LKNlqGxQnm;~$2$VQ/)7VY=Vk`~YkN{8SG4HrCjN~+_dPs5>HW=%PF~+r^5Q%uMT58X~Bq]DUa9;6`~~~~~"
def wild5 : List Nat := eval% b90List "<T7SmILIEg})c@5_~(LXA;<B=G<$rQ/YD~:gNqB&Czvg)*aaB~qFx*Ga|3XY[CtR~,k6)J}[4hX:6J?~%9abm@Z1lIT>*e~cvfE,3ZZAVWg%~,9miM&-{Hx6:^~./RC5V-h]>V3~(J2Q0bkaUo7~'lx#o^Tkg:~5NZCw%bu~Rd%Y^F~n=Yr~Wm"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
