import Uniform2754ChainWarmProofTraceStream64Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$JZ4&]/{U3tn.5B$(-Rw6/}~3F+NrFlnzs(X$$P*cwYP4q~O)2HGROfh2/M13'-lfN.{~9VE&Y($C(&r<Cs<221}y~(Ry&Nir/XyFR?Y<Yr||~mA0jEGB{,unC)ErQS~*0|XcV=BoH#%%K_$~JgQb'EF;o)pim;~~~~~~"
def low4 : List Nat := eval% b90List "$SZs3F2vsJ9Z_Et~$qjisrRBk>e6)xu~$8@Qk(g*zeWm${2~gTS<mct'/hk[M}~S2:JqRcWS#_>[-~8:)4zTbe>}jzK[~)C[DFbb@t(}c|Q~&]8:DIP4%ML[;~2n@Y&)#'9b.~RcR*q}_;E~~~~"
def wild5 : List Nat := eval% b90List "N7qRbt_qU;gFQ48~-Oh]Ue;fV:&EY%B~$^rFZvf-W_:>.b$~ho<Gj]W)$Yew?F~S=f={8Gf>FsW6%~8;MqzLG*f>4.EC~)Ch*(mcgt1_-Ix~&]}8'o`G_qnX&~5e$XMX9%@UV~*$=|ZghiTT~),$KYHV>|~4dPR;5O~AcF>;~;(r"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
