import Uniform2754ChainWarmProofTraceStream32Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "&)7.nvd'WqK]UE.:FVNBf(E~D'ur.Bz/UvPxn7HVk:HY^2~y9P7R.?.L:bzx;3rOH)SI~Go>J/3aIPi{B5XFM8@^?~*C:A[>YCje+9Oa3?|{,~pw3PUofvH[ET%1Zz0~(b^L]^;-8cvX+xWh~;s06_=@fHcGpaQ~~~~"
def low4 : List Nat := eval% b90List "%s]@$4huhbr}Dd~&=[_&6bJHMDK^+~$jjJTUFhY-<k%n~$e?^SR&gIX2{(w~$.?9^S1`o,Lh_)~`&F1'Tq:K.K(e~7cugAH2CyFl{[~$uxp?Wowd{{+s~(X+`TPe-e]y~-?7-^#Qg]~~"
def wild5 : List Nat := eval% b90List "'{,MQ'sB,CAobs@~$$[X84WZg,89G)k~(mYpt}JF<Dc67>~$qBPSp<1=V5Dl1~$/`^DZ;N.nQ>6r~`6&xgscJN*H$I~7eCp^UdcYmpGl~$v&>Ua}NN$lw4~(yMarV)Py(D~vNOZZHTI.~g#Q3[GK#~f0jcXf"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
