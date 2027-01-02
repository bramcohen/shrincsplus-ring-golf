import Uniform2754ChainWarmProofTraceStream64Q15S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "N4vLCn&73Yiy29[Yp=,}'H9;p$4~)+SD.?K^`$6bHiYh#*ALlu/TlC$~0tK.3z9'-o'fNfkHI:[3Rr&DE4~*8Wy*TUdusk|Qby[FOkqEk8-C~$se+:]qOnRb2Y:GJ%tDSUg,]~>G#L(J-vRN%xC:la,[,qx6~&$t(}hXO{B#:aJ@;5a#X^~8TO.]#-o{,[`%A/*MU7~$:SQ*Ry9KoqMp0'7:9~'mw-UGw#<BWF516T~~~~~~"
def low1 : List Nat := eval% b90List "z7|fg/GZ&v0dZi~$1Yz/}(b<%Z+fU9~$M^h/sdAOuDIAQ(~$BVS-=[T3,2<C+V~uEuxM7r>)}Xsu'~$$=OZIF36q`'-jt~TFIUKDr*DfW38l~B}]rw1Nqs-?Z@b~8c{@.N[(5Y,]P&~%^HiO#@S)yda:=~~~~~~"
def wild2 : List Nat := eval% b90List "iOf@'w8%|LKyPPL5)zT~HO}7ZrOdk^@+_B62*_D~)W[<8qIvW*^+IZ=<^[k~$C.}9b>>6auQ_p?J_|r~9lf%XIhwO=W{jNtZsr~&(R(@2kj'q|AJM=;w&~<p(c]S}9nH0eqW$Ac~$`[uXz3$LT))[lm[k~)J_',([F&xjnRMsJ~1Q`qz7]H{3g0wCE~0l2iRm11#>`ijQ~e9ve'&;pZ;@@~%L8r)WWdtG^~(_OMJ>NDv~*xJx}=Q~(-nWy"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
