import Uniform2754ChainWarmProofTraceStream16Q15S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "&tNWUP>nLrwTw`d,_[i#k^~QsH7>Whh%^7$8#8jGFUM]~$LKKH<?nWp}+y_AY'gn>5~r&pi1Yqw3+mo.v)cv7>~9i3a+mZe@}(7jCy1ao~'*=c70SWp)0w>m5+T~Obq^:p8crdQiB4b~&]Y455r{'D7C1[~~~~~~~~"
def low5 : List Nat := eval% b90List "'3W3/iyBl&#9f6~&[dhIy`2c+/o]J~'3C@:fRFoX/ZFf~&6HSSj=SfLP$xh~%8nT$Btnp@iH+;~|D{,ama-O/uy+~?BHKtw2A>x-([~Agm=1b+jcl]y~${PgDiB1=IH~+3[}Sg}t^~~~~~~"
def wild6 : List Nat := eval% b90List "2Z=n#@O3F(7+8U/~&1Z*@1Y)/7kF4Z=~3hjLQ#v3F/[&z>~&Sg,N/sqc{(T@E~%;FN6=IgI$(yXH~|bu%[z9;C=N}2~?E-$sdK|yB}vD~AwOlu-FR@jbS~%]i2y^MwrJ2~$XZ-VaA$PI~$J#d*,:,a~)o2i4Z%~:CsdQ~Y8&~r~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
