import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,15,1,84937601335907991607772120,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~&#K$ns67ZWoS$i~5qJx.N1Oo+|T{~wH118FRRbodR~0;EKIPWJPjTaB~A2Nh}t+Fuq:Fh~)rEto}7y1h`Jb~0V5|(?rFIK7~23Y{Gvrqc~*KGrikz"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "&m_|GRd%aGL[yTt6rkHq.;`l<1J$a~vU^qSvBPbqyE]<c{[;rj=a1HLW;E~%;&ajZs_mz]AO</y^Jfts+aPFhP8~$YV$*cH9f4eTNJn3:pf0$VL/X&N~W|z7/sz0AWB1OyS_<Dt'@c|P(~03oSB:yipFdA{qW(eZ4$]XvZ~%$W8Cl1uOLArUe}Yb/E&i&0~:(XOj$=vpDuvR>G<uQ8Fa~%(*8KUfL7e>D`Ek`$67^~1([kzY'28G#qW,KW:1~d=';Hw<Uyp7eNL[B~%X';GyMevSZj0)8~~~~"
def low0 : List Nat := eval% b90List "&pM,wZQoMV0<@z~~~~*Rs4hV&Vr#iQi[~*{o*Xao24JOadV~D+fulAo3<AOjf~'p}m=jcZ;o&:5^~$XBkpjM1)ux>yD~.NNAU8v6W5(Jq~~~~~~"
def wild1 : List Nat := eval% b90List ".27k'eY^eTTa?N6+1^OE~2$vqz^Ro</^2kknRf2h9~+Z2ey/n81gudjz&E={wO~&+`H50p5Tr1|*_ify@u>~eNrlCsx_)xX40.g(tEG~.=7pwmuhz5V.sZ*VR'l~$0A$Bp@+Y}LDX;;r|Hm~*ef@jg)Nn{qmc$7c:K~FQa1y&*ekXC+c4p$c~$#r^gH#HK>h5/07@&~$,ur>}}7EA&_:Y3C~'tuu>rb%96t;QY~3OKOsdyw_[+{~E=%sC]Zkm|~OV.rekLx~>9+EOn"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
