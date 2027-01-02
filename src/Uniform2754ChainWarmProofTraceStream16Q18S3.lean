import Uniform2754ChainWarmProofTraceStream16Q18S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "17>|/>eInZ.5o<@WT6*<G+>`P~$wEADH10Vua#4<n7+.'`G}cx|~(dExT>S'5p,p,aZ[#Q.8c79j~'5)(06|.E2UH(22&'pi{[6,~$VJecyFZ6,=xj0|B')D)t#~DpzJ(?TeQQWjqJW5G4>0~(Fr+U];_H^h/pVzy8_(~^|1*{C5f?60$QcbLk~(@YTyV:Wdt);ZqCv~BlV).Hy,5&Vp4z~~~~~~~~~"
def low3 : List Nat := eval% b90List "E>p;FNgFIq?#AO~CvLDIZIrUQ5UTo~=@88.A+iZjK>'Z~AwHL#c[}h`S/K@~8`,?(C?t3ne&ma~5{{0JOGn||K8R}~+Tnf,j?'(l8^E^~)>0yv9*KSZ`a52~%b$]?7j.^g89W>~%'Y.ik7??%b?*~~~~~~~~~"
def wild4 : List Nat := eval% b90List "np0)qCUzimCm44OwA;~8SAR:N>gb+D6'%Nx;S~$>7JO}TaK*tV@A=_%R~)cRtYLsD[ch;)7yz5~t8()8hK%$O8`WP4_~.=s[FdAf+a,>^6/j~zey8mSm7KuMU_`L~(Zh},$r_nL6OtGO~;k_melt}qV4a6%~U5OZYtW0fGKyY~Q6nr%<|]%F.'~&f'&ttr+N%'~9QL7{*xQ7~$*C4lIwz~&beRu.~,<yI~47~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
