import Uniform2754ChainWarmProofTraceStream64Q13S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "-NA}@oG0L|Hizq*pAdi`c~$@[^/,^`yD?dXT+piSuNs~&W5qNol7:<5qeT|9`(N/~$olk&DPjhz|oH(|^$D|~Kop0>Go2Boef5iZ-V~)&eJ$,MBdVaf-<BI~Q{tp5nl*74nBGc~~~~~~~"
def low5 : List Nat := eval% b90List "$9B|6YV];Bq.^Gi~}{{)M}.P=$3ISS~eeVD_l[JY?aLFl~X5tCt:Riu.LlC3~9Lg>BU6a@EWSz^~)n4_0)^&qvKO,6~'B0EYB+(M-FZh~=aHpi8bEmz>~$=6IER+HmD~&tRZxDqE~~~~"
def wild6 : List Nat := eval% b90List "$Vm-4xkzB$L{i21~$16W&^]p?b'a^yN~g>_1.hFbX')OL?~X=oBBEjUp{)Hb7~9M$PA.XZAe:u)8~)n57I-T^X;b<v.~'B1jZ9kLIc0un~=g2'jxfGOxO~$RM|sq1$V[~VD-.iyj%~O^VYR&}~$JcjX{~%Op-~$|"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
