import Uniform2754ChainWarmProofTraceStream64Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "&-{vOIX<37Ql9@4`k6u(O.H~IC,h>Hk3m:3UhjK{]2-fmt~$6<gUYG_A)?>Y7JP=O)+1I~h[<zS3oKYLDwU`bt,BU3~8GE@QReVd1i5zZd8RsD~'/JcJ*F@jwi61W,U)k~TBs*a_FD$Wm6dv1z~'E<4#0kv)C$%)%]~~~~~~~~~"
def low4 : List Nat := eval% b90List "'E|0<3U7viEz/?y~&prWMGFjZdR,>&2~%hwc]a2',j-%_]0~%s5g|gK.1&]@)bL~$^lVBPxFb0Ep|^C~wl11sZ8VR6eA,0~CY7p@H_e/lo|t.~J`STs<o6Gf=tC~%pDE<6%RMvV[~0DL*t6r`%)~~~~~~~"
def wild5 : List Nat := eval% b90List "2gLWho*^BPHJPHys~&K;|r=OPI3U(lYF+~4d.<i|#^?Ld3Fx2~&E0C0(mk?WpJb4|~$cMSJ{J8(c?Wm#R~xFY0VmGwyb+/5'~C_6byO-mJ{-/wa~J}W9XUrP(kLn$~'+'{Kd3$?&pV~%xq`(sBav5`~%a'V5W1Fl&~26zc2T%R~d[]]#J~%5nME~'_)~+~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
