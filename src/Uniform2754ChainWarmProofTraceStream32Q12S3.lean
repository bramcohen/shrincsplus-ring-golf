import Uniform2754ChainWarmProofTraceStream32Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "Y1J&u&e{#WQrTq4QI;qrV.uj~)^8@DdB'{t79Q_J&(I&bmM*v~4Qv+ss[,#&0uKl:(z0lYXWC~+N[7+^?rH%Q)ViBH9GBWJ1~$xaTvPm7U=cigcA4CwX&:~:aTE,yl[?|zI-TqS^x-~%+FC&,SwU6dSbe/5Dz~.A,uCu&3?5,u>8hH~M22f3-Oxkm[tj[~~~~"
def low3 : List Nat := eval% b90List "%`Qe,K>@|`vY-%~%b[Ip2@91lEh8U~%P|>r]T+<DId3o~%i5;1FWD-O_{Cy~$[5te-Cyasvtjh~$LM^47i9a)f|G}~oNHC8wPXP]ca%~:gW;BC3^Ev;52~%l6;958OLmX*@~)lP*)aKpNE<~~~"
def wild4 : List Nat := eval% b90List "$Wb*65BXTGVQHRCs$~Fi|9MpKoFS%xJd&d~%$NZRoA'v]CvB')T~,H^gtDiv?9[(uPp~$;rL+rsSxX,L6t&~36SY_HRQ(-^|Dn~%6Od>|MMlwdxR`~BhC7z9Nyu^9'U~&/tWebj>Cl#Gg~o?`.*{c+ZMd~d$LwFV`=%Y~$F7?qW8T,~$6UGG78"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
