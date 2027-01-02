import Uniform2754ChainWarmProofTraceStream64Q16S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "<RLYH5[DlGau4D:Qq6Xv?~&O=0Ixk'[(|-]TdAFJYAE~,zeiy5W;qeDpPT5|t7{G~)<FBW}>g(y%e+3L;4^m~${,=llV/]`q.b<8:G5~EDs#%f1z#e7S'sTN~'6=_yioW{]'_qwg~~~~~~~~~~"
def low5 : List Nat := eval% b90List "&%|RO`S}C(BOtLE~'0Apne+mcT2ALHF~&8=bx+SxiQ1:.>N~$v0}K@T-..n(:yZ~{0r4w12iF=Q%'u~>${0t,FQ9O%aBT~H]ta@p?%B|t_A~&[PD?k_v<NUM~:L,*@JRf7#~$71h]-cRW~~~~~~~"
def wild6 : List Nat := eval% b90List ")qeg74mW07-r6X&~(:]&3Wggt8=9<uZ~&@Vp$#5?h.WAW/Y~$vW'*j7n96vuTdm~{2P@]@o[8CzcSb~>%'KB=7;>frrE}~H^EKOPP)R&5*A~&_2^otz1m-_M~D^}p3U5Rr#~;2^v3]rgy~8}VG44.T~$F%U7#w~(ty=l~50f~K~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
