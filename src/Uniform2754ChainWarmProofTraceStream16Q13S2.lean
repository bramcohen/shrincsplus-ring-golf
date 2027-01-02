import Uniform2754ChainWarmProofTraceStream16Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "_Gq6A1p9h9Kaa%ON+Txi1|R>N2~*+I#@aCZa`yMm0z5)9C[qbczW0~6YdB;nwAZpx}>WLrK]4rcj[Mi~,]j2%kzMTnhE27]m=&Bv{:bD~%H?2K>W}G=UgaFpo+gv;DNT~D>&:ROMb.>qZt&?iY[>Ht~&8c95oy4?P+0>F^kH_dC~8(21_x8rcGTJ;8n:Mp~}IxR/O44ci]1?e1;~&&2%&LK13qU$G/A~~~~"
def low2 : List Nat := eval% b90List "c5QTyhmGlSO}b~Z4M>c[.WxI`=9~gwq9gU|P*q^,P~y*3|>l:*Z$A>7~$B^.^|hi^GFA?2~$4ND^A[`Qg^v>#~X*'|P)&sDaoN@~S3gn0wTgW*Ma4~7cxX5:bp.17A`~(tOPTK{NtPiK+~~~~"
def wild3 : List Nat := eval% b90List "p)jMWfm+>Lt=4;_u<P~EKvIE]Z}<VrT]tW1(W~&/6o2Cgl.3}RO>4&:f~>yJUWd{Cy#{2B;FY`~'/{wy[z|/&k|=*1<<~T<Lhq);Sg4(XIq2p~'QM@=$BC@F2$S[:*~=y&vyUKQn;[tM%2~$,W0}Sx'Hg_YwDD~%QRLHcD>;p6K:H~%<Db@C&8c+?p%~)M6`'j@1'<I~.zbXl%/&;~+HPBY1'"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
