import Uniform2754ChainWarmProofTraceStream32Q17S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "$nnjhL$`)3.L:jWPY-wH)$)%:~:,eqd@O5P:J:/<A-zm|+9#3H~g@6|;_M[CraM+$)zf;:7Ev&~Pr-2CtXh:Seg.XncvHiJ>g~2e)vElB2jt,Of6,a^}_CK~&DBqnk='S/ar?=2Z|Ld_~OzETE0EkKd8Ju1ilq8~'r'+wuq#b#-^q^my%~Fb*'H[.dE_f%1@^~%$'_9N#iEQLt6'~~~~~~~~"
def low3 : List Nat := eval% b90List "7}rzfOd_t>R8#_~:7e7eFk.*b<{EC~8<yp?@lPhMdmR5~1*N.0OXst}c<gG~1@2zr^wE0L$(gS~*lLMiT*0>,fV9r~)-3h-D]EL(r?w(~%S<0Y6d;;xO]nj~Fgsy.Vg+CS(P0~2&$OLyS;-bEH~~~~~~~~"
def wild4 : List Nat := eval% b90List "(|J[s'b`'N7Of{BSC.~$Z]k7x1B5X9=zYn[Pm~+tp+G[jSg7/&GzylF~OE0%B*sC4wnX7&r-~(ncd.'unT{9{>9||~h4}j4cG?2S=1+P,~)JFR@x]5?:1Kx/b~J^H>.5e>oJ)V:v~$|UZqfAR).9DIm~&g,H396c+oZbg~&KQGhJSLQ(yy~9heyGLM<om~$<L:gcYcO~'v1ej$+~0goD&~=Vv~D~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
