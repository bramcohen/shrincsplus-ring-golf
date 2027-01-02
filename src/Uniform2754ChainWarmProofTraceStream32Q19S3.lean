import Uniform2754ChainWarmProofTraceStream32Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "&N6yY)+Nj92$h35_C)A8e4E])~QC)7Y9h3N72_3mPazpI_;j#(~$R>?2FJt3^/Fv<9smnglF=WL~$0*HxCx0IbW*w+i9Y/96.j<~J`F;.>I*.|YL+A9?.fMky~,E&0aTwozeGRDFEX>TJb~$XUDyYiUldoN0G^ooP@~5kqa;=:_iaD/toM(j~$d9$(em0d7Nz|,<#~,zL?Bpe:3zl8:S~~~~~~~~~~"
def low3 : List Nat := eval% b90List "p0>v6mEvx{w]mL~i%ISZBf@nj0hPe~bMr.W+qW+EQ7Q2~i8xMq^j/*4mjma~K.9qQ'JcX`%';E~I6OT(L'AW|(+m2~BgAg#(.8/m<w0u~0GdB3SqL1zS$vh~%;lZXmhnmVemx(~tw/C*aRX^d75~~~~~~~~~~"
def wild4 : List Nat := eval% b90List "I]QUbpj<tn*^;KC4JK~.Kz<'s_n8d]e4sgs+A~_PrcKHoO*E:Agp)I5~&@%<yakwgXT^x1VGE~JHspzv_D,xmLQOc.~'|O4eJ^jb>C<b81k~Mko}06pngFxhkwE~%nINfV8>@3g*E_J~0Pg|V%47bY/|'#~;l{Pz2fYpH/Rp~:,H2lz@tRskX~%&LA`*xvTYq~1C:`WF{uJ~jCud#E:~&3D?Lw~,v&F~:z~%~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
