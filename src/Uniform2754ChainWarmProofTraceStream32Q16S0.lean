import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,16,1,3914122112914903339345742,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~&NCP,r}hv&BYb~0YR4Iq)K2jDfB~);pu,*bJDANu.~%]Kz*kf),r]?~(SFvObN@f7~(Jfb48T{"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List ".GCiu:AQO/sfw#o&E(5>Y5834uivJ~&XQ`f=$hM:%|[[MiNGW2vSyTQcjY{~0jPaVD(*_Eo2*,q1u@h=<Hd1aVlk~5I,'dS_z;`0b3&<{Zj5+k>oPW8P~11y[LjEI}LhO_A5S<[:6x.bdL4~)WDdaxHx?D1h9(o&^5hXDt{Zo~%Dg]dX^ME==9uK&Ji2]Gz<sS~^,kDA(LchK/@+g&z6WFI%q~/w7a;B8r}Pe=T*3WnfHU9~$xS[zc_rv^xuzB5*P7a+~9r4KGIAaLKv&?xHPnK~%0l<'|tn<?)5Z<_j9~26a[Z)i@$umpl+H~d$,3HQ|zIw4n:~~~"
def low0 : List Nat := eval% b90List "~~~~~~~2Fp{`#<;Sle>9~&1G`RH[%r6kCp~CP&^]M.nP:RY~~~~~~~"
def wild1 : List Nat := eval% b90List "1D59?HSH4;v@/U#bv]c*~9*l9ptfcEzjhKj$LQ*Fs~2pjcp;rt2brc.*=^NHRI~)1Ivj9HN[vZbq#,CtCzz~$_qzi{gJZ:0uqJrkv4#h~?<F0Ydyab1/#UZ#JCzl~&O2T.0j5`r`q`/qU$1@~?)sXR}:,rzSe9)he*W~$S@[29*2J0&AUdk|hH~'G6%b+eIGTui3)<y?~(2/c>TrDwzUT3VzD~=0k_PVO;JE{6Ar~$%^u{^X${sP%}~%e=vMseG7=e~'x6RVR3h'~(OfiZty~%nw7z"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
