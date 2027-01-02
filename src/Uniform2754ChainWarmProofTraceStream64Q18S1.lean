import Uniform2754ChainWarmProofTraceStream64Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "x4)}LTm0UY/&BMkXKSJL+WRjv&*~0OX*n4Fye.*6degje,`u+CS1AYp~BR8qecZ_o+0_A4`WEN.aV>yj)h~6q$4Q.LE)O<8(@ALU;O_xlSt(~(|rBb'^yAO:>8lOP2n[oOMn[~$6<JguuJ/wXBHw+bzZ.JZ3i~3+vJRVCicUl'Tcoo5DbDV~$V`tv1L.#jWQ7^J.+:;}~/(G3IXs#ZM'|]'r%+K~^xbZuy3jOHn5AByC~~~~~~~~~"
def low1 : List Nat := eval% b90List "+OG4R#w%eb_8ac4~+LVkxl*o0bFF+g%~+FHcQ`H[&OG?7+E~)cGU6B2TC%r%|3S~'l&KkNc(/J.'B#l~'cuAI;XK=f;/$eY~&D(GX4q>0>h0U#@~%F>eR^(&jZ9TW>F~$,Jd+H.I[,>?u#+~4'&MS;HSha+mT0~~~~~~~~~"
def wild2 : List Nat := eval% b90List "1.DgNaK_;Gi&T;w}DcB8~*37ig1Btj:Nh2NgJ:9K}~$?Y,Lwc?77arl=g]M@}'~<LF#:.#<my`'<MD<po7~'W;X@@|6rFDx1c%@r)*~ZdEYyC?RzP9j&Dc}pt~(03y`ccR7.I_U4R'TF~A]xE<gDzvegEp3Tr*~$<#:NNGac}TQ2;@g/~%o|8hiwn8Y(PJX]q~%eJZ$yuP}jAd[b]~7m']B6F%u^[ef~$</?h)p0sisw~(^$5y;3V`f~7)6yr@LT~SOOsel~w2:2~};~%"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
