import Uniform2754ChainWarmProofTraceStream16Q14S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "&]@(}ZdNK4jjUuc15;AV%2~N3F]ajdh=Y(/zgM:j'h0v~$=dHQDcC71z2[s(`KJv)3~cz|R%g><sbLH3:+c;*k~4j+@0bo9Gbt?pu$a#I~%du>jWosZPn@O;Q|7~>?x7C5UC54Pt*)n~$v8?Z9=Sza*L4o~~~~~~~"
def low5 : List Nat := eval% b90List "&,5:FRD*3?7TwX~&XDqmdo6YWVadN~&FD@s?Eq2#V}$e~$qtruWV4>s8/A|~$MIJLp[J'@x<:,~ob$ncP[(b<1g.~1GRfN'(F+lx|d~3%vyF2Co_poj~oPy{>HBNq[~%xS){%,_a~~~~~"
def wild6 : List Nat := eval% b90List "(LUD^w]@LEp[s*K~$,@]mP61`[UfBqW~*VvVC(,o{u^F26~${R:z0/J(jvB%F~$N;r7NIl_^>'D(~okHar9kz1||E(~1HGIkm0O%:1B3~3*x^ezsL;j]B~$'Ud5/lO>rg~Q5oj8Njp<~KV6T]^vT~$``Apgk~'797D~)IH~)"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
