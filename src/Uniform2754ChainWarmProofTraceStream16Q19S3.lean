import Uniform2754ChainWarmProofTraceStream16Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "/0J{aG%x80PJ{i*[F&,-:yL':~$lqlB|1E5'ak/KN.?r{]&]r:M~(R,ynkO11T<bYYl]m8Fb_:P(~'>aYy&l'X/#,q:]/ee4-L6E~$e<{#i0aiLCBu(>9a<tbI}~JKz_&zxN-,?`t'LWSs[O~*%6F|.202&+cpy%Qa?y~wGbkqHlQ/44}e=HDj~+HU9)oPumb|BQ9P3~Y&ABfe%kXFWC2s~~~~~~~~~~"
def low3 : List Nat := eval% b90List "a$Il:8[vpNC]xe~aT;|36Y'gRbb4^~PV}d-M%Erka1?R~L{,drS9nbYKtMP~I_N?3+tu2:Usug~A/X^'rr)%l2;7;~1lX_L`l.hch-r*~/GQOT0(MmJmsji~&oHJ2fEg.tVC42~&k>9G?X#8oA}S~~~~~~~~~~"
def wild4 : List Nat := eval% b90List "$P4riJvEAV*hP0y&CMr~I(qKbY'7w>D97K=['c~%J1vm]r8.+kBn8[X{|~/tJu4mql]k.F}IOw-~$cTUt3vt0O@.%o+%&~6wQq<<3'5I)E9;g)~$qt]bBLn#$q1$&s}~.#9=u#Mo$PpGoq6~PbtE3/WMqq|;=z~$+Q)/I2hfzglYR~$%GT;;IC{Yc)0~+[inMrc_%pF~]s:p3r`^o~&Hw^3;Pg~1:l)O=~P[w;~$55~&~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
