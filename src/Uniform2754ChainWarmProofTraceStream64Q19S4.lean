import Uniform2754ChainWarmProofTraceStream64Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "*nLXd_Vg+M<M6lY1K:_T3KO~$0`urxrl:FxTc1)}Y^AJ&*W~&Ff8XAW^Xu7Jc57WiqTa0U~%N5N,U9BZ)bczuwG2duoR~w%hDWK.T%W*(5TO_gW4~7B571})s:*xnj')J;@~&4y%GtX?>y4]Wn9+l~E0b'+_5n8+T7k:7~~~~~~~~~~~~"
def low4 : List Nat := eval% b90List ":Jf4FKT2+F]59Sk~=PC{:Ts;nBed]Yk~9.7Bo)Oa_kF{lrw~1DhIx>aO]QD.a&z~.P)#(Y/ikF*2$$i~(u2WYZ9AuEGJEZ:~$pjkI,+b0A`k{s/~&T3N]@Orcq4v=O~AUtxRml1PI_E~%&tbtSW`)Xc~~~~~~~~~~"
def wild5 : List Nat := eval% b90List "&'l9a.2p=D^H`@p^5~cLat)*L`}S)<Uj>5~&I3FI8r*je9fYf?w~;0G7ZMAG(lNWnM%~/N9/J7XnS@aQJTg~)%76|8)7*RfQSuh~$qmcCN6M1JNj^iH~&Z/OFz)>[*_;f+~X;>seHDb{{@@~XrYl<T:FpQ'~U'Dz'q%S/V~'R7P8CDv8~AVA)>dK~$eJovk~*$$W~9u~%~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
