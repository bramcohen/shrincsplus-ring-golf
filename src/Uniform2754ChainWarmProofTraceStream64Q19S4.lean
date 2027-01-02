import Uniform2754ChainWarmProofTraceStream64Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "*nLXd_Vg+M<M6lY1K:_T3KO~$0`urxrl:FxTc1)}Y^AJ&*W~&Ff8XAW^Xu7Jc57WiqTa0U~%N5N,U9BZ)bczuwG2duoR~w%hDWK.T%W*(5TO_gW4~7B571})s:*xnj')J;@~&4y%GtX?>y4]Wn9+l~E0b'+_5n8+T7k:7~~~~~~~~~~~~"
private def l4 : List Nat := eval% b90List ":Jf4FKT2+F]59Sk~=PC{:Ts;nBed]Yk~9.7Bo)Oa_kF{lrw~1DhIx>aO]QD.a&z~.P)#(Y/ikF*2$$i~(u2WYZ9AuEGJEZ:~$pjkI,+b0A`k{s/~&T3N]@Orcq4v=O~AUtxRml1PI_E~%&tbtSW`)Xc~~~~~~~~~~"
private def z5 : List Nat := eval% b90List "&'l9a.2p=D^H`@p^5~cLat)*L`}S)<Uj>5~&I3FI8r*je9fYf?w~;0G7ZMAG(lNWnM%~/N9/J7XnS@aQJTg~)%76|8)7*RfQSuh~$qmcCN6M1JNj^iH~&Z/OFz)>[*_;f+~X;>seHDb{{@@~XrYl<T:FpQ'~U'Dz'q%S/V~'R7P8CDv8~AVA)>dK~$eJovk~*$$W~9u~%~%~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
