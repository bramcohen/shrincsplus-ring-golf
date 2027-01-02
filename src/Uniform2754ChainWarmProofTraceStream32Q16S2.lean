import Uniform2754ChainWarmProofTraceStream32Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List ";'6<$<EUTsGwZ8?K}g4;0e?W?h~%|%{c3shJtr]pLbOf.8owkBn8n~+5'A(&E__)S2<|P1=&2P%W}(@~(&REbV^+V.tT:4^(HdrOuaNj~$T`gA7m7bA8FbU^gKY#IK]#~>;?=Y8KRfxBgdnTTmjC,;~&K5F&Q+x,<6*J/Se?1{?~A);lA|u'*FJ3K6YZq[~%(B)DsB6I_Y96b+1q~,K_mQNcB]=m)_vi~~~~~~~"
def low2 : List Nat := eval% b90List "4NrN]j?[nnOnut~4$eF4W)TZs;@@6~/AvEtJ^vN/4]J?~,cEntVAIIKoh,*~/>^O7)=(4`*VB0~)M,M{H31wf$q|b~(Sh{993,V(*DGk~&0}Q8[z?x%}`F,~$OY`<Vvt,^%?69~Al$`5BZ|M|J+x~~~~~~~"
def wild3 : List Nat := eval% b90List "(vHL8KQaCNa13zm7<+X~%TnYzlm=hT_hl|gY<}[~9<u&u69mgt^?[47]]?~%(D`I(cwf#8pGM:Wca~?yMc)>uVcQY(9PqpM~&`1Hi5#shUW5G4r@4~BQUPlPvbmxukR4{v~${j=/AtvQi8HpWj)~*RlStkYe0rMiHy6~5'oxbaUU8;3_=;~3p)SHi:@8WHOB~||t*3xmW?^]~',),VA+tWp~0AV9Yyd4~=Ggzcz~D+@|~6k"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
