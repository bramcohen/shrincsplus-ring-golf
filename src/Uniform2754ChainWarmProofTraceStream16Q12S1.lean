import Uniform2754ChainWarmProofTraceStream16Q12S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "'+=8pj&z#-B-&a4j9Ke3eEZ9*g7A~]lfCy0U0br9G,%H$v|#FXU#q5[}~$OF<;gPDPMC9vY]T,u8{13JDKk_~YQ`GhMfSHm(t^:ei0c}LM2Zk^~-=>nk]{v<{$3T@CztPQA:ed(~$0'ntV{k`n[k%(@uDweE8vo~*L_u:[zC)^1%pySk-}m)I~D/P_TAhFFyYkzw',oR4~$.cvG3MFAv[SePygMA~%@kEk+.xR14L1f@,~~~"
def low1 : List Nat := eval% b90List "~~~~~~~'wNrwHlup(:^l~(0;'/|;=8U7Zv~$a3`6PXa(oHV|~~~"
def wild2 : List Nat := eval% b90List "'[q.qFO:536ZMeQf,n1~',S1g/.4f)b'_,h@V9U~$eo+xBPCaaF14f$ZoVH~PMsEU>,MGfa/U$)MT}~+xV7m`^D`CugaV$C9Z~$5N$eNk^%wGD1IaQEp~-2d4^-8W;Jq6Z-J8)~_;4^$@z/_DvO.6p0~%R^L|vEe/Cx?-A}<~(_x}guD$'#D`t},~(>EWla'[2<.8<*~-<'b+^|9Jwb0~+ukc`lN4C,"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
