import Uniform2754ChainWarmProofTraceStream64Q12S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "IEE_(D%?Rn#LSb0>NLJN_Wm&>vw~'u9pMI5DJ`iL$?Z|HEe&y/W?oy,~.$GMS:&Is;xU=;$XA<tH*@t_h=~'*y644$I0MQxn?(Z<>}@NAXaa~lGLX5PV[y#ZPk2d'zp]$$UV~+EEy)A[g7.DN:c$?yz^J4D~^@n9[+vb$Tx|zA`p{XCF~&$62KaVHuT152^xw&<O~,h@Is+te)I:+DcTSr~9:HTA+a']A='N>2~~~"
def low1 : List Nat := eval% b90List "%*#Ne5hkQAc/0m~$>ZpPAv9VA<)A*~paYA}l6x$1?$^~$aiTCK/dZEAR{>~(+ju=hQ_>y1%Jc~0ln]a^oAa0s[hk~<Srfb0#zec^4ym~/kszdI2Z#.:xM*~'^BCn3x5t|`P68~Sa6wR%(DcO6nz~~~"
def wild2 : List Nat := eval% b90List "%/hb|I2yBQD6wDI6R4Z~$/tzpone{.hmZW2a_w;~4uuNC(ZNz'$se+&/Nr~&H1[WlZVuvp_|np2pe~]KBCq{5H%37p8a/P[~*VKw4Gw(?GZ$3`4&]~d,MR4=ZNkGh(v`1H~'*B{mVwVmhKv4z#c~3T#*#F<UBg/Hp{D~Fm,pHW'ByY#{nM~CbGk4k1lycV9[~`|#B9.[7ZS%~VkJ++)P+;"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
