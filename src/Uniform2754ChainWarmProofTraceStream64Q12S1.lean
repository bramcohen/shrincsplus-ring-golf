import Uniform2754ChainWarmProofTraceStream64Q12S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "IEE_(D%?Rn#LSb0>NLJN_Wm&>vw~'u9pMI5DJ`iL$?Z|HEe&y/W?oy,~.$GMS:&Is;xU=;$XA<tH*@t_h=~'*y644$I0MQxn?(Z<>}@NAXaa~lGLX5PV[y#ZPk2d'zp]$$UV~+EEy)A[g7.DN:c$?yz^J4D~^@n9[+vb$Tx|zA`p{XCF~&$62KaVHuT152^xw&<O~,h@Is+te)I:+DcTSr~9:HTA+a']A='N>2~~~"
private def l1 : List Nat := eval% b90List "%*#Ne5hkQAc/0m~$>ZpPAv9VA<)A*~paYA}l6x$1?$^~$aiTCK/dZEAR{>~(+ju=hQ_>y1%Jc~0ln]a^oAa0s[hk~<Srfb0#zec^4ym~/kszdI2Z#.:xM*~'^BCn3x5t|`P68~Sa6wR%(DcO6nz~~~"
private def z2 : List Nat := eval% b90List "%/hb|I2yBQD6wDI6R4Z~$/tzpone{.hmZW2a_w;~4uuNC(ZNz'$se+&/Nr~&H1[WlZVuvp_|np2pe~]KBCq{5H%37p8a/P[~*VKw4Gw(?GZ$3`4&]~d,MR4=ZNkGh(v`1H~'*B{mVwVmhKv4z#c~3T#*#F<UBg/Hp{D~Fm,pHW'ByY#{nM~CbGk4k1lycV9[~`|#B9.[7ZS%~VkJ++)P+;"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
