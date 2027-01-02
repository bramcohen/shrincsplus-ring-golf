import Uniform2754ChainWarmProofTraceStream16Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "m]19=HQp.MSJlW%9F/OOq(P~,|R$)2_6#skk<ZNokPMI_lt~@9>+A0Hx3LkRu?S&1tIX4u~5^VB>cQD#?,c[.Og&=@G?~(NOV|^7fHD{ed^lQ<LV6~$'jlfezOX8ypVRJnSDi~0DeM(>wE|'g?ei_t`~$4&0V_P{6C_Yi^ou~*#wcgEiqLz677E~~~~~~~~"
private def l4 : List Nat := eval% b90List ".B&_$%Q}v0*qF/~0*lhJGSO.d#9n<~+x`'U2*(^aH6j)~)/WSePT}.c2i0[~([?Tw3X2m6obS@~&pa2CTZhWb|Zy#~$zjN^^&LLSxe_y~emaz:O[UtQy9Z~`r<*h)x=,pmn~&+=>h/xh9.j~~~~~~~"
private def z5 : List Nat := eval% b90List "&0OYC/4?>}@.b[YOl~c6;%'.dc.d(07Qnv~&.5&j<BkeH*HpaDj~.*;]G.j>m)D5'n(~$2p4RUyeV#WV}6L~4M[H%fS}wbD^i/~&0fhI:e^rPB5%C~lZ:XNB+X/Cn|9~zcNZt1UfKa5X~aZq,'d(nl:p~ZRKPD4$lqO~&H,w+@P')~20v5/x+~NVS#7~|hm~$;~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
