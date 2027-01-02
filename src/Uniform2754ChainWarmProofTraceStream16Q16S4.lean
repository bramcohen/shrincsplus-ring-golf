import Uniform2754ChainWarmProofTraceStream16Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "m]19=HQp.MSJlW%9F/OOq(P~,|R$)2_6#skk<ZNokPMI_lt~@9>+A0Hx3LkRu?S&1tIX4u~5^VB>cQD#?,c[.Og&=@G?~(NOV|^7fHD{ed^lQ<LV6~$'jlfezOX8ypVRJnSDi~0DeM(>wE|'g?ei_t`~$4&0V_P{6C_Yi^ou~*#wcgEiqLz677E~~~~~~~~"
def low4 : List Nat := eval% b90List ".B&_$%Q}v0*qF/~0*lhJGSO.d#9n<~+x`'U2*(^aH6j)~)/WSePT}.c2i0[~([?Tw3X2m6obS@~&pa2CTZhWb|Zy#~$zjN^^&LLSxe_y~emaz:O[UtQy9Z~`r<*h)x=,pmn~&+=>h/xh9.j~~~~~~~"
def wild5 : List Nat := eval% b90List "&0OYC/4?>}@.b[YOl~c6;%'.dc.d(07Qnv~&.5&j<BkeH*HpaDj~.*;]G.j>m)D5'n(~$2p4RUyeV#WV}6L~4M[H%fS}wbD^i/~&0fhI:e^rPB5%C~lZ:XNB+X/Cn|9~zcNZt1UfKa5X~aZq,'d(nl:p~ZRKPD4$lqO~&H,w+@P')~20v5/x+~NVS#7~|hm~$;~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
