import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,18,16,303546076560533031818327804,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "1o?Eb,hiESa`b~8yNZZVzV=}Fww~/y)2Z:|x5-{hW~'c?0-a_$A+rp1~$45$I.1_a7}Xa~%1P1]g|-:vl@h4~=*Y0]Ed/7Gw(<~-2*izdi6)?O6|7~hk.v8UuLPa/zf~*'@TZ_*dkx:Wzd~<Bd(w{+BpamPV~Up)*3uutkBcp9~%e.v)z7+Pc$pV9~-3]:kT6T&|2i~@D1W^G{k#$~c(9-?,>t~$'}$pXh~}Za@~Js"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "&Rj/2rFC_H)7HCehScJ(XHBX<fTT(~wyT2HDcz_]8YR+w*69V3VNJX(=9i~%TtDt'dp})PSeSw:W)2C=fmh9io&~%4q'jeI%EBN<JF*jj{6eYOd+gdy~$#@9sz7pjfrb(Y$<_Sn{kyU6}R~>+z{rjpJxgPs=@R>Z3S+zqCk~(sflWkvE8PXl3g_}Qxr-B#]~{XcVe&3hjV}u81)zs(&Q/~.AlEH0b@bMz,X<|L&7>1~$2.Lz:&ZL`MuNRlJ004~+`[x=*O,mN/YUeY'F~V[jNim]BX?unR3u~~~~~~~"
def low0 : List Nat := eval% b90List "7s7%QOa-D;o$^x~;j$>SQp`rurgZm~fME>GTT^[/bv1F~/IKczeM*2Lrphx~:l=IX[+tW6K2OT~?f3|@$;n1`MF|n~/74FZuD`<)i'nZ~*^x*W6gu`xlUcD~2&|^m'HX(bg-A|~+#.ncw.4kelb^j~~~~~~~~~"
def wild1 : List Nat := eval% b90List "$4g}]H$KI;_GrV)}pQ|;e~$_%}I`|[qkiO(ZNrGYTsc~$$b`YgMTM8f}5@5;|UR9a~D(PU;BVp$FZp3_3NgMV'~*gBU,Bpz?kq+J47ucIE#~$8GR,kW{`wfVCY$0hz/0~/BrsB`PAf[M2ech@XEw~xz#k|rd}v=d-A5@h0y~';sF&GiS1*&$K**WTR~.@zz?k3yj<cD$;DD3~/o+lA8)w(9a>EUG,~$#zC,U?|1MOsae<~([MJ+I7Q#%+Wz~;C9KhB_Bt7$~tBZ(b]{{F~%2<pM.O6~&_mhM9~&or,~$u"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
