import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,11,1,1202124279565404851607556,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List ")66yM/Zz6v04%sS&aqUH$E_OQvoY,~$is>9X>4J2ikwdVSF=1NE;83;R/X=~(/&bVZ4hs'%J;JjQP(KixfhXV#Z0~'kVS8BBWs8|QiQz@)Y:9szB9B#m~%=pS`b68L}<Zw3P>*.p&>$xSME~a?0bW$y,WW(S4&8[NRY|D}Vo~/y%'v)[ZoaS0n,:(;U$mVAb~$[o.OFIRoK9ip2v$0U}i6B~1Of@wyVCc#,UP0.@(C8t~nH]|/X(/Ut<@d}{*IY~%`+Q|@ApaO&o]oe|}~&sDEyb&jyTsE=tS"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "%JBEK{g5v8F[lzE{dEm~&l@74pk)_CFJaMAN(ca~%_+RGd[6CJfoi1]]vd$~$*tgb/dV4YNnh?4oD3d~=xM|,)w,eQ2?{9>3Y/~'f{bU+0^C+{;#:G$6e~YHn_m_Z3b1RU?<2O<~'Zacs[^urB?rN|qQ/~:x5oZic:rSk3$[pG~e`f'Rzh89)dxR^A~nNmA3o#5nreAl4~cf^vhQxR/A%'"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
