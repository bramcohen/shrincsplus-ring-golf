import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,11,1,1202124279565404851607556,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List ")66yM/Zz6v04%sS&aqUH$E_OQvoY,~$is>9X>4J2ikwdVSF=1NE;83;R/X=~(/&bVZ4hs'%J;JjQP(KixfhXV#Z0~'kVS8BBWs8|QiQz@)Y:9szB9B#m~%=pS`b68L}<Zw3P>*.p&>$xSME~a?0bW$y,WW(S4&8[NRY|D}Vo~/y%'v)[ZoaS0n,:(;U$mVAb~$[o.OFIRoK9ip2v$0U}i6B~1Of@wyVCc#,UP0.@(C8t~nH]|/X(/Ut<@d}{*IY~%`+Q|@ApaO&o]oe|}~&sDEyb&jyTsE=tS"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "%JBEK{g5v8F[lzE{dEm~&l@74pk)_CFJaMAN(ca~%_+RGd[6CJfoi1]]vd$~$*tgb/dV4YNnh?4oD3d~=xM|,)w,eQ2?{9>3Y/~'f{bU+0^C+{;#:G$6e~YHn_m_Z3b1RU?<2O<~'Zacs[^urB?rN|qQ/~:x5oZic:rSk3$[pG~e`f'Rzh89)dxR^A~nNmA3o#5nreAl4~cf^vhQxR/A%'"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
