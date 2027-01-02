import Uniform2754ChainWarmProofTraceStream32Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "%^4)bZbk[Pj<;'KqqHi$uEHm']s}~Gx;b)_Zr?@7<H#|M{xX[)8Is/Be~{ZFtdghP[KOn$cDptO8H/|/$FE~SG3&F4l5.2gF]*a#Q=%|vSw5F~0|oN&ignNV8Q(PBXfGC'a`up~%74J,Iu|s3oOCB(;](6'p;=~;/QLcyFZb|_sZ4Z$]egwY~${1b5hoekP9hkQ+`RTNV~/01*v<'5x}'lj[{wY1~R8a&2YE_CwO(46N&~~~~~~~"
def low1 : List Nat := eval% b90List "&F/)f+Sa_m:Z6A~&7R,N|`#_IViGx~&;::ikHC'hVFSe~&^5*Hm'NqK^Ar7~&pX=#pz]s]6r$Q~(HZMy;wY7R:J4^~%s/RC933fR7%p=~%Obo2jP5l18^|3~$COEAV'A8:zknC~Q5QLpP7]}z9ea~~~~~~~"
def wild2 : List Nat := eval% b90List "%Z3U<D9_oE9MoZKL5f3o~$y1<K[Arpb+}OAH2v:p&~`9{;qK'y.#d{ozgKpBG~4F$;m9W92G8Sb^<3@%Y~&5sC1N`jp=TExcWxsUJ~JJ_>5*p1g&VZd06OaG~&Z43O;%M8Q<9Ni1V[$~8mL5[eeXFNqdPECwr~t;A+IobVzcH#*|)7~$|k:6(RHRZwI=+a.~$s[>9o6ZLsU<)c)~.Fe?Fg*lAo<QY~No((wBgY<x%~$Jzp_h,ARn~%xz`Se&W~&b|TWU~%1:k"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
