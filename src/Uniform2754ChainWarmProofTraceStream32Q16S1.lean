import Uniform2754ChainWarmProofTraceStream32Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "%^4)bZbk[Pj<;'KqqHi$uEHm']s}~Gx;b)_Zr?@7<H#|M{xX[)8Is/Be~{ZFtdghP[KOn$cDptO8H/|/$FE~SG3&F4l5.2gF]*a#Q=%|vSw5F~0|oN&ignNV8Q(PBXfGC'a`up~%74J,Iu|s3oOCB(;](6'p;=~;/QLcyFZb|_sZ4Z$]egwY~${1b5hoekP9hkQ+`RTNV~/01*v<'5x}'lj[{wY1~R8a&2YE_CwO(46N&~~~~~~~"
private def l1 : List Nat := eval% b90List "&F/)f+Sa_m:Z6A~&7R,N|`#_IViGx~&;::ikHC'hVFSe~&^5*Hm'NqK^Ar7~&pX=#pz]s]6r$Q~(HZMy;wY7R:J4^~%s/RC933fR7%p=~%Obo2jP5l18^|3~$COEAV'A8:zknC~Q5QLpP7]}z9ea~~~~~~~"
private def z2 : List Nat := eval% b90List "%Z3U<D9_oE9MoZKL5f3o~$y1<K[Arpb+}OAH2v:p&~`9{;qK'y.#d{ozgKpBG~4F$;m9W92G8Sb^<3@%Y~&5sC1N`jp=TExcWxsUJ~JJ_>5*p1g&VZd06OaG~&Z43O;%M8Q<9Ni1V[$~8mL5[eeXFNqdPECwr~t;A+IobVzcH#*|)7~$|k:6(RHRZwI=+a.~$s[>9o6ZLsU<)c)~.Fe?Fg*lAo<QY~No((wBgY<x%~$Jzp_h,ARn~%xz`Se&W~&b|TWU~%1:k"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
