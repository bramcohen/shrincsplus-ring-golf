import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T6
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
private abbrev L := SearchDiffProposal2752.level 18446798701602677395
private abbrev F := full 200
private abbrev C (a b : Nat) (x y z : List Nat) (m : Nat) := lev 18446798701602677395 a b x y z = true ∧ m < (F z).length
def tips := List.replicate 423 S
def v1 : List Nat := eval% L 7 422 76 tips tips []
theorem lev1 : C 7 422 tips tips v1 76 := by decide +kernel
def v2 : List Nat := eval% L 4 76 157 (F v1) (F v1) (ShrinkCostDiff2752.readB89 80 "$#13D8~:@vX}3[L[&Jy3W1<vY#c*UI|P]?zX}2.b$4Qo`GfE4?fU7|9e*$[q&(ma}XoL>JDqD;J)L`Fdtg:]JB6Z']>$OqXqV#:We^2'js;G1=#m0Z$bkm|vIx2h}b{#yPfFp`zKQ8Ny*I7G~zg=]@{M)7OLgD|_@ITmov_py.c=7ef7GA?&$Wex@Yi>stn=NzDWGSn]}(^g3saN$%qiL_wm#e)/#%H#UM]v3?(uE4)3;m;8}3V??Si+IpIwE_;+27Ab+R$9(nUvV1#2A.@uS'D@@nvJurd8qWk{}FRrv[i]B*6((K%2YS9D&EE#:>rgo@I6p:2'ohA:Pdw:typt.;x9):|StT]pbWJqDjZYTAj|(Y2MW*rSPu~7]BU%}<%j(HKJ<[M'+ZK+LyI/>((rX]c3:HB%/u)}lpre?^E7dX:;4JoN:_CPbf)`x@%U$`hk?9`]0Ww#av%aAbC<[8~ciZ|]guJp'zJ<c*MK+z3>KWA?3O.ex;BzX_hI(^JGMyOP:YvI*rkozD(ix:}Kw/O;s>|2^7~qpECb;^>3|AY4ID")
theorem lev2 : C 4 76 (F v1) (F v1) v2 157 := by decide +kernel
def v3 : List Nat := eval% L 4 157 636 (F v2) (F v2) (ShrinkCostDiff2752.readB89 80 "%^4~DdOnWYUH%x>8oetpLKYHbV%J|'f[0]3]Lp5f}o3DtL<(*0Cztm}I|_hi`kV4$E+[rytGQyIUa4pyD/|H^l{/?K+=f;|~mL0s?;;(E_J~x>#CuV5*NRSpB2.>3p|[#M_~[zpMFrY8Xy{Z[+y#ggsGGA_m:ne;j;;t1;(HOx;[UrwucBpYh~4b_u6D+}Cx%7/r{9'bmL(uwyD2r3Ud3WEBqVEh#I2'[SZ@K)jWL)Jc2NUL3A(DC[e@W76Hv%J)Q{F3hl|?ZgpO1jeYz{ElY`m93sS(l*LM}[lywR}5z:N:SXcHkG'pXh73zRfbd6]rY5#Q{tH<{upeK>$}Hs/|AkL{YOQNm@R6~22jdbpM$rPC&*^GWGV^48@w#5?RH<4_#&x(9LRh=JcirRwO/j5+=`8qgcYzm46eIW#=:U3IlO}9xz/fT]du<sAQ.nt]?UG2i`A(BFeGh~p{?bmVQDB}|{pEE*jz;'iK0m5;0A4V`uYd#Plpz4wyr$8:4X:A]2PG8qJpD{;V.'13/gFzJ4V:O}tZ*z]}3]tce%4Zlj4(*k[j+~sy")
theorem lev3 : C 4 157 (F v2) (F v2) v3 1096 := by decide +kernel
def v4 : List Nat := eval% L 9 1096 763 (F v3) (F v3) []
theorem lev4 : C 9 1096 (F v3) (F v3) v4 1965 := by decide +kernel
def v5 : List Nat := eval% L 9 1965 1020 (F v4) (F v4) []
theorem lev5 : C 9 1965 (F v4) (F v4) v5 6839 := by decide +kernel
def J : Jn := ⟨6,6839,406732584240120397706884074318359686830,281814411383153,281814411383178,18446739670360424861,18446744073743187025,19674677611044432999,23488486069402618661⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (F v5) (F v5) = true := by decide +kernel
theorem fee : (23488486069402618661+1099511627777)*10^10 ≤ pwL 18446798701602677371 16 21762 * 11938438556 := by decide +kernel
#print axioms root
#print axioms fee
end Alias29.SearchCost.T6
