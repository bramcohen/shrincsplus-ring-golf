import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T5
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
private abbrev L := SearchDiffProposal2752.level 18446798701602677395
private abbrev F := full 200
private abbrev C (a b : Nat) (x y z : List Nat) (m : Nat) := lev 18446798701602677395 a b x y z = true ∧ m < (F z).length
def tips := List.replicate 423 S
def v1 : List Nat := eval% L 7 422 157 tips tips []
theorem lev1 : C 7 422 tips tips v1 157 := by decide +kernel
def v2 : List Nat := eval% L 4 157 636 (F v1) (F v1) (ShrinkCostDiff2752.readB89 80 "ylZ+p0:8XD`EW]5>psl9Uw/MmU8kNq(40}R6&YV?}B#`*}E3=#47kUtGRK55of>GW]^'[393Z>T1L)dD's?ChPRN0|vj)X.sY#.LU(.Huh1a<WmTUIT(QuNcDtMWDNpgqZ.RVe$'1zxs_8c8(MSNg1'z{F9kY1QThDeJcL[sQ<0/y&^76+V%;%#ZN.(gjU}4(BuftWR>cgAE&Ap:u4)*[_~BFjbBAdSciUv_kObhH((ifK8csiNxEcwl=9_Ord8q[I[/$n]PO.J{KzFQp]Nt#e=zF7iG>gu+HPn3zhlW:P8Ct4l3XHwSl#pUh?Lq])R^U#[Gu4.VI*Fik)PK)|8#~=7yf6b#{XJjSMRO?NSkG>MZ|aG{Fc$+CU1^Sx{wIaZ2}a{4r;iE5yt?Z$:>}T?Z`Bw*YQ}jD/n;]O8zEnRM0cal<U9yN=G*O>;tiPx7dT1*&H/grB.uB.`gO}VFBz]Lx57_k.%O#86o:'mH^er(~Un<_Gx*Z'?)1=3R[F5<Wn=|VTZAuL'AF&~CSz*xbTB|r`8'}4Q}UQ.E'F5]N(auq")
theorem lev2 : C 4 157 (F v1) (F v1) v2 1096 := by decide +kernel
def v3 : List Nat := eval% L 9 1096 763 (F v2) (F v2) []
theorem lev3 : C 9 1096 (F v2) (F v2) v3 1965 := by decide +kernel
def v4 : List Nat := eval% L 9 1965 1020 (F v3) (F v3) []
theorem lev4 : C 9 1965 (F v3) (F v3) v4 6839 := by decide +kernel
def J : Jn := ⟨6,6839,406732584240120397706884074318359686830,281814411383153,281814411383178,18446739670360424861,18446744073743187025,19511588637078010458,23293783357174536147⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (F v4) (F v4) = true := by decide +kernel
theorem fee : (23293783357174536147+1099511627777)*10^10 ≤ pwL 18446798701602677371 16 18951 * 11938438556 := by decide +kernel
#print axioms root
#print axioms fee
end Alias29.SearchCost.T5
