import Uniform2754ChainWarmProofTraceStream64Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "A>xXr|`wGgrR@Ady]$o8M$vv~&ir(@0E&q*Uc&V{4ypk%LGl7~.6'|+'xm5u}P]GT96v)Bjcn~(YEE^Gxg6E0mlw4qF5V*:/~$Oy'id<JZ_&MZL]_hUyT5~9W^op2i;H^/GgBQqO%w~%COim{a}>EUbLoq2=+~41EXU#2'G'5rhvxW~o)Kj.ycWhjr7|%~~~~~~"
def low3 : List Nat := eval% b90List "%*l?]{4F5swM*Cg~%#';5X%$%ye|Gm%~$smG(S?j&Nz<fw6~$nlF}HQkM6'h}0s~$'DkD_hq5(6FtXV~l.`:($@A8x#TvR~LJ_J'WR{n78gCV~)1zK|Z5tOQ0):L~)EFo@vv<:4KBo~::q7>sjm#{u~~~~~"
def wild4 : List Nat := eval% b90List ",H46'].7_HVS5uCiI~%?&$.57=q3?AwQ=e6~/GM/js&H`(9tZ>N)~W:9,(1MS'*wml9I~*KH;t3y6>c'T`0x~$]*D)IO_aZ:*dSr~SBppSBt#66=.Rh~)Yfc|S8.(yz;6:~+)HBrc4jT|<9G~'$6}3<*)Xz9,~&RU=&;OhOC_~19+v%'4r#~EH?aj2<~Vr9jt~GC&"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
