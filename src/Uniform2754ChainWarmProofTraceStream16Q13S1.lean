import Uniform2754ChainWarmProofTraceStream16Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "'otx*W-aH{rB8pq'9(^Csc^=:OxJ~j9%`vLC<yS%nv=4L)b*O6?6:`jz~$qzX8ocdG+T;^Vb8Pg55yu;-3T(~mv0lPe*{n|w}|ihB_8&wiMe$0~2EW[tz_?psGb<j`Ix<;#=)*$~$vEc7<K4H'$cJM&G/$3XBZC~16*WUj8:G[0Mm>QY>GWyn~mGI.9Xa{<#t:Q:3_vg0~%}`%.DV`K*2=,$wa6T~*_|QS,Uf'`,OMlgw~~~~"
def low1 : List Nat := eval% b90List "~~~%[xAyR<I#F'wB~~&3rhTOFn_d8_#~-*E#{_gcv]sLQ~-q.@sg5t$.2U/~.w[+hEeT#tC2#~&iBBd?X'I6oUs~~~~"
def wild2 : List Nat := eval% b90List "6&68BZnGjjXmQ)[0G_{~4/TAr]C#gENTCi86wxS~*A(Q7O9uDR2PA1{lL?I~%0;h,Q;d)%6=T2M%=a>~I%Z7wstO#kOy{NMoxr~(.e7B5O#4z>fW*w9Hr~N@K7k<l<%(=wZIE(#~%lQqR0NHxiJ-GU8['~-jl(6k,vZF6f6>^7~;6#KODh2%c/=p;,~9l{{W+3+YV?;|q~ee%t3D9Q.a]E~$:#mGrw5=oi~{skg:=E6"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
