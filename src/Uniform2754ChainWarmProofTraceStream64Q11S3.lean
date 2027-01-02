import Uniform2754ChainWarmProofTraceStream64Q11S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "-r*UZ9g{7Mr1w%#915Y|/a$`~$<5'te{axK|>U,;XxPD6k.hD~&;pn^[C)mOjXJH-|_:@tj4@~$Ht<iPVx3}WPDZ'DyT&|&3~<b2I%DP*4{%DPHbIQWgO~&#<3qOxnqd[sTJ,PQe-~70Jqg(;bGxDmsxW8F~}@5]+a.;0?R?(wm~%G;-%>KJ3'%L]O~~~"
def low3 : List Nat := eval% b90List "w6g%d^wtq@d`Xz~j)?qf$34*,^RYr~q)`i-#6QX3$)0m~M=N[`CnfUDLWdN~OvLl9Or3R<hSnz~6yD6gUWDj6rXUe~+mI<:bTo8Rp%dX~$_?'Aw=XhMM'+A~5^(mVVU0{*=(~E74o('bbjg~~"
def wild4 : List Nat := eval% b90List "*Xy.tdR%:@jl}DBK~$i=F6Vn&'1:7[8Mt~,77|Tl_[R,USJpT~qSze/n@=G{I6L_~TSMOil^@?8S>d^~7TN'}bWf5KzNGb~+rMfp-pLad`aXG~$_]EFzu8|+adX,~6tBe?C'g8Kp$~&1NlD|]A.9;~%W@OPd,d0B~%TE}P15r"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
