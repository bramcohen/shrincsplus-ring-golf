import Uniform2754ChainWarmProofTraceStream16Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$9zDygv?`Mb8b2e8|7agzv]u~3Y4}CCj6j|@;3<PjwFBa<Mn~U$E/8|A,3f;-0#W{>xa*(n~H.4kh'm'Imj;^B8]I-kMU~1)(.$SED:D-7nH)/2XZe~&DVf_+n)X)=6UtYdQ(N~UxudYK1Tk'Rjvn#$I~)@V9R`((CsK#3Xro~U>B5Q8[?Ql-'L^~~~~~~~~~~~"
def low4 : List Nat := eval% b90List "Xazom{<,v1N)HS~Zj*[;@*r.ze}H)~VfArggVavW,%9$~Pa+X1:Ng)79c]v~?wop}rwd3<zO)#~5ri+Rc];S.11Ku~/XPrhP6Z0HAS_&~&]]7bc.V_@E['q~(M8?I#@V#sOD}~EL|/[08m/12~~~~~~~~~~"
def wild5 : List Nat := eval% b90List "IQkfC$NgX?{QgRaRs~,'@w0H*$Tq%0njWy_~MtyZAWTmGc{J0ct#~$Z|A(xzgWE=a|iUO~2oao[:uN(og39G|~%40nY++(z3pNo$d~@:d:gJr^s)QuPu~'dpCPJL%ABm&Y9~,[{Y,qowO^n5U~,lu8.c[*n+Bz~,4y$86GGe<Q~q1mivd19H~(fCrb+'+~AL,O1l~$Gbzo~'OJ~/~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
