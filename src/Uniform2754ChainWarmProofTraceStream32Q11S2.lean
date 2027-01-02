import Uniform2754ChainWarmProofTraceStream32Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List ")dkGCKbcKq1I}PH&#.x(x6vf^T~fl8i.09gOh3%2j]A95^HhYz5g~$o[>tWT'0CxjriC&0+b#*N,Zp~j;|B$$jq`g}^23;Z7>{7XsB~0qwy9ntxr.WUUA6?SQFd,C~$X^P/L0hdot_&pzr;$INk~-Uu,0)X)C`)c.OO]f:]~Q?sGscu;@b7LY.43(~$OV1&9FTSD/a_Vzs~%e@kfy8@Q`&Sl;~~"
def low2 : List Nat := eval% b90List "(UTffO.7]A-LO~)18=D^P^JZ5%F~(A,;TfPr8UyTo~-?H+Gm@rYCh45~0&?R?*ynrZdN*~K_eD>|[+5}#K>~n#@4?I<P{x6HV~<YVz}|]3b3(CD~-{RDS$ioTs]*u~;;&l_>9g,_5n~~"
def wild3 : List Nat := eval% b90List "[Coxer:d=Lz&m2qe`~:Q{+rM:F$*If:HQ;m~%(r@E}oEv?`q*mNh6~3vIi<bSt,ct=CbJn~%V.$Tmypo*[=jHnB~A>rYMr0qvFAUd4c~%oS)}1U?X[R9?Ox~3eUZ8't$>;y251~mwW|bfnT(anSG~$nY{j(^MB^0cr~$K<}z<.@t@'W~$IKuw,k|4]"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
