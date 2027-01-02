import Uniform2754ChainWarmProofTraceStream32Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "$P'MT<*]*Gr&-nidR5K'B}ggP~5NKr$63]B:p8OJN;yN_?O2-j~Wr*V?d,xkgq|zyxYSAjB9%E~E#o7}_KRM.Ds;s.Z>D?*MX~-tst4e.ZK1dE'}2ZDT:s5~%2(R9NH^{W}8GtjZI-?L~=YUt-k1.R%;@^+/>m(~%[L6tP(Xz[bOJL4XC~4F_oq71&iUhuPT$~]`t7<'A;*Hdru~~~~~~~"
def low3 : List Nat := eval% b90List "1C^yLp%T#(=sgn~2LnmFNgg_qH<*w~.0GNh*,]w{E^i4~+q|0#F-U-2Jd])~+<tao0Z}'?6Ai3~(,{:Vn^Yi?Kn>u~&gHeKhl]9hD.og~%-4{`AlCq(9l1{~1Z@oQ+[Wsw6hA~)@{qj4'l29n<~~~~~~~"
def wild4 : List Nat := eval% b90List "%CtB,'X,v;m9?,(AD(~[kDmncuU)c2svR+(v~&HVUQSCMX:Cm_*E&a~3oYKd+Rc1..2l;ma~%6|7t1)NX(DHbT4$~=&+2f(L;1>Z^?Wu~%MAn?g/UnGDSykE~3:9+9X##Lk1[rh~i##CZ<Y%hdjH-~$Ih0&$n(pq5o5~$>?Tx7?RvS)F~*HJbE>&A=>~BQm}n5(e~$*)SyHi~%;m;q~%y*~&"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
