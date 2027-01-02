import Uniform2754ChainWarmProofTraceStream32Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "%}bu.Nw]MsZ<R}t`oT4[;>q.<t1v~MU}{Vk,_36NAg2xye,em3qGi7ql~$1_Vc&YzY#&MGg_Yoyg}cUv:NTs~`[QjPmlA'RBYNN;#Cw`&LBD/t~5Pw<,Y+jg,2Cs,+J:BIO[8ey~&7wW=;K4IB0>4'y%IyYG,T(~H[.<Dkz37^6d0,V{EOm)g~&IGX[hQ=M=L6n{;w{Yug~9M7S5AVB_9'ESr%qen~$.Y^XL(16,w:}}bK;~~~~~~~~"
def low1 : List Nat := eval% b90List ")G;ccz,fj+r=2@~*]B5H,K]&5'$on~*@|55RqJ^P`Sn8~,d]S<(*8z]:.DJ~,}SATm$2JIj&S$~*vb;0B'x_Y^+Q$~(,uLYP)vE_VQ$*~'t'y,3.r;6=2`}~%&M_Xq)7^e=#zh~Yb}4Xe2RymzD_~~~~~~~~"
def wild2 : List Nat := eval% b90List ")8UOO'n)B/dP7&nfRB}N~'atZ(Snx(+]pw%VtpfsS~$[8<h@jaf@R1dr_dOed)~K}ML2Ap3ky:@|#fjR&r~*mwlp%p.ws*g)nK*+NJ~$'wMn)%'4B3aYfHBB8Y~+n3&tCP/[xe{zf]W|d~VuA}N0wfupNy+=]}1~%3|_TW&ufA+5=|:Se~'rJQ.,:VO21i*|*l~'^IZo86`${r5Sq:~AecB[B|v+JLd7~$^<N&${mT,M?~),UAz;W42Z~4Xh>Q;2(~C.ctE&~H&+6~7K"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
