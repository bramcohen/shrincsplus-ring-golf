import Uniform2754ChainWarmProofTraceStream64Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "ZJYcj}8790n=u%#u_3]my8.%A<K~+1QcFRMxKxx7^}l$w}pS/#ujI|K~6_SycH|c@[=hCt3K.3fq0{;^;D~.Z/VcU&-6_NL0=KI,y)`p}xA(~&O^3'pGmf'`t`@;5UpBf)+:E~__0za>n/jl[:>67#w.z;FN~*q'm/5u_,)qUH_P/K*13_~h8QBIcflE8=&lo)kdWi~'{q2j>`md]l(y&}*yI~;/gwl-3_mO(B{5(v~~~~~~~~"
def low1 : List Nat := eval% b90List "&}X:Ap'cGRE0B|i~'%Gz2JKdq&Sjcze~&d)66>ms]4;b:DN~&Gv2qrjjT<9tgzn~%q=eU^*_y{U#q8c~%2Z+X39]2/k4mn?~$aD2Ys'QJ9%/J@p~$$J8Ut?K%Ulj]Qo~QuF6;1V=Bt[9[|~/,8f)fP<,:<Xpo~~~~~~~~"
def wild2 : List Nat := eval% b90List "'jBpGDl]tuBGk8boL`dV~%Y<pE=H?Oh(^X[Hssass~M:{3kiH?pdYD>S[L`kl~+mPSZ(bT6%Wq)k:/4%T~$^Fs_3*SRocK4CvU,r7~6wg@E{Oa_3-%Ub?z0p~$rCgT=0NEFEN%jV)uV~-v$8z`JsDV{6wD24e~M&K]auAkC0e)L@E;~$()/%/Ptged;TQxz~$$Q{(E(&_-ME6Q,~)^]rqwYD2,]]%~DL)efxJj]jR~$H+?*?L`U2~&w#U=mtO~*Quw_v~+uH;~'w"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
