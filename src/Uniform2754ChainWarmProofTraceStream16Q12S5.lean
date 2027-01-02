import Uniform2754ChainWarmProofTraceStream16Q12S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "$NKeYN}}hon]HU+UFJ/m.E~3O4llom&d:|j6fEmp`H*3~NT:Tt5VK&MbVa3&*.d[L~7cUGp-IYZso<$0?)}eL~']KniHHShZXlpP'D*4~ZC[naY{@f(DEc(Hq~'j5T9-fYe3lBd^U~:Iz=%F.:X7r)n~~~~~"
def low5 : List Nat := eval% b90List "$=PMo(Mp..@$eX~$@u|=j;`EOg]=N~yfSnGCD)`B->c~oG}>KsAJzLAn-~W$4fd<$2weJqn~<98LwyfW&STGO~&@EJO3OR}NX*'~${<U0>P{>:`{~*3VD03bp4j~4Qh2GkqR~~~"
def wild6 : List Nat := eval% b90List ":s;i5UCcrvMy&_~(b$BQL,%Tih}Pp~$1*P>65Xy$ul0B~o|%nKc%b*)2>*~W(*}ex:(]#U*8~<9_O}re*5shJY~&@HqN,hf/&l52~${PA@)d$W*KU~+%?xZ]Nn$A~%)e(]*'G9~$h/UQ#mK~&J+`Uj~&#5I"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
