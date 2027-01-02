import Uniform2754ChainWarmProofTraceStream32Q15S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List ",XtU_`cBsy.f$ma@B;Z^i'[~$<CocgH#W11eVn554Ju|Xe8~&X)X{,g`hy`]E};0eKm#sO~%-|'Q]U`m%=6qy`Tva?4P~ZL9*]4FgSN&Ym/c.nmG~,tM}FX)xsSoa;PqvOA~$4tzhN/l8{D@Wz_I;~,B>*o7/?7M)nf5l~D?(eJP9HmY0zt~~~~~~~"
def low4 : List Nat := eval% b90List "*C#(^AWKa(XCZ>~*El#F2nB?ENj[9~+A'Mu9<<Bq#4E3~(f`lE@y#=BtX5,~'>1W5BD>gN24%?~%Xpj;:hjb#p.=M~$Q:;pFnOq4Hymv~,g>Pa}EzaP`KC~'mh?%xp5'MzA~6|NUjvF`XA~~~~~~"
def wild5 : List Nat := eval% b90List "5]dfkQ;sndNfs`I4~'&LUC@Lq140Va3XG~4l?fMhgg-)6EN3X~a3OKG*bWPH$is_~-H9z;a.aQ&ms(^~&EYtBiAUhNiYJu~$WrDe>w|+Ipy1F~-2lF}JD/@^f+U~)Lc,aC)y#;e]~&vNu[{IOH*B~&Qgq<'`ioF~3j0A$q^6~]B5AMX~$N*Ck~%+%~&"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
