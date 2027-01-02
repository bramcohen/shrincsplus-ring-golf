import Mathlib.Tactic.Eval
import HeavyFinalEval2752

/-!
# Exact weights and cutoffs for all 51 `(k, n)` pairs (`n ∈ 29..45`) of `Heavy.finalDate`
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.RouteDigits.Eval
open LargePort

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

def finalCut (u : Fin 17) (k : Fin 3) : ℕ :=
  match u.val with
  | 0 => match k.val with | 0 => 110 | 1 => 109 | _ => 114
  | 1 => match k.val with | 0 => 112 | 1 => 111 | _ => 116
  | 2 => match k.val with | 0 => 114 | 1 => 112 | _ => 117
  | 3 => match k.val with | 0 => 115 | 1 => 114 | _ => 119
  | 4 => match k.val with | 0 => 117 | 1 => 115 | _ => 120
  | 5 => match k.val with | 0 => 119 | 1 => 117 | _ => 122
  | 6 => match k.val with | 0 => 121 | 1 => 119 | _ => 123
  | 7 => match k.val with | 0 => 123 | 1 => 120 | _ => 125
  | 8 => match k.val with | 0 => 124 | 1 => 122 | _ => 127
  | 9 => match k.val with | 0 => 126 | 1 => 124 | _ => 129
  | 10 => match k.val with | 0 => 128 | 1 => 126 | _ => 130
  | 11 => match k.val with | 0 => 130 | 1 => 128 | _ => 132
  | 12 => match k.val with | 0 => 132 | 1 => 129 | _ => 134
  | 13 => match k.val with | 0 => 134 | 1 => 131 | _ => 136
  | 14 => match k.val with | 0 => 137 | 1 => 133 | _ => 138
  | 15 => match k.val with | 0 => 139 | 1 => 135 | _ => 140
  | _ => match k.val with | 0 => 141 | 1 => 137 | _ => 142

private def b90 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37
    acc * 90 + d) 0
private def decHW (s : String) : List (ℕ × ℕ) :=
  let d0 := b90 "1>dRDM"
  (s.splitOn "!").map fun r =>
    match r.splitOn " " with
    | [a, e5, e2] => (b90 a * 5 ^ e5.toNat!, d0 <<< e2.toNat!)
    | _ => (0, 1)
private def wqRaw : List (ℕ × ℕ) := eval% decHW "TX/Wo&wk{MN7OK.yuN*6j_}1l{S$;RFf&1yVY$]Zv 24 156!cp:T?ccNcF@ArJZ2l/Qu7_rcwt^YV(?q^wfk^L8d 25 151!/H4&_J?;&w]i4F}UT:#Usc$fgkq_+?lEibT'EISd 24 151!$[^<`e+bZ9IOHy[>J<v?H%;L{8MU7W6JU$d0~9t,v 25 155!W5Y.^%`flU]U/j)S'$xA?zb6V49YIk2$O5rz#a4N? 23 154!$Q)xCz8F]_Bqooneezb#OO^f'C8%(+#8K|$|fy?<? 24 156!(7N2+O)ae1L1)xF`1P[%UeF+yxji~XSJWe?DqhYvv 24 156!62n.V,V'gS8&4tK4cVewo~fmFDQ`@;c#`mMCW$_8d 23 154!TGMbW^YAlpfr>dz~FP[<oS{Ve^S@K7hs8I)3P+5, 24 156!n?@4tdK^y5/8~Z)S$({}yo<0N9#<h/+u6*4:Zm+, 24 155!&.{C}SsMzQKB2wAL~M,FCwe>?9>_IqNqmXc22tPfd 23 153!+Gp+>hepAT`sEm~+fZz+$OKwf<b(uXVlMCzlv#mv 24 155!PGYMKfRzCmO/'#%0R%PmId_)h*OE{P{Tj.kpb6mv 24 156!%*>0FTEq(ah?aZq)lv4YYe@>Vn|MN}(nOPP{}gRdv 23 154!(_iZp{<oV[,*8`[(Peeegl$x&t+A,D=JE#'j?fZv 24 156!$]lSmGFh#I4qw?C'Ss~:R2*PKt.()1UJ[Gee=;a? 24 153!0.YsDSIV2*7:f0Ilhjv/M*yEwRn_lJ[FQ3Yj<P#v 24 154!A75q@X`2tBw{|`l|ekpid>mlK|L%8zD|wFo[dv 24 147!&f>ma$3hjQ=$O;E>5mPYA#nDlWiTh}ih(8KCTON? 24 156!%F6Xh'.ulW'2Jfb?^_pjg/)5)duMJd+HoOojBm]d 23 151!Xg>oW:y=jL_v>YdtfU|~$4.GGwGr>n>A1}O'lfd 24 156!%AIH7`KB7v~3`$C}:A8W5xV`r57k:Q#e_NNjDa? 25 153!$LuD.sS9Q72,%[ajDU*nvgy#8grnA'2?({'=2b,v 23 152!%&&3b;I[y1{fpD<`JV6=K&x3>*9lR/*ris~$zj? 24 153!kcymzd,84srS*Y#EEkNyw%aXm[Nf>l(###z>E? 24 151!$f^tJ89C`9_X?TRs'TCnN,3_jIbN,7HHYZ+f^ufd 23 154!%Kj2>]wb4?PGrs&c=Am(uPXt=sU_S)p'X{N2j6v 24 155!$_gDZ6HZ9>UVa|AI)UiXCtTW%pYbeIx*6P*K?<? 24 154!,#w9D}KC$q_VNeRN0HSM(GPxX[pI=:+IU{KkKs? 24 154!e8w8Gu4x^o$`M0KLpDW9y8MSQhkK(a`sZ|?u5, 24 155!$cL(mClsWU'[$E+Jcoo<94]D=72wUEd}vL',=,v 24 156!0dPwut0%lr,SF^J6|2xUEp_dPWfV[UlQ[62._8d 23 154!6>=C8L&b0p^'usG[mC9wO9Ne]SIv@L=^pyy'Y, 24 155!7&nP{aobWApK7(>}aN`}c%ZpRs]YU.EgRj7zj? 24 155!0W|.3f$p(`PaFQ#MN?0MB5(lxwpDSX04}c^Rdv 25 154!(*,P21@0$oCb2<z'BRM,k=,Vad'W$iuGf3,J)? 24 155!X7=,1n[iHA=]fvUDm1Z#'6xzV|M`Ck%$>cd<? 24 152!A`##r<r~5<W]*=s].*~Jm;RX$&4O0nis3odmv 23 146!0FIK(6b5t{O',uH`*fj8%F:5eZ)hx3H0*gb>, 25 154!$,Fl&)a(cRC>4V_ux5yYKX$/d0OX(Rkl3y9ps? 24 155!/'*L9>KdrC0L>D'3kDe]lS*a~h@Lw<`c`J+m~, 23 153!fOr{fmLRE.z=@QX#U4@f?'$@cp'xz`V%b.0s? 24 156!/UE8l^BBvXEn[]8k76[1^g|?D;5_kGUrVltN? 24 154!%o=)roJ,Q6WodQH>^>V;}v;#Ik~PMHbsxk)ISd 23 153!4w@6pETXJxqWczl&K,sbn/F7UXFQGL|Xn,Fod 24 156!.P88:`JotjPSNKiEz)imp0Dpn5&'=K%x/'x)? 24 156!$I/Vw'`}4nNixV(5pjKhBZjT&0=]YRbYiLx{P, 23 154!'<;=0l#DgjgD)gw?SbSLmbO/@I<|2rPa8IA)? 24 156!%AbEm5jA7]1]GF4QKMl15hl0|=p62e>2TIV/d 24 156!C)Y'iw.cVIo7WP/emBTenN3CwcuGeeZ?j8ia? 23 154!$'pKZd=PAMBwX]^a`L2v+,.[F,oly%efRX@Sd 24 156"
def finalWQ (u : Fin 17) (k : Fin 3) : ℚ :=
  let p := wqRaw.getD (3 * u.val + k.val) (0, 1)
  (p.1 : ℚ) / (p.2 : ℚ)

theorem finalWQ_eq : ∀ u : Fin 17, ∀ k : Fin 3, W k (u.val + 29) = finalWQ u k := by
  decide +kernel

#print axioms finalWQ_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.RouteDigits.Eval
