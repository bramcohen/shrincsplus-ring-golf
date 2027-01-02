import Mathlib.Tactic.Eval
import Uniform2752Security2752StoreUAC
/-!
# The 99 targets and the three column sums

`tgt33 k i = (m, H₂, f)`: the exact targets of `docs/reduction/Uniform2754WorkerThreeTargets.md`
on the 33 chosen cells (`--targets`, SHA-256 `21681331…6957316`), `(0,0,0)` elsewhere.
`meanRate`, `feeRate`, `diagRate`: per-cell upper bounds of the three readouts of
`columnsD3 tgt33 hT` (mean and fee exact; diag `4H₂/7` on the chosen cells, `min (m/2) f` at the
literals elsewhere). `meanSum`, `feeSum`, `diagSum`: their weighted totals against the
`security_2752` ceilings, by `decide +kernel`.

`Strong2754P.security_2752_targets`: `security_2752_threeLane` at `tgt33` with `colMean`, `colFee`, `colDiag`
discharged. Its Product input is the 99 statements `hT`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.Targets
open Short2755.Primary.RootGame.Alias29 Reentry
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
open scoped Classical
private def b90 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37
    acc * 90 + d) 0

private def decRow (s : String) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match s.splitOn " " with
  | [n1, a1, b1, c1, n2, a2, b2, c2, n3, a3, b3, c3] =>
    (b90 n1, 2^a1.toNat! * 5^b1.toNat! * 41^c1.toNat!,
     b90 n2, 2^a2.toNat! * 5^b2.toNat! * 41^c2.toNat!,
     b90 n3, 2^a3.toNat! * 5^b3.toNat! * 41^c3.toNat!)
  | _ => (0, 1, 0, 1, 0, 1)

private def tgt33Raw : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := eval% ([
  "4=|u2'Y6h'p)#G`I_k'[4#KD$ 279 0 0 &x5~bf,<I%zU?l]tBp=od2{)n 279 0 0 %[ve`lL~rtL>f,z,wtn},L>)n 279 0 0",
  "/Ta0fkJ'Hwqv@[y$7IVFwU2&*9 284 0 0 &,EPRWl_C7H{?D'D|1eAgXI}iK 284 0 0 %0?*u?7WH+IuusK0v<vmgIj#wp 284 0 0",
  "}$v~kNe@hO3~e):'17TM$=]9d` 286 0 0 >75#Y)rwS`t4m}cZjS$P*O(;s( 286 0 0 6S]WcCsiaD=XlFt~;]D?Pv^>h; 286 0 0",
  "$<z*gqKmnApam?.e*Fz;XtwxH(RU 292 0 0 IKjE>EYd@{zU992`M(?woCc8yeU 292 0 0 ?*2*|Oc:n)`'I7FR`OhhUGEzYi1 292 0 0",
  "62a5Yl;wq:/+y>zgls}&G8<rNh'O 295 0 0 )HpZ89tXunX~<$G;]L'8M)~w=Zmt 295 0 0 'fchh2+2V~vr/+F`I5<E{'.3Uz'O 295 0 0",
  "/2::MhIwTVemnBx;Z.Vs8=0:uS^[G 300 0 0 '9V=z|BJ1(Ea&wKVaY?wZJiNR5|q~ 300 0 0 &4u)CeL*D1)o^'~8P@D;Wy]YQ?]3l 300 0 0",
  ",H.f`EfDB;F$RRR/>3Y8AAhZzF=k= 299 0 0 &nx~>(|[hyBHTeAIlu303*&oZ2V;O 299 0 0 %x%xJ&|18n(xA?_<Es@cLO<3FP8$t 299 0 0",
  "P)FqGTE_]Mw>=isj}zd7,*7@,V2K`~ 307 0 0 7(kvCQ76~&$y@`Wy%8PT|W4[oHoC%G 307 0 0 2my&5c]WlFHGX|;V%BL&s~hz|Z~udY 307 0 0",
  "=@[#r/Nuh4{^Y'Uy8e~*9Q?9p.GTY>v 312 0 0 /Z8LBFxN<%@c}~hrL/fe$,Vt=E)~wnd 312 0 0 ,12Zq)lo'B>KqUsKi:6Ur^pE_].*;k, 312 0 0",
  "uF5?[P|U1eKjIhvhwJyl^)f5HiF@r&Q 313 0 0 Jv)$4hQ>K8|Lyuq;W{7H6/OEGpKDM&Q 313 0 0 C+q8{M]%J5,MQ1ke9P~3)>2Wd*av<O, 313 0 0",
  "$}]:903^ZPdmBda{,Uwf$S]t;7'1/.UC3 320 0 0 $$$*/s2H)sv9[C*OT6~0mcLVSx;GHm[,W 320 0 0 ngY6vxf8H{#vg*%#R66m#tO_hHg8is13 320 0 0",
  ").HDaGZ*N6s#2;}Q,og_4%5^5:#w^}7W[ 321 0 0 &<SqbD_*hic.Q_qCSu_WyL~@V$)L[g&g$ 321 0 0 %bht6NHACc^dT:Cu;;>8AM{iXb*mU8:Ln 321 0 0",
  "19#`&.(2.pdv8J/l4=qL;%yxh$D9y2x<nr 328 0 0 *J8WI|^XdHY2&%n;d&~S3D_&irS:0RU>;M 328 0 0 )3QepB|#Vjb[:nGF)G2xKNwH~Xxo*LD$(M 328 0 0",
  "&TY2w0Rax2%>.g7YC6dDK1)}wJoyuv)gFjG 332 0 0 %*(Q|kT'p#`q^yyiAtwliQ3L<Yy%LGuHf#~ 332 0 0 $hLhtRVZt;C/V&c0]rhk(oZHS*Srvl7h|Al 332 0 0",
  "yH#g)_CE%3YtNzWH(2IkY[B&QnUa#Ncw8^t 336 0 0 WhqPmriTmW}HnpSh31t,Rbvj$?dp`I3j/=O 336 0 0 P+DpM/:es`Z`?`Ln&M5i{;nHkEsO(h0O^Db 336 0 0",
  ":3UK+'3F{:WJB3GEoWN0<5v)=s[?PY@,G2qC 340 0 0 24JZYS7*GG;z'QA4(B;w;ZI1,:Cg.J>EsDqC 340 0 0 08ZJrC,MbRr=Hh24(Iiki[VA'p%2nHq6UItz 340 0 0",
  "(kQ*3V^QX+sRK6</p4Ags41Ow6,=S/e]V)E3U 344 0 0 $w{'MVV3NHVWPC[hj(],nb'80r:+.xJ.=}piS 343 0 0 $anG;S,`?'P}7(SYz*NXeR'M'uhOU=ivbt.{S 343 0 0",
  "%~w.8OM9WWWsZXy[KWTyK<9{Y5=%QP(h#cCR7A 349 0 0 %)9q~j+Dl7i.umayY&/s?U%5tEk8n]cR.%,rCx 349 0 0 &_MGG;*|dE{MDf~x^227(&$Ras3jW,^bNjZ[*1 350 0 0",
  "0FFq#o^Aw?'zuiTe+|;'teW_%_mZfW@mUq;).pn 357 0 0 'J[MA9ktMkQ1w6[K1Z7_}i8vtTdP'v>(&&>eP)r 356 0 0 *ufESSuzoR$nO4095QCZfQwV8>D3,N?WkbQ3@`[ 357 0 0",
  "y5+N:baF,YZd<%Y#xT7ix,lOXE(]vS{C 303 10 0 WPZ[b{bY5Q>*xASgOaT9S]?J0An$Zd0@7 303 11 1 H(Iz,n}'pU35`hx&9AW%?cchOc#8&e?K$ 303 11 1",
  "AA{h)$t.#2*xPBQV,#SnwTEZ5`.Zi4+5MM 309 12 0 &xD]r90ySN2z~7?Z*Q=>dGCIq=]J`s#4*HO 309 12 1 %mhe~]j;Oy#028k]_fY,/N/'%jBxW4rJYOb 309 12 1",
  "~NyWpE^ep33,[`&er6m5{37Mx9|NKe]Y2+j 314 13 0 0~i,S~?LWFPCF_g7T)P+xL(s9dgkh@D_`;YK 314 13 1 $uXLn2IlQsxXg9w5P>~^l6)~u4ti636|GkaE 314 12 1",
  "Y<7MV{IJ]]EdXki~h&JKo;A{:itkivJ8,01U 319 13 0 +B%Rbf=GI9bzW_h@0T3^>u}~hCnB=1NYK[rc/ 319 13 1 )4GM1A@635QU~cm<}@}9xvvtN:KLyXb`.6W'S 319 13 1",
  "+[aOPBNgb#[}lUnp<%IIe=P6B~:7*L$eZkL1i; 324 15 0 $Kq]V*@'QErkZNfvo0iUg%L/N?{tdtvb8<xIxqt 324 15 1 7W<QeP<;UGSh)8:Rbw/Dl]#`XB;*4YMd8C+]*M 324 14 1",
  ")1f5.$6IOoO3HLe_]H7HB0E'IZFIhcho76?5`ZY 327 16 0 7fLrZ3l~M@:q_J^hj%cp?+uT89I'N+YTj+Dk1eY 327 15 1 pGvt#f;'U7ki6O:0gdt;wPP1hI+h2sjBtocfxdh 327 16 1",
  "j%YJZ]y}E#dDKw@zP#rJ4#V9gEmQ,f9Jt%YVk*lI 334 17 0 1%$[tTPmx>=uj}4/sZ|?*W4QnR}v3oe(d<;2<Z%fr 334 17 1 .*t$,}1#>7V:J=wn+.K>tm#>xcVt=m[4*>F)vW#WM 334 17 1",
  "%.PSUR8BZJdPxp_~3+hqOC8NHB>'yCm_c(o]@H5X,A 339 18 0 IurN7Y+B5,9)m4`n&.p?_FLdY;zj:oRXR$:B%D`OxI 339 18 1 Ae{4{rL99W7[0&H40Q_vqX%2/g_ta~mkWI4CGt8hbn 339 18 1",
  "WlCZldhm#gRjC]qlER#^$8'_9:h;xhs@3RwIQ]Lg)I 343 18 0 %2sAbnEIJuPUP<U8aRXc&UmX2fLktmN<RlVh)r1u`{I 343 17 1 Bwnd2x.#VF~eGe3n>h9^4lkSeMM?eT;+f?I,hB>$'A 343 16 1",
  "3K&eBGr}NCcBYyPu;_QA|,86rs730)T3]B[(C{)mqB%~ 349 20 0 &FWye>HIFBcoFh$b/,VaU8o45>Pump1?s]cI@#`s]ZIZ1 349 20 1 %eFkn0M6U$=FAATw56eKw'3{$VFL]%vg_8l[:40]QJe{U 349 20 1",
  ".7`@qrTQT2+,gkan)fmR9{7?W8w]S;8%Zv%zZFAR+E_B; 352 21 0 %BqB%EWnhkM<5r~F`FpG5*o(7@5GYLeyLBx'IEsUdSCY8* 352 21 1 $u}ubG^4ZJ#:ts}1_ust&/738+Sp;zTx%vScyqx/*rT#`b 352 21 1",
  "$4~Q9$x.m}Fm~9p2f(^hL,O6REkOgnNoMiQrJ0?W|oCX587 359 22 0 6I*)f}Lh(W3lVzC'd$Ze|K_/XN?=k@]j[8GpLl*PUYpX&1 359 19 1 pHc0~X+s${P%.N8JP?N`<1l/K^BeDj.Vp[SrY7Rqz_sRB/ 359 20 1",
  "j<;7f+FJmdf5LsCIugS*xJ.uY[:V]VT|iTH/1u=K*1BWdMt 362 23 0 &Kr,wkb`|ts.D,@k17o,r:}PX|JawXl*&^)&2w`w(ML~:|Hb 362 22 1 292[$).DC58+>H$rMg{y#R'VA2r@H<_}2sIqXTuAdxn6Ab5l 362 23 1",
  "twuo]voGt)g|B;%bR/@Q9iIr@XAoe>)GU[=Kr56C;wTCPy& 364 22 0 %(I#X/P>FeR#3^7r68},<U[:?4U'<%?9pz4%)K_h|#V`oQNj 363 21 1 0859VD.zi=|Q$WNU|fZnA8Wxeh'7vo@}^0_<Jc?B0fGQ}/d4| 370 22 1"
]).map decRow

noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-- The 99 exact targets `(m, H₂, f)` (q = i+1; k = 0 is u = 16, k = 1 is u = 32). -/
def tgt33 (k : Fin 3) (i : Fin 28) : ℚ × ℚ × ℚ :=
  let idx : Option ℕ :=
    match k.val == 0 && Nat.ble 8 i.val && Nat.ble i.val 26,
          k.val == 1 && Nat.ble 11 i.val && Nat.ble i.val 24 with
    | true, _ => some (i.val - 8)
    | _, true => some (19 + (i.val - 11))
    | _, _ => none
  match idx with
  | some j =>
    let r := tgt33Raw.getD j (0, 1, 0, 1, 0, 1)
    ((r.1 : ℚ) / (r.2.1 : ℚ), (r.2.2.1 : ℚ) / (r.2.2.2.1 : ℚ), (r.2.2.2.2.1 : ℚ) / (r.2.2.2.2.2 : ℚ))
  | none => (0, 0, 0)

/-- `chosen` as a Bool. -/
def chosenB (k : Fin 3) (i : Fin 28) : Bool :=
  (k.val == 0 && 8 ≤ i.val && i.val ≤ 26) || (k.val == 1 && 11 ≤ i.val && i.val ≤ 24)

theorem chosen_iff (k : Fin 3) (i : Fin 28) : _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i ↔ chosenB k i = true := by
  unfold _root_.Uniform2754.ChainDetailed.Product.Columns.chosen chosenB
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

def meanRate : Rates := fun k i =>
  Load.unitCap k * (if chosenB k i then (tgt33 k i).1 else ScalarCell.mLit k i)
def feeRate : Rates := fun k i =>
  Load.unitCap k * (if chosenB k i then (tgt33 k i).2.2 else ScalarCell.fLit k i)
def diagRate : Rates := fun k i =>
  Load.unitCap k * (if chosenB k i then 4 * (tgt33 k i).2.1 / 7
    else min (ScalarCell.mLit k i / 2) (ScalarCell.fLit k i))

theorem ratio_eq : Draw2754P.ratio point2752 = 5713/4002 := by
  unfold Draw2754P.ratio; rw [point2752_K]; norm_num

theorem meanSum : Draw2754P.ratio point2752 * tableCost meanRate ≤ 29625/10^6 := by
  rw [ratio_eq]; decide +kernel

theorem feeSum : Draw2754P.ratio point2752 * tableCost feeRate +
    (30980811/151000000000000 : ℚ) ≤ 9625/10^6 := by
  rw [ratio_eq]; decide +kernel

theorem diagSum : Draw2754P.ratio point2752 * tableCost diagRate ≤ 704628/10^8 := by
  rw [ratio_eq]; decide +kernel

variable (hT : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
  ScalarCell.TBounds k i (tgt33 k i).1 (tgt33 k i).2.1 (tgt33 k i).2.2)

theorem meanCol_eq : Columns.meanCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT) = meanRate := by
  funext k i
  unfold Columns.meanCol meanRate _root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3
  by_cases h : _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i
  · rw [dif_pos h, if_pos ((chosen_iff k i).mp h), CellDataC.toV_meanRoot, ScalarCell.threeLane_meanRoot]
  · rw [dif_neg h, if_neg (by rw [← chosen_iff]; exact h), CellDataC.toV_meanRoot,
      ScalarCell.scalarCell_meanRoot]

theorem feeCol_eq : Columns.feeCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT) = feeRate := by
  funext k i
  unfold Columns.feeCol feeRate _root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3
  by_cases h : _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i
  · rw [dif_pos h, if_pos ((chosen_iff k i).mp h), CellDataC.toV_feeRoot, ScalarCell.threeLane_feeRoot]
  · rw [dif_neg h, if_neg (by rw [← chosen_iff]; exact h), CellDataC.toV_feeRoot,
      ScalarCell.scalarCell_feeRoot]

theorem diag_le (k : Fin 3) (i : Fin 28) :
    Uniform2754.ChainDetailed.quoteDiagSV ∅ (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT) k i ≤ diagRate k i := by
  unfold Uniform2754.ChainDetailed.quoteDiagSV diagRate
  rw [dif_neg (Set.notMem_empty _)]
  refine mul_le_mul_of_nonneg_left ?_ (Load.capPos k)
  unfold _root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3
  by_cases h : _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i
  · rw [dif_pos h, if_pos ((chosen_iff k i).mp h), CellDataC.toV_diagRoot]
    exact ScalarCell.threeLane_diagRoot_le k i _ _ _ _
  · rw [dif_neg h, if_neg (by rw [← chosen_iff]; exact h), CellDataC.toV_diagRoot]
    exact le_min (ScalarCell.threeLane_diagRoot_le_mean k i _ _ _ _)
      (ScalarCell.threeLane_diagRoot_le_fee k i _ _ _ _)

theorem colMean : Draw2754P.ratio point2752 * tableCost (Columns.meanCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT)) ≤
    29625/10^6 := by
  rw [meanCol_eq]; exact meanSum

theorem colFee : Draw2754P.ratio point2752 * tableCost (Columns.feeCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT)) +
    (30980811/151000000000000 : ℚ) ≤ 9625/10^6 := by
  rw [feeCol_eq]; exact feeSum

theorem colDiag : Draw2754P.ratio point2752 *
    tableCost (Uniform2754.ChainDetailed.quoteDiagSV ∅ (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT)) ≤ 704628/10^8 :=
  (mul_le_mul_of_nonneg_left (tableMono (diag_le hT)) (by rw [ratio_eq]; norm_num)).trans diagSum

#print axioms meanSum
#print axioms feeSum
#print axioms diagSum
#print axioms colMean
#print axioms colFee
#print axioms colDiag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.Targets


namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint

variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752)
    (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer)
    (Q : ℕ) (amount : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)



/-- **The 2,752 security statement on the 99 targets.** `security_2752_threeLane` at `tgt33` with
the three column sums proved (`Targets.colMean`, `colFee`, `colDiag`). Hypotheses: the local image
arguments (`Ut Us Ub Uo`, `ft fs fb fo`), the reader (`coin v adv amount`, `cmp` at n = gap = 0,
`top` in the form (6), `low`, `hi`), the 99 `TBounds` statements `hT`, `hM1` and `hH1`. -/
theorem security_2752_targets
    (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
    (hT : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
      Reentry.ScalarCell.TBounds k i (Targets.tgt33 k i).1 (Targets.tgt33 k i).2.1 (Targets.tgt33 k i).2.2)
    (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (cmp : Comparison point2752
      (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
      coin v adv (fun _ _ => 0) Q amount (fun _ => 0))
    (top : actual ≤ ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  security_2752_threeLane Ut Us Ub Uo coin v adv Q amount actual ft fs fb fo Targets.tgt33 hT hM1 hH1
    (Targets.colMean hT) (Targets.colFee hT) (Targets.colDiag hT) low hi cmp top

#print axioms security_2752_targets
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
