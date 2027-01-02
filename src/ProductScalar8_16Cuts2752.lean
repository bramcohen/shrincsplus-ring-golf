import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell8_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `8_16`. -/
private def valT_8_16Table : List (List ℕ) := eval% decValT ",&GxT9BTvcciMN[1G^+yM,'cJWlP+/yHB[g'DIHc#nz,JwjcdrE:4.}b]8df1uFO),$NBM#~s&nt6#q|UDY}&3_J,&b7XRFxEk$3$wPslS6CXx%,Q'J@UwPQFG9>c'8wQpL'v 4,4(S*7CQM2u`4.|)3_`6%kt,A'Khx:6~c*h~pQ2=h.*:k6;,kuPUW8p3zP=3B~xDR'_Q`,s[17<K#oxjEf:c9lA/k6a$,(S.TLg$JF})YMKJ.B)D&2A},6iOoT^_A1w{IE0HNE&Bg@.=,Q&=z[~|>Cg}h/Lf?rSRE7Xp,$$ZUm|$~4sv0U:$K)Mr'{TU|,$xd)gD(P1UOHX7bf.50ck+f&,&K8KaMvrVp)%j^66)G/%DKR@;$BOc7[wNO|wM=.Y^q0ODC?,6j[P/C`5Um4r_RQEqi1B$[',.?9?$Sh3~c06tNMet^UzII>0,b&cu>FkBv:|JXkND>AYH$}k1,%4#U[}^&@wgkNM+)(U4l'^qR1,(=TjiZ0n&v[<=$$r(Dfs=/S3l,/{^Vye%B+^kTUW{2%A7<mumg2,9grGN.1OPRZZT8HWA%'I9aWF%,Ji&APA5|_8oH@+%i7d/C)bmYz;3QBuH$:a@?Dm}@&RTF0M8'y,%7FK=$SPcntt{H+2DlivdOEw?,$2<Rfg4<RJy[3vAH:T^8*6I+St,*BHyY:.VZ$aR<tv[2[YJ/eKvIg,=e#ewZQ*:i&Q#|>D)3:/h&JI_n,`VUA':M$H@IE>gD'NXqg=W6OeE,&hPJZQvsd2lRZ9z@oi/F%q~xR^ 5,%Xg1DJ&Qj5+Yo2CaxYpvOx_QSBM,'WxpdpTGfG?pE``>Y`}^#+VlLf#;$mvQ'cjMvjE#POeQ/^w}R(RnY,>8)2W.@*At]*JjQ#X52Hza{ROw,1XKb#|[cV*_F^?kv8wf~L'DC)>O,w0JFfG3Df)8CB#6tu?_i'Vp9)^q,%zXnZ0e_+p[46nx{x&8gV%Hw:#y|,*3P6l?@%(x6d.to)ilrLXxU#|qVq,3w{)}(IF=F/v|#b/2otBdI>_o8pI,B::z>`B]]Vk4>6$]8YD7Pa9~=Chr,X)aeiIkg'?B(H0{Wg7w+)[Pn%hrF;8mOJGD+HA_$2@x'H..]~V8}W?{,+@=6lmNwG9ktbVT.3'GcTh1Z4kM 5,$Wpv_C8`+?V<UXGG4.B%qr83Z2:SX,.}VwG5Aat7hWivWq^]fK}wp9R0Qxk,FD4XnQT}MS2y1J?L4d`2Mdei|*Srv,uW1nGO(mTU*87lnmX8L2|BT$@f]C1,$rZ_J'5T5~s~(tXX&$X0_F4aho`AM[,&Sb7Q>YKRqx/l)apdc[KbzCH.1f_'1,):+?>}g9vp0bq:&NafZu&RyHp@:j/p;%O0%4i.Pc}hXRQOMYC3RF~9(HFN{,G*w{Wa'x}O2Z6UJmr0&f/YFy|``7*,64Q~cmcWt=/uX#&+iC<7t_yJKmylo|,$:OTRcprC6wnG$L&O[$he=FIW~2&4W=,'%ZRnD#S3rK@mlDn~qL2hi:%r=r1*%b,.l1e8OKdxgd_i{Si9hu$8:1dE?k#qK:,9G$chv?D|]]:XpFXQ&:<Ker0Bi6ISs:,LWF<'Ww&e/Nt/a~I6&'O:xUJyc*O:Cm,kEn:FUm*c?g[`OEr#lR^vtN0AsU8YqG;A(^9NU@&DMabKSxU1AR>}2E#O#^t*,'/oXyP3<S@_XQfqDU5cqWg8DHFRGn+=,(u$zQ%]aq=&SaSK4X`[kBW?B)M6%|cd 5,2]n_0OKzAYb8Jl6=gcf=>VxeCjZa~[l$,$FyRIdlOYeEF0pC?I]6G0*~y{4OXaCE: 5,$7M#c|yET8$PcBtH`qKeW>s_ua2'`HPHM,%RzZSUVUiSX.&eKo^WFMI`SC:ZiE58jjM,)SDqrub<o9jy@4x&IceQ*RJJNg7$xjy( 6,+GAx+]9yNRQ^d]nN%4%|9J3M?u`|ul^cD;&9$&rB.32r`Iz~6F~&Glj1k1y~v%|PQ,S7f2be2oIhbzrVL6t0hu^0j.S'd>$DBY,=T0l1'3bi_{%<YJG+ezvP_i#PZlyPys{4,$_.Ze|<q.C]/N+FzjouY:F|<ovaMf4BCfz,(6bFhx=$jz.GioyyDxr[e^+ScXRj@4U@5l,k[s~BW.`M&XYu0yZqKYdLJTc|NFi(X}1E 4,?h+iq$=4}7LtWf|k9B1ygm^Ld~@&WF+2F*,VEen>p(OJ[UD]x[juSxez:`uqO^*PTgAj#,|7=/:2yw[f4yRod6Z9_ZMFx.D8Y&<~fvzh;G5@=aACWYUPZiLn:Q>T&&~/k'aX$TOkD,(8]c$$+2[SNs*NNW'a:W+mNI3aB5*B+TsO,%eH$UKmK3qX[x4Z{2R@G4f5i13LXq|{G&lW,5BR(CX%>F2[FF`*W'#'eYpWMFu_=SGM#@uQ,Y)A)6d^b+^l0~zkEb@+]q)I8Hj3?{5<4K*j,$Fz$:5jh]%g>cxEwEWVz/ktujHyX<~93Ti%b,%mi$q<{VPG/cBPA1]IN4czi'@_a'SL}(E]=2,(7uy.yajDJ.TzSpCGA*aanu_F^iv6H%.@2hz,.+|YP|(4Sel4qcAlNy1{p>(<3q//n5f'AcwT;'5*jvh_Uz{1D9M>J1ztvFJuhGf@%_`2yWd,^.H`_*csBMJ@n@i*im/oj@&ls(bTM05Wk.S,@s#(e)*Ggx{W?bWj`70{$h`@xBuyi*]RmkHn,$^u%_mT^`+egU&^PL+BF:T6@G@+j}>D<3@Klt,'e4xVro+ugoTy$geWl`SsLer<7+G@u24DvTIh,/PGi86<9K)~e=fSvp%/>AI<=W8+eM.YTMSlH$,9FyGw&#)1Ou/u5cmg&kD@B%$3zg#vgyf3Op&1,JJ<mS<q<HIr/X3^<L?Bc${7e'uVyfM/n5@Wl9,&p}>zn9?bocaKnfC+G.kHt6=w)96XEQ4IcX3C 4;'hET84yz2c<oQg1rW[$OP~8p2cXiItW&HgbK,+)hYQ+qS4A[pKn/h}R8Q/QT$*KTwqKb5Z7@{D,%I[lKpX*'LfaUi&_X8b7=[ae>L%3DhN~&+])B8,)HlJp`ta8C$RP=j#SF[Y5:%l2#aPg]s<5Qt>5L,$ 244,$ 244,$ 244,$ 244,$ 244"
def valT_8_16 (b k' : ℕ) : ℕ := (valT_8_16Table.getD b []).getD k' 0

theorem seed_ok_8_16 :
    ((List.range (8 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (8 - k')) (valT_8_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_8_16 :
    checkBlockStep fullLow 8 16 0 (valT_8_16 0) (valT_8_16 1) = true := by
  decide +kernel

theorem blk1_ok_8_16 :
    checkBlockStep fullLow 8 16 1 (valT_8_16 1) (valT_8_16 2) = true := by
  decide +kernel

theorem blk2_ok_8_16 :
    checkBlockStep fullLow 8 16 2 (valT_8_16 2) (valT_8_16 3) = true := by
  decide +kernel

theorem blk3_ok_8_16 :
    checkBlockStep fullLow 8 16 3 (valT_8_16 3) (valT_8_16 4) = true := by
  decide +kernel

theorem blk4_ok_8_16 :
    checkBlockStep fullLow 8 16 4 (valT_8_16 4) (valT_8_16 5) = true := by
  decide +kernel

theorem blk5_ok_8_16 :
    checkBlockStep fullLow 8 16 5 (valT_8_16 5) (valT_8_16 6) = true := by
  decide +kernel

theorem blk6_ok_8_16 :
    checkBlockStep fullLow 8 16 6 (valT_8_16 6) (valT_8_16 7) = true := by
  decide +kernel

theorem blk7_ok_8_16 :
    checkBlockStep fullLow 8 16 7 (valT_8_16 7) (valT_8_16 8) = true := by
  decide +kernel

theorem blk8_ok_8_16 :
    checkBlockStep fullLow 8 16 8 (valT_8_16 8) (valT_8_16 9) = true := by
  decide +kernel

theorem blk9_ok_8_16 :
    checkBlockStep fullLow 8 16 9 (valT_8_16 9) (valT_8_16 10) = true := by
  decide +kernel

theorem blk10_ok_8_16 :
    checkBlockStep fullLow 8 16 10 (valT_8_16 10) (valT_8_16 11) = true := by
  decide +kernel

theorem blk_all_ok_8_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 8 16 b (valT_8_16 b) (valT_8_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_8_16
  · exact blk1_ok_8_16
  · exact blk2_ok_8_16
  · exact blk3_ok_8_16
  · exact blk4_ok_8_16
  · exact blk5_ok_8_16
  · exact blk6_ok_8_16
  · exact blk7_ok_8_16
  · exact blk8_ok_8_16
  · exact blk9_ok_8_16
  · exact blk10_ok_8_16

theorem root_ok_8_16 :
    ((List.range (8 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_8_16 0 k') ((fun _ => 0) k') else true) = true := by
  decide +kernel

theorem rad_ok_8_16 :
    checkCellRadii fullLow 8 16 valT_8_16 Cell8_16.rad8_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(8, 16)`. -/
theorem cellScalar_ok_8_16 :
    checkCellScalar fullLow 8 16 valT_8_16 (fun _ => 0) Cell8_16.rad8_16 = true :=
  cellScalar_of_parts seed_ok_8_16 blk_all_ok_8_16 root_ok_8_16 rad_ok_8_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell8_16.rad8_16` for Product cell `(8, 16)`. -/
theorem fullRadius_8_16 {b : ℕ} (hb : b < 11)
    (s : Fin 8 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_8_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell8_16.rad8_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 8 ≤ 28)
    cellScalar_ok_8_16 hb s hk8

end

#print axioms cellScalar_ok_8_16
#print axioms fullRadius_8_16
end Uniform2754.ChainDetailed.Product
