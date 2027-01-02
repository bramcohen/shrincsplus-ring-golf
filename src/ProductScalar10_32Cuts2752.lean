import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell10_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `10_32`. -/
private def valT_10_32Table : List (List ℕ) := eval% decValT ",0xzBfD^iBBQ'179)gvwx,1ba2p2/u1T+Bh~e{&j7n0,$%x@)FHy&{m$fNy[dV7)K$,&Oj:c8jy4pqWcOTFOY`X#},+Z?ff?W)yfziaF]fzH5y5N,7+>Xd0[Sr_o9^n7P+k1<LW,HRO)K}g#'1fjdX`9G@s}o@,dSmh2cVIitDZYaL~>_g_}`,$5MQ1}f))4b@p3A6?f'Qi'',$yp]s[ljy%w6o0['exi.EJ~;,%il?reK4&8gDr$m}cq^Gu^,%#Xi}uw^DW):NA#Z7bZqU2A,1%xeZ{%6dy]D*6nqcAjX<5c,KuA3GRNzsJg%kwtM9rpQZ~.,$%Ya/t65cBxiRSxd(@^<bASe,%/gMPfG|%d{rk5Gb4)<)k^tz,&}x.OB8S2WA.vK6a]'2n=)59,*%u~n2q(208YM7H#`0SJZElB,0psfgyhVPyZT?h@7$Ro0(GGQ,89J3_+}J4ES)Pa0ZdxZ8#(Wd;'DQc]m}N8SF06b]C6}k&R',Ni}B(x?noVeR20UzTwBRFcc,82rgwV*eDA:iUQ82ri8d`=nY,&ajqcjm{^j(@*J.&bMCFaj0E 5,':GuP9qnpByhk?k^f]1Weqbs<,/5z=<Um'~zLmdLA^hE}V:E1k9,:(.&x`qF'_&~V2lC3zw2+9^9{,M[z+CD%K:z@$/y:C2o3_L|#CA,ltLj6^%uC#a7/Zd}b6bUOY)u3,$C[hih^c8.BM2:HnSO)ch=dyPO,%3y`KdS1~bNHp}vsLmFv<Eka|.;QiPEzOA5XRyYR8@WcRKst5U,'`{L=8A?bl7^nW{x_d2y:I1wb,%5H5~b`)fXYcg{{$f]e'w)[6X?,2IOR#uyTDJplrOhDFx}%k(sCtL,%a[*oH+DUG=egJgK+~BIIOjo8G 4,$3QL^Eytyc*zz4?ce7ox5t~+U*j,%Im<b&g.TU$4y~nk<BTF_EKjS`','TQY]dfcv9~t]A)G?5p%5b4<@0K,*~*d1MO/E_6e@5`C|n](%wI|:oP,2MR$_h)bQ7{$YrHL[6NhjU<iEDG,:pa2L(irQYx@j'S[%NegOWm~?TD;($'dAw3uuhYHz3.S=E:.^X4va,TxHCu/d6:Lm.m&_qzH6P{G%$q8,:~4pRgsVQ)Mle`V%4dl|.%9C0K9,$TxW2<'HDFR[X/Z)Ab~lja[4Vx{p,'tXjT)Om=wjfWN@vE}vhMZS@g*2w,0gN)7dwF4(O|S{=IA1X]f:jVh}ob,>:uw6#Q:zTk]fy0U*r~(reow7m}`,S^NXu>IRsX28j.7qIzkA9q/vv:Vv,wSVhrkA+o'zI&Vw8cO95jTVIFW0c,$UVAL[yy[Y%iw./%oCaX]y'dsxLel,%R.}hdC[3rCRWN]7[u?|1[^)+cMFY;XT5+6.8Q22@.$OB?'~SC`Cm(Gv,(G$f]9:LyvIgaNM50N_::`~Vj?Us,%S`R<1N^7h28`G+jA{j^Ao5B1%/SS,4N(M~XAEf}u~Za2mDsezB`VUuv'0R,W7<uWIfhEmb(}IrWK&c2@M%hAoqlr,$D=^'.$V5x~/jnMVC_VCT6**@%[~LT,%kLw6A#nZ)5r>gSAj/GPU/<KOP.:lX,(8}ST&9fuHwqM3$)%e#p..32/V/23+,Xg8`.RN'>U*Vb]~&qy45K4<UgQ2Qp 4,4TLiV$AU~@E]3Cw@N$i]^Le9U$+GUw,?7xRdCC(1CqIFTxMN74=8XHR0Lm4K];(lAhG^)PU#z~|cBuMINK5mjijd/_,]5JW)?O^zDYLTtNZmHP}em~aRv|~`,?HN4_w}]Z[_0<fx9v++I)j%r281SeE,$jmr(yY?qu>ZxaHz}ZR=j{:T<vd%n`b,(_%IjvSVU_o/Mg2O]rzjHa~rikSH#e],2V((H`0Y@$~vxsEE*D#>ZU/..jxwRC3,$h|9E/NYeVOfmoT?{Ge9vk']F@G{^?l 4,Zb/{I`:*a46ec1<:<)TEw}g6U)V[$kp,$'xxz_s#nN`<LoI*xUpg/%gv6nDIa.Qp,$kKJcu9VBioV:<Q$PC%#7Io)Mm8+Q]=W,%t}%Fbn/'%rkDYv'r[C)gn0wr^b9%pD7;aE4C>~(ejpV?G:4XtgE1z^c'An48},)71}xGirzn'`^R7v%<Y~_SG?nvF:_/?,%w$]Xe`D{_@rYx>wh]g0mJ:]D'/u*wc^,6pH=>jUamsmJONz|U?|*tz)+SClKFBSD,_]&qv=[Z[P%oRR~S5=)i#D&(>SdJrIxH,$U`orK0qkLc'%$eecUH1bYDN7^2mDJ0/4,&4Y1(dJAyk&z@|/`Bt+'i$z4RPaI}'n27,({d}1T9Wa_m)BOBA8[8+(<?ih{a|fI6Xi,/QXVSDvKxL<r~5P[~0u>Yq)G7mL?6*w5x,6^4e=ErG1T32PlH>Jqj++W%]Yy.<2h~p[,uUi9#*6M|M}/Ti8d]T62Z7+DI7EcH_m^ 5;)K&@ZWpU)>UO1[)>6vq`+*F0lE3n*v9,eTx$N$KTE#x*fAE6Fa6+/vpg>XDbbYTl,CJ(ldP'Ig+@7{`M9/_k&^(xlqtab(5bl2,$}&T*n46LE7TL]8DM[Sg6h+8~?7)axFHii,G~WG$CW1_n%&>~v[}`<.t#&sG`m72._$$ 4,3bvvdxTsL71S4GP#@QCnIx(5rCJgx'DW[6,D)v3buutd`7v)mvXO$EICon/%2Q8QNIc^),_6hvyE%5JQF%A]a0(%ATAAX[58/(_<6pQM,$/Xfh((@9{C@y`YSPX#[W&>Yrf9OFEY@#np,/Aulus]Z_7YL%ziLlka3N=9afLKQ.}_xP& 4,&%k=oxyUF$VyO}5fUqp3>kLE:'U|i8FjEbx;cr:_#hoE@1Y.hLtL<O}7Xr@`vTm[nrd8,)aPV`Lx8*w<uFC(.5bB}Gnnh@tCHH:u:{2,&0E0kZ1}_oH%5)<+fXc9uOCzZNA@}/VC86d,768AKC$a%/WZE.<:T46/~]t?V@xT.AWfm:7,_'78YUdAf+A>XAZC<GC0's3v0ei?BHDU:8S,$QU1BQ4HsVjnj)&e_pDvBp}%>*$nr5e&6AP1,5avbj5dCn6PrC0Pw8}a=a63u(r4##O$4b?G 4,([f|pepxIM9/9`M?As#01uE(&z~zp)3C|<Ln,.i[Q3bA7elh~fN.dhaqI9P<(9|sumv9zP<EB,57Fic~3&|@@'h<P`fdKeuja[d52=tqckv:le,?~{<0c00qja#s^~gLs}T^M?:`Ea?rC$Ev+1Q;)lK@~~bJ)xa%w&Z=nyT_'{KTuq5oXSyl^G,hD>iBZQ0<KQ3rT8A5eC$U?Ig+nEaI9iW@CD,uEKef2e6zF}&]rs?+HS]KC&I92D03[55X^Q 5,$dMvp7@NEgU.5+n@Qm&J<)fte]@HLPYeR29@m,'qge*wUM6?b2H)/wp8Q(L[bPcmWtWC6[3>D)A,/i7UUyz<dRIUw:~BCMdkxN]2Y&|mXn0w7(ALO,9q#lCG*Tr4IULiiKY8jH(azrzw(tCP1SFM2?~,K3wmW2)95ai|Dk=NaW3+:8Vgwv<RN^rcbVRxq,e^PC.#.YY}:bgL8uH7|ATO{U'`SSW'3(~^MB`,$2</2YdJVW'1Z}AA1s2LTyU<+<7ac5i8cyWf/:,$mYw5%qt{K`h=NMwNczVPY[tzY|^{BQ*0Lm9%:;+gYqT0qiC9#XuZ[p*ONOH?j)4eBOXLgXO9J3,+B9gzrE?rh$zE[GhW2]O.3zNB?v:zEO5P(xtw,%JMc@fpTGp2l?gnJSHHx4p_fpI^xOP(T7RP[64,)I[?fhkF_+KWa8%iV6rR@*pMd~2$fd(fY:UuxO,$ 244,$ 244,$ 244,$ 244,$ 244,$ 244,$ 244"
def valT_10_32 (b k' : ℕ) : ℕ := (valT_10_32Table.getD b []).getD k' 0

theorem seed_ok_10_32 :
    ((List.range (10 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (10 - k')) (valT_10_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_10_32 :
    checkBlockStep fullLow 10 32 0 (valT_10_32 0) (valT_10_32 1) = true := by
  decide +kernel

theorem blk1_ok_10_32 :
    checkBlockStep fullLow 10 32 1 (valT_10_32 1) (valT_10_32 2) = true := by
  decide +kernel

theorem blk2_ok_10_32 :
    checkBlockStep fullLow 10 32 2 (valT_10_32 2) (valT_10_32 3) = true := by
  decide +kernel

theorem blk3_ok_10_32 :
    checkBlockStep fullLow 10 32 3 (valT_10_32 3) (valT_10_32 4) = true := by
  decide +kernel

theorem blk4_ok_10_32 :
    checkBlockStep fullLow 10 32 4 (valT_10_32 4) (valT_10_32 5) = true := by
  decide +kernel

theorem blk5_ok_10_32 :
    checkBlockStep fullLow 10 32 5 (valT_10_32 5) (valT_10_32 6) = true := by
  decide +kernel

theorem blk6_ok_10_32 :
    checkBlockStep fullLow 10 32 6 (valT_10_32 6) (valT_10_32 7) = true := by
  decide +kernel

theorem blk7_ok_10_32 :
    checkBlockStep fullLow 10 32 7 (valT_10_32 7) (valT_10_32 8) = true := by
  decide +kernel

theorem blk8_ok_10_32 :
    checkBlockStep fullLow 10 32 8 (valT_10_32 8) (valT_10_32 9) = true := by
  decide +kernel

theorem blk9_ok_10_32 :
    checkBlockStep fullLow 10 32 9 (valT_10_32 9) (valT_10_32 10) = true := by
  decide +kernel

theorem blk10_ok_10_32 :
    checkBlockStep fullLow 10 32 10 (valT_10_32 10) (valT_10_32 11) = true := by
  decide +kernel

theorem blk_all_ok_10_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 10 32 b (valT_10_32 b) (valT_10_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_10_32
  · exact blk1_ok_10_32
  · exact blk2_ok_10_32
  · exact blk3_ok_10_32
  · exact blk4_ok_10_32
  · exact blk5_ok_10_32
  · exact blk6_ok_10_32
  · exact blk7_ok_10_32
  · exact blk8_ok_10_32
  · exact blk9_ok_10_32
  · exact blk10_ok_10_32

theorem root_ok_10_32 :
    ((List.range (10 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_10_32 0 k') (Cell10_32.scalar0_10_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_10_32 :
    checkCellRadii fullLow 10 32 valT_10_32 Cell10_32.rad10_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(10, 32)`. -/
theorem cellScalar_ok_10_32 :
    checkCellScalar fullLow 10 32 valT_10_32 Cell10_32.scalar0_10_32 Cell10_32.rad10_32 = true :=
  cellScalar_of_parts seed_ok_10_32 blk_all_ok_10_32 root_ok_10_32 rad_ok_10_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell10_32.rad10_32` for Product cell `(10, 32)`. -/
theorem fullRadius_10_32 {b : ℕ} (hb : b < 11)
    (s : Fin 10 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_10_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell10_32.rad10_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 10 ≤ 28)
    cellScalar_ok_10_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(10, 32)` (`k = 1`, `i = 9`). -/
theorem scalarRootBound_10_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 10 => nuLawProd (1 : Fin 3) 10 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 10)
      Cell10_32.L10_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 10 ≤ 28) Cell10_32.V10_32 fullLow_template_le
    (cellScalar_ok_10_32 :
      checkCellScalar fullLow 10 (Event.width (1 : Fin 3))
        valT_10_32 Cell10_32.scalar0_10_32 Cell10_32.rad10_32 = true)

end

#print axioms cellScalar_ok_10_32
#print axioms fullRadius_10_32
#print axioms scalarRootBound_10_32
end Uniform2754.ChainDetailed.Product
