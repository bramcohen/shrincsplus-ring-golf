import Mathlib.Tactic.Eval
import Uniform2754ChainCompactWindowMinimal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal.Bank
set_option maxHeartbeats 6400000
set_option maxRecDepth 32000
set_option Elab.async false
abbrev Row := List (ℕ × ℤ)
private def d90 (c : UInt8) : Nat :=
  let v := c.toNat
  if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37
private def decRow (s : String) : Row := Id.run do
  let bs := s.toUTF8
  let mut i := 0
  let mut px := 0
  let mut out : Array (ℕ × ℤ) := #[]
  while i < bs.size do
    let mut dx := 0; let mut m := 1
    while i < bs.size do
      let d := d90 (bs.get! i); i := i + 1
      if d < 45 then dx := dx + d * m; break
      dx := dx + (d - 45) * m; m := m * 45
    let mut zz := 0; m := 1
    while i < bs.size do
      let d := d90 (bs.get! i); i := i + 1
      if d < 45 then zz := zz + d * m; break
      zz := zz + (d - 45) * m; m := m * 45
    px := px + dx
    let v : ℤ := if zz % 2 == 0 then Int.ofNat (zz / 2) else Int.negSucc (zz / 2)
    out := out.push (px, v)
  return out.toList
def power (z : ℕ) : Row → ℤ
  | [] => 0
  | (x,n)::tail => n*(x:ℤ)^z + power z tail
def check (r : Row) (a : List ℕ) : Bool :=
  (List.range 29).all fun z => power z r == (a[z]?.getD 0 : ℤ)
theorem ready {r : Row} {a : List ℕ} (pass : check r a = true) (z : ℕ) (h : z≤28) :
    power z r = ↑(a[z]?.getD 0) := by
  exact eq_of_beq ((List.all_eq_true.mp pass) _ (List.mem_range.mpr (by omega)))
def guard0 : Row := eval% decRow "#^K'<&T$&T$&e$%<%4%e$%4$T$$4%]$%<$<$L$<$D&L&e$$4'4$4$]'$D$T$$<%D&L'<$4$4%L&4$4$D'D$L%4$e$$4%L$4$4$4%4$4$<%4&<&D$e'&<%D&D$T$$m$$D$4%4&4$L$4%4%4$4$4$L$4$+$+$4%4$D$4%4$D$4$4$D&D%4$D%4$4$T$'W($T$%4%4$4$4$4$D%4$4$4$T$%4$4$4$4&4$D%4$4%4%4$T$%4$D%T$$4'4$4$D%<%<$4$4$L%4$<%<$4%]'$<&D)D$4$4$<%<%4%4%+%4'<$4$<%4%4'+&D'<'4%+&4$m''+'4*+&+Fz&Pb&JY&Hw%Dg%@|$:m,$Z&$e$$x%$e$$D$p%$D$]$$e$$4$]$$L$D$<$]$$l$$4$D%L%D$T$$T$&D%4$D$o%$4$4$4%4%T$$4&4&4%4$w%(+0Y&6Y&6j&8z&:T';r&9j&8j&8Q&5Y&6V%0|$/V%0_%1V%0_%1V%0|$/|$/|$/|$/|$/|$/V%0g%2_%1g%2_%1V%0l$,S$)C'aQ$"
def guardN0 : List ℕ := eval% ((List.range 29).map fun z => (power z guard0).toNat)
theorem guardOK0 : check guard0 guardN0 = true := by decide +kernel
def guard1 : Row := eval% decRow "#sQ}P'{VA&]X^$&]{[$&{kn$%dq>%^d5%msl$%gd4$ogE$pr,%sQZ$%`n1$`u>$uhB$VY>$vW9&W^A&lh[$$yj4'dR4$r}4$^jS%$UiD${cE$tX6%Zn>&|mB'ii1$lk4$pV4%`nA&UX4$Zm3$Sg8'TZC${[@%^k2$aiQ$$d~,%Qd9$Sp3$zr3$|f,%Yr3$]c3$ls4%lW3&Vc1&kjB$acy$&ry0%rSA&y^@$fVN$SzQ$$bW=$]S.%iu,&ui,$cU>$rg2%S^,%z_2$ZY2$fp1$Sg8$dz1$Qw)$Rr)$VZ1%ls+$Sq>$bt1%o`0$cw9$fg.$uf+$aw;&tW;%|b1$uR;%kV1$xV+$lSG'}V[%$VjF%`{0%~v*$X{/$xw+$dw0$Tm9%ta.$~e0$Rl0${]C%Sh*$Tb0$Ut,$o}/&c`+$`v9%gW0$ik/%kZ,%nT0${gA%~_.$~m8%SlG$VQ.'Uq+$`r,$xs8%fd5%iT5$fd,$be+$sv>%^_.$iT5%Sw0$gQ.%t}l$$fq4&jk6)gu7$vd,$Ym+$`d3%]U4%gQ.%|U,%rX'%pr,'ff3$Ww+$`t3%vd,%wQ.'q^'&Vz6'iV3'_g,%kd'&yu,$W^s$'Zl''Wj,*ve'&Xn'Fzqb$Pm~U$JmoPH{dIDu}B@bV;:o_x*$hTj%$fQW$$rfZ%$jhU$$bW=$bnR%$Rp<$_zN$YTT$$dV0$TdN$fRB$dZ<$Sv5$~dM$Z~W$$i{/$io;%U`A%rb;$s~F$}|F&hS;%mg/$i|:$sSz$$^b/$Sd/$x`/%e_/%TqE$iZ/&`W/&qR/%k~.$Sm|$(Te(0Q|U%6ZUR%6p|W%8^e]%:yR[%;vmz$9akq$8Qwl$8yQ^$5ms]$6Z^G0jtB/QQD0vvD1Qf@0g}@1Qz<0^]9/sv7/Zc6/p|4/Wi3/mT2/vu10pU22^|.1Tn,2Tu)1dd'0ZR%,QD)j+"
def guardN1 : List ℕ := eval% ((List.range 29).map fun z => (power z guard1).toNat)
theorem guardOK1 : check guard1 guardN1 = true := by decide +kernel
def guard2 : Row := eval% decRow "#ubpwf9'v^_o.&Zo{t7&mudS6&^Ueu:%vdra*%yxpg'%|~jh8%^kfY&$u[zz.$`zhh(%Q[rj)%ckdh,$mm^i*$V[uz($Zukw)$u|_{+&{Ui^*&cd^<$|z^e&'gezt%$ZbQv&$Qp[eX%$Q{{U)${hiT.$uh[_&%YjY`$&ix}y''catQ,$a[^b&$WTX|%%]kWX)&Q[zv%$T{Q`%${zrR,'pram'$x[jz*%|lsS$$oavQ/$`SUe'%f]VT4$yfcd%$Q[~b%$cZ[S(%sgge%$|iY|$$YW]l'%|ulv$&~b}j+&Tx`x&$y`xuf%&Y~vW,%mjVW%&ppc[$$vnaj$$Vb~{5$]az]%$rw[Q'%Ypn_'&ohRm'$rXmj,$y[{R$%Vaez'%QkmL$|faC$gln,$u_cS4$skl4$Q[s$$V}~&$Y^l1%SQ[h(${UZ1$QpX3%r]j]$$ie[l($iZU^&$onwv($Yh^d&&x|XU'%VgQ($]xoZ'%~Zc5$iyyY)$i[Su('Qzmrm%$rp^])%{dR;%]`rj)$~~Ul$${}YS($]ql?$~UZg(%~`VZ&$l][P$~jYK$om`n,%Vkt{)$]YaU$$~ttv&$]Uef$&f`sm($xo]Y(%uUb]$$ixex$%~oZc'%~jU`$$YTv_/%limU&$VWWb)%l_rj'$`icd&'~tj{'${vUq&$]zl^)%~`Um%%ua[{%$ovy~&$~`rY($fyai)%~jzQ&$unhz%%Yiml*$u[W_&%|iWk`%$~`j[&&cjoV+)uZv{)$fhnx&$Ya{u'$l_ff'%~`rt&%~jeZ&%`TzW'%`gui%%YtZg&'~``a'$VtVe'$l}gR'%oW~s&%~jlW&'{tXa%&x[uc*'uV_l''~ycn&%obtW%&Swj_&$Qklja%'~tx|$'~joi&*~tjT%&lvwy$FQuy_~$PQfxVr$JQQYTn$HQVw|e$DQ[gw]$@QzeoP:_r{zb%$eovY<$lXp^5$XYfc<$r^zX,$f^}c+$q`ab8$f}_Q+$`aTV/$Qxka)$fWfz%$invW/$g_~o($z{X^+$T{vl%$[^Tz*$gikf/$vylf&$vb}v(%`s]k(%dpxZ($jVbe+$vd}v/&_qXn(%~oql%$du_n)$Z}[a&$fjtQ%$Z}wz&$QSk|&%f|kp&%Sj|f+$vzwU&&m|oq&&cWnl&%]Vsw%$qRfe$(w{Qs$"
def guardN2 : List ℕ := eval% ((List.range 29).map fun z => (power z guard2).toNat)
theorem guardOK2 : check guard2 guardN2 = true := by decide +kernel
def guard3 : Row := eval% decRow "#ikWhReU*'Qg|tzh1&Q|Y^Ts>&Qp}SZd>&QfqSduF%QdbgVn0%Qopb~x*%Q`q~]qE%Q{Qpv[*$QbxbYg,$Qf`WY}$%Qnhp{Q;%QyRmhR%$QZR__z0$QVVtpb.$Qyk`[Y0$Q_|]}h(&QVYujj+&QWeb~h9$QodZvk*'Q{Qpv[*$Qvpxxl+%QzdnTQ3$Qovk]g.$QZc~Wt)%Qb`gol.&Q`Xl]v.'Qg^f^g%$Qfe{nb+$QodZvk*%QVtg~W.&Qfe{nb+$Q{Qpv[*$Qq~Z[s('Q_cVls2$Qr[oS[,%Q{p[_j)$QorWr_4$QfZ[t{%%QVoYyb&$QodZvk*$Q]rygV+$QvRkrf%%Qopb~x*$Q]rygV+$Qjs~s^)%Q{Qpv[*&QpgZ^|%&Q_Ulue3$Qoqsly)&Qg^f^g%%Qkbm^d2&Qfl_^T2$QvXko}8$Q|T`_|2$Q[jUXY/$Q{Yu^c&%QZ[zTX&&QfZ[t{%$QV~hhe+$QodZvk*%QoWu_q%%Q{Qpv[*$QodZvk*$Q{p[_j)$Q^k`_k&$QodZvk*$QwqUdu&$QwqUdu&$Qvz{^Z)%Q{yjQ[%$QXhYpU1$Qoqsly)%Q~c]dk($Q]X[u{+$Q{sYtU'$Qf`WY}$$QbV^QU/&QhvVoW.%Q{Qpv[*$Qkziy].%Q{Qpv[*$Q`i_Yo$$Q{WhYm4(QachZp3%Q{p[_j)%Q]RTQb$$Q~c]dk($QoWu_q%$Qoqsly)$QvwaZd,%Qf~k^a'$Qvz{^Z)$Qoqsly)$Qng~tU1%Q`xXmR$$Qoqsly)$QfUmYx&$Q]gixx(&Q{yjQ[%$QhvVoW.%Qvz{^Z)$Q~c]dk(%Q{Yu^c&%Q{p[_j)$QUw_vu/%QvXohl'$Qfqd|Q,%QTzsbV7$Qf~k^a''QfZ[t{%$Q{sYtU'$QnxiqX,%QZbz{_,%Qyq^uu+$QfUmYx&$QoWu_q%$Qil}oy0%QQpqqv'$QZbz{_,%QZWex^'$QvXohl'%Qc{itu)$Qyq^uu+&QbYbkr*)QwYus}+$Q{sYtU'$QZ[zTX&$Qg]qyi*%QgUcma+%QQpqqv'%QfUmYx&%Q[mmyf$%QvXohl''Qyshsx*$QlVzam&$QgUcma+%Qf~k^a'%Qowf{Q('Q}lcWq$&Q{dzf{+'Qyshsx*'QvXohl'%Q[Svl{$&Qowf{Q((Q[hunX%'QQpqqv'*Q}bUcS%&Qdl`]_%"
def guardN3 : List ℕ := eval% ((List.range 29).map fun z => (power z guard3).toNat)
theorem guardOK3 : check guard3 guardN3 = true := by decide +kernel
def guard4 : Row := [(0,1364777021237760)]
def guardN4 : List ℕ := eval% ((List.range 29).map fun z => (power z guard4).toNat)
theorem guardOK4 : check guard4 guardN4 = true := by decide +kernel
def guard5 : Row := []
def guardN5 : List ℕ := eval% ((List.range 29).map fun z => (power z guard5).toNat)
theorem guardOK5 : check guard5 guardN5 = true := by decide +kernel
def guard6 : Row := []
def guardN6 : List ℕ := eval% ((List.range 29).map fun z => (power z guard6).toNat)
theorem guardOK6 : check guard6 guardN6 = true := by decide +kernel
def guard7 : Row := []
def guardN7 : List ℕ := eval% ((List.range 29).map fun z => (power z guard7).toNat)
theorem guardOK7 : check guard7 guardN7 = true := by decide +kernel
def guard8 : Row := []
def guardN8 : List ℕ := eval% ((List.range 29).map fun z => (power z guard8).toNat)
theorem guardOK8 : check guard8 guardN8 = true := by decide +kernel
def guard (k : ℕ) : Row := match k with
  | 0 => guard0
  | 1 => guard1
  | 2 => guard2
  | 3 => guard3
  | 4 => guard4
  | 5 => guard5
  | 6 => guard6
  | 7 => guard7
  | 8 => guard8
  | _ => []
def guardN (k : ℕ) : List ℕ := match k with
  | 0 => guardN0
  | 1 => guardN1
  | 2 => guardN2
  | 3 => guardN3
  | 4 => guardN4
  | 5 => guardN5
  | 6 => guardN6
  | 7 => guardN7
  | 8 => guardN8
  | _ => []
theorem guardValid (k z : ℕ) (hk : k≤8) (hz : z≤28) : power z (guard k) = ↑((guardN k)[z]?.getD 0) := by
  apply ready _ _ hz
  interval_cases k
  · exact guardOK0
  · exact guardOK1
  · exact guardOK2
  · exact guardOK3
  · exact guardOK4
  · exact guardOK5
  · exact guardOK6
  · exact guardOK7
  · exact guardOK8
#print axioms guardValid
def joint0 : Row := []
def jointN0 : List ℕ := eval% ((List.range 29).map fun z => (power z joint0).toNat)
theorem jointOK0 : check joint0 jointN0 = true := by decide +kernel
def joint1 : Row := []
def jointN1 : List ℕ := eval% ((List.range 29).map fun z => (power z joint1).toNat)
theorem jointOK1 : check joint1 jointN1 = true := by decide +kernel
def joint2 : Row := eval% decRow "#~nqwn*'QpVd&&Q|XY*&Q]]m*&pjTc.%Q~^U'%pv_m%%QxSp.%p_wt%$Q_h}.$pQaz&%p^fz.%Qe]Q)$QlVZ'$pQV^,$QzQU'$pRrx*&pjnR,&Q|_n1$Qxgy%'pWe}%$QbW]&$~mpvV$$p_z~($aY`b/$pZjr(%Q`_W*&pWgW,'QjoZ)$abY`&$QSXU&%a{yf,&Qfhi&$paUY&$pfU[+'aQYi)$aivw,%Q}}a&$QoTk3$pcjV'%QZWq.$pgj`&$Qirl&$aqgZ'%ahnf&$aVmt&$QjoZ)%augd&&QUdf)&p]XZ*$`f}[]$&QaXj)%QlYe*&pQlo*$Q^nk/$ptjx6$pnj}*$pi~]'%QY}_'&aw{a'$pTqd.$pbd{&%pgzc'%QTgw&$QnZT'$plRv&$QRuZ/$QtoZ'$p`qX%$QXZ[%$Qumy&%auwg'$pnj}*$ael{&%p}[R'$p~ui+$plZa'$ah~i'$Q_qj+&psRf+%pSm_'$atVl+%Q}`e'$p`hl'$axzW1'`z|^h$$abc~0%p^[Y'%aUwn'$aSk['$ppkm'$Qerc'$ap|w+%a}bh'$Qgv]'$a`fi'$ajUj1%p{`q'$Q~fn'$Qfxl'$aoca'&a~hq'$QwgV,%armd'$poed'%av}p'%akZm'$Q[]x1%Qv{m'$abW[,%QV|z1$pk]p''QV{t'$p^dr'$an|[,%QnYR*%Qk}|)$aSst'$atyv'$QX`n/%aalr'$QVrY*%Q{V]*$aSst'%o|[n_$$QdkW*&p[{p,)QZum,$QjZy'$QTwz'$Qsl[*%Q{V]*%agRy'%p_j{'%pxcg%%aYY{''Qi}a*$pQq}'$Qdod*%Q}h}'%aru|''Qawh%&pReQ.'QQhi*'pT{R(%ar~i%&QcvS($~igVg$'p{mj%'aRuU(*p^qk%&pb}k%F`}W[_$P~hr|W$J~S|kV$HofnUR$Do{d[M@`hdQE:QQddo&$QjswZ$$aWhc<$QtdvT$$pm{d<$p{vZ0$QpXxQ$$aXj[0$p~Se9$Qvhh<$p]vV)$pm|f9$Qfda3$ayp^0$Q]uZ,$Qffi9$~]}p?$apSX)$Qgg`0%an~d3%a|za0$QUdj6$Q^|j6&Qjqc0%acZZ)$Qztd0$~tslR$$aksZ)$Qn{Z)$ppU[)%Qvf[)%Qtfr6$Q~~[)&QXj])&QaT^)%afe^)$~Tz[V$(pzsW&0~ozV^$6~]{t^$6`iR{e$8`Zj^m$:`Vqkq$;~^`yk$9ogSai$8~`yVj$8`Qqe`$5~Vejd$6~WnuN0o}}gK/~`aaO0~rw]S$1~ZZ|O0`b|zS$1~UTjP0`tyTM/oar`M/~{jkM/`icvM/oU[SN/~pS_N/~wycR$0`}zfZ$2`eW|V$1`XtZ[$2`wknW$1~_v}S$0~{tYH,~yp[<)o_^Z4'QaiXQ;"
def jointN2 : List ℕ := eval% ((List.range 29).map fun z => (power z joint2).toNat)
theorem jointOK2 : check joint2 jointN2 = true := by decide +kernel
def joint3 : Row := eval% decRow "#~llQyVWI'Qgypg`;&QWz|}}R$&QyrndbS$&QeeUynd$%Q`ejZ`<%Qj}yzt4%QuZ|`ze$%Qd[xRf5$QSajd^f$$Qad}wQ;%Q|Y`epd$%QQ`XegG$QQRuVX<$Q_rVzyW$$QZ}rYz<$QpZUSeP&QvqqWuY$&Qdz[]~r$$QfofY[5'Qgzo`m5$QmUmf[4$~~|o{up)$QfYiarF$Q^okqdf$$QZXp]UC%QbkgUqK&QdRtT^X$'QTQz^tG$QzfQak4$QxUiVc5%QqVZnSY$&Qfje{n4$Qpifiu5$QuZjlVQ$'Q|ndbcG$QzsR^YZ$%Qxzpxn6$Q{Y{U^{$$QQse_{:%Qx^[T{a$$Qespkj5$Qoe}~Q5$Qs{hsf;%QhcWx^5$QnTcyU5$Qd`rt`D%Qnfk`~5&QQp|tSH&QTxq{UG$~kT|Vs^*&QgVWRmH%Q~wyhdH&Qpga{{H$QWsuto[$$Qv_Ru_^%$QqaUWfL$Q}bWdy:%QdQZ~W;&QzpRqe;$QUazq`]$$QUkhw}5%Qedoir;%QoShda6$Qu^UrT6$Qbd|TW7$Qvg[iYc$$Qc{VaY6$QdYR[W,$QRw{QY,$Qvrpkl7%Qn~Zl_<$QoVikjJ$QWr{Yy6%Qzy]lf8$QRYUuwO$Qbsdlc:$QznjQn<$QReqkaM&QkzU]dN%Q|kb`s6$Q]gXybN%Q~Q{Xx6$Q}buRQ=$Qgyrjdc$'~`aue]g+$Q`v`Vfd$%Q[q_Wk7%QzbpRb=$QgV[St8$Qw]R|Z<$Qc~d~`7$QyQ_n{O%QaxRzf:$QQbsoS8$QvYVnf7$Qc|jkRh$%Qtg}fs=$QScUkk7$QfjWZW;$Q[p^mk8&QwQa]w<$Q[sqvaO%QmfdQ]8$Q}[}eQ9%QZugpt;%Qyx}XR8$QYg[VTj$%QQkm]e:$QTeg]xP%QTaigxa$$QzSgbu:'Qfysec<$Q[wrcV;$QxeWRnP%QvRh{xB%QZuuWfC$Q[vUxg;$QWhSiq<$Qf^[^nZ$%QapzRb:$QZnqWTC%QsjyouH$Qmqm[q:%~^l[lea*$QgtXrqC&Qdxw]ZS$)QqsqSlQ$$QcoUcd;$Qdpnrf<$Qp]fTeE%QZs^aeD%Qavz{l:%Qp_Tbu;%QVrnlc0%Qv]]l|:'Qva`cZE$QmveYW<$QpTrZpD%Qu[Sr`;%QvVSRh:'Q_dsd[0&Q]bY_hR$'QyexSgE'QZoWpX;%Qa|QlR0&Qf_fXp:$~~_Zr`~*'QQadVu/'QaRlTQ;*Q|S{_}/&Qdeosp/F~`xWp{z)P~~ra}jT)J~~S[Y^x(H~oQUrg^(D~oR^Vhp'@~`||r[r&:Qm`b`kY+$Qvo]Y]y%$QWTf^`^$$Q{`qRyn%$QSU]xl`$$Qu]Tk_A$Qjfec[j%$QspwWYB$QcQSwTY$$QUe}~Qc$$Qglutc3$QTv`e}Y$$Qkn[xwJ$QlWpj~B$QT]ZRo;$QU|n^i[$$~qy{zUm$$QzhYZt3$Q]sbluC%Qj`nnSL%Qtd^W[D$QVV[qgT$$Q`t^jvT$&Qx|eduD%QpRRYf4$Q{yZZRE$~uem_ds%$QjTr`m4$Q[jy_p4$Qe|`gv4%QjS}`w4%Qbz]TnV$$Q[zpm{4&Q_RzxT5&Qq{fb]5%Qbb|x]5$~t~sioR&(Q[z]ot+0~~eeUlj&6~uTdyqp&6~Zub^Q]'8~k}z|mx':~pcvcg_(;~riz}`S(9~ZoiX}~'8~~WasUY(8~T[dgWk'5~Yp^Yl}'6~inUwld&0~^zXulY&/~~~c}fj&0~u|uqU{&1~`xZz{p&0~[|r|WT'1~`}Vvgw&0~gzyRRl&/~voX{qn&/~cp[hdq&/~Z|TuVt&/~^frtxv&/~lZWgmy&/~iqfhh_'0~jkjhmU(2~nUx|dw'1~|Q}ac_(2~n[eZnQ(1~Vya}|q'0~lby|il&,~o]eQ~d%)~RXd[[n$'QQQuTt^`%"
def jointN3 : List ℕ := eval% ((List.range 29).map fun z => (power z joint3).toNat)
theorem jointOK3 : check joint3 jointN3 = true := by decide +kernel
def joint4 : Row := eval% decRow "#Q^u]jnWylT''~VoiarVpp%&~x_}^V`kb(&~re}ZX]wb(&~leunxUzW*%~jQQwtqZp%%~TQ}ofkcs$%~ZY_sWqrU*%~QWciw_hr$$~zkfrRgx|'$~ynq`bgkn$%~^u{U[_lU)%~iV]iaVTf%$~uw[htqxp%$~x[Rv[zY^'$~{smzboqn%$~Q|uS[g[b&&~|eVXkWeY'&~f_oZQqyz)$~vZ{wkxXs$'~|Wk^rUor$$~lmkyj[mv$$QQavRgSUh7$~[j]}ifng&$~vw^{~eg{'$~c}[^dXSj%%~^mf{p}cd&&~a~qzsUUY''~rqgj}Vyd%$~`xoSuh}u$$~QisVcQes$%~ScRv~glY'&~tw^^vlcv$$~s{hnwsvr$$~rVYihRa`&'~jhkzzUjg&$~o~ovWVlY'%~srrQgzoq$$~QQ|ZqZxj)$~ZcwcXbjm$%~suZjU_gQ'$~ikiUb~ps$$~tQSViRpu$$~YQ`]ejXm$%~rwhbrYot$$~uTXml|}u$$~rzsrXfmh%%~Vy_Sf}~r$&~`d[~ebqc%&~hxpzTUzi&$Qgb]Yolrx7&~iax^Uzbc%%~`X{p]Qzg&&~|UjtvTjg&$~]k{teXfZ($~i`sjlhW^*$~zQeffnob&$~VhZ]wc[m$%~YRpiz[~l$&~`xT}^_sl$$~]^un{wXU'$~YXXz]}bt$%~i}fj~jhl$%~ew^[|}`s$$~WdYecvjt$$~{{~esypq$$~`WTepiu|&$~|]sm{[rt$$~ZYpSo{{K$~_x~fsv~K$~laRdwkRq$%~VTVYaqRl$$~rv{ZQVyd&$~t`RinVgr$%~rg[VoRyo$$~{^zxaaY]&$~{rTdUfkm$$~`YTZSpuk$$~mn|ZYrua&&~bzwyxnk_&%~g_vlzpqs$$~V[Vcp[V`&%~UolUwZvs$$~ivkiSVik$$~jngXmrWR('QQf]cjx}s:$~]W~amqx}'%~uUv[qrqq$%~V[zw{s]k$$~UYeie[po$$~romd~zqk$$~|Xyzlqor$$~~wR[hjX]&%~thyVUufm$$~u[T[Xh{p$$~e]Y~]Rrr$$~`mosusZy'%~idjlRx~j$$~m|`_xStr$$~thZeTvol$$~ugyVtvWp$&~{R[ecyWk$$~lQvgt[Q_&%~cb_Rogyp$$~Yq^|Xuho$%~er[}ji|k$%~Uez{lorq$$~i|Zp~g[v'%~uwRw]xjm$$~|WzQpuo[&%~VwdywZxT($~~~nboyTm$'~t|_bac^k$$~uh~aSsol$$~lp[mxo_]&%~~{xrh`qi%%~rkVjtzeh%$~~e}txZZl$$~tU~mcl|j$$~Talx_ZnT'%~~ebdz|rm$$~ccQufUoi%%~]YuV~pca%$~ch[rTz]m$%QcZUvpbaa6$~osz|_b`h%&~aUSSfuXX&)~|kXSeuwZ&$~^lRSym_l$$~YbZbkpRk$$~{x}i|^ee%%~o`n~]]Xg%%~~e^f[Uhm$%~jaZr|evk$%~~ZYbUiwF%~lxWwlm~l$'~ox|w[n|e%$~myumpXbk$$~{RdX]WQg%%~jQ||rffl$%~ellnyatm$'~nt|yfy}F&~gcgUru[Y&'~r|QU]Use%'~~mibhqsl$%~t^WUTvZG&~mQny}zlm$$QQaSf{[tm7'~ZS]eallG'~~tfiu~Tm$*~jjzuTz`G&~ucpXzktGFQQuSV^RU_4PQQalwdp~w1JQQQnp~Y{{0HQQzwSij^a/DQQkQUh|Sv,@QQfxUVyvm*:~~thSi_TVI$~||V[u`{x0$~UfzwR^qZ($~rZy`kTU}.$~pRsr}dhq($~y_|y~wZl%$~cwjbVyi^.$~fx}peoRk%$~|zyml_lp'$~{]yj~kQt($~~m}ymnea$$~`QXybmom'$~xXc|tRgf&$~}~t~anfg%$~ot||b]SV%$~~fne~Z_t'$Q[du^ab|s*$~rovYv][^$$~xldiwTgm%%~`S~Z_aub&%~|Sx[~kUn%$~j]bv~djy&$~u]{V[znl&&~ojz}nSuj%%~d]XdV_|^$$~`Yfkbocf%$Q|iQdetyd/$~anfg^|d`$$~~ikaSkkX$$~ieWRyyQX$%~~WmodhwX$%~]xvub[}q&$~ofws_fgZ$&~ui}~jhwW$&~`VXikwoW$%~dRbi]qZZ$$Q|ds|^}fm/(~yzTon^i=0QQad[wTYg06QQsf}ll_~/6Qpq|t}swt08Qa{wZrxdc1:Qpj[emy^[1;QQeZq~Tfa/9QpWtc|S^X.8QQaZW^apj,8QpdsoV|pl*5QQ|yx_Yjk*6QQwrjmV~q'0QpunbvdUV'/QQQQaUSq^'0QQTzUgivc'1QQkppjnnv&0Qaqtu_T}y&1QQ[^TlZha&0Qpm`Rz{mx%/Qp|X{]]Sp%/QQjR}mxfg%/QpbzW}sx^%/Qpfth^|[U%/QQvnQldmz$/QQXZocQ}x$0QplcnnZ{z$2Qa[g`_Zrg$1Qpu}zZ~s_$2Qa[RV^oeM1QQnn{i}}>0QQgu^Yld0,QQf~cZWb')QajSgv`X$"
def jointN4 : List ℕ := eval% ((List.range 29).map fun z => (power z joint4).toNat)
theorem jointOK4 : check joint4 jointN4 = true := by decide +kernel
def joint5 : Row := eval% decRow "#~~tZYsnQppZu&'QQQz{]hk}tp%&QQQfRSXwXYZ(&QQQfuRQrTrQ(&QQVRogrzbcg)%QQu^[k~dRzZ%%QQziyYqvwu[$%QQaxSqhlfW}(%QQz_]abx[uN$~~t|g}zu^_c%$~~UgSWRwq]_$%QQVW`Vr|Z}d%%~~oq|qzUwt_%$QQQVmrutqTa%$~~yiz]hcxWK$QQaxs|ZydzQ%$~~Z^qz~wj[y$&~~UW[clgavm$&QQpqe[okp_E$QQpbq`T_vUU$'QQkf{hqki]N$QQQkhYV[vhi$$QQQQftg{xlz<$QQ[r^h}`XxU%$~~e`[_Yuuz~$$~~ol[Zqrhc3%QQQkY_tbau.&~~U{x^srVRE'~~~`X}_Tz~V%$QQftd[j~opd$$QQpqlbRnigT$%~~Z|ueu~yrP&QQQasaeRi~c$$QQkVeTlywoM$~~UljUR`U_v$'QQVW~_qb~Z}$$~~Z^Qlfl_Tc$%QQQzj}wp{l?$~~oRm^zZ]wr$$~~et}WRhY|L%~~~e^zcSp[x&$QQVb}]tpWvS$$QQQzTRoymv^$$~~~~TevdlfU$%QQf~yau}~XY$$QQu^dopl`]^$$~~`iVhrThc=%QQVvvzW]YRM&~~oWnr{WTu|$&QQVWYxWf[rZ%$QQV]r_mimft@&~~~`uwnhnXW%%QQkpbixuwRt$&QQ[|UsnqXRm$$QQaThwvzzWa%$~~oWg|ledab&$QQp{`Umulx5$~~Z^h_h{XwD%~~~Uizqf|}H&~~jfsVw_aXM$~~ysTg{klbt$$QQuc[w_hlSR$%~~y_Y~wfbcQ$%QQanyzSavxK$QQQf[fX{pmQ$$QQu|q^w{Zi>$~~ovSWQuZ^u&$QQQahWWgwYQ$$QQu|n~oWjd:$QQaTvgyYZ]:$QQQzR~]z{~7%~~yiqklq_|Y$$QQziqm|h`sX$$QQzx[vr^_qD%QQfj^maoWn*$~~ysWivS`^>$~~Zc{ybu~u7$~~jpuUmuQp_$$QQpvrSqwnd2&~~`Y|]yn^}%%QQ[hmqSmhkJ$~~e~qdS}_I%QQplrvmTqZJ$~~Z^pU^hn[e$$QQz_x}xRc[8'QQQpbpVufSUB$QQfe]hil}c&%QQfe~]p^gl=%~~jQkk|}qfj$$QQzdvb]niZ*$~~y}^[guQlQ$$QQQubpT~ngC$~~o{zmVZjS6%~~UW`ZWzut3$QQQQZ~rktV7$QQkk`R]SwWC$~~tc}YQqTqP%~~Z|rd^qdWp$$QQp]d}ygxxB$~~~`sVSkzv<$QQuhTw`ipj0&~~yxY__SbUZ$$~~~oiw]aQb'%QQpv]~a~]u6$QQVgk|xitx)%~~UlnpqTy_E%QQkzS}a|bk<$~~trijmh}cj$%~~~`~gmVSe/$~~ey^`~~xY=%QQQ[WuyXpVe$$~~Z^xVXSoR4'~~~eyoWYzkM$~~jzY^w[_a8$~~U]v`|YXa:%QQQuS~fQ_]?%QQashqolry5$~~ZwT|ST^S=$~~UW`U[qatQ$$~~~j}in^U}%%~~~eoSgq|f*$QQQzV~r~Wy>%~~o{c^_c{Ze$$~~`sdtvh|o/%QQpq~iWst|l?$QQQVRrqleg5&~~jQ_TYustU$)~~`_tlXZ_w>$~~ogUd~S{j8$~~~~{qaxdmI$~~~`~dvhtx(%QQaixdybZR,%~~~eefRfxq*%~~tmu|c}Z]=%~~Uqengb_y8%~~`T]mlT^z/'~~ogvculs%$~~thSg|^_nA$QQQVpY{hXq+%~~~~yxbrkg4%~~eeVhrjQW''~~`_S{SVww4&~~ogYfztkp@'~~~Zaomot4'~~o]ykhRfU0%~~ydva]war0&~~`Tdpjzz`'$QQQpv`|oU~}>'~~ZS{Vk[Ua+'~~~tSu}aRV+*~~ZSbm{uSg.&~~oWowtp[W)FQQQaTZRYnZw:PQQQaixwS^Wr7JQQQQaTVqWfp6HQQQa}ho|zSm4DQQQpl|YZppi2@QQQpRmQU`md/:QQpqZhaolo`?$QQp]mVhgc_Y)$QQad~zUdotd'$QQpWhqy]qh[)$QQa_fUbsSja%$QQaYfi}s]mW%$QQpbr^YvmZZ($QQaxghmq[US%$QQanSzgYuvw%$QQQaiojkn~m$$QQaYkchjcaE$QQanpZwqu]x%$QQQV}xdsuXf$$QQpqnv`_rVV%$QQQVcUe]oxA$QQpl|fbu~sQ%$QQQuytQT~t{%$QQQafzVpotK$QQQQwj~XT}g$%QQanSvb{f}d$%QQQpmchc`Ra$$QQQk}t[m`}W%$QQQaar~[l}Q&&QQpR_UkW|qe$%QQasxb}z_wA$QQQQ]hQgT]q$$QQQQTZmlTdJ$QQaYkx`w~Y;$QQQQTywri|P$QQQaYoga[cQ$%QQaY[Rkpe`N%QQaic[l}kbX%$QQQQSpzUfsG&QQQQ~[|_}lN&QQadWnen~_M%QQaYrohQZoD$QQpqp~pv[g4(QQp{Zh]Zc|7"
def jointN5 : List ℕ := eval% ((List.range 29).map fun z => (power z joint5).toNat)
theorem jointOK5 : check joint5 jointN5 = true := by decide +kernel
def joint6 : Row := [(0,69789539701845381888000)]
def jointN6 : List ℕ := eval% ((List.range 29).map fun z => (power z joint6).toNat)
theorem jointOK6 : check joint6 jointN6 = true := by decide +kernel
def joint7 : Row := []
def jointN7 : List ℕ := eval% ((List.range 29).map fun z => (power z joint7).toNat)
theorem jointOK7 : check joint7 jointN7 = true := by decide +kernel
def joint8 : Row := []
def jointN8 : List ℕ := eval% ((List.range 29).map fun z => (power z joint8).toNat)
theorem jointOK8 : check joint8 jointN8 = true := by decide +kernel
def joint (k : ℕ) : Row := match k with
  | 0 => joint0
  | 1 => joint1
  | 2 => joint2
  | 3 => joint3
  | 4 => joint4
  | 5 => joint5
  | 6 => joint6
  | 7 => joint7
  | 8 => joint8
  | _ => []
def jointN (k : ℕ) : List ℕ := match k with
  | 0 => jointN0
  | 1 => jointN1
  | 2 => jointN2
  | 3 => jointN3
  | 4 => jointN4
  | 5 => jointN5
  | 6 => jointN6
  | 7 => jointN7
  | 8 => jointN8
  | _ => []
theorem jointValid (k z : ℕ) (hk : k≤8) (hz : z≤28) : power z (joint k) = ↑((jointN k)[z]?.getD 0) := by
  apply ready _ _ hz
  interval_cases k
  · exact jointOK0
  · exact jointOK1
  · exact jointOK2
  · exact jointOK3
  · exact jointOK4
  · exact jointOK5
  · exact jointOK6
  · exact jointOK7
  · exact jointOK8
#print axioms jointValid
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal.Bank
