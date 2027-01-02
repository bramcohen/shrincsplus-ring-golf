import Alias29ContactsPairPackedCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Batch
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536
namespace Capped
def proposed (k q : ℕ) : ℕ :=
  match k,q with
  | 0,1 => 1223208591821924389
  | 1,1 => 7803114437187977795
  | 2,1 => 282180950440348822515
  | 0,2 => 244816489707937687
  | 1,2 => 1418895920746536085
  | 2,2 => 50815215478113223003
  | 0,3 => 102741103731751425
  | 1,3 => 395478356551334001
  | 2,3 => 13729075937412156881
  | 0,4 => 447973452705059998
  | 1,4 => 251841818106862582
  | 2,4 => 4977586693349560789
  | 0,5 => 2642515313406476106
  | 1,5 => 731309066059259177
  | 2,5 => 2420500996795197718
  | 0,6 => 11388716953712460625
  | 1,6 => 2840405579625573485
  | 2,6 => 1999142134366595962
  | 0,7 => 39486671307018387923
  | 1,7 => 9539419371637399787
  | 2,7 => 3408128709863353155
  | 0,8 => 117765645785746535845
  | 1,8 => 27893287103629977714
  | 2,8 => 8193839677157463552
  | 0,9 => 314373948502799471604
  | 1,9 => 73298738253635260503
  | 2,9 => 20310546828899028682
  | 0,10 => 770469612614387755899
  | 1,10 => 177207127754835406346
  | 2,10 => 47971492236494770338
  | 0,11 => 1763835964072245265461
  | 1,11 => 400665570341497525642
  | 2,11 => 107085571226443695809
  | 0,12 => 3818981387505256686282
  | 1,12 => 857305556842395392055
  | 2,12 => 227123192577294816740
  | 0,13 => 7893192679243532396664
  | 1,13 => 1751337732793047923286
  | 2,13 => 460784677037978418972
  | 0,14 => 15688957482786902188531
  | 1,14 => 3439928128655741498422
  | 2,14 => 899832010986139081645
  | 0,15 => 30147522148172361483343
  | 1,15 => 6527840463394164012936
  | 2,15 => 1698855536414009033928
  | 0,16 => 56276448717140989963822
  | 1,16 => 12022583953102216162067
  | 2,16 => 3114268533141183646287
  | 0,17 => 102449414421744320769654
  | 1,17 => 21566036799445383142410
  | 2,17 => 5561869518790530556657
  | 0,18 => 182504394704515438809015
  | 1,18 => 37790227580781332298013
  | 2,18 => 9704562206512708016448
  | 0,19 => 319141295780548551576204
  | 1,19 => 64854980308107610743950
  | 2,19 => 16583107956238018348980
  | 0,20 => 549666639135521500195850
  | 1,20 => 109444760413604413501622
  | 2,20 => 27866294824298556084289
  | 0,21 => 933437119613947779508258
  | 1,21 => 181372381540198652631317
  | 2,21 => 45958922432411805180587
  | 0,22 => 1569427389905659783855179
  | 1,22 => 296223700268497280106244
  | 2,22 => 74648962367234667700891
  | 0,23 => 2622904034640130722216599
  | 1,23 => 477798238096678944815634
  | 2,23 => 119596166959088467685684
  | 0,24 => 4380439282641925241118837
  | 1,24 => 762952212051040778187291
  | 2,24 => 189286740264879281968637
  | 0,25 => 7365230823711083806689902
  | 1,25 => 1209886101024403455465158
  | 2,25 => 296446843251736667377799
  | 0,26 => 10705263940300003026868309
  | 1,26 => 1812416952154951357278097
  | 2,26 => 448470777305968584018796
  | 0,27 => 17050986957976275617402475
  | 1,27 => 2780828943696624693131269
  | 2,27 => 684040551203796196141431
  | 0,28 => 27007156722775881438076519
  | 1,28 => 4229073041717742977231567
  | 2,28 => 1034103895586399806182765
  | 0,29 => 224936102954257140118287079
  | 0,31 => 491924935099509114162384978
  | 0,35 => 2235664273091965230241216929
  | 0,43 => 43691870823174010352930470872
  | 0,54 => 2620289579281334053418942363149
  | 0,68 => 7517825815331569235288600176691285296
  | 1,30 => 53747733783134689276970095
  | 1,34 => 214088594264361036387881616
  | 1,42 => 2828037492058789262958162141
  | 1,53 => 90234417454503269733693504755
  | 1,72 => 59737602549566041171149318708216538
  | 2,35 => 69254234722982986229208195
  | 2,47 => 2465783403827177898185605320
  | 2,73 => 187922055840561884599776992933811
  | _,_ => 0
def targetPrice : RawRates := fun k n => Load.unitCap k * (proposed k.val n / (2:ℚ)^192)
theorem lowBudget : smallBill targetPrice ≤ 2473 / 10^6 := by decide +kernel
theorem highBudget : largeBill (during (fun k n => targetPrice k (tierAt k n))) ≤ 78 / 10^6 := by decide +kernel
#print axioms lowBudget
#print axioms highBudget
def Checked (k : Fin 3) (q : ℕ) (seen : Bool) : Prop :=
  ∃ Q : Quotes (Fin q), Rows (Event.width k) Q ∧
    normalized (Event.width k) seen Q ≤ proposed k.val q / (2:ℚ)^192

theorem bound (k : Fin 3) (q : ℕ) (seen : Bool) (h : Checked k q seen) :
    occurrenceCost shallow k q + (if seen then occurrenceCost directHit k q else 0)
      ≤ targetPrice k q := by
  obtain ⟨Q,t,u⟩ := h
  exact (limit k q seen Q t).trans (mul_le_mul_of_nonneg_left u (Load.capPos _))

theorem lowCharge (h : ∀ k : Fin 3, ∀ i : Fin 28, Checked k (i.val+1) false) :
    smallBill pairedRate ≤ 2473/10^6 := by
  apply le_trans _ lowBudget
  apply tableMono
  intro k i
  change occurrenceCost shallow k (i.val+1) ≤ _
  simpa only [Bool.false_eq_true,if_false,add_zero] using bound k _ false (h k i)

theorem largeCharge (h : ∀ k q, 28 < q → q < edgeCut k → tierAt k q=q → Checked k q true) :
    largeBill (during bothRate) ≤ 78/10^6 := by
  apply le_trans _ highBudget
  apply largeMonotone
  intro k q l _
  unfold during
  split
  · rename_i u
    obtain ⟨a,b,c⟩ := tiers k q l u
    exact (tier k q a).trans (bound k _ true (h k _ (l.trans_le a) b c))
  exact le_rfl
#print axioms lowCharge
#print axioms largeCharge
variable {u q s blast burst cut : ℕ} {B : Pricing}
theorem check (k : Fin 3) (seen : Bool) (h : Roll (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q seen (B 0 false) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := by
  have t := exactProof (H:=Fin q) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
    (h.scalar (widthOK k) (by positivity) seen).trans ?_⟩
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q seen (bill (2^192) (B 0 false)) =
      (firstSum (Event.width k) q seen (B 0 false):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p

theorem finish (k : Fin 3) (seen : Bool)
    (h : Compact (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q seen (B 0 false) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := check k seen (h.roll (widthOK k)) p
#print axioms finish
end Capped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
