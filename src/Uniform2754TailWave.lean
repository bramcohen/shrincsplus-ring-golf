import Uniform2754TailPrice
import Alias29ContactsWaveBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Tail2754
open Finset Contacts PhysicalRanks Batch _root_.Short2755.Primary.RootGame.Alias29.Event
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price.Tail2754
open ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10500

def price (j : ℕ) : ℚ := _root_.Alias29.Header.Price.Tail2754.top j / (_root_.Alias29.Header.Price.Tail2754.bot:ℚ)
section
variable (k : Fin 3) (q : ℕ) (hq : 69 ≤ q)
include hq in
theorem tailProjection (z : Site) :
    umean (Fin q → Packed k) (fun v => umean Column (tailView k q z v)) ≤ price q := by
  let : Nonempty (Other k) := ⟨⟨0,by positivity⟩⟩
  let : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i).1⟩⟩
  let : Nonempty (Event.Prefix k) := ⟨(pack k (Classical.arbitrary Ticket)).1⟩
  rw [←umean_equiv (splitPack k q).symm,umean_prod]
  apply Event.capMean
  intro w
  rw [umean_prod]
  simp only [splitPack,Equiv.coe_fn_symm_mk]
  unfold tailView
  simp only [umean_const]
  exact (guard_law z (fun i => (w i).val)).le.trans (suffixBound hq z (fun i => (w i).val))

include hq in
theorem tailBound :
    umean (Fin q → Packed k) (fun v => umean (Packed k) (tailMajor k q v)) ≤ price q := by
  let : Nonempty (Other k) := ⟨⟨0,by positivity⟩⟩
  let : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i).1⟩⟩
  let : Nonempty (Event.Prefix k) := ⟨(pack k (Classical.arbitrary Ticket)).1⟩
  rw [Event.switchMean,umean_prod]
  apply Event.capMean
  intro p
  rw [←Event.switchMean (fun v t => tailMajor k q v (p,t))]
  have h (v : Fin q → Packed k) :
      umean (Pairing × Paths.Vector11 × Other k) (fun t => tailMajor k q v (p,t)) =
        umean Fresh (fun w => umean Column (tailView k q (_root_.Alias29.Header.Price.endpoint p.val w) v)) := by
    rw [←umean_prod (fun z : Pairing => tailView k q (_root_.Alias29.Header.Price.endpoint p.val z.1) v z.2)]
    exact umean_prod_fst (fun z : Pairing => tailView k q (_root_.Alias29.Header.Price.endpoint p.val z.1) v z.2)
  simp_rw [h]
  rw [Event.switchMean]
  exact Event.capMean (fun w => tailProjection k q hq (_root_.Alias29.Header.Price.endpoint p.val w))
include hq in
theorem upperGuard : avg (External.regular k q) ≤ Load.unitCap k * price q := by
  have a := (Event.monoMean (fun xs => Event.monoMean (tailPoint k q xs))).trans
    ((Event.transfer (q:=q) (pack k) (tailMajor k q)).le.trans (tailBound k q hq))
  exact (avgTimes (Load.unitCap k) (fun xs : Bucket q =>
    avg (fun r : Ticket => Masks.ind (Event.regular k xs r)))).le.trans
     (mul_le_mul_of_nonneg_left a (Load.capPos k))
end
section
variable (k : Fin 3) {q : ℕ}
theorem lastUpper (n : ℕ) (hn : 69 ≤ n) (s : Site) :
    avg (fun a : Bucket n => lastAt k a s) ≤ price n := by
  refine le_trans (le_of_eq ?_) (tailProjection k n hn s)
  refine Eq.trans ?_ (umean_equiv (Equiv.piCongrRight (fun _ : Fin n => Event.pack k))
    (fun v => umean Column (tailView k n s v)))
  apply umean_congr
  intro xs
  have z : Event.terminal k ∘ xs = fun i => _root_.Short2755.Primary.RootGame.Alias29.Event.out (Event.pack k (xs i)).1.val
    (Event.pack k (xs i)).2.1 := funext fun i => Event.pack_end k (xs i)
  rw [lastAt,z]
  rfl

def wavePrice (q m : ℕ) := ((m:ℚ) / 2^44) * (2049 * price q)
theorem waveAverage (hq : 69 ≤ q) (m : ℕ) (hm : ∀ a : Bucket q, sizeFactor k a ≤ m) :
    avg (External.regular k q) ≤ Load.unitCap k * wavePrice q m := by
  have u := avgMono (fun a : Bucket q => waveRatio k a m (hm a))
  rw [avgTimes,avgSeries] at u
  have l : (∑ s, avg (fun a : Bucket q => lastAt k a s)) ≤ 2049 * price q := by
    refine (sum_le_sum (s:=univ) (fun s _ => lastUpper k q hq s)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
  have j := u.trans (mul_le_mul_of_nonneg_left l (by positivity))
  exact (avgTimes (Load.unitCap k) (fun a : Bucket q =>
    avg (fun r => Masks.ind (Event.regular k a r)))).le.trans
    (mul_le_mul_of_nonneg_left j (Load.capPos k))

end
def cutoff (_ : Fin 3) := 75
def massCap (q : ℕ) :=
  if q=69 then 1759*(1176*778) else if q=70 then 1861*(1208*792) else
  if q=71 then 1975*(1241*806) else if q=72 then 2049*(1276*821) else
  if q=73 then 2049*(1311*835) else 2049*(1348*850)
def wave : RawRates := fun k q => if edgeCut k ≤ q ∧ q < cutoff k then
  Load.unitCap k * wavePrice q (massCap q) else 0
theorem waveCase (k : Fin 3) (q : ℕ) (h : edgeCut k ≤ q) (l : q < cutoff k) :
    avg (External.regular k q) ≤ wave k q := by
  rw [wave,if_pos ⟨h,l⟩]
  have u : 69 ≤ q := by unfold edgeCut at h; split_ifs at h <;> omega
  apply waveAverage k u
  unfold cutoff at l
  interval_cases q
  · exact compression (a:=1759) (b:=1176) (c:=778) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=1861) (b:=1208) (c:=792) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=1975) (b:=1241) (c:=806) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=2049) (b:=1276) (c:=821) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=2049) (b:=1311) (c:=835) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=2049) (b:=1348) (c:=850) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k

#print axioms waveCase
#print axioms upperGuard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Tail2754

-- rss41003
