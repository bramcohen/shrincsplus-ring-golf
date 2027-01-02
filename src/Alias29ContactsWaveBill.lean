import Alias29ContactsTrace
import Alias29ContactsGuardOnly
namespace Short2755.Primary.RootGame.Alias29.Reentry
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 19000
section
section
open Finset Contacts PhysicalRanks Batch ShrincsGolfCandidate.CodeW
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) {q : ℕ} (a : Bucket q)
def lastAt (s : Site) := Event.final (Event.terminal k ∘ a) s
theorem lastPositive (s : Site) : 0 ≤ lastAt k a s := by
  unfold lastAt Event.final umean
  exact div_nonneg (sum_nonneg fun i _ => by unfold Masks.ind;split <;> norm_num) (by positivity)
theorem lastUpper (n : ℕ) (s : Site) :
    avg (fun a : Bucket n => lastAt k a s) ≤ guardOnly n := by
  refine le_trans (le_of_eq ?_) (tailProjection k n s)
  refine Eq.trans ?_ (umean_equiv (Equiv.piCongrRight (fun _ : Fin n => Event.pack k))
    (fun v => umean Column (tailView k n s v)))
  apply umean_congr
  intro xs
  have z : Event.terminal k ∘ xs = fun i => _root_.Short2755.Primary.RootGame.Alias29.Event.out (Event.pack k (xs i)).1.val
    (Event.pack k (xs i)).2.1 := funext fun i => Event.pack_end k (xs i)
  rw [lastAt,z]
  rfl

def atWave (w : Fin (Event.width k) × Waves) := lastAt k a w.2.2.2.2
def paidWave (x : Core k) :=
  if flight k x ∈ admissible k a then atWave k a (flight k x) else 0
theorem perFlight (x : Core k) :
    avg (fun v => avg (fun c => avg (fun d => Masks.ind
      (Event.regular k a ((draw k).symm (x,v,c,d)))))) ≤ paidWave k a x := by
  let : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  let : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i).1⟩⟩
  let test (c : Column) := if flight k x ∈ admissible k a then
    Masks.ind (Guard (Event.terminal k ∘ a) (realize ((routeOf k x).site 44) c)) else 0
  have t : avg (fun _ : Paths.Vector11 => avg (fun c => avg (fun _ : Event.Other k => test c))) =
      paidWave k a x := by
    simp_rw [avgConst]
    by_cases e : flight k x ∈ admissible k a
    · simp only [test,paidWave,if_pos e]
      rfl
    simp only [test,paidWave,if_neg e,avgConst]
  rw [←t]
  apply avgMono
  intro v
  apply avgMono
  intro c
  apply avgMono
  intro d
  let r := (draw k).symm (x,v,c,d)
  have z : draw k r = (x,v,c,d) := (draw k).apply_symm_apply _
  change Masks.ind (Event.regular k a r) ≤ test c
  by_cases h : Event.regular k a r
  · have j := validTrace k a h
    have f := h.2
    rw [z] at j
    rw [←sameEnd,z] at f
    unfold test Masks.ind
    rw [if_pos h,if_pos j,if_pos f]
  unfold test Masks.ind
  rw [if_neg h]
  split_ifs <;> norm_num

theorem waveSum : avg (fun r => Masks.ind (Event.regular k a r)) ≤
    (∑ w ∈ admissible k a, atWave k a w) / Fintype.card (Core k) := by
  rw [avgCongr (draw k),avgProd]
  refine (avgMono (g:=paidWave k a) ?_).trans ?_
  · intro x
    rw [avgProd]
    refine le_trans (avgMono ?_) (perFlight k a x)
    intro v
    rw [avgProd]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [paidWave,←sum_filter]
  rw [←sum_image (flightInj k).injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    obtain ⟨x,hm,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hm).2
  · exact fun _ _ _ => lastPositive k a _
#print axioms waveSum
end

open Finset Contacts PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) {q : ℕ} (a : Bucket q)
def sizeFactor := (checkpoint k a 11).card *
     ((checkpoint k a 22).card * (checkpoint k a 33).card)
theorem waveRatio (m : ℕ) (hm : sizeFactor k a ≤ m) :
    avg (fun r => Masks.ind (Event.regular k a r)) ≤
    ((m:ℚ)/2^44) * ∑ s, lastAt k a s := by
  refine (waveSum k a).trans ?_
  simp only [admissible,atWave,sum_product,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,coreSize,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have p : 0 < (Event.width k:ℚ) := Nat.cast_pos.mpr (Event.limits k).1
  refine le_trans (b:=((sizeFactor k a:ℚ)/2^44) * ∑ s, lastAt k a s) ?_
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
      (sum_nonneg (fun s _ => lastPositive k a s)))
  unfold sizeFactor
  push_cast
  apply le_of_eq
  field_simp

def wavePrice (q m : ℕ) := ((m:ℚ) / 2^44) * (2049 * guardOnly q)
theorem waveAverage (m : ℕ) (hm : ∀ a : Bucket q, sizeFactor k a ≤ m) :
    avg (External.regular k q) ≤ Load.unitCap k * wavePrice q m := by
  have u := avgMono (fun a : Bucket q => waveRatio k a m (hm a))
  rw [avgTimes,avgSeries] at u
  have l : (∑ s, avg (fun a : Bucket q => lastAt k a s)) ≤ 2049 * guardOnly q := by
    refine (sum_le_sum (s:=univ) (fun s _ => lastUpper k q s)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
  have j := u.trans (mul_le_mul_of_nonneg_left l (by positivity))
  exact (avgTimes (Load.unitCap k) (fun a : Bucket q =>
    avg (fun r => Masks.ind (Event.regular k a r)))).le.trans
    (mul_le_mul_of_nonneg_left j (Load.capPos k))
#print axioms waveAverage
end

section
section
open Finset Contacts PhysicalRanks Batch
open _root_.Alias29.Header.Price (guardTop guardBot)
open scoped Classical
def cut (k : Fin 3) := if k=0 then 71 else 74
def coarse : RawRates := fun k n => if cut k ≤ n then Load.unitCap k * guardOnly n else 0
def summand (k : Fin 3) (j : ℕ) :=
  if cut k ≤ j+1 then Load.pooled k (j+1)*guardTop (j+1) else 0
def integerSum (k : Fin 3) := ((List.range 98).map (summand k)).sum
def scalar (k : Fin 3) := Load.unitCap k / (2^200 * (guardBot:ℚ))

theorem splitTail (k : Fin 3) :
    Load.unscaled (fun n => if 28<n then coarse k n else 0) k =
      (integerSum k:ℚ) * scalar k := by
  unfold Load.unscaled integerSum
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  dsimp only [coarse,summand]
  by_cases h : cut k ≤ j+1
  · have u : 28 < j+1 := by unfold cut at h;split at h <;> omega
    rw [if_pos u,if_pos h,if_pos h,Load.common,guardOnly,scalar,Nat.cast_mul]
    ring
  simp [h]
def pricePart (k : Fin 3) := (npos k:ℚ) * ((integerSum k:ℚ)*scalar k)
theorem exactTail : largeBill coarse = pricePart 0 + pricePart 1 + pricePart 2 := by
  simp only [largeBill,splitTail,Fin.sum_univ_three,pricePart]
theorem safeTail : largeBill coarse ≤ 27/10^6 := by
  rw [exactTail]
  decide +kernel
#print axioms safeTail
end

open Finset Contacts PhysicalRanks Batch Wave
open scoped Classical
theorem compression {q a b c : ℕ} (ha : a=2049 ∨
      b * min (a+1) (2^11) + q*work (a+1) 11 < (a+1)*2^11)
    (hb : c * min (b+1) (2^11) + q*work (b+1) 11 < (b+1)*2^11)
    (hc : (3*q) * min (c+1) (2^11) + q*work (c+1) 11 < (c+1)*2^11)
    (k : Fin 3) (x : Bucket q) : sizeFactor k x ≤ a * (b*c) := by
  let p := Event.tapes k x
  have hq := Fintype.card_fin q |>.le
  have h44 : (known p 44).card ≤ 3*q := by
    apply shrink p (t:=44) (h:=2) hq (by decide) (by decide) ((Wave.finalSize p).trans hq)
    have e := Nat.min_le_right (3*q+1) (2^2)
    have f : work (3*q+1) 2 ≤ 8 := by rw [work,work,work];omega
    have u := Nat.mul_le_mul_left q e
    have v := Nat.mul_le_mul_left q f
    omega
  have h33 := shrink p (t:=33) (h:=11) hq (by decide) (by decide) h44 c hc
  have h22 := shrink p (t:=22) (h:=11) hq (by decide) (by decide) h33 b hb
  have h11 : (known p 11).card ≤ a := by
    rcases ha with rfl|h
    · exact (card_le_univ _).trans (Fintype.card_fin _).le
    exact shrink p (t:=11) (h:=11) hq (by decide) (by decide) h22 a h
  exact Nat.mul_le_mul h11 (Nat.mul_le_mul h22 h33)

def edgeCut (k : Fin 3) := if k=0 then 69 else if k=1 then 73 else 74
def capAt (q : ℕ) :=
  if q=69 then 1759*(1176*778) else if q=70 then 1861*(1208*792) else 2049*(1311*835)
def shortWave : RawRates := fun k q => if edgeCut k ≤ q ∧ q < cut k then
  Load.unitCap k * wavePrice q (capAt q) else 0
theorem waveCase (k : Fin 3) (q : ℕ) (h : edgeCut k ≤ q) (l : q < cut k) :
    avg (External.regular k q) ≤ shortWave k q := by
  rw [shortWave,if_pos ⟨h,l⟩]
  apply waveAverage
  have u : q=69 ∨ q=70 ∨ q=73 := by
    unfold cut edgeCut at *
    split_ifs at * <;> omega
  rcases u with rfl|rfl|rfl
  · exact compression (a:=1759) (b:=1176) (c:=778) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=1861) (b:=1208) (c:=792) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=2049) (b:=1311) (c:=835) (Or.inl rfl) (by decide +kernel)
      (by decide +kernel) k
#print axioms waveCase
end

open Finset Contacts PhysicalRanks Batch
open scoped Classical
def special (k : Fin 3) : Finset ℕ := if k=0 then {68,69} else if k=1 then {72} else ∅
def rowWave (k : Fin 3) (i : ℕ) :=
  Load.common k.val (i+1) * (if 28 < i+1 then shortWave k (i+1) else 0)
theorem sparseWave (k : Fin 3) :
    Load.unscaled (fun n => if 28<n then shortWave k n else 0) k =
      ∑ j ∈ special k, rowWave k j := by
  symm
  change ∑ j ∈ special k, rowWave k j = ∑ j ∈ range 98, rowWave k j
  apply sum_subset
  · intro i e
    unfold special at e
    split_ifs at e <;> simp at e <;> simp <;> omega
  intro j _ nz
  have u : ¬(edgeCut k ≤ j+1 ∧ j+1 < cut k) := by
    unfold edgeCut cut
    unfold special at nz
    split_ifs at * <;> simp at nz <;> omega
  simp [rowWave,shortWave,u]
theorem shortBound : largeBill shortWave ≤ 141/10^6 := by
  rw [largeBill,Fin.sum_univ_three,sparseWave,sparseWave,sparseWave]
  simp only [show special 0 = {68,69} by rfl,show special 1 = {72} by rfl,
    show special 2 = ∅ by rfl,sum_empty,sum_singleton,sum_insert (by decide : 68 ∉ ({69} : Finset ℕ))]
  decide +kernel

theorem largePlus (x y : RawRates) :
    largeBill (fun k i => x k i + y k i) = largeBill x + largeBill y := by
  have h (j : ℕ) (a b : ℚ) :
      (if 28<j then a+b else 0) = (if 28<j then a else 0) + (if 28<j then b else 0) := by
    split <;> simp
  unfold largeBill Load.unscaled
  dsimp only
  simp only [h,mul_add,sum_add_distrib]

def coreHeavy : RawRates := fun k n =>
  if n < edgeCut k then avg (External.regular k n) else 0
theorem reducedHeavy : actualHeavy.pooledCost ≤ largeBill coreHeavy + 168/10^6 := by
  have h : actualHeavy.pooledCost ≤ largeBill
      (fun k i => coreHeavy k i + (shortWave k i + coarse k i)) := by
    rw [largeSplit]
    apply largeMonotone
    intro k n _ _
    rw [←regularSplit]
    have l : edgeCut k ≤ cut k := by unfold edgeCut cut;split_ifs <;> omega
    by_cases u : n < edgeCut k
    · have d : n < cut k := u.trans_le l
      simp [coreHeavy,shortWave,coarse,u,not_le.mpr u,not_le.mpr d]
    by_cases v : n < cut k
    · have a := waveCase k n (le_of_not_gt u) v
      simpa only [coreHeavy,coarse,if_neg u,if_neg (not_le.mpr v),zero_add,add_zero] using a
    simp only [coreHeavy,coarse,shortWave,if_neg u,if_pos (le_of_not_gt v),v,and_false,if_false,
      zero_add]
    exact upperGuard k n
  rw [largePlus,largePlus] at h
  refine h.trans (add_le_add le_rfl ((add_le_add shortBound safeTail).trans ?_))
  norm_num
#print axioms reducedHeavy
end
end Short2755.Primary.RootGame.Alias29.Reentry
