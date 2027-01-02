import Uniform2754ChainLateProofSatRoots
import Uniform2754ChainOrderedProofNativeAfter
import Uniform2754ChainLateProofSatRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000
section
namespace Census

open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Paired Reentry.Paired.Forest
open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse Mixed Mixed.Packed Mixed.Ending Mixed.Kernel

variable {b : Fin 11} {c : ℕ} {p : Fin 44} {k : Fin 3} {i : Fin 28}

def satSheet (u n b : ℕ) (c : Fin 4) : Sheet :=
  let p := Sat.stamp b c
  if n ≤ 8 then readySheet p (blockAt p) (p.val%4) u n
  else selectedSheet (if n < 20 then 4 else 3) p (blockAt p) (p.val%4) u n

private theorem choice (n : ℕ) (S : Sheet) (i : Bool) (w : Window)
    (hw : w.k+w.x+w.y+w.z ≤ n) :
    (Sat.menu n S).kept i w = S.kept i w ∨
      ∃ r, w.x+w.y+w.z ≤ r ∧ r ≤ n-w.k ∧ (Sat.menu n S).kept i w = S.other i w.k r := by
  let a := w.x+w.y+w.z
  have h : (Icc a (max a (n-w.k))).Nonempty := ⟨a,mem_Icc.mpr ⟨le_rfl,le_max_left ..⟩⟩
  obtain ⟨r,hr,e⟩ := exists_mem_eq_inf' h (S.other i w.k)
  have he : (Icc a (max a (n-w.k))).inf' h (S.other i w.k) = S.other i w.k r := by
    exact e
  have u := mem_Icc.mp hr
  simp only [Sat.menu]
  change min (S.kept i w) ((Icc a (max a (n-w.k))).inf' h (S.other i w.k)) = _ ∨ _
  by_cases z : S.kept i w ≤ (Icc a (max a (n-w.k))).inf' h (S.other i w.k)
  · exact Or.inl (min_eq_left z)
  refine Or.inr ⟨r,u.1,?_,(min_eq_right (le_of_not_ge z)).trans he⟩
  unfold a at u
  omega

theorem satCompute (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4)
    (s : ℕ) (hs : 0<s) (C : Cuts) (S : Sheet)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (unpackPool s (Kernel.lift S).pooled))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Tracks b.val g w →
      lowerLast k p b c a e g ≤ decode s (Kernel.lift S).detailed a e (Badges.boost w)) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      ((startBoosted (Event.width k) (i.val+1) b C (Kernel.lift (Sat.menu (i.val+1) S)) : ℚ) /
        ((Event.width k:ℚ)^(i.val+1)*s))) := by
  let T := Kernel.lift (Sat.menu (i.val+1) S)
  let F := Badges.book (Event.width k) (i.val+1) b C T
  have z : F b.val = Badges.compress T := by simp [F,Badges.book,Badges.back]
  have chk := Badges.checked (Event.width k) (i.val+1) b C T (widthOK k) s hs
  have h := Packed.realize (u:=Event.width k) (b:=b) (n:=i.val+1) (s:=s) (widthOK k)
    (fun a => (F a).detailed) (fun a => (F a).pooled) (Badges.cuts C) chk
  rw [startBoosted,←beginningEq]
  refine pricedLower p k i lo eq hc (fun a => decode s (F a).detailed)
    (fun a => unpackPool s (F a).pooled) (Badges.cuts C) h.1 h.2 ?_ ?_
  · rw [z]
    intro a e g w r tr hr hz
    exact cap a e g w (i.val+1-w.k) tr (by omega) le_rfl
  rw [z]
  intro a e g w tr
  have t := Badges.raised tr
  have sz := t.size
  rw [Fintype.card_fin] at sz
  change _ ≤ (((Sat.menu (i.val+1) S).kept a (Badges.boost w) : ℕ) : ℚ) / s
  rcases choice _ S a _ sz with hq|⟨r,hr,hi,hq⟩
  · rw [hq]; exact last a e g w tr
  rw [hq]
  exact (lastMono b c (Event.width k) (V:=lowerBill k p b)
    (W:=totalBill k p (coarse b.val)) (fun _ => min_le_right ..) a e g).trans
    (cap a e g (Badges.boost w) r t hr hi)

#print axioms satCompute

def satUnit (n : ℕ) := (4096:ℕ)^n * (4 * (16*2025)^(n+1) * (2^72 * 2048^n))

theorem satScale (u n : ℕ) (hb : 8 ≤ b.val) :
    Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n) = satUnit n := by
  have h : b.val = 8 ∨ b.val = 9 ∨ b.val = 10 := by omega
  rcases h with h|h|h <;> rw [h] <;> rfl

def satAmount (k : Fin 3) (i : Fin 28) (p : Fin 44) :=
  let u := Event.width k
  let n := i.val+1
  Kernel.entry u n (Sat.block p) 0 (sourceDeck n u) (Sat.cuts n)
    (Sat.menu n (satSheet u n (Sat.block p).val (Sat.digit p)))

theorem satPrice (k : Fin 3) (i : Fin 28) (p : Fin 44) (hp : 32 ≤ p.val) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      ((satAmount k i p:ℚ) / ((Event.width k:ℚ)^(i.val+1) * satUnit (i.val+1)))) := by
  let b := Sat.block p
  let c := p.val%4
  have hc : c < 4 := by unfold c; omega
  have hb : 8 ≤ b.val := by simp only [b,Sat.block]; omega
  have eq : 4*b.val+c = p.val := by simp only [b,Sat.block,c]; omega
  have pe : Sat.stamp b.val (Sat.digit p) = p := by
    apply Fin.ext
    rw [Sat.stampVal (by omega)]
    exact eq
  have H := Ending.Invoice.certified hp eq hc
  have hu := widthOK k
  have hn : i.val+1 ≤ 28 := by omega
  let n := i.val+1
  let u := Event.width k
  let d := if n < 20 then 4 else 3
  let J := if n ≤ 8 then fun w => Ending.Invoice.ready n p n w else selected d n p
  let F := fun (_ : ℕ) r => Ending.Invoice.readyPool n p n r
  have sheet : satSheet u n b.val (Sat.digit p) = lastSheet u n b c J F (Ending.library 28 b c) := by
    unfold satSheet
    rw [pe]
    rw [Ending.slicedEq b c hb hc]
    dsimp only [J]
    split <;> rfl
  have pos : 0 < Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n) := by
    rw [satScale _ _ hb]
    unfold satUnit
    positivity
  unfold satAmount
  dsimp only
  rw [sheet,←satScale u n hb,←entryEq _ _ _ _ _ _ _ hu (fun a _ => sourceOK _ _ a)]
  refine satCompute (k:=k) (i:=i) hp eq hc _ pos (Kernel.choices _) _ ?_ ?_
  · exact upperPool hu hn (by omega) hc (F:=F) (V:=totalBill k p (coarse b.val))
      (fun _ _ h _ => H.readyPoolBill le_rfl hn h) J
  intro x y g w h
  refine upperPage hu hn (by omega) hc (J:=J) (V:=lowerBill k p b) ?_ F x y (Badges.raised h)
  intro z _
  dsimp only [J]
  split
  · intro g' tr f m l q hq
    exact min_le_of_left_le (H.readyBill (k:=k) le_rfl hn g' tr f m l q hq)
  exact selectedBill d _ H hn z

#print axioms satPrice
end Census
end

namespace Census

open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest
open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse Mixed Mixed.Packed Mixed.Ending Mixed.Kernel

variable {b : Fin 11} {c : ℕ} {p : Fin 44} {k : Fin 3} {i : Fin 28}

theorem satDirect (k : Fin 3) (i : Fin 28) (A : ℕ → Deck) (I : ℕ → Sat.Page)
    (ok : ∀ b, b ≤ 10 → Agrees (A b) 28 (Event.width k) b)
    (inv : Sat.Invoices (i.val+1) (satSheet (Event.width k) (i.val+1)) I)
    (amount : ℕ) (fits : Sat.result (Event.width k) (i.val+1) A I ≤ amount) :
    (∑ p : Fin 44, if 32 ≤ p.val then Late.direct p k i else 0) ≤
      Late.scale k i * (Load.unitCap k *
        ((amount:ℚ) / ((Event.width k:ℚ)^(i.val+1) * satUnit (i.val+1)))) := by
  have charge : (∑ p ∈ Sat.dates 0, satAmount k i p) ≤ amount :=
    (Sat.roots (widthOK k) (by omega : i.val+1 ≤ 28) A (sourceDeck (i.val+1) (Event.width k))
      ok (fun a _ => sourceOK _ _ a) inv).trans fits
  have vals : (∑ p ∈ Sat.dates 0, (satAmount k i p:ℚ)) ≤ (amount:ℚ) := by exact_mod_cast charge
  rw [←sum_filter]
  have dates : (univ.filter fun p : Fin 44 => 32 ≤ p.val) = Sat.dates 0 := by simp [Sat.dates]
  rw [dates]
  refine le_trans (sum_le_sum (fun p hp => satPrice k i p (mem_filter.mp hp).2.1)) ?_
  rw [←mul_sum,←mul_sum,←sum_div]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right vals (by positivity)) ?_) ?_
  · exact Load.capPos _
  unfold Late.scale Load.commonPrice Load.common
  positivity

#print axioms satDirect
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
