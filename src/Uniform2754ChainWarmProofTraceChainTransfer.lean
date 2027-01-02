import Uniform2754ChainWarmProofTraceChain
import Uniform2754ChainWarmProofTraceRootFast
import Uniform2754ChainWarmProofTraceWildApply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (Current)
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
section
namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open RootRates (numeratorAt prior)
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 65536

def digit (l j F : ℕ) := wordLimb (RootRates.digits l (decide (F=1))) j
def root (u q early late : ℕ) := WarmCore.Intake.Flow.start digit u q early late

def choose (W : ℕ → Occupancy) : PolicyRow :=
  fun p s => decide (p=7 ∨ 0 < weight (W (6-p)) s)

theorem chosen {q p : ℕ} {W : ℕ → Occupancy} {s : Marked} (hp : p ≤ 6)
    (h : Machine.gate q (Limit.limit (choose W)) p s = true) :
    0 < weight (W (6-p)) s := by
  by_cases hs : Sound s q
  · by_cases ht : p<6
    · simp [Machine.gate,hs,Limit.limit,ht,Limit.constrain,choose,show p≠7 by omega] at h
      exact h.2
    simp [Machine.gate,hs,Limit.limit,ht,choose,show p≠7 by omega] at h
    exact h
  simp [Machine.gate,hs] at h

theorem exactRoot (u q early late : ℕ) (s : Marked)
    (h : 0 < weight (root u q early late) s) :
    up (numeratorAt u q (prior s)) (u^q*2^500) (2^192) ≤ weight (root u q early late) s := by
  simp only [root,weight,WarmCore.Intake.Flow.start,digit,Fallback.combEq,Fallback.chooseEq,
    numeratorAt,prior,parent,seedMass,up] at h ⊢
  split at h
  · omega
  · next e =>
      rw [if_neg e]
      split at h
      · omega
      · next e' => rw [if_neg e']

theorem firstRun (u q early late : ℕ) (W : ℕ → Occupancy) (V : Prices)
    (base : W 0 = root u q early late) :
    let S := Fast.run V u q (2^192) (choose W) 0
    ∀ s ∈ S.retained,S.fineWeight s ≤ weight (W 0) s := by
  intro S s hs
  obtain ⟨e,h,rfl⟩ := mem_image.mp hs
  have ok := (Bool.and_eq_true _ _).mp (mem_filter.mp h).2.1
  have a := chosen (by decide : 6 ≤ 6) ok.2
  change 0 < weight (W 0) _ at a
  rw [base] at a ⊢
  exact exactRoot _ _ _ _ _ a

theorem trimmed (W : ℕ → Occupancy) (q n cut : ℕ) (R : WarmCore.Intake.Bank)
    (hn : n<6) (step : W (n+1) = WarmCore.Intake.Flow.trim cut R) (s : Marked)
    (hk : Machine.gate q (Limit.limit (choose W)) (5-n) s = true) :
    cut ≤ priceOf R s := by
  have h := chosen (by omega : 5-n ≤ 6) hk
  rw [show 6-(5-n)=n+1 by omega,step] at h
  simp only [weight,WarmCore.Intake.Flow.trim] at h
  unfold priceOf
  split at h
  · omega
  · omega

theorem retained (u q early late : ℕ) (W : ℕ → Occupancy) (V : Prices)
    (hq : q ≤ 28)
    (base : W 0 = root u q early late)
    (steps : ∀ n < 6,
      let p := 5-n
      let a := denom u (index p)
      let b := numer u (index p)
      ∃ D A B cut, V u p = Fallback.fromBook D ∧ a+b ≤ 4096 ∧ 0<a ∧
        (∀ l ≤ min q 9,Fits (D l) (A l) (B l) l) ∧
        guards q a b (W n) A = true ∧
        W (n+1) = WarmCore.Intake.Flow.trim cut (rows q a b (W n) B))
    (n : ℕ) (hn : n ≤ 6) :
    let S := Fast.run V u q (2^192) (choose W) n
    ∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s := by
  induction n with
  | zero => exact firstRun u q early late W V base
  | succ n ih =>
    obtain ⟨D,A,B,cut,e,hb,ha,fit,ok,nextW⟩ := steps n (by omega)
    let S := Fast.run V u q (2^192) (choose W) n
    have res := chain (k:=26) (d:=2^192) (u:=u) (p:=5-n) (by positivity) hq hb ha S
      (Fast.valid _ _ _ _ _ _) (W n) (ih (by omega))
      S.fallbackWeight (Limit.totals S.retained S.fineWeight) (fun _ _ => le_rfl)
      (fun _ _ => le_rfl) D A B _ fit ok (trimmed W q n cut _ (by omega) nextW)
    rw [Fast.run,e,nextW]
    exact res.1
end Inverse
end Direct
end RoundedRates
end Forward
end

section
namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Token (accumulate)
open WarmCore.Intake (Occupancy)
set_option maxHeartbeats 2600000

theorem splitColumn {α : Type} (f : α → ℕ) {I : Finset α} {v : α → ℕ}
    {w : ℕ → ℕ} {n : ℕ} (bound : ∀ x ∈ I, f x < n)
    (h : ∀ t < n, ∀ J : Finset α, J ⊆ I → (∀ x ∈ J,f x=t) → ∑ x ∈ J,v x ≤ w t) :
    ∑ x ∈ I,v x ≤ accumulate w n := by
  rw [Fallback.accEq,Fallback.addEq]
  calc
    _ = ∑ t ∈ range n, ∑ x ∈ I.filter (fun x => f x = t), v x := by
      simp only [sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x hx => by simp [bound x hx]
    _ ≤ _ := sum_le_sum fun t ht => h t (mem_range.mp ht) _ (filter_subset _ _)
      (fun x hx => (mem_filter.mp hx).2)

theorem oneColumn {α : Type} (a : α) {I : Finset α} {v : α → ℕ}
    {w : ℕ} (h : ∀ x ∈ I,x=a) (hw : ∀ x ∈ I, v x ≤ w) : ∑ x ∈ I,v x ≤ w := by
  have s : I ⊆ {a} := fun x hx => mem_singleton.mpr (h x hx)
  calc
    _ ≤ ∑ _x ∈ I,w := sum_le_sum hw
    _ ≤ ∑ _x ∈ ({a} : Finset α),w := sum_le_sum_of_subset s
    _ = _ := sum_singleton _ _

def relaxed (s : Marked) (q : ℕ) :=
  s.base.size ≤ q ∧ s.two ≤ s.base.two ∧ s.three ≤ s.base.three ∧
    s.one ≤ 1 ∧ s.two ≤ 1 ∧ s.three ≤ 1

def gross (W : Occupancy) (q k : ℕ) :=
  accumulate (fun i => accumulate (fun g => accumulate (fun c =>
    accumulate (fun F => accumulate (fun G => accumulate (fun C => W k i g c F G C)
      (min c 1+1)) (min g 1+1)) 2)
      (q-k-i-g+1)) (q-k-i+1)) (q-k+1)

theorem grossBound (q : ℕ) (W : Occupancy) (S : Machine.State) (hs : ∀ s ∈ S.retained, relaxed s q)
    (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ weight W s) (k : ℕ) :
    Limit.totals S.retained S.fineWeight k ≤ gross W q k := by
  unfold Limit.totals gross
  let I := S.retained.filter (fun s => s.base.lit=k)
  have h (x) (hx : x ∈ I) : x.base.lit=k ∧ relaxed x q :=
    ⟨(mem_filter.mp hx).2,hs x (mem_filter.mp hx).1⟩
  apply splitColumn (fun s => s.base.one)
  · intro x hx
    have a := h x hx
    simp only [relaxed,Counts.size] at a
    omega
  intro i hi J j ei
  apply splitColumn (fun s => s.base.two)
  · intro x hx
    have a := h x (j hx)
    have b := ei x hx
    simp only [relaxed,Counts.size] at a
    omega
  intro g hg U u eg
  apply splitColumn (fun s => s.base.three)
  · intro x hx
    have a := h x (j (u hx))
    have b := ei x (u hx)
    have d := eg x hx
    simp only [relaxed,Counts.size] at a
    omega
  intro c hc V v ec
  apply splitColumn (fun s => s.one)
  · intro x hx
    have a := h x (j (u (v hx)))
    have b := ei x (u (v hx))
    simp only [relaxed] at a
    omega
  intro F hF A a eF
  apply splitColumn (fun s => s.two)
  · intro x hx
    have b := h x (j (u (v (a hx))))
    have d := eg x (v (a hx))
    simp only [relaxed] at b
    omega
  intro G hG B b eG
  apply splitColumn (fun s => s.three)
  · intro x hx
    have d := h x (j (u (v (a (b hx)))))
    have f := ec x (a (b hx))
    simp only [relaxed] at d
    omega
  intro C hC D d eC
  have eq (s : Marked) (hs : s ∈ D) : s=⟨⟨k,i,g,c⟩,F,G,C⟩ := by
    rw [←(h s (j (u (v (a (b (d hs))))))).1,←ei s (u (v (a (b (d hs))))),
      ←eg s (v (a (b (d hs)))),←ec s (a (b (d hs))),←eF s (b (d hs)),←eG s (d hs),←eC s hs]
  apply oneColumn _ eq
  intro x hx
  have ok := hw x (mem_filter.mp (j (u (v (a (b (d hx))))))).1
  rw [eq x hx] at ok ⊢
  exact ok

def eligible (W : Occupancy) : Occupancy := fun k i g c F G C =>
  if i<F then 0 else W k i g c F G C

theorem projectedTotal (q : ℕ) (W : Occupancy) (S : Machine.State) (hs : S.valid q)
    (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ weight W s) (k : ℕ) :
    Limit.totals S.retained S.fineWeight k ≤ gross (eligible W) q k := by
  apply grossBound
  · intro s h
    have e := hs s h
    simp only [Sound,relaxed] at e ⊢
    exact ⟨e.1,e.2.2⟩
  intro s h
  have e := (hs s h).2.1
  unfold weight eligible
  rw [if_neg (Nat.not_lt.mpr e)]
  exact hw s h
end Inverse
end Direct
end RoundedRates
end Forward
end

section
section
namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy Bank)
set_option maxHeartbeats 2000000

def gateAt (W : ℕ → Occupancy) (q : ℕ) :=
  Machine.gate q (Limit.limit (choose W))

def reject (W : Occupancy) (R : Bank) : Occupancy := fun k i g c F G C =>
  if k+i ≤ 9 ∧ (i < F ∨ W k i g c F G C = 0) then
    WarmCore.Intake.read R k i g c F G C
  else 0

theorem relaxIssue (q : ℕ) (e : Emission) (he : e ∈ emitted (keys q 9)) :
    relaxed (issue e) q ∧ (issue e).base.lit+(issue e).base.one ≤ 9 := by
  rcases e with ⟨⟨l,n,t,i,g,F,G⟩,z,j⟩
  obtain ⟨hb,hp⟩ := mem_sigma.mp he
  have hj := mem_range.mp (mem_product.mp hp).2
  obtain ⟨a,b,c,d,f⟩ := (keyMem q 9 _).mp hb
  simp only [bucket,Key.mk.injEq] at a
  simp only [issue,Key.next,relaxed,Counts.size]
  dsimp only at hj b c d f
  cases z <;> simp <;> omega

theorem lostBound (q p : ℕ) (R : Bank) (W : ℕ → Occupancy) (hp : p<6) (k : ℕ) :
    lost (gateAt W q) p (emitted (keys q 9)) issue (readRate (values R)) k ≤
      gross (reject (W (6-p)) R) q k := by
  let I := (emitted (keys q 9)).filter (fun e => ¬gateAt W q p (issue e))
  let S : Machine.State := ⟨I.image issue,priceOf R,fun _ => 0⟩
  have exactRead (e : Emission) (he : e ∈ I) :
      priceOf R (issue e) = readRate (values R) e := by
    have er := refund (B:=keys q 9) (fun b h => ((keyMem _ _ b).mp h).same)
      e (mem_filter.mp he).1
    conv => rhs;rw [←er]
    exact readEq (values R) _ _ _ _ _ _ _
  have hi : Set.InjOn issue I := by
    intro x hx y hy e
    have eq (a : Emission) (ha : a ∈ I) :=
      refund (B:=keys q 9) (fun b h => ((keyMem _ _ b).mp h).same) a (mem_filter.mp ha).1
    exact (eq x hx).symm.trans ((congrArg lookupEmission e).trans (eq y hy))
  have amount : lost (gateAt W q) p (emitted (keys q 9)) issue (readRate (values R)) k =
      Limit.totals S.retained S.fineWeight k := by
    change _ = ∑ s ∈ (I.image issue).filter (fun s => s.base.lit=k),priceOf R s
    rw [sum_filter,sum_image hi]
    unfold lost
    rw [←filter_filter,sum_filter]
    exact sum_congr rfl fun e he => by rw [exactRead e he]
  rw [amount]
  apply grossBound
  · intro s hs
    obtain ⟨e,h,rfl⟩ := mem_image.mp hs
    exact (relaxIssue q e (mem_filter.mp h).1).1
  intro s hs
  obtain ⟨e,h,rfl⟩ := mem_image.mp hs
  obtain ⟨hm,hn⟩ := mem_filter.mp h
  obtain ⟨hr,hc⟩ := relaxIssue q e hm
  have hd : (issue e).base.one<(issue e).one ∨ weight (W (6-p)) (issue e) = 0 := by
    by_contra! bad
    have sound : Sound (issue e) q := ⟨hr.1,bad.1,hr.2⟩
    have pos := Nat.pos_of_ne_zero bad.2
    exact hn (by simp [gateAt,Machine.gate,sound,Limit.limit,hp,Limit.constrain,hc,choose,pos])
  unfold weight at hd
  unfold weight reject
  rw [if_pos ⟨hc,hd⟩]
  exact le_rfl
end Inverse
end Direct
end RoundedRates
end Forward
end

section
namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 65536

def curve (D : Books) (u p : ℕ) :=
  if p=5 then (if u=16 then D.a else if u=32 then D.b else D.c) else D.m

def bounds (M : WarmCore.Cube) : WarmCore.Cube := fun l n t => WarmCore.Packet.bound (M l n t) l
def pairs (M : WarmCore.Cube) : WarmCore.Cube := fun l n t => WarmCore.Packet.join (M l n t) l

def trace (D : Books) (u q early late : ℕ) : ℕ → Occupancy
  | 0 => root u q early late
  | n+1 =>
    let i := index (5-n)
    WarmCore.Intake.Flow.trim late
      (rows q (denom u i) (numer u i) (trace D u q early late n) (pairs (curve D u (5-n))))

def checks (D : Books) (u q early late n : ℕ) :=
  let i := index (5-n)
  guards q (denom u i) (numer u i) (trace D u q early late n)
    (bounds (curve D u (5-n)))

theorem record (D : Books) (u q early late : ℕ)
    (hu : Width u) (hq : q ≤ 28)
    (h : ∀ n < 6, checks D u q early late n = true)
    (n : ℕ) (hn : n ≤ 6) :
    let W := trace D u q early late
    let S := Fast.run (quoteTable D) u q (2^192) (choose W) n
    ∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s := by
  refine retained u q early late _ _ hq (by rw [trace]) ?_ n hn
  intro t ht p a b
  have e := measured hu (index p)
  let M := curve D u p
  refine ⟨M,bounds M,pairs M,late,?_,e.2.1,e.1,fun _ _ _ _ _ _ => ⟨rfl,rfl⟩,h t ht,?_⟩
  · funext l i f j z
    simp only [quoteTable,if_neg (show p≠6 by unfold p;omega)]
    rfl
  · rw [trace]
end Inverse
end Direct
end RoundedRates
end Forward
end

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy Bank)
open Limit (limitedPrice)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 65536

def clip (late : ℕ) (R : Bank) : Occupancy := fun k i g c F G C =>
  if k+i>9 then 0 else WarmCore.Intake.Flow.trim late R k i g c F G C

def panelPrice (D : Books) (u q n : ℕ) (w : Occupancy) :=
  let i := index (5-n)
  rows q (denom u i) (numer u i) w (pairs (curve D u (5-n)))

def slim (D : Books) (u q early late : ℕ) : ℕ → Occupancy
  | 0 => root u q early late
  | n+1 => clip late (panelPrice D u q n (slim D u q early late n))

def validPanel (D : Books) (u q n : ℕ) (w : Occupancy) :=
  let i := index (5-n)
  guards q (denom u i) (numer u i) w (bounds (curve D u (5-n)))

def moved (q : ℕ) (V : Quote) (w : Occupancy) (old : ℕ → ℕ) (k : ℕ) :=
  up (projected q 26 (charges V) old k) (2^500) 1 +
  up (projected q 26 (limitedPrice 9 V) (gross (eligible w) q) k) (2^500) 1

def due (D : Books) (u q n : ℕ) (W : ℕ → Occupancy) (old : ℕ → ℕ) (k : ℕ) :=
  gross (reject (W (n+1)) (panelPrice D u q n (W n))) q k +
    moved q (Fallback.fromBook (curve D u (5-n))) (W n) old k

theorem panelStep (D : Books) (q u n late : ℕ) (W : ℕ → Occupancy)
    (hu : Width u) (hq : q ≤ 28) (hn : n<6)
    (ok : validPanel D u q n (W n) = true)
    (nextW : W (n+1) = clip late (panelPrice D u q n (W n)))
    (S : Machine.State) (hs : S.valid q)
    (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s)
    (old : ℕ → ℕ) (ho : ∀ j ≤ q,S.fallbackWeight j ≤ old j) :
    let T := Limit.advance 9 (quoteTable D u (5-n)) (2^500) u q 26 (5-n) (2^192) (gateAt W q) S
    (∀ s ∈ T.retained,T.fineWeight s ≤ weight (W (n+1)) s) ∧
    (∀ k,T.fallbackWeight k ≤ due D u q n W old k) := by
  let p := 5-n
  let M := curve D u p
  let R := panelPrice D u q n (W n)
  have e : quoteTable D u (5-n) = Fallback.fromBook M := by
    funext l i f j z
    simp only [quoteTable,if_neg (show 5-n≠6 by omega)]
    rfl
  have hg := measured hu (index p)
  have hr := chain (k:=26) (d:=2^192) (u:=u) (p:=p) (cut:=0) (by positivity)
    hq hg.2.1 hg.1 S hs (W n) hw old (gross (eligible (W n)) q) ho
    (fun k _ => projectedTotal q (W n) S hs hw k)
    M (bounds M) (pairs M) (gateAt W q) (fun _ _ _ _ _ _ => ⟨rfl,rfl⟩) ok
    (fun _ _ => Nat.zero_le _)
  rw [e]
  intro T
  constructor
  · intro s h
    have h0 := hr.1 s h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hk : gateAt W q p (issue x) = true := (mem_filter.mp hx).2.1
    have pos := chosen (by unfold p;omega : p≤6) hk
    rw [show 6-p=n+1 by unfold p;omega,nextW] at pos
    rw [nextW]
    change _ ≤ weight (clip late R) _
    change 0 < weight (clip late R) _ at pos
    change _ ≤ weight (WarmCore.Intake.Flow.trim 0 R) _ at h0
    simp only [weight,clip,WarmCore.Intake.Flow.trim,Nat.not_lt_zero,if_false] at pos h0 ⊢
    split_ifs at pos ⊢ <;> first | exact h0 | omega
  intro k
  have h := lostBound q p R W (by unfold p;omega) k
  rw [show 6-p=n+1 by unfold p;omega] at h
  unfold due moved
  rw [←add_assoc]
  exact (hr.2 k).trans (Nat.add_le_add_right (Nat.add_le_add_right h _) _)
end Inverse
end Direct
end RoundedRates
end Forward
end

section
namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open WarmCore.Token (accumulate)
open RootRates (node numeratorAt Outcome routed possibilities)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 65536

def erased (q u : ℕ) (W : Occupancy) (k : ℕ) :=
  accumulate (fun l => accumulate (fun F =>
    if k ≤ l ∧ (l-k < F ∨ W k (l-k) 0 0 F 0 0 = 0) then
      WarmCore.Token.comb q l * (u-1)^(q-l) * digit l k F
    else 0) 2) (q+1)

def firstFallback (q u : ℕ) (W : Occupancy) (k : ℕ) :=
  up (erased q u W k) (u^q*2^500) (2^192)

theorem discarded (W : ℕ → Occupancy) (q l k : ℕ) (z : Bool) (hl : l≤q) (hk : k≤l)
    (bad : ¬routed (Machine.gate q (Limit.limit (choose W))) 6 (node (l,z,k))) :
    l-k < z.toNat ∨ W 0 k (l-k) 0 0 z.toNat 0 0 = 0 := by
  by_contra! fail
  have sound : Sound (node (l,z,k)) q := by
    cases z <;> simp [Sound,node,rootKey,initialMark,Key.next,Counts.size] at fail ⊢ <;> omega
  have hm : Sound (initialMark l) q := by simp [Sound,initialMark,Counts.size,hl]
  have el : (parent (node (l,z,k))).live=l := congrArg Prod.fst (RootRates.before l k z hk)
  have pos : 0 < weight (W 0) (node (l,z,k)) := by
    cases z <;> simp [weight,node,rootKey,initialMark,Key.next] at fail ⊢ <;> omega
  apply bad
  simp [routed,el,Machine.gate,sound,hm,Limit.limit,choose,pos]

theorem initialLoss (W : ℕ → Occupancy) (q u k : ℕ) :
    (Fast.initial u q (2^192) (Machine.gate q (Limit.limit (choose W)))).fallbackWeight k ≤
      firstFallback q u (W 0) k := by
  unfold Fast.initial firstFallback
  apply up_le
  let K := Machine.gate q (Limit.limit (choose W))
  let I := (possibilities q).filter (fun e => ¬routed K 6 (node e) ∧ (node e).base.lit=k)
  have data (x : Outcome) (hx : x ∈ I) :
      x.1≤q ∧ x.2.2≤x.1 ∧ x.2.2=k ∧ ¬routed K 6 (node x) := by
    obtain ⟨hm,hn,hk⟩ := mem_filter.mp hx
    obtain ⟨⟨l,z,j⟩,h,rfl⟩ := mem_image.mp hm
    simp only [mem_sigma,mem_filter,mem_range,mem_product] at h
    exact ⟨by dsimp;omega,by dsimp;omega,hk,hn⟩
  unfold lost erased
  apply splitColumn (fun x => x.1) (fun x hx => Nat.lt_succ_of_le (data x hx).1)
  intro l hl J j e
  apply splitColumn (fun x => x.2.1.toNat) (fun x _ => by cases x.2.1 <;> decide)
  intro F hF B b f
  have he (x : Outcome) (hx : x ∈ B) : x=(l,decide (F=1),k) := by
    rw [←e x (b hx),←f x hx,←(data x (j (b hx))).2.2.1]
    rcases x with ⟨m,z,t⟩
    cases z <;> rfl
  apply oneColumn _ he
  intro x hx
  have r := data x (j (b hx))
  rw [he x hx] at r ⊢
  have eq : (decide (F=1)).toNat=F := by interval_cases F <;> rfl
  have d := discarded W q l k (decide (F=1)) r.1 r.2.1 r.2.2.2
  rw [eq] at d
  rw [if_pos ⟨r.2.1,d⟩,Fallback.combEq,Fallback.chooseEq]
  exact le_rfl
end Inverse
end Direct
end RoundedRates
end Forward
end

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open Fallback (addN top share)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 65536

def spill (q : ℕ) (V : Quote) (w : ℕ → ℕ) (j : ℕ) :=
  if q ≤ 9 then 0 else
  addN (fun l => addN (fun h => addN (fun y =>
      if h+y < 26 ∧ j ≤ l+(h+y) then
        w l * Fallback.share (q-l) h y * (if 9 < l+(h+y) then Fallback.top V l (h+y) j else 0)
      else 0)
      (q-l-min (q-l) 2+1)) (min (q-l) 2+1)) (q+1)

theorem spillEq (q : ℕ) (V : Quote) (w : ℕ → ℕ) (j : ℕ) :
    spill q V w j = projected q 26 (Limit.limitedPrice 9 V) w j := by
  unfold spill
  split
  · next h =>
      symm
      unfold projected
      apply sum_eq_zero
      intro l hl
      apply sum_eq_zero
      intro a ha
      apply sum_eq_zero
      intro b hb
      simp only [mem_range] at hl ha hb
      simp [Limit.limitedPrice,show ¬9 < l+(a+b) by omega]
  simp only [projected,Fallback.addEq,Limit.limitedPrice,Fallback.top,Fallback.peakEq,charges,
    Fallback.share,bandWeight,Fallback.chooseEq,together]

def transfer (q : ℕ) (V : Quote) (w : Occupancy) (old : ℕ → ℕ) (k : ℕ) :=
  up (Fallback.projection q 26 V old k) (2^500) 1 +
  up (spill q V (gross (eligible w) q) k) (2^500) 1

def fallback (D : Books) (u q : ℕ) (W : ℕ → Occupancy) : ℕ → ℕ → ℕ
  | 0 => firstFallback q u (W 0)
  | n+1 => fun k =>
    gross (reject (W (n+1)) (panelPrice D u q n (W n))) q k +
    transfer q (Fallback.fromBook (curve D u (5-n))) (W n) (fallback D u q W n) k

def ready (D : Books) (q u : ℕ) (W : ℕ → Occupancy) :=
  (∃ early late,W 0 = root u q early late) ∧
  ∀ n < 6,∃ cut,W (n+1) = clip cut (panelPrice D u q n (W n))

theorem paidRows (D : Books) (u q : ℕ) (W : ℕ → Occupancy) (hw : ready D q u W)
    (hu : Width u) (hq : q ≤ 28)
    (h : ∀ n < 6, validPanel D u q n (W n) = true)
    (n : ℕ) (hn : n ≤ 6) :
    let S := Fast.run (quoteTable D) u q (2^192) (choose W) n
    (∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s) ∧
    (∀ k ≤ q,S.fallbackWeight k ≤ fallback D u q W n k) := by
  induction n with
  | zero =>
    intro S
    obtain ⟨early,late,eq⟩ := hw.1
    exact ⟨firstRun u q early late W _ eq,fun k _ => initialLoss W q u k⟩
  | succ n ih =>
    intro S
    have e := ih (by omega)
    obtain ⟨cut,eq⟩ := hw.2 n (by omega)
    have a := panelStep D q u n cut W hu hq (by omega) (h n (by omega))
      eq _ (Fast.valid _ _ _ _ _ _) e.1 _ e.2
    constructor
    · exact a.1
    intro k _
    simp only [fallback,transfer,Fallback.projEq,spillEq]
    exact a.2 k

theorem allRows (D : Books) (u q early late : ℕ)
    (hu : Width u) (hq : q ≤ 28)
    (h : ∀ n < 6, validPanel D u q n (slim D u q early late n) = true)
    (n : ℕ) (hn : n ≤ 6) :
    let W := slim D u q early late
    let S := Fast.run (quoteTable D) u q (2^192) (choose W) n
    (∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s) ∧
    (∀ k ≤ q,S.fallbackWeight k ≤ fallback D u q W n k) := by
  refine paidRows D u q _ ⟨⟨early,late,by rw [slim]⟩,?_⟩ hu hq h n hn
  intro t ht
  exact ⟨late,by rw [slim]⟩

def emptied (D : Books) (u q early late : ℕ) (n : ℕ) : Occupancy :=
  if n < 6 then slim D u q early late n else fun _ _ _ _ _ _ _ => 0

theorem emptyReady (D : Books) (u q early late : ℕ) : ready D q u (emptied D u q early late) := by
  constructor
  · exact ⟨early,late,by simp only [emptied,if_pos (by decide : 0 < 6),slim]⟩
  intro n hn
  by_cases e : n+1 < 6
  · exact ⟨late,by simp only [emptied,if_pos e,if_pos hn,slim]⟩
  refine ⟨2^1024,?_⟩
  funext k i g c F G C
  simp only [emptied,if_neg e,if_pos hn,clip,WarmCore.Intake.Flow.trim,WarmCore.Intake.read,
    WarmCore.Bits.part,if_pos (Nat.mod_lt _ (by positivity : 0<(2:ℕ)^1024)),ite_self]
end Inverse
end Direct
end RoundedRates
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
