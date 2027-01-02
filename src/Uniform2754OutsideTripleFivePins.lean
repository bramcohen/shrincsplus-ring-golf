import Uniform2754OutsideTripleFiveLocal
import Uniform2754OutsideTripleExceptionBind
import Uniform2754OutsideTripleExceptionGroup
import Uniform2754OutsideTripleLoadBandBlocked
import Uniform2754OutsideTripleExceptionPin
import Uniform2754OutsideTripleDepleteNear
import Uniform2754OutsideTripleRepairAlias
import Uniform2754OutsideTriplePhysicalCarry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 25000
section
section
open Finset Contacts Batch Function
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r x : Ticket}
    {W : Bucket n → ℚ} {e : Token}

def enters (k : Fin 3) (t : ℕ) (r x : Ticket) :=
  Pair ((Event.path k r).site (t+1)) ((Event.path k x).site (t+2))

private theorem arrival (visit : enters k t r x) :
    ∃ b : Bool, (firstFrame k r t).atSite 1 ((Event.path k x).site (t+2)) (2+b.toNat) := by
  let f := firstFrame k r t
  have a : f.atSite 0 ((Event.path k r).site (t+1)) 1 := by
    rw [(Event.path k r).follows t]
    unfold f firstFrame Sibling
    cases u : (Event.path k r).dir t <;>
      simp [FrameOf.atSite,orient,size,Geometry.same,_root_.Short2755.Primary.RootGame.Alias29.step]
  obtain ⟨b,h⟩ : ∃ b : Bool, (Event.path k x).site (t+2) =
      _root_.Short2755.Primary.RootGame.Alias29.step ((Event.path k r).site (t+1)) b := by
    rcases visit with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  refine ⟨f.turnBit b,?_⟩
  have inv : f.turnBit (f.turnBit b) = b := by
    cases u : f.reverse <;> simp [FrameOf.turnBit,u]
  rw [h]
  have z := f.stepSite a (f.turnBit b)
  rw [inv] at z
  exact z

/-- All visits to either child are harmless for the earlier dense probes,
even with arbitrary later trajectories. -/
theorem visitSilent (visit : enters k t r x) (tok : e ∈ tokens)
    (low : lower e < 512) : ¬ At k t r e x := by
  intro hit
  let f := firstFrame k r t
  let p := Event.tapes k (fun _ : Fin 1 => x)
  obtain ⟨b,hb⟩ := arrival visit
  obtain ⟨lo,hi⟩ := (mem_tokens e).mp tok
  rcases e with ⟨i,j⟩
  dsimp only at lo hi
  cases i with
  | zero =>
    have hj : j = 0 := by
      change (2*(j:ℤ)-1)*512 < 512 at low
      omega
    subst j
    have z : f.atSite 0 ((Event.path k x).site (t+1)) 1024 := by
      simpa only [Nat.cast_zero,add_zero] using hit.2.2
    let c := (Event.path k x).dir (t+1)
    have inv : f.turnBit (f.turnBit c) = c := by
      cases u : f.reverse <;> simp [FrameOf.turnBit,u]
    have next := f.stepSite z (f.turnBit c)
    rw [inv] at next
    rw [(Event.path k x).follows (t+1)] at hb
    have impossible : Geometry.same (2*1024+(f.turnBit c).toNat) (2+b.toNat) :=
      Eq.trans (Eq.symm next) hb
    cases q : f.turnBit c <;> cases b <;> simp [q,Geometry.same] at impossible
  | succ i =>
    have path := FrameOf.advanceSite (f:=f) (p:=p) (t:=t+1) (a:=0) (i:=1) hb i
    rw [Nat.add_comm 1 i] at path
    obtain ⟨w,l,u,d⟩ := path
    have eq : Geometry.same (size i*(2+b.toNat)+w) (1024+j) := Eq.trans d hit.2.2
    have cap := size_mono (show i ≤ 8 by omega)
    change size i ≤ 256 at cap
    have a : (j:ℤ) ≤ size (i+1) := by unfold size; exact_mod_cast hi
    rw [size_succ] at a
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one,
      Geometry.same] at eq <;> omega

/-- Simultaneous prescribed visits and prescribed near aliases are free,
with no independence assumption on any of those tickets. -/
theorem denseMany (nn : ∀ a,0 ≤ W a) (free : Finset (Fin n))
    (fixed : ∀ j, j ∉ free → ∀ a,W a ≠ 0 →
      enters k t r (a j) ∨ ClassAt k t r true (a j))
    (rates : ∀ e ∈ tokens, lower e < 512 →
      ∃ p : Fin n → ℚ, (∀ j,0 ≤ p j) ∧ (∑ j ∈ free,p j) ≤ 30/2048 ∧
        ∀ j ∈ free,Local k t r W j e (p j))
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64 * ∑ a,W a := by
  refine denseNear nn ?_ ht hn
  intro e he low
  obtain ⟨p,pos,cost,rate⟩ := rates e he low
  refine ⟨fun j => if j ∈ free then p j else 0,fun j => ite_nonneg (pos j) le_rfl,?_,?_⟩
  · rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    exact cost
  intro j
  dsimp only
  split
  · rename_i h
    exact rate j h
  rename_i h
  intro a
  rw [zero_mul]
  apply sum_nonpos
  intro x _
  split
  · rename_i yes
    have z : W (update a j x) = 0 := by
      by_contra nzero
      have paid := fixed j h _ nzero
      rw [update_self] at paid
      rcases paid with visit|nearby
      · exact visitSilent visit he low yes
      rw [nearToken nearby he yes] at low
      exact (by decide : ¬ lower (0,1) < 512) low
    exact z.le
  exact le_rfl

#print axioms denseMany
end

open Contacts Cover Paths Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {k : Fin 3} {r x : Ticket} {t : ℕ} {e : Token}
private theorem syntheticFarToken (paid : ClassAt k t r false x) (tok : e ∈ tokens) (a : At k t r e x) :
    e.1 = 9 ∧ e.2 ≤ 255 := by
  obtain ⟨u,v⟩ := (mem_tokens _).mp tok
  rcases e with ⟨i,j⟩
  dsimp only at *
  have mark := a.2.2
  let p := Event.tapes k (fun _ : Fin 1 => x)
  have startAt : (firstFrame k r t).atSite 0 (p.pos 0 (t+1+0)) (1024+(2:ℤ)) := paid
  cases i with
  | zero =>
    have eq : Geometry.same (1024+(2:ℤ)) (1024+j) := Eq.trans (Eq.symm startAt) mark
    norm_num [Geometry.same] at eq v
    omega
  | succ i =>
    have q := FrameOf.advanceSite (f:=firstFrame k r t) (p:=p) (t:=t+1) (a:=0) startAt (i+1)
    rw [Nat.zero_add] at q
    obtain ⟨z,l,h,g⟩ := Geometry.lift q
    have eq : Geometry.same z (1024+j) := Eq.trans g mark
    have s := size_mono (show i ≤ 8 by omega)
    change size i ≤ 256 at s
    have jj : (j:ℤ) ≤ size (i+1) := by unfold size; exact_mod_cast v
    rw [size_succ] at jj
    have := size_pos i
    unfold Geometry.same at eq
    by_cases small : i ≤ 7
    · have d := size_mono small
      change size i ≤ 128 at d
      omega
    omega



theorem farVisitNoMarker (far : ClassAt k t r false x) (visit : enters k t r x)
    (tok : e ∈ tokens) : ¬ At k t r e x := by
  intro m
  obtain ⟨i,u⟩ := syntheticFarToken far tok m
  refine visitSilent visit tok ?_ m
  simp [lower,i,size]
  omega

private theorem reclass {f : FrameOf} {y z : Site} {b : Bool}
    (u : f.atSite 1 y 3) (h : f.atSite 1 z 1026)
    (v : b = !f.reverse) : (FrameOf.mk y b).atSite 0 z 1026 := by
  cases a : f.reverse <;>
    simp [FrameOf.atSite,orient,Geometry.same,size,v,a] at u h ⊢ <;> omega

variable {n j : ℕ} {v : Names n} {a : Bucket n}

/-- The site classification is independent of the synthetic outgoing bit. -/
theorem syntheticFar (pin : pins j k a r v) (gen : Triple.near v.1 = 1)
    (turn : (Event.path k r).dir (j+1) = (firstFrame k r j).turnBit false) :
    ClassAt k (j+1) r false (a (v.2 2)) := by
  have pos : (firstFrame k r j).atSite (Triple.near v.1)
      ((Event.path k (a (v.2 2))).site (j+1+Triple.near v.1)) (1024+size (Triple.near v.1)) :=
    pin.2.2.2.2.2
  rw [gen] at pos
  have eq : (firstFrame k r j).turnBit true = !((Event.path k r).dir (j+1)) := by
    rw [turn]
    cases b : (firstFrame k r j).reverse <;> simp [FrameOf.turnBit,b]
  have z := (firstFrame k r j).stepSite (anchor k r j) true
  rw [eq] at z
  exact reclass (f:=firstFrame k r j) (y:=Sibling (Event.path k r) (j+1))
    (b:= !((Event.path k r).dir (j+1))) z pos (by
      rw [turn]
      cases b : (firstFrame k r j).reverse <;> simp [FrameOf.turnBit,b])

/-- Favorable generation-one synthetic label. Its prescribed direction
enters a child of the target, excluding markers at every probe depth. -/
theorem syntheticClear (pin : pins j k a r v) (gen : Triple.near v.1 = 1)
    (turn : (Event.path k r).dir (j+1) = (firstFrame k r j).turnBit false)
    (inward : Physical.bit j k r v.1 (fun i => a (v.2 i)) = true)
    (tok : e ∈ tokens) : ¬ At k (j+1) r e (a (v.2 2)) := by
  have far := syntheticFar pin gen turn
  have vis : enters k (j+1) r (a (v.2 2)) := by
    have toTarget := (firstFrame k r j).stepSite (anchor k r j) false
    rw [←turn,←Path.follows] at toTarget
    have target : (firstFrame k r j).atSite (Triple.near v.1)
        ((Event.path k r).site (j+1+1)) (size (Triple.near v.1)) := by rw [gen]; exact toTarget
    have h := Physical.inwardShared pin inward target
    rw [gen] at h
    unfold enters
    cases b : (firstFrame k r j).turnBit false
    · rw [b] at h; exact Or.inl h
    rw [b] at h; exact Or.inr h
  exact farVisitNoMarker far vis tok

#print axioms syntheticFar
#print axioms syntheticClear
end

section
section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Up to four simultaneous prescribed helper tickets. Each ticket may
spoil a block of adjacent probes, irrespective of its conditional law. -/
theorem manyOffers (F : Finset (Fin n)) (nn : ∀ a, 0 ≤ W a) (price : OtherRates k t r W F)
    (lo : 2 ≤ F.card) (hi : F.card ≤ 4) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      F.card/64 * mass W (allOffered k t r F) := by
  apply aggregateOffers nn price
  intro v U used pos pin rates
  have apart : Apart k t r v F := by
    intro i hi b z hb hz le hit
    exact blockedLate (x:=v i) (usedAlias _ _ (used i hi)) hb hz le hit
  have pay := omitContinue certified pos apart (fun ok => otherRow pos rates ok)
    0 0 .start le_rfl F (by exact Subset.rfl) hi
  have fee : (certified.fee F.card 0 0:ℚ) ≤ (scale:ℚ) * (F.card/64) := by
    have cap : (64:ℚ) * certified.fee F.card 0 0 ≤ F.card * (scale:ℚ) := by
      exact_mod_cast certified.initial F.card lo hi
    linarith only [cap]
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ) < scale)
  rw [←mul_assoc,←emptyHistory k t r U]
  refine le_trans ?_ (pay.trans (mul_le_mul_of_nonneg_right fee
    (sum_nonneg (fun _ _ => ite_nonneg (pos _) le_rfl))))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i event
    by_cases weight : U a = 0
    · simp [weight]
    have yes : omitPending v F F k t r univ [] 0 0 a := by
      refine ⟨by simp [realizes],?_⟩
      intro b _ hb clear
      obtain ⟨e,he,hit,i,here⟩ := denseCover event ht hn hb
      refine ⟨e,he,hit,Or.inl rfl,i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,here⟩
      intro paid
      have eq : a i = v i := by by_contra ne; exact weight (pin i paid a ne)
      rw [eq] at here
      exact clear i paid ⟨e,he,hit,here⟩
    rw [if_pos yes]
  exact ite_nonneg (pos a) le_rfl

#print axioms manyOffers
end

open Finset Contacts Batch Function Tensor Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem allCounts (F : Finset (Fin n)) (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k t r W F) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      (1/1000+waive F.card) * mass W (allOffered k t r F) := by
  have pos : 0 ≤ mass W (allOffered k t r F) :=
    sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl
  by_cases many : 5 ≤ F.card
  · refine le_trans ?_ (le_mul_of_one_le_left pos (by rw [waive,if_pos many]; norm_num))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.2]
    exact ite_nonneg (nn a) le_rfl
  rw [waive,if_neg many]
  by_cases no : F.card=0
  · have empty := card_eq_zero.mp no
    subst F
    have a := zeroUsed nn rates ht hn
    have b : 0 ≤ ∑ x,W x := sum_nonneg (fun x _ => nn x)
    simp only [allOffered,notMem_empty,false_implies,implies_true,and_true,card_empty,
      Nat.cast_zero,zero_div,add_zero]
    refine a.trans ?_
    have e : mass W (allOffered k t r ∅) = ∑ x,W x := by simp [mass,allOffered]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by norm_num : (0:ℚ) ≤ 1/1000)) pos)
  by_cases one : F.card=1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    have p : ExceptRates k t r W i 30 := by
      simpa only [remainingRates,mem_singleton,ExceptRates,ne_eq] using rates
    have eq : allOffered k t r {i} = (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) := by
      funext a; simp [allOffered]
    simpa only [eq,card_singleton,Nat.cast_one] using
      (denseOffer nn p ht hn)
  refine manyOffers F nn ?_ (by omega) (by omega) ht hn
  intro e he _
  obtain ⟨p,pos,b,loc⟩ := rates e he
  exact ⟨p,pos,(sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)).trans b,loc⟩

theorem allTagged (k : Fin 3) (r : Ticket) (F : Finset (Fin n)) (ht : t ≤ 19) (hn : n ≤ 28)
    (G : (↥F → Ticket) → (Fin n → Terminal) → ℚ) (nn : ∀ a z,0 ≤ G a z) :
    mass (fun a => G (fun l => a l.val) (tag k ∘ a))
      (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      (13:ℚ)^heavy F.card * (1/1000 + grant F.card) *
      mass (fun a => G (fun l => a l.val) (tag k ∘ a)) (allOffered k t r F) := by
  refine (allCounts F (fun _ => nn _ _) (taggedFamily k r F ht hn G nn) (by omega) hn).trans ?_
  exact mul_le_mul_of_nonneg_right (Parity.slot _ (by norm_num))
    (sum_nonneg fun _ _ => ite_nonneg (nn _ _) le_rfl)

#print axioms allTagged
end

section
section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem classAlias {x : Ticket} (paid : ClassAt k t r false x) :
    AliasSite ((Event.path k x).site (t+1)) ((Event.path k r).site (t+1)) := by
  rw [(Event.path k r).follows t]
  unfold ClassAt firstFrame Sibling at paid
  cases u : (Event.path k r).dir t <;>
    simp [u,FrameOf.atSite,Geometry.orient,Geometry.size,AliasSite,Geometry.same,
      _root_.Short2755.Primary.RootGame.Alias29.step] at paid ⊢ <;> omega

private theorem feeCap : ∀ m b : Fin 5, 1 ≤ m.val →
    (b.val ≤ m.val ∨ (m.val=1 ∧ b.val ≤ 2)) →
    128 * omitFee b.val 0 0 ≤ (1+2*m.val)*scale := by decide +kernel

theorem syntheticSkip (F B : Finset (Fin n)) (v : Bucket n) (pos : ∀ a,0 ≤ W a)
    (pin : ∀ i ∈ F, Fixed W i (v i)) (prices : remainingRates k t r W F)
    (sub : B ⊆ F) (paid : ∀ i ∈ B,ClassAt k t r false (v i))
    (unpaid : ∀ i ∈ F, i ∉ B → ClassAt k t r true (v i))
    (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 4) (limit : B.card ≤ m ∨ (m=1 ∧ B.card ≤ 2))
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (1/128 + (m:ℚ)/64) * ∑ a,W a := by
  have rates : OtherRates k t r W F := by
    intro e he _
    obtain ⟨p,nn,cost,loc⟩ := prices e he
    exact ⟨p,nn,(sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn j)).trans cost,loc⟩
  have apart : Apart k t r v F := by
    intro i hi b z hb hz le hit
    by_cases mem : i ∈ B
    · exact blockedLate (classAlias (paid i mem)) hb hz le hit
    obtain ⟨e,u,g,here⟩ := hit
    have h := g.1
    unfold denseStart at h
    rw [nearToken (unpaid i hi mem) u here] at h
    change (512:ℤ) < (↑(b*12):ℤ)+37 at h
    omega
  have pay := omitContinue certified pos apart (fun ok => otherRow pos rates ok)
    0 0 .start le_rfl B sub (by omega)
  have fee : (certified.fee B.card 0 0:ℚ) ≤ (scale:ℚ) * (1/128 + (m:ℚ)/64) := by
    have z : 128 * certified.fee B.card 0 0 ≤ (1+2*m)*scale :=
      feeCap ⟨m,by omega⟩ ⟨B.card,by omega⟩ lo limit
    have cap : (128:ℚ) * certified.fee B.card 0 0 ≤ (1 + 2*(m:ℚ)) * (scale:ℚ) := by
      exact_mod_cast z
    linarith only [cap]
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ) < scale)
  rw [←mul_assoc,←emptyHistory k t r W]
  refine le_trans ?_ (pay.trans (mul_le_mul_of_nonneg_right fee
    (sum_nonneg (fun _ _ => ite_nonneg (pos _) le_rfl))))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i event
    by_cases weight : W a = 0
    · simp [weight]
    have yes : omitPending v F B k t r univ [] 0 0 a := by
      refine ⟨by simp [realizes],?_⟩
      intro b _ hb clear
      obtain ⟨e,he,hit,i,here⟩ := denseCover event ht hn hb
      refine ⟨e,he,hit,Or.inl rfl,i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,here⟩
      intro paid
      have eq : a i = v i := by by_contra ne; exact weight (pin i paid a ne)
      rw [eq] at here
      by_cases belongs : i ∈ B
      · exact clear i belongs ⟨e,he,hit,here⟩
      have h := hit.1
      unfold denseStart at h
      rw [nearToken (unpaid i paid belongs) he here] at h
      change (512:ℤ) < (↑(b*12):ℤ)+37 at h
      omega
    rw [if_pos yes]
  exact ite_nonneg (pos a) le_rfl

#print axioms syntheticSkip
end

section
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem syntheticRight (F : Finset (Fin n)) (v : Bucket n) (pos : ∀ a,0 ≤ W a)
    (pin : ∀ i ∈ F, Fixed W i (v i)) (prices : remainingRates k t r W F)
    (paid : ∀ i ∈ F,ClassAt k t r false (v i)) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 24274/1000000 * ∑ a,W a := by
  have test (e) (he : e ∈ tokens) (b) (l : 12 ≤ b) (h : b < 24) (hit : Hits b e) :
      affordable k t r W e := by
    obtain ⟨p,nn,cost,loc⟩ := prices e he
    refine ⟨p,nn,cost,?_⟩
    intro j
    by_cases mem : j ∈ F
    · intro a
      refine le_trans ?_ (mul_nonneg (nn j) (sum_nonneg fun _ _ => pos _))
      apply sum_nonpos
      intro x _
      split
      · rename_i yes
        have q := silent (paid j mem) he l h hit
        exact (pin j mem _ (by rw [update_self]; intro eq; exact q (eq ▸ yes))).le
      exact le_rfl
    exact loc j mem
  let P : Band k t r W 12 24 := localHalf pos test
  rw [←emptyHistory k t r W]
  exact rightHalf pos P ht hn

#print axioms syntheticRight
end

section
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
    {F : Finset (Fin n)}

theorem groupRemaining (rate : remainingRates k t r W F) (v : ↥F → Ticket) :
    remainingRates k t r (groupWeight W F v) F := by
  intro e he
  obtain ⟨p,pos,cost,loc⟩ := rate e he
  refine ⟨p,pos,cost,?_⟩
  intro j hj a
  have same (x : Ticket) : groupView F (update a j x) = groupView F a := by
    funext i
    exact update_of_ne (show i.val ≠ j from fun h => hj (h ▸ i.property)) _ _
  simp only [groupWeight,same]
  by_cases eq : groupView F a = v
  · simp only [if_pos eq]
    exact loc j hj a
  simp only [if_neg eq,ite_self,sum_const_zero,mul_zero,le_refl]

theorem aggregateAny {c : ℚ} (nn : ∀ a,0 ≤ W a) (rate : remainingRates k t r W F)
    (P : Bucket n → Prop)
    (stable : ∀ a v : Bucket n, (∀ j ∈ F,a j = v j) → P v → P a)
    (point : ∀ (v : Bucket n) (U : Bucket n → ℚ), P v →
      (∀ a, 0 ≤ U a) → (∀ j ∈ F, Fixed U j (v j)) → remainingRates k t r U F →
      mass U (fun a => repair t k n a r) ≤ c * ∑ a,U a) :
    mass W (fun a => repair t k n a r ∧ P a) ≤
      c * mass W (P) := by
  rw [groupSum W F,groupSum W F (P),mul_sum]
  apply sum_le_sum
  intro y _
  let U := groupWeight W F y
  by_cases existsOffer : ∃ v, groupView F v = y ∧ P v
  · obtain ⟨v,vw,good⟩ := existsOffer
    have pin (j) (hj : j ∈ F) : Fixed U j (v j) := by
      intro a ne
      apply if_neg
      intro e
      exact ne (congrFun (e.trans vw.symm) ⟨j,hj⟩)
    have hasOffer (a) (ha : U a ≠ 0) : P a := by
      apply stable a v _ good
      intro j hj
      by_contra bad
      exact ha (pin j hj a bad)
    have pos (a) : 0 ≤ U a := ite_nonneg (nn _) le_rfl
    have rhs : mass U (P) = ∑ a,U a := by
      unfold mass
      apply sum_congr rfl
      intro a _
      by_cases ha : U a = 0
      · simp [ha]
      exact if_pos (hasOffer a ha)
    change mass U (fun a => repair t k n a r ∧ P a) ≤ c * mass U (P)
    rw [rhs]
    refine le_trans ?_ (point v U good pos pin (groupRemaining rate y))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.1]
    exact ite_nonneg (pos a) le_rfl
  have absent (a) (h : P a) : U a = 0 :=
    if_neg (fun e => existsOffer ⟨a,e,h⟩)
  change mass U (fun a => repair t k n a r ∧ P a) ≤ c * mass U (P)
  have clear (A : Bucket n → Prop) (incl : ∀ a,A a → P a) : mass U A = 0 := by
    unfold mass
    apply sum_eq_zero
    intro a _
    split
    · rename_i h
      exact absent a (incl _ h)
    rfl
  rw [clear (fun a => repair t k n a r ∧ P a) (fun _ h => h.2),
    clear (P) (fun _ h => h),mul_zero]

#print axioms aggregateAny
end

open Finset Contacts Batch Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

def synthEvent (k : Fin 3) (t : ℕ) (r : Ticket) (F : Finset (Fin n)) (i : Fin n)
    (a : Bucket n) := ClassAt k t r false (a i) ∧ allUsed k t r F a

theorem syntheticOffers (F : Finset (Fin n)) (i : Fin n) (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k t r W (insert i F)) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ synthEvent k t r F i a) ≤
      (1/128 + waive F.card) * mass W (synthEvent k t r F i) := by
  by_cases many : 5 ≤ F.card
  · have pos : 0 ≤ mass W (synthEvent k t r F i) :=
      sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl
    refine le_trans ?_ (le_mul_of_one_le_left pos (by rw [waive,if_pos many]; norm_num))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.2]
    exact ite_nonneg (nn a) le_rfl
  rw [waive,if_neg many]
  apply aggregateAny nn rates
  · intro a v same good
    refine ⟨?_,?_⟩
    · rw [same i (mem_insert_self _ _)]
      exact good.1
    intro j hj
    have eq := same j (mem_insert_of_mem hj)
    simpa only [Used,Event.tapes,eq] using good.2 j hj
  intro v U paid pos pin prices
  have nonneg : 0 ≤ ∑ a,U a := sum_nonneg (fun _ _ => pos _)
  by_cases zero : F.card = 0
  · have rate : ExceptRates k t r U i 30 := by
      intro e he
      obtain ⟨p,pn,b,loc⟩ := prices e he
      exact ⟨p,pn,b,fun j ne => loc j (by simp [card_eq_zero.mp zero,ne])⟩
    refine (pinFar pos (pin i (mem_insert_self _ _)) rate paid.1 ht hn).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [zero];norm_num) nonneg
  let G := insert i F
  let B := G.filter fun j => ClassAt k t r false (v j)
  have sub : B ⊆ G := filter_subset _ _
  have far (j) (h : j ∈ B) : ClassAt k t r false (v j) := (mem_filter.mp h).2
  have near (j) (h : j ∈ G) (out : j ∉ B) : ClassAt k t r true (v j) := by
    have ne : ¬ ClassAt k t r false (v j) := fun q => out (mem_filter.mpr ⟨h,q⟩)
    rcases mem_insert.mp h with eq|mem
    · subst j; exact (ne paid.1).elim
    exact (classify (x:=v j) (usedAlias _ _ (paid.2 j mem))).resolve_right ne
  have length : G.card ≤ F.card+1 := card_insert_le _ _
  by_cases fit : B.card ≤ F.card ∨ (F.card=1 ∧ B.card ≤ 2)
  · exact syntheticSkip G B v pos pin prices sub far near F.card (by omega) (by omega) fit ht hn
  have bnd : B.card ≤ G.card := card_le_card sub
  have eq : B = G := eq_of_subset_of_card_le sub (by omega)
  refine (syntheticRight G v pos pin prices (fun j h => far j (by rw [eq];exact h)) ht hn).trans ?_
  have lo : (2:ℚ) ≤ F.card := by exact_mod_cast (by omega : 2 ≤ F.card)
  exact mul_le_mul_of_nonneg_right (by linarith only [lo]) nonneg

#print axioms syntheticOffers
end

open Finset Contacts Batch Function Tensor Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem syntheticPins (v : Names n) (F : Finset (Fin n))
    (gen : Triple.near v.1 = 1)
    (turn : (Event.path k r).dir (j+1) = (firstFrame k r j).turnBit false)
    (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k (j+1) r W (insert (v.2 2) F))
    (hj : j ≤ 27) (hn : n ≤ 28) :
    mass W (fun a => pins j k a r v ∧ repair (j+1) k n a r ∧ allUsed k (j+1) r F a) ≤
      (13:ℚ)^heavy F.card * (1/128+grant F.card) *
        mass W (synthEvent k (j+1) r F (v.2 2)) := by
  have m := syntheticOffers F (v.2 2) nn rates (by omega) hn
  refine le_trans ?_ (m.trans (mul_le_mul_of_nonneg_right
    (Parity.slot _ (by norm_num)) (sum_nonneg fun _ _ => ite_nonneg (nn _) le_rfl)))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have e : synthEvent k (j+1) r F (v.2 2) a := ⟨syntheticFar h.1 gen turn,h.2.2⟩
    rw [if_pos (And.intro h.2.1 e)]
  split
  · exact nn _
  exact le_rfl

#print axioms syntheticPins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
