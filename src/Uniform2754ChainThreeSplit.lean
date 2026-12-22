import Uniform2754ChainThreeStream
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


open Late.Ordered
variable {m : ℕ} {r : Ticket}

def Stream.sent (u : Stream) (d : ℕ) := move (u.pos d) (!(u.dir d))

/-- Joined only follows children in the continuing cone. A send carries
its rank when the rank is read. The final guard can read a different slot. -/
structure Supports (k : Fin 3) (r : Ticket) (j : Fin 44) (u : Stream) (v : Fin m → Stream) : Prop where
  atEnd : ∃ i, (v i).last = u.last
  leaf : ∃ i, (v i).pos 46 = u.pos 46
  send : ∀ d, j.val < d → d < 46 →
    inside (firstFrame k r j.val) (d-j.val) (u.sent d) →
    ∃ i, (v i).sent d = u.sent d ∧ (d < 44 → (v i).rank d = u.rank d)

theorem supportsSelf {u : Stream} {v : Fin m → Stream} (i : Fin m) (e : v i = u) :
    Supports k r j u v := by
  subst u
  exact ⟨⟨i,rfl⟩,⟨i,rfl⟩,fun _ _ _ _ => ⟨i,rfl,fun _ => rfl⟩⟩

theorem linkLift {u : Fin n → Stream} {v : Fin m → Stream}
    (h : ∀ i, Supports k r j (u i) v) (l d : ℕ) (a : Site)
    (lo : j.val < d) (hi : l+d = 46)
    (cone : inside (firstFrame k r j.val) (d-j.val-1) a)
    (ok : link u l d a) : link v l d a := by
  induction l generalizing d a with
  | zero =>
    obtain rfl : d = 46 := by omega
    rw [link] at ok ⊢
    obtain ⟨i,e⟩ := ok
    obtain ⟨p,same⟩ := (h i).leaf
    exact ⟨p,same.trans e⟩
  | succ l ih =>
    rw [link] at ok ⊢
    intro b
    have next := insideMore cone b
    rw [show d-j.val-1+1 = d-j.val by omega] at next
    rcases ok b with deep | ⟨i,e⟩
    · left
      exact ih (d+1) _ (by omega) (by omega) (by rwa [show d+1-j.val-1 = d-j.val by omega]) deep
    right
    obtain ⟨p,same,_⟩ := (h i).send d lo (by omega) (by unfold Stream.sent move;rw [e];exact next)
    exact ⟨p,same.trans e⟩

theorem tailLift {u : Fin n → Stream} {v : Fin m → Stream}
    (h : ∀ i, Supports k r j (u i) v) (ok : tailEvent j k r u) : tailEvent j k r v := by
  obtain ⟨f,⟨i,a⟩,⟨l,b⟩,c⟩ := ok
  obtain ⟨i',e⟩ := (h i).atEnd
  obtain ⟨l',p⟩ := (h l).atEnd
  refine ⟨?_,⟨i',by simpa only [e] using a⟩,⟨l',by simpa only [p] using b⟩,?_⟩
  · intro d lo hi
    have cone := inCone (k:=k) (x:=r) (p:=j) lo
    rcases f d lo hi with deep | ⟨t,g,rank⟩
    · left
      exact linkLift h _ _ _ (by omega) (by omega)
        (by rwa [show d+1-j.val-1 = d-j.val by omega]) deep
    right
    obtain ⟨q,same,word⟩ := (h t).send d lo (by omega) (by unfold Stream.sent move;rw [g];exact cone)
    exact ⟨q,same.trans g,by rw [word hi];exact rank⟩
  rcases c with ⟨t,g⟩|extra
  · obtain ⟨q,same⟩ := (h t).atEnd
    exact Or.inl ⟨q,by simpa only [same] using g⟩
  right
  intro d
  obtain ⟨t,g⟩ := extra d
  obtain ⟨q,same⟩ := (h t).atEnd
  exact ⟨q,by simpa only [same] using g⟩

#print axioms linkLift
#print axioms tailLift

/-- Continue from a prescribed first child using a fresh tape. -/
def released (t : Fin 44) (site : ℕ → Site) (dir : ℕ → Bool) (c : ℕ → Site) (w : Tape k) :
    Stream :=
  let v := attached (c (43-t.val)) w
  ⟨fun d => if d ≤ t.val then site d
    else if d ≤ 44 then c (d-(t.val+1)) else extendSite v d,
   fun d => if d ≤ t.val then dir d else if h : d < 44 then w.1.2 ⟨d,h⟩
    else if d = 44 then v.u else v.v,
   Paths.ordinary w.2.1,v⟩

def carrier (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r : Ticket) (z : Tape k) :=
  released (cut j s hj) (fun d => center j s r z (d-(j.val+1)))
    (fun d => centerBit j s r z (d-(j.val+1)))
    (fun i => center j s r z (Ordinary2754.Triple.near s+1+i)) z

def dormant (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r x : Ticket) (y : Tape k) :=
  released (cut j s hj) (Event.path k x).site
    (fun d => if d < (cut j s hj).val then Event.turn x d else (firstFrame k r j.val).turnBit false)
    (outward (cut j s hj) x r j y) y

def chosen (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) :=
  if inward j s hj r z then carrier j s hj r z else dormant j s hj r x y

theorem liveCopy (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) (d : ℕ)
    (lo : (cut j s hj).val < d) :
    let real := shifted j s hj r x z y
    let v := chosen j s hj r x z y
    v.pos d = real.pos d ∧ v.dir d = real.dir d ∧ v.last = real.last ∧
      (inward j s hj r z ∨ (cut j s hj).val < 4*(d/4) → v.rank d = real.rank d) := by
  have l := not_le.mpr lo
  have a := not_lt.mpr lo.le
  have b := ne_of_gt lo
  by_cases h : inward j s hj r z
  · simp only [chosen,if_pos h,carrier,released,shifted,continuation,resume,if_neg l,if_neg a,
      if_neg b,ite_self,eq_self,implies_true,and_self]
  simp only [chosen,if_neg h,dormant,released,shifted,continuation,resume,if_neg l,if_neg a,
    if_neg b,eq_self,true_and]
  rintro (e|e)
  · contradiction
  rw [if_pos e]

theorem beforeCut (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) (d : ℕ)
    (lo : j.val < d) (hi : d ≤ (cut j s hj).val)
    (h : (firstFrame k r j.val).atSite (Ordinary2754.Triple.near s)
      ((Event.path k x).site (cut j s hj).val) (1024+size (Ordinary2754.Triple.near s)))
    (hit : inside (firstFrame k r j.val) (d-j.val) ((shifted j s hj r x z y).sent d)) :
    d = (cut j s hj).val := by
  let a := Event.path k x
  let q := Ordinary2754.Triple.near s
  have small : q ≤ 1 := by unfold q Ordinary2754.Triple.near;split <;>decide
  have st : (firstFrame k r j.val).atSite q (a.site (j.val+1+q)) (↑(1024+2^q : ℕ)) := by
    push_cast
    exact h
  have step : (shifted j s hj r x z y).pos d = a.site d := by
    simp only [shifted,if_pos hi];rfl
  unfold Stream.sent at hit
  rw [step] at hit
  change d ≤ j.val+1+q at hi
  exact le_antisymm hi (critical _ le_rfl (by omega : q ≤ 8) st lo (by omega) _ hit).1

#print axioms liveCopy
#print axioms beforeCut

theorem carrierSend (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r)
    (hit : inside (firstFrame k r j.val) ((cut j s hj).val-j.val)
      ((shifted j s hj r (a (g 2)) z y).sent (cut j s hj).val)) :
    (carrier j s hj r z).sent (cut j s hj).val =
      (shifted j s hj r (a (g 2)) z y).sent (cut j s hj).val := by
  let q := Ordinary2754.Triple.near s
  let t := cut j s hj
  let u := shifted j s hj r (a (g 2)) z y
  let o := oldSlot j s hj r (a (g 2)) z y
  let f := firstFrame k r j.val
  have small : q ≤ 1 := by unfold q Ordinary2754.Triple.near;split <;>decide
  have le : j.val < t.val := by unfold t cut;dsimp;omega
  have h : f.atSite q ((Event.path k o).site t.val) (1024+size q) := by
    rw [show (Event.path k o).site t.val = _ from oldStart (s:=s) hj r (a (g 2)) z y t.val le_rfl]
    exact p.2.2.2.2.2
  have ok := shiftedOk hj g a r z y p
  have e : Late.Ordered.nextSite (Event.path k o) t.val = u.sent t.val := by
    unfold Late.Ordered.nextSite Stream.sent
    rw [ok.1 _ le (by omega),show (Event.path k o).dir t.val = _ from ok.2.1 _ le (by omega)]
  have h' : inside f (t.val-j.val) (Late.Ordered.nextSite (Event.path k o) t.val) := by
    rw [e];exact hit
  have l : t.val-j.val ≤ 9 := by change j.val+1+q-j.val ≤ 9;omega
  have eq := copySend (p:=j) (w:=o) h (by omega) le l h'
  refine Eq.trans ?_ (eq.trans e)
  have a1 := walking (j:=j.val) (k:=k) (x:=r) (Event.path k o) false
    (!(f.turnBit (Event.turn o t.val))) (le_refl q)
  simp only [Bool.toNat_false,Nat.cast_zero,sub_zero] at a1
  have pos : center j s r z q = (Late.Ordered.carry k r j q o).site t.val :=
    Reentry.Uniform2754.HighSource.samePoint (atNear j s r z q le_rfl) a1
  have tr : centerBit j s r z q = (Late.Ordered.carry k r j q o).dir t.val := by
    rw [carryDir (t:=t.val) r o k j q le_rfl,if_pos (show t.val = j.val+1+q from rfl),
      centerBit,if_neg (lt_irrefl q),dif_pos (show j.val+1+q < 44 from t.isLt)]
    have b := oldTurn (s:=s) hj r (a (g 2)) z y t le_rfl
    rw [if_pos rfl] at b
    rw [show Event.turn o t.val = _ from b,Bool.not_not]
    rfl
  have time : t.val-(j.val+1)=q := by change j.val+1+q-(j.val+1)=q;omega
  change (carrier j s hj r z).sent t.val = Late.Ordered.nextSite (Late.Ordered.carry k r j q o) t.val
  simp only [Stream.sent,carrier,released,if_pos (show t.val ≤ (cut j s hj).val from le_rfl),
    time,pos,tr,Late.Ordered.nextSite]

/-- After an outward send the old path cannot send back into the cone
while the shared rank word is still in use. -/
theorem afterWord (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r) (d : ℕ)
    (after : (cut j s hj).val < d) (hi : d < 46)
    (hit : inside (firstFrame k r j.val) (d-j.val)
      ((shifted j s hj r (a (g 2)) z y).sent d)) :
    inward j s hj r z ∨ (cut j s hj).val < 4*(d/4) := by
  by_cases yes : inward j s hj r z
  · exact Or.inl yes
  right
  by_contra same
  let q := Ordinary2754.Triple.near s
  let t := cut j s hj
  let u := shifted j s hj r (a (g 2)) z y
  let o := oldSlot j s hj r (a (g 2)) z y
  let f := firstFrame k r j.val
  have small : q ≤ 1 := by unfold q Ordinary2754.Triple.near;split <;>decide
  have le : j.val < t.val := by unfold t cut;dsimp;omega
  have h : f.atSite q ((Event.path k o).site t.val) (1024+size q) := by
    rw [show (Event.path k o).site t.val = _ from oldStart (s:=s) hj r (a (g 2)) z y t.val le_rfl]
    exact p.2.2.2.2.2
  have b := oldTurn (s:=s) hj r (a (g 2)) z y t le_rfl
  rw [if_pos rfl] at b
  have no : (Event.path k o).dir t.val = f.turnBit false := by
    change Event.turn o t.val = _
    rw [show Event.turn o t.val = _ from b]
    change (!z.1.2 t) ≠ f.turnBit true at yes
    cases h : z.1.2 t <;> cases e : f.reverse <;> simp [FrameOf.turnBit,h,e] at yes ⊢
  have eq : (mask k r j q o).site d = (Event.path k o).site d :=
    Late.Ordered.exchange _ true h no after
  have low : j.val < d := le.trans after
  have short : d-j.val ≤ 9 := by change ¬j.val+1+q < 4*(d/4) at same;omega
  have pos : (Event.path k o).site d = u.pos d :=
    (shiftedOk hj g a r z y p).1 d low hi.le
  apply farOutside (maskSite j k r o q) low short (!(u.dir d))
  rw [eq,pos]
  exact hit

#print axioms carrierSend
#print axioms afterWord

theorem supportPair (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r)
    {v : Fin m → Stream} (i l : Fin m)
    (head : v i = carrier j s hj r z) (spare : v l = dormant j s hj r (a (g 2)) y) :
    Supports k r j (shifted j s hj r (a (g 2)) z y) v := by
  let t := cut j s hj
  have small : t.val < 46 := by have := t.isLt;omega
  obtain ⟨b,hb⟩ : ∃ b, v b = chosen j s hj r (a (g 2)) z y := by
    unfold chosen
    split
    · exact ⟨i,head⟩
    exact ⟨l,spare⟩
  have e := liveCopy (s:=s) hj r (a (g 2)) z y 46 small
  refine ⟨⟨b,?_⟩,⟨b,?_⟩,?_⟩
  · rw [hb];exact e.2.2.1
  · rw [hb];exact e.1
  intro d lo hi hit
  rcases le_or_gt d t.val with h|h
  · have eq := beforeCut (s:=s) hj r (a (g 2)) z y d lo h p.2.2.2.2.2 hit
    subst d
    refine ⟨i,by rw [head];exact carrierSend hj g a r z y p hit,fun _ => ?_⟩
    rw [head]
    simp only [carrier,released,shifted,if_neg (show ¬(cut j s hj).val < 4*((cut j s hj).val/4) by omega)]
  have copy := liveCopy (s:=s) hj r (a (g 2)) z y d h
  refine ⟨b,?_,?_⟩
  · rw [hb,Stream.sent,copy.1,copy.2.1];rfl
  rw [hb]
  exact fun _ => copy.2.2.2 (afterWord hj g a r z y p d h hi hit)

/-- Append the dormant allowance on both outcomes of the common bit. -/
def double (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z y : Tape k) : Fin (n+1) → Stream :=
  Fin.cons (carrier j s hj r z)
    (Function.update (actualStream k ∘ a) (g 2) (dormant j s hj r (a (g 2)) y))

theorem pairTail (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r)
    (ok : tailEvent j k r (renewed j s hj g a r z y)) :
    tailEvent j k r (double j s hj g a r z y) := by
  refine tailLift (fun i => ?_) ok
  by_cases e : i = g 2
  · subst i
    rw [renewed,Function.update_self]
    apply supportPair hj g a r z y p 0 (g 2).succ
    · rfl
    simp only [double,Fin.cons_succ,Function.update_self]
  apply supportsSelf i.succ
  simp only [double,renewed,Fin.cons_succ,Function.update_of_ne e]

#print axioms supportPair
#print axioms pairTail

def pairFee (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) :=
  let x := (relativeDraw j hj s k).symm (r,z)
  weighted j g a x.1 z *
    avg (fun y => Masks.ind (tailEvent j k x.1 (double j s hj g a x.1 x.2 y)))

theorem pairLe (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z : Tape k) (p : initial j s g k a r) :
    conditionalFee j hj s g a r z ≤ pairFee j s hj g a r z := by
  let x := (relativeDraw j hj s k).symm (r,z)
  have pin := (priorDraw hj g a r z).mpr p
  unfold conditionalFee pairFee
  dsimp only
  refine mul_le_mul_of_nonneg_left (avgMono fun y => ?_) ?_
  · unfold Masks.ind
    split
    next h =>
      have e := pairTail hj g a x.1 x.2 y pin ((substituted hj g a x.1 x.2 y pin).mp h)
      rw [if_pos e]
    split <;> norm_num
  unfold weighted
  exact sum_nonneg fun e _ => by split;exact meterNN ..;exact le_rfl

def pairEstimate (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3) :=
  Load.unitCap k * avg (fun r => avg (fun a =>
    Masks.ind (initial j s (roles i) k a r) *
      avg (pairFee (k:=k) j s hj (roles i) a r)))

theorem twoPaths (i : Fin 25) (hj : j.val ≤ 27) (s : Fin 3) :
    estimate i j k hj s ≤ pairEstimate i j k hj s := by
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  refine avgMono fun r => avgMono fun a => ?_
  by_cases p : initial j s (roles i) k a r
  · simp only [Masks.ind,if_pos p,one_mul]
    exact avgMono fun z => pairLe hj _ a r z p
  simp [Masks.ind,p]

#print axioms pairLe
#print axioms twoPaths

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
