import Uniform2754CompleteFirstUse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.FirstUse
open PhysicalRanks Paired Wide.Repair.Hybrid

variable {i j h d : ℕ} {S : Finset Seed}

/-- Set exactly the directions between the miss and the outward child. -/
def reroute (w : Contacts.Path) (i j : ℕ) (a : Tape) : Tape := fun k =>
  if i+1 ≤ 45-k.val ∧ 45-k.val ≤ i+1+j then (frame w i).turnBit true else a k

def reparent (w : Contacts.Path) (i j : ℕ) (x : Seed) : Seed :=
  let a := reroute w i j x.2
  (Coins.backward a (i+1) (Sibling w i),a)

theorem reparentStart (w : Contacts.Path) (i j : ℕ) (x : Seed) :
    (play (reparent w i j x)).site (i+1) = Sibling w i :=
  Coins.right ..

theorem rerouteDir (x : Seed) (hd : d ≤ 45) :
    (play (reparent w i j x)).dir d =
      if i+1 ≤ d ∧ d ≤ i+1+j then (frame w i).turnBit true else (play x).dir d := by
  simp [play,reparent,through,bitAt,reroute,show 45-(45-d)=d by omega]

theorem sameDir (x : Seed) (hi : i+1+j < 45) (lo : i+1+j < d) :
    (play (reparent w i j x)).dir d = (play x).dir d := by
  have ne : ¬ (i+1 ≤ 45-(45-d) ∧ 45-(45-d) ≤ i+1+j) := by omega
  simp only [play,reparent,through,bitAt,reroute,if_neg ne]

def route (w : Contacts.Path) (i j : ℕ) (x : Seed) :=
  (play x).site (i+1) = Sibling w i ∧
    ∀ h ≤ j, (play x).dir (i+1+h) = (frame w i).turnBit true

theorem routed (x : Seed) (hi : i+1+j < 45) : route w i j (reparent w i j x) := by
  refine ⟨reparentStart ..,?_⟩
  intro h le
  rw [rerouteDir x (by omega),if_pos (by omega)]

theorem route.left {x : Seed} (q : route w i j x) (le : h ≤ j+1) :
    (frame w i).atSite h ((play x).site (i+1+h)) (size h-1) := by
  induction h with
  | zero =>
    rw [Nat.add_zero,q.1]
    exact (frame w i).zeroSite
  | succ h ih =>
    have e := (frame w i).stepSite (ih (by omega)) true
    rw [←Nat.add_assoc,(play x).follows,q.2 h (by omega),size_succ]
    rw [show 2*size h-1=2*(size h-1)+((true.toNat):ℤ) by simp;omega]
    exact e

theorem rejoins {x : Seed} (hi : i+1+j < 45)
    (m : markAt (play x) w i j (size j))
    (bit : (play x).dir (i+1+j) = (frame w i).turnBit false)
    (lo : i+1+(j+1) ≤ d) :
    (play (reparent w i j x)).site d = (play x).site d := by
  induction d, lo using Nat.le_induction with
  | base =>
    have q := (routed (w:=w) x hi).left (h:=j+1) le_rfl
    rw [size_succ] at q
    exact FrameOf.siteUnique q (outward m rfl bit)
  | succ d ge ih =>
    rw [(play _).follows,(play x).follows,ih,sameDir x hi (by omega)]

def dormantPool (w : Contacts.Path) (i j : ℕ) : Finset Seed :=
  univ.filter (route w i j)

theorem routeEntry (early : i+1 ≤ 26) (small : j ≤ 8)
    (all : ∀ x∈S,route w i j x) :
    Entry play w S (i+1) 10 (j+1) ((2:ℚ)^46 / 2^(j+1)) := by
  have beginAt (x) (hx : x∈S) := (all x hx).1
  have src := freeSource (d:=i+1) (S:=S) (by omega) (fun x hx y hy =>
    (beginAt x hx).trans (beginAt y hy).symm)
  have fixed : ∃ y, ∀ x∈S,(play x).site (i+1+(j+1)) = y := by
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨w.site 0,by simp⟩
    exact ⟨_,fun y hy => FrameOf.siteUnique ((all y hy).left le_rfl) ((all x hx).left le_rfl)⟩
  apply retired early small _ fixed
  · intro x hx
    unfold dormant
    rw [beginAt x hx]
    exact (frame w i).zeroSite
  obtain ⟨y,dest⟩ := fixed
  have old := Partial.pin src (Subset.refl _) (by omega : i+1 ≤ i+1+(j+1))
    (by omega) beginAt dest
  apply sparseMono play old (Subset.refl _)
  rw [Nat.add_sub_cancel_left,←mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [min_eq_right (by omega : j+1 ≤ 11)] using rate (le_refl (j+1)) (by omega)

theorem ofFilter {T : Finset Seed} (w : Contacts.Path) (early : i+1 ≤ 26) (small : j ≤ 8) :
    Entry play w (T.filter (route w i j)) (i+1) 10 (j+1) ((2:ℚ)^46 / 2^(j+1)) :=
  routeEntry early small (fun _ hx => (mem_filter.mp hx).2)

theorem dormantEntry (w : Contacts.Path) (early : i+1 ≤ 26) (small : j ≤ 8) :
    Entry play w (dormantPool w i j) (i+1) 10 (j+1) ((2:ℚ)^46 / 2^(j+1)) :=
  ofFilter (T:=univ) w early small

def outwardSeed (w : Contacts.Path) (i j : ℕ) (x : Seed) :=
  markAt (play x) w i j (size j) ∧
    (play x).dir (i+1+j) = (frame w i).turnBit false

/-- The erased directions suffice to invert the substitution. -/
def erased (i j : ℕ) (x : Seed) : Fin j → Bool := fun h => (play x).dir (i+1+h.val)

theorem recover {x y : Seed} (a : outwardSeed w i j x) (b : outwardSeed w i j y)
    (p : reparent w i j x = reparent w i j y) (bits : erased i j x = erased i j y) :
    x=y := by
  have tapes : x.2=y.2 := by
    funext k
    by_cases h : i+1 ≤ 45-k.val ∧ 45-k.val ≤ i+1+j
    · rw [←bitRound k x.2,←bitRound k y.2]
      by_cases e : 45-k.val=i+1+j
      · rw [e]
        exact a.2.trans b.2.symm
      have q := congrFun bits ⟨45-k.val-(i+1),by omega⟩
      simp only [erased,Nat.add_sub_of_le h.1] at q
      exact q
    have q := congrFun (congrArg Prod.snd p) k
    simpa only [reparent,reroute,if_neg h] using q
  have same : motion x.2 x.1 (i+1+j)=motion y.2 y.1 (i+1+j) :=
    FrameOf.siteUnique a.1.2.2 b.1.2.2
  rw [tapes] at same
  exact Prod.ext ((travel _ _).1 same) tapes

theorem preimageBound (all : ∀ x∈S,outwardSeed w i j x)
    {D : Finset Seed} (lands : ∀ x∈S,reparent w i j x ∈ D) :
    S.card ≤ D.card * 2^j := by
  have e := card_le_card_of_injOn (fun x => (reparent w i j x,erased i j x))
    (s:=S) (t:=D ×ˢ (univ : Finset (Fin j → Bool)))
    (fun x hx => mem_product.mpr ⟨lands x hx,mem_univ _⟩)
    (fun x hx y hy h => recover (all x hx) (all y hy) (congrArg Prod.fst h) (congrArg Prod.snd h))
  simpa [card_product,Fintype.card_fun] using e

#print axioms rejoins
#print axioms dormantEntry
#print axioms preimageBound

end Coins.Account.FirstUse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
