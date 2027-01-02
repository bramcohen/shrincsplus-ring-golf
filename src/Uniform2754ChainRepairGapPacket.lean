import Uniform2754ChainRepairGapAge
import Uniform2754ChainRepairGapMark
import Uniform2754ChainRepairGapStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired
def tier (b c : ℕ) : Status → ℕ
  | .pending => 1
  | .centered => 2
  | .released a _ rad mark =>
    if b-a  ≤  2 ∧ premium rad mark=4 then 8
    else if b-a = 3 ∧ c=0 ∧ premium rad mark=4 then 4
    else if b-a  ≤  2 ∨ b-a=3 ∧ c<2 then 2 else 1

theorem tierRange (b c : ℕ) (s : Status) : 1  ≤  tier b c s ∧ tier b c s  ≤  8 := by
  cases s <;> simp only [tier] <;> (try split_ifs) <;> decide

theorem tierFee {a b c i rad : ℕ} {d : ℤ} {mark : Bool}
    (hi : i<4) (hc : c<4) (lt : a ≤ b) (ok : Available rad i mark)
    (ne : d≠0) (lo : -(rad:ℤ)  ≤  d) (up : d ≤ rad)
    (tag : premium rad mark ≠ 2) :
    GapReceipt.tagFee (4*b+c+1) (4*a+i+1) d  ≤ 
      prepaid rad mark * tier b c (.released a i rad mark) := by
  have bf : baseFee (4*b+c+1) (4*a+i+1) =
      if b-a ≤ 2 ∨ b-a=3 ∧ c<2 then 2 else 1 := by
    simp only [baseFee, Nat.add_sub_cancel, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    split_ifs <;> omega
  have ofe : outerFee (4*b+c+1) (4*a+i+1) =
      if b-a ≤ 2 then 8 else if b-a=3 ∧ c=0 then 4 else baseFee (4*b+c+1) (4*a+i+1) := by
    simp only [outerFee, Nat.add_sub_cancel, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    split_ifs <;> omega
  by_cases hh : premium rad mark=4
  · have h : mark=true ∧ rad=4 := by unfold premium at hh; split at hh <;> simp_all
    obtain ⟨rfl,rfl⟩ := h
    rw [GapReceipt.tagFee,ofe,bf,tier,prepaid,premium]
    by_cases e : d.natAbs≥2
    · rw [if_pos e]
      refine le_trans (min_le_right _ _) ?_
      split_ifs <;> omega
    rw [if_neg e,priorFee,if_pos (show d.natAbs=1 by omega)]
    split_ifs <;> omega
  have p : priorFee d  ≤  prepaid rad mark := by
    have := ok.1
    cases mark <;> simp only [priorFee,prepaid,premium,Bool.false_eq_true,if_false,if_true] at tag hh ⊢ <;> split_ifs <;> omega
  simp only [tier,hh,and_false,if_false,GapReceipt.tagFee,bf]
  split
  · exact le_trans (min_le_left _ _) (by rw [mul_comm];exact Nat.mul_le_mul_right _ p)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ p
end Forest
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired
variable {A : Finset (Core k)} {j b c : ℕ} {M : ℚ} {g : Status}

theorem Slice.ceiling (v : Slice k A w j M g) : atTime (j+1) g  ≤  j+1 := by
  cases g with
  | centered => exact le_rfl
  | pending => exact Nat.zero_le _
  | released a i rad m => exact Nat.succ_le_succ (v.freed _ _ _ _ rfl).2.1

theorem Slice.mass (v : Slice k A w j M g) : (A.card:ℚ)  ≤  M := by
  refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_) v.size
  cases g with
  | released a i rad m =>
    have h := Nat.cast_pos.mp (prepaidPos (v.freed _ _ _ _ rfl).2.2.1)
    exact_mod_cast (show 1 ≤ credit (.released a i rad m) from h)
  | _ => simp [credit]

def Offset (k : Fin 3) (A : Finset (Core k)) (w : Path) (j : ℕ)
    (g : Status) (d : ℤ) :=
  ∀ a i rad m,g=.released a i rad m →
    d≠0 ∧ -(rad:ℤ) ≤ d ∧ d ≤ rad ∧ ∀ y∈A,
      (releaseFrame w j (4*a+i+1)).atSite 0 ((routeOf k y).site (4*a+i+1)) d

theorem Slice.select (v : Slice k A w j M g) (h : A.Nonempty) : ∃ d,Offset k A w j g d := by
  cases g with
  | released a i rad m =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨_,_,_,r,e⟩ := v.freed a i rad m rfl
    obtain ⟨d,ne,l,u,z⟩ := openedOffset (r x hx) j
    refine ⟨d,?_⟩
    rintro a' i' rad' m' eq
    cases eq
    refine ⟨ne,l,u,fun y hy => ?_⟩
    rw [e y hy x hx]
    exact z
  | _ => exact ⟨0,by intro a i rad m e;contradiction⟩

theorem Slice.rate (v : Slice k A w (4*b+c) M g) (hc : c<4) (ht : badge g ≠ 2)
    {d : ℤ} (h : Offset k A w (4*b+c) g d)
    (rel : g ≠ .centered ∧ g ≠ .pending) :
    GapReceipt.tagFee (4*b+c+1) (atTime (4*b+c+1) g) d  ≤  credit g * tier b c g := by
  cases g with
  | released a i rad m =>
    obtain ⟨hi,t,e,_⟩ := v.freed _ _ _ _ rfl
    obtain ⟨ne,l,u,_⟩ := h _ _ _ _ rfl
    exact tierFee hi hc (by omega) e ne l u ht
  | _ => simp at rel
end Forest
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired
variable {j b c : ℕ} {A : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Status} {d : Fin n → ℤ} {z : Fin n}

structure Packet (k : Fin 3) (A : Fin n → Finset (Core k)) (w : Path) (j : ℕ)
    (M : Fin n → ℚ) (g : Fin n → Status) (d : Fin n → ℤ) (z : Fin n) : Prop where
  stage : ∀ a, Slice k (A a) w j (M a) (g a)
  priced : ∀ a, Offset k (A a) w j (g a) (d a)
  unique : ∀ a,g a≠.centered → g a≠.pending → atTime (j+1) (g a)=j+1 → d a=1 → a=z
  tag : ∀ a,badge (g a)≠2

def free (g : Fin n → Status) := univ.filter fun a => g a=.pending
def live (g : Fin n → Status) := univ.filter fun a => g a=.centered

theorem outside (a : Fin n) (h : a∉free g ∪ live g) : g a ≠ .centered ∧ g a≠.pending := by
  simpa [free,live,and_comm] using h

def Packet.actual (p : Packet k A (Event.path k x) j M g d z) (hj : j<44) :
    Incoming k n j x (onCore k ∘ A) := by
  refine ⟨free g,live g,fun a => atTime (j+1) (g a),d,z,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ h u => by
      have c := (mem_filter.mp h).2
      have q := (mem_filter.mp u).2
      simp_all
  · exact fun a => visibleCore (p.stage a).closed (p.stage a).ceiling hj
  · intro a h
    ext y
    rw [Function.comp_apply,onCore,(p.stage a).virgin (mem_filter.mp h).2,drawSite _ _ _ (by omega)]
    simp [←Fin.val_inj,Event.path]
  · intro a h y e
    rw [←drawSite _ _ _ hj]
    exact (p.stage a).live (mem_filter.mp h).2 _ e
  · intro a h t l _
    have f := (p.stage a).closed
    rw [(mem_filter.mp h).2] at f
    exact stableCore f l
  · intro a h
    have o := outside a h
    cases e : g a with
    | released b i rad mark =>
      obtain ⟨_,q,r,_⟩ := (p.stage a).freed _ _ _ _ e
      obtain ⟨_,lo,hi,_⟩ := p.priced a _ _ _ _ e
      have := r.1
      simp only [atTime]
      omega
    | _ => simp [e] at o
  · intro a h y m
    have o := outside a h
    cases e : g a with
    | released b i rad mark =>
      have q := ((p.stage a).freed _ _ _ _ e).2.1
      simp only [atTime]
      rw [←drawSite k y _ (by omega)]
      exact (p.priced a _ _ _ _ e).2.2.2 _ m
    | _ => simp [e] at o
  · exact fun a h => p.unique a (outside a h).1 (outside a h).2
  exact fun a _ _ l _ => stableCore (p.stage a).closed ((p.stage a).ceiling.trans l)

end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
