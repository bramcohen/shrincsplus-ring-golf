import Uniform2754TransportBottomUpper
import Uniform2754TransportFullBase
import Uniform2754CallsScan
import Alias29RootMiss
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place Channel)
open Search ShrincsGolfCandidate.Match
open Alias29.Shortage (Node Ans merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option exponentiation.threshold 550

abbrev Ticket := Half × Half
abbrev Owner (m : Width) := Fin m.owners
abbrev Book (m : Width) := Owner m → List (Ticket × Node)
abbrev Selection (m : Width) := Owner m → Ticket
abbrev Entry (m : Width) := Node × Selection m
abbrev MatchPair (m : Width) := Entry m × Entry m

def coarse (v : Label) : Node := BitVec.ofNat 129 (v.1.val + v.2.val * 2^120)
theorem coarse_eq (a : Answer) :
    coarse (truncate (label a)) = merkleNodeOf (BitVec.ofFin a) := by
  apply BitVec.eq_of_toNat_eq
  rw [Alias29.Shortage.toNat_merkle]
  simp only [coarse,truncate,label,BitVec.toNat_ofNat,BitVec.toNat_ofFin,Alias29.Shortage.HI_A]
  omega

theorem caps (j : Row) : (cap j).val = Uniform2754.Calls.cap j.val := by
  unfold cap Uniform2754.Calls.cap
  split_ifs <;> rfl

/-- Bottom-up input counts from the S1 profile. A pair (b,n) requests at most
n outputs from each child, matching b low bits. -/
def levels (m : Width) : List (ℕ × ℕ) :=
  (Uniform2754.Shortage.profile m.owners).dropLast.dropLast

theorem height (m : Width) : 2^(levels m).length = m.owners := by
  cases m <;> decide +kernel

variable {m : Width}
structure Stream (m : Width) (V : Type) where
  entries : List V
  need : Option (Owner m)

/-- The streaming machine retains repeated values. Count entries by
position and leave the exceptional-case cost to the visit bound. -/
def bounded (n : ℕ) (s : Stream m (Entry m)) : Stream m (Entry m) :=
  let xs := s.entries.take n
  ⟨xs, if xs.length < n ∧ xs.length = s.entries.length then s.need else none⟩

theorem bounded_sub (n : ℕ) (s : Stream m (Entry m)) :
    (bounded n s).entries ⊆ s.entries :=
  List.take_subset _ _

def childInputs (bits : ℕ) (l r : Stream m (Entry m)) : Stream m (MatchPair m) :=
  let n := min (2*l.entries.length) (2*r.entries.length+1)
  let eq := fun a b : Entry m => decide (rsd bits a.1 = rsd bits b.1)
  ⟨disc eq l.entries r.entries n,
    if l.entries.length ≤ r.entries.length then l.need else r.need⟩

theorem selected {bits} {l r : Stream m (Entry m)} {p : MatchPair m}
    (h : p ∈ (childInputs bits l r).entries) :
    p.1 ∈ l.entries ∧ p.2 ∈ r.entries := by
  obtain ⟨_,a,b⟩ := mem_disc _ _ _ _ _ h
  exact ⟨List.mem_of_mem_take a,List.mem_of_mem_take b⟩

def path (n i : ℕ) (p : MatchPair m) : Selection m := fun k =>
  if k.val < (2*i+1)*2^n then p.1.2 k else p.2.2 k

def response (f : Upper) (pos : Place) (ch : Channel) (p : MatchPair m) : Ans :=
  BitVec.ofFin (f pos ch p.1.1.toFin p.2.1.toFin)

def inputs (f : Upper) (pos : Place) (n i : ℕ) (p : MatchPair m) : Entry m :=
  (merkleNodeOf (response f pos (.merge ⟨n%5,by omega⟩ ⟨i%32,by omega⟩) p),path n i p)

/-- An extensional stream of outputs available from the current owner
prefixes. The next demand is for the first missing alternating extension. -/
def branch (f : Upper) (pos : Place) (a : Book m) :
    List (ℕ × ℕ) → ℕ → ℕ → Stream m (Entry m)
  | [], i, n =>
    if h : i < m.owners then
      bounded n ⟨(a ⟨i,h⟩).map (fun p => (p.2,fun _ => p.1)),some ⟨i,h⟩⟩
    else ⟨[],none⟩
  | (b,c)::ls, i, n =>
    let l := branch f pos a ls (2*i) c
    let r := branch f pos a ls (2*i+1) c
    let q := childInputs b l r
    bounded n ⟨q.entries.map (inputs f pos ls.length i),q.need⟩

def rootInputs (f : Upper) (pos : Place) (a : Book m) :
    List (ℕ × ℕ) → Stream m (MatchPair m)
  | [] => ⟨[],none⟩
  | (b,c)::ls => childInputs b (branch f pos a ls 0 c) (branch f pos a ls 1 c)


def FromBook (a : Book m) (n i : ℕ) (sel : Selection m) :=
  ∀ k : Owner m, i*2^n ≤ k.val → k.val < (i+1)*2^n → ∃ v, (sel k,v) ∈ a k

theorem paired {a : Book m} {n i} {p : MatchPair m}
    (l : FromBook a n (2*i) p.1.2) (r : FromBook a n (2*i+1) p.2.2) :
    FromBook a (n+1) i (path n i p) := by
  intro k lo hi
  rw [pow_succ,←Nat.mul_assoc,Nat.mul_right_comm] at lo hi
  unfold path
  split
  · apply l
    · rw [Nat.mul_comm 2];exact lo
    · assumption
  · apply r
    · omega
    · rw [show 2*i+1+1=(i+1)*2 by omega]; exact hi

theorem branch_picks (f : Upper) (pos : Place) (a : Book m) (ls : List (ℕ × ℕ))
    (i n : ℕ) {e : Entry m} (he : e ∈ (branch f pos a ls i n).entries) :
    FromBook a ls.length i e.2 := by
  induction ls generalizing i n e with
  | nil =>
    rw [branch] at he
    split at he
    · rename_i hi
      obtain ⟨⟨p,v⟩,hm,rfl⟩ := List.mem_map.mp (bounded_sub _ _ he)
      intro k lo up
      simp only [List.length_nil,pow_zero,Nat.mul_one] at lo up
      have eq : k = ⟨i,hi⟩ := Fin.ext (by simp;omega)
      subst k
      exact ⟨v,hm⟩
    · contradiction
  | cons pair ls ih =>
    obtain ⟨b,c⟩ := pair
    rw [branch] at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (bounded_sub _ _ he)
    obtain ⟨hl,hr⟩ := selected hp
    exact paired (ih _ _ hl) (ih _ _ hr)

theorem root_picks (f : Upper) (pos : Place) (a : Book m)
    {ls : List (ℕ × ℕ)} {p : MatchPair m}
    (hp : p ∈ (rootInputs f pos a ls).entries) :
    FromBook a ls.length 0 (path (ls.length-1) 0 p) := by
  cases ls with
  | nil => contradiction
  | cons t ls =>
    obtain ⟨b,c⟩ := t
    rw [rootInputs] at hp
    obtain ⟨hl,hr⟩ := selected hp
    exact paired (branch_picks _ _ _ _ _ _ hl) (branch_picks _ _ _ _ _ _ hr)

/-- Every internal merge is strictly below the final unmerged offer. -/
theorem fields_in_range (depth index : ℕ) (h : depth < (levels m).length - 1)
    (hi : index < 2^((levels m).length - (depth+1))) :
    depth % 5 = depth ∧ index % 32 = index := by
  have n : (levels m).length ≤ 6 := by cases m <;> decide +kernel
  have t : 2^((levels m).length - (depth+1)) ≤ (2:ℕ)^5 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (hi.trans_le t)⟩

#print axioms root_picks
#print axioms coarse_eq
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
