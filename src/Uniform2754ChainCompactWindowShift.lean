import Uniform2754ChainCompactWindowMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option maxRecDepth 22000
variable {k : Fin 3} {t n d c s m : ℕ} {a : Bucket n} {r x : Ticket}
    {i : Fin n} {S : Finset (Fin n)}

def usable (k : Fin 3) (t : ℕ) (r x : Ticket) (c : ℕ) :=
  c < 10 ∧ ∃ b < 2^c, At k t r (c,b) x

def amount (k : Fin 3) (t : ℕ) (r x : Ticket) (d : ℕ) :=
  if ∃ c, d ≤ c ∧ usable k t r x c then (cells k t r x).card else 0

def pool (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n) (S : Finset (Fin n)) (d : ℕ) :=
  ∑ i ∈ S, amount k t r (a i) d

theorem zeroCut (k : Fin 3) (t : ℕ) (r x : Ticket) :
    amount k t r x 0 = (cells k t r x).card := by
  unfold amount
  split
  · rfl
  rename_i neg
  symm
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨c,b,hc,hb,u,_⟩ := (mem_filter.mp hy).2
  exact neg ⟨c,Nat.zero_le _,hc,b,hb,u⟩

theorem delete (iS : i ∈ S) (h : m ≤ pool k t r a S d) (hit : usable k t r (a i) c) :
    m-2^(10-c) ≤ pool k t r a (S.erase i) d := by
  obtain ⟨hc,b,hb,e⟩ := hit
  have hw := width hc hb e
  have p : amount k t r (a i) d ≤ 2^(10-c) := by unfold amount;split <;> omega
  have u : pool k t r a (S.erase i) d + amount k t r (a i) d = pool k t r a S d :=
    sum_erase_add _ _ iS
  omega

theorem splitDepth (h : m ≤ pool k t r a S d) :
    m ≤ pool k t r a S (d+1) ∨
    ∃ i ∈ S, usable k t r (a i) d ∧ m-2^(10-d) ≤ pool k t r a (S.erase i) d := by
  by_cases ex : ∃ i ∈ S, usable k t r (a i) d
  · obtain ⟨i,hi,hit⟩ := ex
    exact Or.inr ⟨i,hi,hit,delete hi h hit⟩
  left
  refine h.trans (sum_le_sum fun i hi => ?_)
  unfold amount
  split
  · rename_i pos
    obtain ⟨c,l,u⟩ := pos
    have ne : d ≠ c := fun eq => ex ⟨i,hi,eq.symm ▸ u⟩
    rw [if_pos (show ∃ j, d+1≤j ∧ usable k t r (a i) j from ⟨c,by omega,u⟩)]
  · exact Nat.zero_le _

theorem shift {ι : Type} {U : Finset ι} {f : ι → ℕ} (h : m ≤ ∑ i ∈ U, f i) (s : ℕ) :
    m-U.card*s ≤ ∑ i ∈ U, (min m (f i)-s) := by
  have p : m ≤ ∑ i ∈ U, min m (f i) := by
    by_cases ex : ∃ i ∈ U, m ≤ f i
    · obtain ⟨i,hi,hf⟩ := ex
      have l := single_le_sum (f:=fun j => min m (f j)) (fun _ _ => Nat.zero_le _) hi
      simpa only [min_eq_left hf] using l
    refine h.trans (sum_le_sum fun i hi => ?_)
    exact le_min (by by_contra! bad; exact ex ⟨i,hi,bad.le⟩) le_rfl
  have u : (∑ i ∈ U, min m (f i)) ≤ ∑ i ∈ U, (min m (f i)-s+s) :=
    sum_le_sum fun i hi => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at u
  omega

def fire (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n) (S : Finset (Fin n))
    (d m s : ℕ) (i : Fin n) (c : ℕ) :=
  if usable k t r (a i) c ∧ m-2^(10-c) ≤ pool k t r a (S.erase i) d then
    min m (2^(10-c))-s else 0

theorem sieve (h : m ≤ pool k t r a S d) (lo : 2 ≤ s) :
    m-S.card*s ≤ ∑ i ∈ S, ∑ c ∈ Ico d 9, fire k t r a S d m s i c := by
  refine (shift (f:=fun i => amount k t r (a i) d) h s).trans ?_
  apply sum_le_sum
  intro i hi
  unfold amount
  split
  · rename_i pos
    obtain ⟨c,l,hit⟩ := pos
    have cap : (cells k t r (a i)).card ≤ 2^(10-c) := by
      obtain ⟨hc,b,hb,e⟩ := hit
      exact width hc hb e
    by_cases small : c<9
    · have mem := mem_Ico.mpr ⟨l,small⟩
      refine le_trans ?_ (single_le_sum (f:=fire k t r a S d m s i)
        (fun _ _ => Nat.zero_le _) mem)
      unfold fire
      rw [if_pos ⟨hit,delete hi h hit⟩]
      omega
    have nine : c=9 := by have := hit.1;omega
    rw [nine] at cap
    change (cells k t r (a i)).card ≤ 2 at cap
    omega
  · simp

#print axioms splitDepth
#print axioms sieve
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
