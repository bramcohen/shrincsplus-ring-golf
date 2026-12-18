import Uniform2754ChainRepairBranch
import Uniform2754ChainRepairClosing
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


namespace Coins
def suffixCheck (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (k : Option (Finset (Fin n))) (b : Bonus n) (x : Fin n → Seed) :=
  (∀ j,k=some j → j=central (play ∘ shifts b x) (goal B (shift b t)) 32 c.D) ∧
  block q z 32 (refresh v b) (play ∘ shifts b x) (goal B (shift b t)) c.D c.ys.2 ∧
  terminalTrial B c.T (central (play ∘ shifts b x) (goal B (shift b t)) 36 c.D) v t b.1 x b.2

def pass32 (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (S : Fin n → Finset Seed) (k : Option (Finset (Fin n))) :=
  sumGate q z B 32 v t S c.D c.ys.2 k (fun D j => renewCount B D c.T j v t)

theorem price32 (h : B≤44) (q z : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (S : Fin n → Finset Seed) (k : Option (Finset (Fin n))) :
    mass S (suffixCheck q z B v t c k) ≤ pass32 q z B v t c S k := by
  refine branch _ (fun j b x => terminalTrial B c.T j v t b.1 x b.2) c.D c.ys.2 k
    (s:=32) (q:=q) (z:=z) (v:=v) (t:=t) (by decide) h ?_
  exact fun b x u => ⟨u.2.1,u.1,u.2.2⟩

def pass28 (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n) (S : Fin n → Finset Seed) :=
  if B=28 then sumGate q z B 28 v t S c.A c.ys.1 none (fun D j => pass32 q z B v t c D (some j))
  else if c.A=∅ ∧ c.ys.1=[] then pass32 q z B v t c S none else 0

theorem price28 (h : B≤44) (q z : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (S : Fin n → Finset Seed) :
    mass S (fun b => retest q z B v t b c) ≤ pass28 q z B v t c S := by
  unfold pass28
  split
  · rename_i eq
    refine le_trans (branch _ (fun j => suffixCheck q z B v t c (some j)) c.A c.ys.1 none
      (s:=28) (q:=q) (z:=z) (v:=v) (t:=t) (by decide) h ?_) ?_
    · intro b x u
      have m := u.first
      rw [if_pos eq] at m
      exact ⟨m.1,fun _ e => by contradiction,
        fun _ e => (Option.some.inj e).symm.trans m.2,u.second,u.next,u.finish⟩
    unfold sumGate
    exact sum_le_sum fun _ _ => price32 h _ _ _ _ _ _ _
  rename_i eq
  split
  · refine le_trans ?_ (price32 h q z v t c S none)
    apply avgMono; intro b
    apply sum_le_sum; intro x _
    have u : retest q z B v t b c x → suffixCheck q z B v t c none b x :=
      fun j => ⟨fun _ e => by contradiction,j.second,j.next,j.finish⟩
    unfold Masks.ind
    split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto
  rename_i bad
  have empty (b : Bonus n) (x : Fin n → Seed) : ¬retest q z B v t b c x := by
    intro u
    have e := u.first
    rw [if_neg eq] at e
    exact bad e
  simp [mass,Masks.ind,empty,avg]
#print axioms price28
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

