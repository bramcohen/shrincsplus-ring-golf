import Uniform2754ChainRepairSixBand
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

namespace Fees
attribute [local irreducible] lines
abbrev Choice := Fin 7 × Bool
def active (s : ℕ) (d : Fin 4) : Finset Choice :=
  univ.filter fun p => p.1.val+1 < Wide.Repair.cut s d
def issue (d : Fin 4) (p : Choice) := token d p.1 p.2
def gap (s : ℕ) (d : Fin 4) (p : Choice) := (issue d p).credit (Wide.Repair.cut s d)

theorem activeMember {d : Fin 4} {t : Wide.Ticket}
    (e : Wide.Repair.legal s d t) (w : t.j≠0) :
    ∃ p∈active s d, t=issue d p := by
  rcases divideTicket e with h | ⟨r,l,b,g⟩
  · exact (w h.2).elim
  exact ⟨(r,b),mem_filter.mpr ⟨mem_univ _,l⟩,g⟩

def present (s : ℕ) (d : Fin 4) (g : ℕ) (x : List Wide.Ticket) :=
  x=(if g=0 then [] else [fringe d]) ∨ 0<g ∧
    ∃ p∈active s d,(g≤gap s d p ∧ x=[issue d p]) ∨ (gap s d p<g ∧
       ∃ t∈active s d,x=[issue d p,issue d t])

theorem representLine {d : Fin 4} {g : ℕ} {x : List Wide.Ticket}
    (h : x∈lines s d g) : present s d g x := by
  have w : permitted s d g x := by
    rw [lines,mem_filter] at h
    exact h.2
  rcases w with u | ⟨l,t,rfl,e,z⟩
  · cases x with
    | nil =>
      have a : g=0 := by simpa [fitsRow] using u
      left
      simp [a]
    | cons t ys =>
      rw [fitsRow] at u
      obtain ⟨p,m,rfl⟩ := activeMember u.2.1 u.2.2.1
      refine Or.inr ⟨u.1,p,m,?_⟩
      have v := u.2.2.2
      cases ys with
      | nil =>
        left
        exact ⟨Nat.sub_eq_zero_iff_le.mp (by simpa [fitsRow,gap] using v),rfl⟩
      | cons j zs =>
        rw [fitsRow] at v
        obtain ⟨a,l,rfl⟩ := activeMember v.2.1 v.2.2.1
        have f := v.2.2.2
        cases zs with
        | nil => exact Or.inr ⟨Nat.sub_pos_iff_lt.mp v.1,a,l,rfl⟩
        | cons => exact (show False from f).elim
  left
  rw [if_neg (by omega : g≠0)]
  rcases divideTicket e with a | ⟨r,_,b,rfl⟩
  · rw [a.1]
  cases b <;> simp [token] at z
#print axioms representLine
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

