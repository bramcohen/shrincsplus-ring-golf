import Alias29ColumnFamilySites
import Alias29ColumnFamilyWire
import Alias29ColumnFamilyTopWire
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 10000
def region (l : ℕ) (q : Query) := q.1 = 0 ∧
  ((if l = 0 then qLow q = 5*256 ∨ qLow q = 6*256 else qLow q = 2*256+(l-1)*4096) ∨
    qLow q % 4096 = 4+l*256)
def internal (l pos : ℕ) (s : Site) : Location :=
  if l = 0 then
    if s.k = 1 then ⟨5,0,pos+s.i*2^48,s.n,0,0,s.a,s.b⟩
    else ⟨6,0,pos,s.i,s.k-2,0,s.a,s.b⟩
  else ⟨2,l-1,pos,s.i,s.k-1,s.n,s.a,s.b⟩
def fan (l : ℕ) := if l = 1 then 1024 else 512
def terminal (l pos : ℕ) (a b : FieldTree.Node) : Offer :=
  ⟨l,pos / fan l,pos % fan l,a,b⟩
variable {l pos pos' : ℕ} (hl : l ≤ 3) (hp : pos < 2^40) (hr : pos' < 2^40)
    {s t : Site} (hs : s.ok (decide (l = 0))) (ht : t.ok (decide (l = 0)))
include hl hp hs in
theorem inside : (internal l pos s).ok := by
  unfold Site.ok at hs
  unfold internal
  split
  next e =>
    subst l
    simp only [decide_true,ite_true] at hs
    split <;> simp only [Location.ok] <;> omega
  next e =>
    simp only [e,decide_false,Bool.false_eq_true,if_false] at hs
    simp only [Location.ok];omega

include hp hr hs ht in
theorem separate (e : internal l pos s = internal l pos' t) : pos = pos' ∧ s = t := by
  cases s; cases t
  unfold Site.ok at hs ht
  simp only at hs ht
  unfold internal at e
  by_cases z : l = 0
  · subst l
    simp only [decide_true,ite_true,forall_const] at hs ht
    simp only [ite_true] at e
    split at e <;> split at e <;> simp only [Location.mk.injEq] at e <;>
      simp only [Site.mk.injEq] <;> split_ands <;> first | omega | tauto
  simp only [if_neg z,Location.mk.injEq] at e
  simp only [Site.mk.injEq]
  split_ands <;> first | omega | tauto

include hl hp in
theorem root_valid (a b : FieldTree.Node) : (terminal l pos a b).ok := by
  unfold terminal Offer.ok fan
  split <;> simp only <;> omega
theorem parent_inj {a b x y : FieldTree.Node} (e : terminal l pos a b = terminal l pos' x y) :
    pos = pos' ∧ a = x ∧ b = y := by
  simp only [terminal,Offer.mk.injEq] at e
  refine ⟨?_,e.2.2.2.1,e.2.2.2.2⟩
  have h := Nat.mod_add_div pos (fan l)
  rw [e.2.1,e.2.2.1,Nat.mod_add_div] at h
  exact h.symm
#print axioms separate
end
end Alias29.Shortage.Keys.Family
