import Uniform2754HighSourceOrderedEventOrdSourceSibling

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def lowParent (tc G g : ℕ) :=
  if g < G then tc / 2^(G-g) else tc * 2^(g-G)

def highParent (tc G g : ℕ) :=
  if g < G then tc / 2^(G-g) else (tc+1)*2^(g-G)-1

theorem parent_range {tc G g v : ℕ} (hc : Compatible tc G g v) :
    lowParent tc G g ≤ v/2 ∧ v/2 ≤ highParent tc G g := by
  unfold Compatible at hc
  unfold lowParent highParent
  split at hc
  next h =>
    rw [if_pos h,if_pos h,hc,Nat.div_div_eq_div_mul,←pow_succ,
      show G-(g+1)+1 = G-g by omega]
    exact ⟨le_rfl,le_rfl⟩
  next h =>
    rw [if_neg h,if_neg h]
    rw [width,show g+1-G = g-G+1 by omega,pow_succ',←Nat.div_div_eq_div_mul] at hc
    rw [←hc,add_mul,one_mul]
    have h₁ := Nat.div_mul_le_self (v/2) (2^(g-G))
    have h₂ := Nat.mod_add_div (v/2) (2^(g-G))
    have h₃ := Nat.mod_lt (v/2) (by positivity : 0 < 2^(g-G))
    rw [mul_comm (2^(g-G))] at h₂
    omega

def knownBit (tc G g : ℕ) := tc / 2^(G-(g+1)) % 2

theorem known_bit {tc G g v : ℕ} (h : g < G) (hc : Compatible tc G g v) :
    v%2 = knownBit tc G g := by
  rw [Compatible,if_pos h] at hc
  rw [hc,knownBit]

#print axioms parent_range
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
