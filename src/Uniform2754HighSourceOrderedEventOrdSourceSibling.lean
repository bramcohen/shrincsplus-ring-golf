import Uniform2754HighSourceOrderedEventOrdSourceSeries

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def sibling (v : ℕ) := 2*(v/2)+1-v%2

def width (G g : ℕ) := g+1-G

def baseSibling (tc G g : ℕ) :=
  if g < G then sibling (tc/2^(G-(g+1))) else tc*2^(width G g)

def Compatible (tc G g v : ℕ) : Prop :=
  if g < G then v = tc/2^(G-(g+1)) else v/2^(width G g) = tc

theorem sibling_div (v n : ℕ) : sibling v / 2^(n+1) = v / 2^(n+1) := by
  rw [pow_succ',←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  rw [show sibling v / 2 = v / 2 by unfold sibling; omega]

theorem sibling_range {tc G g v : ℕ} (hc : Compatible tc G g v) :
    ∃ j < 2^width G g, sibling v = baseSibling tc G g + j := by
  unfold Compatible at hc
  unfold baseSibling
  split at hc
  next h =>
    exact ⟨0,by positivity,by simp only [if_pos h,hc,Nat.add_zero]⟩
  next h =>
    rw [if_neg h]
    have hw : width G g = g-G+1 := by unfold width; omega
    have he : sibling v / 2^width G g = tc := by rw [hw,sibling_div,←hw,hc]
    refine ⟨sibling v % 2^width G g,Nat.mod_lt _ (by positivity),?_⟩
    rw [←he,mul_comm,Nat.div_add_mod]

#print axioms sibling_range
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
