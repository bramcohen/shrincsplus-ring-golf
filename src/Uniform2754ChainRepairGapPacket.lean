import Uniform2754ChainRepairGapOffset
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

#print axioms Packet.actual
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

