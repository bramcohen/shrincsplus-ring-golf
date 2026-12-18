import Uniform2754CallsBind
import Uniform2754CallsUniform

/-! Read both quarters and then their half from one physical table.
The ordering on the 25 child pairs is a parameter. Only its injectivity
is needed for the joint law. -/
namespace Uniform2754.Calls.Wire
open Alias29.Shortage (Ans merkleNodeOf)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 320000
set_option exponentiation.threshold 600

def region (p : Position) (j : Fin 2) (i : Fin 256) (k : Packet) : Prop :=
  ∃ r : Ring, r.p = p ∧ r.row = j ∧ r.site = i ∧ r.packet = k.val

theorem regions {p q j l i t} (h : p ≠ q ∨ j ≠ l ∨ i ≠ t) (k : Packet)
    (a : region p j i k) (b : region q l t k) : False := by
  obtain ⟨x,rfl,rfl,rfl,hx⟩ := a
  obtain ⟨y,rfl,rfl,rfl,hy⟩ := b
  have := Ring.unique (hx.trans hy.symm)
  subst y
  simp at h

variable {m : ℕ}

def Site.reader (s : Site m) : Reader Packet Ans (Column m 7) (region s.p s.j s.i) where
  get := s.read
  law := s.uniform
  localRead := by
    intro h g eq
    have e : h ∘ s.addr = g ∘ s.addr := by
      funext u
      obtain ⟨a,b,c⟩ := s.loc u
      exact eq _ ⟨s.request u,a,b,c,rfl⟩
    unfold Site.read
    rw [e]

abbrev Quarters := Column 5 7 × Column 5 7

def children (i : Fin 128) (side : Fin 2) : Fin 256 :=
  ⟨2*i.val+side.val,by omega⟩

def quartersRegion (p : Position) (i : Fin 128) (k : Packet) : Prop :=
  region p 1 (children i 0) k ∨ region p 1 (children i 1) k

def siblings (p : Position) (i : Fin 128) (x y : Label × Label) :
    Reader Packet Ans Quarters (quartersRegion p i) :=
  (quarters p (children i 0) x.1 x.2).reader.bind
    (fun _ => (quarters p (children i 1) y.1 y.2).reader)
    (regions (.inr (.inr (by
      change children i 0 ≠ children i 1
      intro e
      have := congrArg Fin.val e
      simp [children] at this))))

variable (order : Fin m ↪ (Fin 5 × Fin 5))

def ordered (a : Quarters) (u : Fin m) : Label × Label :=
  (route (by decide : 5 ≤ 2^129) (a.1 0) (order u).1,
   route (by decide : 5 ≤ 2^129) (a.2 0) (order u).2)

theorem ordered_once (a : Quarters) : Function.Injective (ordered order a) := by
  intro u v e
  exact order.injective (Prod.ext (route_inj _ _ (congrArg Prod.fst e))
    (route_inj _ _ (congrArg Prod.snd e)))

theorem ordered_eq (a : Quarters)
    (l : Function.Injective (merkleNodeOf ∘ a.1 0))
    (r : Function.Injective (merkleNodeOf ∘ a.2 0)) (u : Fin m) :
    ordered order a u =
      (labelOf (a.1 0 (order u).1), labelOf (a.2 0 (order u).2)) := by
  rw [ordered,direct _ _ l,direct _ _ r]
  rfl

def halfRegion (p : Position) (i : Fin 128) (k : Packet) : Prop :=
  quartersRegion p i k ∨ region p 0 ⟨i.val,by omega⟩ k

def family (order : Fin m ↪ (Fin 5 × Fin 5)) (hm : m ≤ 25)
    (p : Position) (i : Fin 128) (x y : Label × Label) :
    Reader Packet Ans (Quarters × Column m 7) (halfRegion p i) :=
  (siblings p i x y).bind
    (fun a => (halves p i (ordered order a) (ordered_once order a) hm).reader)
    (by
      intro k h hk
      rcases h with h|h
      · exact regions (.inr (.inl (by decide))) k h hk
      · exact regions (.inr (.inl (by decide))) k h hk)

#print axioms ordered_eq
#print axioms family
end
end Uniform2754.Calls.Wire
