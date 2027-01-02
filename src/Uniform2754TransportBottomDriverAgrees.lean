import Uniform2754TransportBottomDriverSchedule
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
section
variable {sz : Sizes} {K A : Type} {n : ℕ} (w : Layout K) (a : K → Accepted) (u : Setup K A)

def selectedRegion (q : Query) :=
  ∃ o, middle o ∧ w.addresses (addr q) o

def gate : Gate sz (K × Coord) := fun _ q _ => decide (selectedRegion w q)

def vacant (k : Cell) : Prop :=
  LocalKey k ∧ ∀ r, w.legitimate a r → (w.build a u).cell (original (w.build a u)) r ≠ k

theorem local_packet {b v} {r : Read Half} {k : Cell} (h : k.val = packet b v r) : LocalKey k := by
  unfold LocalKey
  rw [h]
  cases r <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩

theorem same_region {o : Layout.Output K} {r : Read Half} (mid : middle o)
    (e : place r = place (w.read o)) (leg : w.legitimate a r) :
    ∃ p, examined a p ∧ middle p ∧ r = w.read p := by
  rcases leg with ⟨p,hp,rfl⟩|outside
  · refine ⟨p,hp,?_,rfl⟩
    cases p <;> cases o <;> first | trivial | contradiction | simp [place,read] at e
  · obtain ⟨k,hk⟩ := w.belongs o
    have same (t : Read Half) : ownerSlot (place t) = ownerSlot t := by cases t <;> rfl
    exact (outside k ((same r).symm.trans ((congrArg ownerSlot e).trans ((same _).trans hk)))).elim

theorem empty_key (q : Query) (use : selectedRegion w q)
    (off : ∀ p, ¬Matches w a u (original (w.build a u)) q p) :
    ∃ k, one q = some k ∧ vacant w a u k := by
  obtain ⟨o,mid,b,v,r,eq,he⟩ := use
  have bound : addr q < 2^512 := by
    rw [eq]
    cases r <;> first | exact Uniform2754.Calls.Wire.Ring.bound _ | exact Uniform2754.Calls.Wire.Root.bound _
  let k : Cell := ⟨addr q,bound⟩
  refine ⟨k,dif_pos bound,local_packet (k:=k) eq,?_⟩
  intro t legit same
  let x := original (w.build a u)
  have er : packet b v r = packet (u.base x) (w.operand a u x) t :=
    eq.symm.trans (congrArg Fin.val same.symm)
  have pe (c : Field → Half → Label) (s : Read Half) : place (form c s) = place s :=
    by cases s <;> rfl
  have et : place t = place (w.read o) := by
    rw [←he,←pe v r,←pe (w.operand a u x) t,RequestView.unique er]
  obtain ⟨p,hp,hm,rfl⟩ := same_region w a mid et legit
  exact off p ⟨hp,hm,eq.trans er⟩
end

variable {sz : Sizes} {K A : Type} {n : ℕ} (w : Layout K) (a : K → Accepted) (u : Setup K A)
variable (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (d : Tape n) (U : Table)

def Installed : Prop :=
  ∀ i k, (plan w a u draw s pg (gate w) (vacant w a u) n).key d i = some k → U k = d i

theorem agrees (copied : Installed w a u draw s pg d U)
    (H : Hash) (consistent : Consistent H U)
    (i : Fin n) (q : Query) (k es r)
    (he : walk w a u draw s pg (gate w) d i.val = ((.ask q k,es),r))
    (fresh : cached q es = none)
    (off : ∀ o, ¬Matches w a u (original (w.build a u)) q o)
    (use : selectedRegion w q) :
    (taped s (gate w) d).answer es q (PublicRun.visible (original (w.build a u)) r) = H q := by
  obtain ⟨c,hc,vc⟩ := empty_key w a u q use off
  have idx : (plan w a u draw s pg (gate w) (vacant w a u) n).key d i = some c := by
    change atStep w a u (gate w) (vacant w a u) (walk w a u draw s pg (gate w) d i.val) = some c
    rw [he]
    simp [atStep,observation,fresh,gate,use,eligible,hc,vc]
  have len := current (install w a u draw (taped s (gate w) d)) pg (original (w.build a u)) i.val
  unfold walk at he
  rw [he] at len
  have e : es.length = i.val := len.2 trivial
  have key : addr q = c.val := by
    unfold one at hc
    split at hc
    · exact congrArg Fin.val (Option.some.inj hc)
    contradiction
  rw [consistent q c key,copied i c idx]
  simp [taped,e,i.isLt,gate,use]
end
end Uniform2754.Compiler.Tape
