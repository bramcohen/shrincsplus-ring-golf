import Uniform2754CompletePins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch PhysicalRanks
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace Forest.Physical.Post
variable {n j t b : ℕ} {g : List Tile} {k : Fin 3} {y : Ticket}
abbrev Record := Return.Trace
def full (k : Fin 3) (x : Ticket) : Record :=
  ⟨fun i => (Event.path k x).site i.val,fun i => Event.turn x i.val,
   fun i => Event.digits x i.val,Event.last x⟩

def combine (h : g.length ≤ n) (k : Fin 3) (Y : Bucket (n-g.length))
    (Z : Fin g.length → Record) (i : Fin n) : Record :=
  if a : i.val < g.length then Z ⟨i.val,a⟩ else full k (Y ⟨i.val-g.length,by omega⟩)

def pos (z : Record) (t : ℕ) : Site := if h : t < 47 then z.site ⟨t,h⟩ else 0
def dir (z : Record) (t : ℕ) := if h : t < 46 then z.dir ⟨t,h⟩ else false
def rank (z : Record) (t : ℕ) := if h : t < 44 then z.rank ⟨t,h⟩ else 0
def lastWord (z : Record) : End := ⟨pos z 44,dir z 44,dir z 45,z.last⟩

structure Agrees (k : Fin 3) (b : ℕ) (x : Ticket) (z : Record) : Prop where
  p : ∀ i,b ≤ i → i < 47 → pos z i = (Event.path k x).site i
  d : ∀ i,b ≤ i → i < 46 → dir z i = Event.turn x i
  r : ∀ i,b ≤ i → i < 44 → rank z i = Event.digits x i
  l : z.last = Event.last x

theorem onFull (x : Ticket) : Agrees k b x (full k x) := by
  constructor
  · intro i _ hi; rw [pos,dif_pos hi]; rfl
  · intro i _ hi; rw [dir,dif_pos hi]; rfl
  · intro i _ hi; rw [rank,dif_pos hi]; rfl
  · rfl

theorem onPath (x : Ticket) (r : Return.Release) (hb : r.time.val ≤ b) :
    Agrees k b x (Return.observe r k x) := by
  constructor
  · intro i lo hi
    rw [pos,dif_pos hi]
    change (Event.path k x).site (max i r.time.val) = _
    rw [max_eq_left (hb.trans lo)]
  · intro i lo hi
    rw [dir,dif_pos hi]
    have h : r.time ≤ (⟨i,hi⟩ : Fin 46) := hb.trans lo
    simp only [Return.observe,if_pos h]
  · intro i lo hi
    rw [rank,dif_pos hi]
    simp only [Return.observe,if_pos (hb.trans lo)]
  · rfl

theorem onCombined (h : g.length ≤ n) (a : window j g) (X : Bucket g.length)
    (Y : Bucket (n-g.length)) (ready : ∀ i : Fin g.length,arrival j (g.get i) ≤ b)
    (i : Fin n) :
    Agrees k b (splice h X Y i)
      (combine (g:=g) h k Y (fun l => Return.observe (releases a l) k (X l)) i) := by
  unfold combine splice
  split
  · exact onPath _ _ (ready _)
  · exact onFull _

def reached (Z : Fin n → Record) : ℕ → ℕ → Site → Prop
  | 0,t,x => ∃ i,pos (Z i) t=x
  | u+1,t,x => ∀ d,reached Z u (t+1) (step x d) ∨
      ∃ i,step (pos (Z i) t) (!(dir (Z i) t)) = step x d

def accepts (k : Fin 3) (y : Ticket) (b : ℕ) (Z : Fin n → Record) :=
  (∀ t,b ≤ t → t < 44 →
    reached Z (45-t) (t+1) (Sibling (Event.path k y) t) ∨
      ∃ i,step (pos (Z i) t) (!(dir (Z i) t)) = Sibling (Event.path k y) t ∧
        Event.digits y t ≤ rank (Z i) t) ∧
    Guard (lastWord ∘ Z) (Event.terminal k y)

variable {X : Bucket n} {Z : Fin n → Record}
theorem joined (agree : ∀ i,Agrees k b (X i) (Z i))
    {u : ℕ} {x : Site} (lo : b ≤ t) (hi : t+u ≤ 46)
    (yes : Joined (Event.tapes k X) u t x) : reached Z u t x := by
  induction u generalizing t x with
  | zero =>
    obtain ⟨i,hit⟩ := yes
    exact ⟨i,((agree i).p t lo (by omega)).trans hit⟩
  | succ u ih =>
    rw [reached]
    intro d
    rcases yes d with p|⟨i,p⟩
    · exact Or.inl (ih (by omega) (by omega) p)
    right
    refine ⟨i,?_⟩
    rw [(agree i).p t lo (by omega),(agree i).d t lo (by omega)]
    exact p

theorem suffix (agree : ∀ i,Agrees k b (X i) (Z i)) (lo : j < b) (hi : b ≤ 44)
    (ok : HighSource.suffix k n y j X) : accepts k y b Z := by
  constructor
  · intro t h l
    rcases ok.1 t (by omega) l with p|⟨i,e,f⟩
    · exact Or.inl (joined agree (by omega) (by omega) p)
    right
    refine ⟨i,?_⟩
    rw [(agree i).p t h (by omega),(agree i).d t h (by omega),(agree i).r t h l]
    exact ⟨e,f⟩
  have eq : lastWord ∘ Z = Event.terminal k ∘ X := by
    funext i
    simp only [Function.comp_apply,lastWord,(agree i).p 44 hi (by decide),
      (agree i).d 44 hi (by decide),(agree i).d 45 (by omega) (by decide),(agree i).l]
    rfl
  rw [eq]
  exact ok.2

def postFee (h : g.length ≤ n) (a : window j g) (k : Fin 3) (y : Ticket) (b : ℕ) :=
  (n.descFactorial g.length : ℚ) * (pastRate k j g *
    avg (fun Y => if restPrefix k y n j g.length Y then probability (fun X : Bucket g.length =>
      accepts k y b (combine (g:=g) h k Y (fun i =>
        Return.readFrom (releases a i) (landing k y j (g.get i)) (X i)))) else 0))

theorem postBound (h : g.length ≤ n) (a : window j g)
    (lo : j < b) (hi : b ≤ 44) (ready : ∀ i : Fin g.length,arrival j (g.get i) ≤ b) :
    drawPrice k n j g y ≤ postFee h a k y b := by
  refine drawBound h a (fun Y Z => accepts k y b (combine (g:=g) h k Y Z)) ?_
  intro X Y ok
  exact suffix (onCombined h a X Y ready) lo hi ok.2.2.2

#print axioms postBound
end Forest.Physical.Post
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
