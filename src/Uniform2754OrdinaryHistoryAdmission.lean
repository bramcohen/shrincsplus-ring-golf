import Uniform2754OrdinaryHistorySplitThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
variable {H : Type} (p : Tapes H) (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)

def branchHit (h : H) : List Bool → ℕ → Site → Prop
  | [],_,_ => False
  | b::xs,t,x => Pair (p.pos h t) (step x b) ∨ branchHit h xs (t+1) (step x b)

theorem onBranch {n t : ℕ} {x : Site} :
    (Contacts.Joined p n (t+1) x ∨ Sent p t x) ↔
    (∀ ys : List Bool,ys.length=n → ∃ h,Pair (p.pos h t) x ∨ branchHit p h ys (t+1) x) := by
  induction n generalizing t x with
  | zero =>
    constructor
    · intro e _ _
      rw [Contacts.Joined] at e
      obtain ⟨h,g⟩ := suppliedChild p e
      exact ⟨h,Or.inl g⟩
    intro e
    obtain ⟨h,g|g⟩ := e [] rfl
    · exact joinedPair p 0 g
    exact False.elim g
  | succ n ih =>
    rw [Contacts.Joined]
    constructor
    · rintro (e|⟨h,e⟩) ys he
      · cases ys with
        | nil => simp at he
        | cons b ys =>
          obtain ⟨h,g⟩ := ih.mp (e b) ys (by simpa using he)
          exact ⟨h,Or.inr g⟩
      exact ⟨h,Or.inl (e ▸ pairStep _ _)⟩
    intro e
    by_cases s : ∃ h,Pair (p.pos h t) x
    · obtain ⟨h,g⟩ := s
      exact joinedPair p (n+1) g
    left
    intro b
    apply ih.mpr
    intro ys he
    obtain ⟨h,g|g⟩ := e (b::ys) (by simp [he])
    · exact False.elim (s ⟨h,g⟩)
    exact ⟨h,g⟩

theorem branchAll {n t : ℕ} {x : Site} :
    Contacts.Joined p (n+1) t x ↔ ∀ ys : List Bool,ys.length=n+1 → ∃ h,branchHit p h ys t x := by
  rw [Contacts.Joined]
  constructor
  · intro e ys he
    cases ys with
    | nil => simp at he
    | cons b ys => exact (onBranch p).mp (e b) ys (by simpa using he)
  intro e b
  exact (onBranch p).mpr (fun ys he => e (b::ys) (by simp [he]))

theorem prefixPass {i : ℕ} (hi : i<44)
    (h : Direct p w u v i ∨ Immediate p w i) : Valid p w u v i := by
  rcases h with (a|a)|a
  · exact Or.inl (visitedJoined p _ _ _ a)
  · exact Or.inr a
  left
  rw [show 45-i=44-i+1 by omega,Contacts.Joined]
  intro b
  obtain ⟨h,e⟩ := a b
  exact joinedPair p _ e
end

inductive Probe where
  | early (i : ℕ) (b : Bool)
  | later (i : ℕ) (ys : List Bool)
  | last (i : Fin 4)
  | cover (z : ℤ)

def solo (k : Fin 3) (a : Ticket) := Event.tapes k (fun _ : Unit => a)
def directBit (k : Fin 3) (r a : Ticket) (i : ℕ) :=
  Direct (solo k a) (Event.path k r) (fun _ => Event.digits a) (Event.digits r) i

def probe (k : Fin 3) (j : ℕ) (r a : Ticket) : Probe → Prop
  | .early i b => i ≤ j ∧ (directBit k r a i ∨
    Pair ((Event.path k a).site (i+1)) (step (Sibling (Event.path k r) i) b))
  | .later i ys => j ≤ i ∧ i < 44 ∧ ys.length=45-i ∧
    (directBit k r a i ∨ branchHit (solo k a) () ys (i+1) (Sibling (Event.path k r) i))
  | .last i => Masks.supplies (Event.terminal k a) (Event.terminal k r) i
  | .cover z => (firstFrame k r j).blocked (solo k a) (j+1) (min 11 (45-j)) z

def collect {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n) (x : Probe) :=
  ∃ h,probe k j r (a h) x

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)
theorem directSome (i : ℕ) : (∃ h,directBit k r (a h) i) ↔
    Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) i := by
  constructor
  · rintro ⟨h,⟨_,e⟩|⟨_,e,g⟩⟩
    · exact Or.inl ⟨h,e⟩
    exact Or.inr ⟨h,e,g⟩
  rintro (⟨h,e⟩|⟨h,e,g⟩)
  · exact ⟨h,Or.inl ⟨(),e⟩⟩
  exact ⟨h,Or.inr ⟨(),e,g⟩⟩

theorem branchSolo (h : Fin n) (ys : List Bool) (t : ℕ) (x : Site) :
    branchHit (solo k (a h)) () ys t x ↔ branchHit (Event.tapes k a) h ys t x := by
  induction ys generalizing t x with
  | nil => simp [branchHit]
  | cons b ys ih => rw [branchHit,branchHit,ih];rfl

theorem earlySome {i : ℕ} (hi : i ≤ j) :
    (∀ b,collect k j r a (.early i b)) ↔
    Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) i ∨
    Immediate (Event.tapes k a) (Event.path k r) i := by
  rw [←directSome]
  constructor
  · intro e
    by_cases d : ∃ h,directBit k r (a h) i
    · exact Or.inl d
    right
    intro b
    obtain ⟨h,_,g⟩ := e b
    exact ⟨h,g.resolve_left (fun f => d ⟨h,f⟩)⟩
  rintro (⟨h,e⟩|e) b
  · exact ⟨h,hi,Or.inl e⟩
  obtain ⟨h,g⟩ := e b
  exact ⟨h,hi,Or.inr g⟩

theorem laterSome {i : ℕ} (lo : j ≤ i) (hi : i<44) :
    (∀ ys : List Bool,ys.length=45-i → collect k j r a (.later i ys)) ↔ Event.valid k a r i := by
  constructor
  · intro e
    by_cases d : ∃ h,directBit k r (a h) i
    · exact prefixPass _ _ _ _ hi (Or.inl ((directSome k r a i).mp d))
    left
    rw [show 45-i=44-i+1 by omega,branchAll]
    intro ys he
    obtain ⟨h,_,_,_,g⟩ := e ys (by omega)
    exact ⟨h,(branchSolo k a h ys _ _).mp (g.resolve_left (fun f => d ⟨h,f⟩))⟩
  rintro (e|⟨h,f,g⟩) ys he
  · rw [show 45-i=44-i+1 by omega,branchAll] at e
    obtain ⟨h,g⟩ := e ys (by omega)
    exact ⟨h,lo,hi,he,Or.inr ((branchSolo k a h ys _ _).mpr g)⟩
  exact ⟨h,lo,hi,he,Or.inl (Or.inr ⟨(),f,g⟩)⟩

theorem allBlocked : (∀ z,0 ≤ z → z < size (min 11 (45-j)) →
    collect k j r a (.cover z)) ↔ completeAt k a r j (min 11 (45-j)) := by
  constructor
  · intro b z l t
    obtain ⟨h,i,e,x,_,g,u⟩ := b z l t
    exact ⟨i,e,x,h,g,u⟩
  intro b z l t
  obtain ⟨i,e,x,h,g,u⟩ := b z l t
  exact ⟨h,i,e,x,(),g,u⟩
end

def acceptsProbes (j : ℕ) (m : Probe → Prop) :=
  j<44 ∧ ¬(∀ b,m (.early j b)) ∧
  (∀ i < j,∀ b,m (.early i b)) ∧
  (∀ i,j ≤ i → i<44 → ∀ ys : List Bool,ys.length=45-i → m (.later i ys)) ∧
  (∀ i,m (.last i)) ∧
  ∀ z,0 ≤ z → z < size (min 11 (45-j)) → m (.cover z)

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)

theorem acceptance : acceptsProbes j (collect k j r a) ↔ fullAt j k n a r := by
  constructor
  · rintro ⟨lt,miss,past,later,last,cover⟩
    have lose := mt (earlySome k j r a le_rfl).mpr miss
    have old (i) (hi : i < j) := (earlySome k j r a hi.le).mp (past i hi)
    refine ⟨⟨⟨?_,(Masks.splitGuard _ _).mpr last⟩,lt,fun e => lose (Or.inl e),
      fun e => lose (Or.inr e),old⟩,(allBlocked k j r a).mp cover⟩
    intro i hi
    rcases lt_or_ge i j with l|l
    · exact prefixPass _ _ _ _ hi (old i l)
    exact (laterSome k j r a l hi).mp (later i l hi)
  rintro ⟨⟨⟨valid,guard⟩,lt,d,p,old⟩,complete⟩
  refine ⟨lt,?_,fun i hi => (earlySome k j r a hi.le).mpr (old i hi),
    fun i l hi => (laterSome k j r a l hi).mpr (valid i hi),
    (Masks.splitGuard _ _).mp guard,(allBlocked k j r a).mpr complete⟩
  intro h
  exact ((earlySome k j r a le_rfl).mp h).elim d p

def assigned (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n) (h : Fin n) (x : Ticket) :=
  let f := firstFrame k r j
  let p := solo k x
  (h=v.2 0 → f.marker p (j+1) (far v.1) 0 ()) ∧
  (h=v.2 1 → f.marker p (j+1) 1 1 ()) ∧
  (h=v.2 2 → f.marker p (j+1) (near v.1) (size (near v.1)) ())

theorem admission (v : Names n) :
    pins j k a r v ↔ acceptsProbes j (collect k j r a) ∧ ∀ h,assigned k j r v h (a h) := by
  rw [acceptance]
  constructor
  · rintro ⟨e,l,m,u⟩
    refine ⟨e,?_⟩
    intro h
    exact ⟨by rintro rfl;exact l,by rintro rfl;exact m,by rintro rfl;exact u⟩
  rintro ⟨e,t⟩
  exact ⟨e,(t _).1 rfl,(t _).2.1 rfl,(t _).2.2 rfl⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
