import Uniform2754OutsideTriplePhysicalDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def Inside (f : FrameOf) (d : ℕ) (z : Site) :=
  ∃ x : ℕ,2^d ≤ x ∧ x < 2^(d+1) ∧ f.atSite d z x

variable {j n d : ℕ} {k i : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}
    {f : FrameOf} {z u : Site}

theorem Inside.child (h : Inside f d z) (b : Bool) : Inside f (d+1) (step z b) := by
  obtain ⟨x,lo,hi,h⟩ := h
  have g := f.stepSite h (f.turnBit b)
  rw [unturn] at g
  refine ⟨2*x+(f.turnBit b).toNat,?_,?_,by push_cast;exact g⟩
  · rw [pow_succ];omega
  rw [pow_succ _ (d+1)]
  have : (f.turnBit b).toNat ≤ 1 := by cases f.turnBit b <;> decide
  omega

theorem siblingInside (hd : 1 ≤ d) :
    Inside (firstFrame k r j) d (Sibling (Event.path k r) (j+d)) := by
  obtain _|e := d
  · omega
  rw [show j+(e+1)=j+1+e by omega,Sibling]
  apply Inside.child
  exact cone (anchor k r j) e

theorem Inside.other (h : Inside f d z) (b : Bool)
    (p : Pair u (step z b)) (ne : u ≠ z) :
    ∃ y : ℕ, alternate d y ∧ f.atSite d u y := by
  obtain ⟨x,lo,hi,h⟩ := h
  obtain ⟨c,e⟩ : ∃ c, step u c = step z b := by
    rcases p with p|p
    · exact ⟨false,p.symm⟩
    exact ⟨true,p.symm⟩
  have q := f.otherSite h (f.turnBit b) c ne (by rw [unturn];exact e)
  refine ⟨1024+(x+(f.turnBit b).toNat),?_,by push_cast;exact q⟩
  have : (f.turnBit b).toNat ≤ 1 := by cases f.turnBit b <;> decide
  unfold Physical.alternate
  omega

def Inward (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket) (v : Names n) (i : Fin 3) :=
  i=2 ∧ bit j k r v.1 (fun i => a (v.2 i)) = true

theorem earlyPair (h : pins j k a r v)
    (inside : Inside (firstFrame k r j) d z)
    (lo : 2 ≤ d) (hi : d ≤ 9) (exceptFar : d = 9 → i ≠ 0) (b : Bool) :
    Pair ((Event.path k (a (v.2 i))).site (j+1+d)) (step z b) ↔
      Inward j k a r v i ∧ (Event.path k (a (v.2 i))).site (j+1+d) = z := by
  constructor
  · intro p
    have eq : (Event.path k (a (v.2 i))).site (j+1+d) = z := by
      by_contra ne
      obtain ⟨y,hw,q⟩ := inside.other b p ne
      obtain ⟨e,t⟩|⟨_,_,no⟩ := windowDelay (i:=i) h lo hi (Or.inr hw) q
      · exact exceptFar t e
      exact no hw
    obtain ⟨x,l,u,m⟩ := inside
    rw [←eq] at m
    obtain ⟨e,t⟩|⟨e,t,_⟩ := windowDelay (i:=i) h lo hi (Or.inl ⟨l,u⟩) m
    · exact (exceptFar t e).elim
    exact ⟨⟨e,t⟩,eq⟩
  rintro ⟨_,eq⟩
  rw [eq]
  exact pairStep z b

def descend : List Bool → Site → Site
  | [],z => z
  | b::bs,z => descend bs (step z b)

def visitsBranch (p : Path) : List Bool → ℕ → Site → Prop
  | [],_,_ => False
  | b::bs,t,z => p.site t=z ∨ visitsBranch p bs (t+1) (step z b)

/-- Split only at nodes inside the continuing cone. A possible exact visit
by the inward near label is kept, as is the entire unscreened tail. -/
theorem earlyBranch (h : pins j k a r v) (pre post : List Bool)
    (inside : Inside (firstFrame k r j) d z) (lo : 2 ≤ d)
    (hi : d+pre.length ≤ 9) :
    branchHit (solo k (a (v.2 i))) () (pre++post) (j+1+d) z ↔
    (Inward j k a r v i ∧ visitsBranch (Event.path k (a (v.2 i))) pre (j+1+d) z) ∨
      branchHit (solo k (a (v.2 i))) () post (j+1+d+pre.length) (descend pre z) := by
  induction pre generalizing d z with
  | nil => simp [visitsBranch,descend]
  | cons b bs ih =>
    rw [List.length_cons] at hi
    rw [List.cons_append,branchHit,visitsBranch,descend,List.length_cons,
      show j+1+d+(bs.length+1)=j+1+(d+1)+bs.length by omega,
      show j+1+d+1=j+1+(d+1) by omega,ih (inside.child b) (by omega) (by omega)]
    change Pair ((Event.path k (a (v.2 i))).site (j+1+d)) (step z b) ∨ _ ↔ _
    rw [earlyPair h inside lo (by omega) (by omega) b,and_or_left,or_assoc]

theorem siblingBranch (h : pins j k a r v) (pre post : List Bool)
    (lo : 2 ≤ d) (hi : d+pre.length ≤ 9) :
    let z := Sibling (Event.path k r) (j+d)
    branchHit (solo k (a (v.2 i))) () (pre++post) (j+1+d) z ↔
    (Inward j k a r v i ∧ visitsBranch (Event.path k (a (v.2 i))) pre (j+1+d) z) ∨
      branchHit (solo k (a (v.2 i))) () post (j+1+d+pre.length) (descend pre z) :=
  earlyBranch h pre post (siblingInside (by omega)) lo hi

#print axioms earlyPair
#print axioms earlyBranch
#print axioms siblingBranch
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
