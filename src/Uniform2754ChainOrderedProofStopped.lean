import Uniform2754ChainOrderedProofStop
import Uniform2754ChainOrderedProofForward
import Uniform2754ChainOrderedProofLaw
import Uniform2754ChainOrderedProofPhysical
import Uniform2754ChainOrderedProofCondition
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {a : Path} {f : FrameOf} {t g i y : ℕ} {bitX : Bool}

theorem earlier (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g : ℕ)))
    (l : i < g) (u : g ≤ 8)
    (e : f.atSite (i+1) (_root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX) (↑y))
    (lo : 2^(i+1) ≤ y) (hi : y < 2^(i+2)) : False := by
  have m : 2^g ≤ 256 := (Nat.pow_le_pow_right (by decide : 0<2) u).trans (by decide)
  have actual : ∃ z : ℕ, z ≤ 2^(i+2) ∧
      f.atSite (i+1) (a.site (t+(i+1))) (↑z) := by
    rw [←Nat.add_assoc,a.follows]
    have pos : 0 < y := lt_of_lt_of_le (by positivity) lo
    by_cases h : a.dir (t+i)=bitX
    · rw [h]
      exact ⟨y,hi.le,e⟩
    cases q : f.reverse <;> cases v : a.dir (t+i) <;> cases bitX <;>
      simp [v] at h
    all_goals
      simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] at e
      first
      | refine ⟨y+1,by omega,?_⟩
        simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] <;> omega
      | refine ⟨y-1,by omega,?_⟩
        simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] <;> omega
  obtain ⟨z,hz,r⟩ := actual
  let n := g-(i+1)
  have pn : i+1+n=g := by unfold n; omega
  have b := landing (y:=1024+2^g) (n:=n) r (by rw [Nat.add_assoc t,pn]; exact a0) (by omega)
  have v := (index f a (t+(i+1)) n).isLt
  have lim := Nat.mul_le_mul_right (2^n) hz
  rw [←pow_add,show i+2+n=g+1 by omega,pow_succ] at lim
  have s := Nat.pow_le_pow_right (by decide : 0<2) (show n ≤ g by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at b
  omega
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover
variable {a w : Contacts.Path} {f : FrameOf} {t g i y d : ℕ} {bitX : Bool}

theorem tracked (base : f.atSite 0 (w.site t) 1) (n : ℕ) (dir : f.turnBit (w.dir (t+n)) = true)
    (h : n < i) : ∃ x : ℕ, 2^i+2^(i-(n+1)) ≤ x ∧ x < 2^(i+1) ∧ f.atSite i (w.site (t+i)) x := by
  induction i with
  | zero => omega
  | succ l ih =>
    by_cases he : n=l
    · subst l
      obtain ⟨x,xl,xu,xp⟩ := cone base n
      have q := f.stepSite xp (f.turnBit (w.dir (t+n)))
      rw [unturn,←w.follows,Nat.add_assoc t,dir] at q
      refine ⟨2*x+1,?_,?_,?_⟩
      · rw [Nat.sub_self,pow_zero,pow_succ]; omega
      · rw [pow_succ _ (n+1)]; omega
      · push_cast; simpa using q
    obtain ⟨x,xl,xu,xp⟩ := ih (by omega)
    have q := f.stepSite xp (f.turnBit (w.dir (t+l)))
    rw [unturn,←w.follows,Nat.add_assoc t] at q
    let b := (f.turnBit (w.dir (t+l))).toNat
    have bh : b ≤ 1 := by unfold b;cases f.turnBit (w.dir (t+l)) <;> decide
    refine ⟨2*x+b,?_,?_,?_⟩
    · rw [show l+1-(n+1)=l-(n+1)+1 by omega,pow_succ,pow_succ]; omega
    · rw [pow_succ _ (l+1)]; omega
    · push_cast; exact q

theorem retire (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g:ℕ))) (u : g ≤ 8)
    (b : f.atSite 0 (w.site t) 1) (n : ℕ) (ha : n < g) (h : i < 10)
    (dir : f.turnBit (w.dir (t+n))=true) :
    _root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX ≠ Sibling w (t+i) := by
  intro hit
  have helper (x : ℕ) (xl : 2^i ≤ x) (xu : x < 2^(i+1)) (xp : f.atSite i (w.site (t+i)) x) :
      g ≤ i ∧ 2*x < 2^(i+1)+2^(i-g) := by
    let v := f.turnBit (!(w.dir (t+i)))
    have vh : v.toNat ≤ 1 := by cases v <;> decide
    have s := f.stepSite xp (f.turnBit (!(w.dir (t+i))))
    unfold Sibling at hit
    rw [unturn,←hit] at s
    have e : f.atSite (i+1) (_root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX)
        (↑(2*x+v.toNat:ℕ)) := by push_cast;exact s
    have low : 2^(i+1) ≤ 2*x+v.toNat := by rw [pow_succ]; omega
    have high : 2*x+v.toNat < 2^(i+2) := by rw [pow_succ _ (i+1)];omega
    have gi : g ≤ i := by by_contra bad; exact earlier a0 (by omega) u e low high
    exact ⟨gi,lt_of_le_of_lt (by omega) (later a0 gi h e high)⟩
  obtain ⟨x,xl,xu,xp⟩ := cone b i
  have gi := (helper x xl xu xp).1
  obtain ⟨y,yl,yu,yp⟩ := tracked b n dir (by omega : n < i)
  have o := (helper y ((Nat.le_add_right _ _).trans yl) yu yp).2
  have pos := Nat.zero_le (2^(i-(n+1)))
  have := Nat.pow_le_pow_right (by decide : 0<2) (show i-g ≤ i-(n+1) by omega)
  rw [pow_succ] at o
  omega
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {a w : Contacts.Path} {f : FrameOf} {t g i y d : ℕ} {bitX : Bool}

abbrev move := _root_.Short2755.Primary.RootGame.Alias29.step

/-- At height h an owner at generation g cannot affect a point in the
target cone outside its initial interval of width 2^(h-g-1). -/
theorem noChild (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g:ℕ))) (u : g ≤ 8)
    (h : i < 10) (p : f.atSite (i+1) (move (a.site (t+i)) bitX) y)
    (l : 2^(i+1) ≤ y) (r : y < 2^(i+2)) (q : 2^(i+1)+2^(i-g) ≤ y) : False := by
  by_cases e : i < g
  · exact earlier a0 e u p l r
  exact (not_lt_of_ge q) (later a0 (by omega) h p r)

def away (f : FrameOf) (n i : ℕ) (p : Site) :=
  ∃ y : ℕ, 2^(i+1)+2^(i-n) ≤ y ∧ y < 2^(i+2) ∧ f.atSite (i+1) p y

theorem away.notChild {p : Site} {n : ℕ} (c : away f n i p)
    (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g:ℕ))) (u : g ≤ 8)
    (h : i < 10) (ng : n < g) : move (a.site (t+i)) bitX ≠ p := by
  rintro rfl
  obtain ⟨z,l,r,s⟩ := c
  exact noChild a0 u h s ((Nat.le_add_right ..).trans l) r
    ((Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) _).trans l)

theorem away.descend {p : Site} {n : ℕ} (c : away f n i p) (ni : n ≤ i) (b : Bool) :
    away f n (i+1) (move p b) := by
  obtain ⟨z,l,r,s⟩ := c
  have q := f.stepSite s (f.turnBit b)
  rw [unturn] at q
  have v : (f.turnBit b).toNat ≤ 1 := by cases f.turnBit b <;> decide
  refine ⟨2*z+(f.turnBit b).toNat,?_,?_,by push_cast;exact q⟩
  · rw [show i+1-n=i-n+1 by omega,pow_succ _ (i+1),pow_succ _ (i-n)]
    omega
  rw [pow_succ _ (i+2)]
  omega

theorem deferred {n : ℕ} (base : f.atSite 0 (w.site t) 1)
    (dir : f.turnBit (w.dir (t+n))=true) (h : n < i) :
    away f n i (Sibling w (t+i)) := by
  obtain ⟨x,l,r,s⟩ := tracked base n dir h
  have q := f.stepSite s (f.turnBit (!(w.dir (t+i))))
  rw [unturn] at q
  let b := f.turnBit (!(w.dir (t+i)))
  have v : b.toNat ≤ 1 := by cases b <;> decide
  refine ⟨2*x+b.toNat,?_,?_,by push_cast;exact q⟩
  · rw [show i-n=i-(n+1)+1 by omega,pow_succ,pow_succ]
    omega
  rw [pow_succ _ (i+1)]
  omega
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {a w : Contacts.Path} {f : FrameOf} {t g n i : ℕ}

theorem beforeTurn (base : f.atSite 0 (w.site t) 1)
    (dir : f.turnBit (w.dir (t+i))=false) :
    away f i i (Sibling w (t+i)) := by
  obtain ⟨x,l,r,s⟩ := cone base i
  have q := f.stepSite s (f.turnBit (!(w.dir (t+i))))
  rw [unturn] at q
  have b : f.turnBit (!(w.dir (t+i))) = true := by
    cases h : f.reverse <;> cases z : w.dir (t+i) <;> simp [FrameOf.turnBit,h,z] at dir ⊢
  rw [b] at q
  refine ⟨2*x+1,?_,?_,?_⟩
  · rw [Nat.sub_self,pow_zero,pow_succ];omega
  · rw [pow_succ _ (i+1)]; omega
  push_cast;simpa [Sibling] using q

inductive Below : Site → ℕ → Site → Prop where
  | root (x : Site) : Below x 0 x
  | more {x y : Site} {l : ℕ} (h : Below x l y) (b : Bool) : Below x (l+1) (move y b)

theorem retain {p z : Site} {l : ℕ} (h : Below p l z) (v : away f n i p) (hn : n ≤ i) :
    away f n (i+l) z := by
  induction h with
  | root => exact v
  | more _ b ih => exact away.descend ih (hn.trans (Nat.le_add_right ..)) b

theorem retiredTree (base : f.atSite 0 (w.site t) 1)
    (first : ∀ b ≤ n, f.turnBit (w.dir (t+b))=true ↔ b=n)
    (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g:ℕ))) (u : g ≤ 8) (ng : n < g)
    (ne : i ≠ n) {l : ℕ} (h : i+l < 10) {z : Site} (d : Below (Sibling w (t+i)) l z) :
    ¬ Pair (a.site (t+(i+l))) z := by
  have e : ∃ q ≤ i, q < g ∧ away f q i (Sibling w (t+i)) := by
    by_cases c : n < i
    · exact ⟨n,c.le,ng,deferred base ((first n le_rfl).mpr rfl) c⟩
    have b := mt (first i (by omega)).mp ne
    exact ⟨i,le_rfl,by omega,beforeTurn base (by simpa using b)⟩
  obtain ⟨q,qi,qg,v⟩ := e
  have hh := retain d v qi
  rintro (e|e)
  · exact hh.notChild a0 u h qg (bitX:=false) e.symm
  exact hh.notChild a0 u h qg (bitX:=true) e.symm
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {j : Fin 44} {k : Fin 3} {m : Fin 9} {n d : ℕ} {g : List Tile}

theorem targetTurn (j d n : ℕ) (u : d < n) (h : j+1+n ≤ 46) (k : Fin 3) (r : Ticket) :
    let y := force j d n r
    ∀ b ≤ d, (firstFrame k y j).turnBit ((Event.path k y).dir (j+1+b))=true ↔ b=d := by
  intro y b hb
  have e := forced j d n r h b (by omega)
  change (if !(Event.turn y j) then !(Event.turn y (j+1+b)) else Event.turn y (j+1+b))=true ↔ b=d
  rw [←e]
  change (if !(Event.turn y j) then !(Event.turn y (j+1+b)) else Event.turn y (j+1+b))=true ↔
    Event.turn y (j+1+b)=Event.turn y j
  cases Event.turn y j <;> cases Event.turn y (j+1+b) <;> decide

def Retired (k : Fin 3) (j d : ℕ) (r x : Ticket) :=
  ∀ i, i ≠ d → ∀ l, i+l < 10 → ∀ z : Site,
    Below (Sibling (Event.path k r) (j+1+i)) l z →
    ¬Pair ((Event.path k x).site (j+1+(i+l))) z

theorem retiredPhysical (a : g ∈ filtered k n j.val m) (s : stopHere j m)
    (hd : d < generation g) (r : Ticket) (X : Bucket g.length) :
    let y := force j.val d (len (generation g) d) r
    markers k y j.val g X → ∃ q : Fin g.length,
      (g.get q) = (generation g, size (generation g)) ∧ Retired k j.val d y (X q) := by
  intro y h
  unfold stopHere at s
  obtain ⟨_,u,v⟩ := nearSlot a (by omega)
  obtain ⟨q,e⟩ := List.mem_iff_get.mp (List.mem_of_getLast? v)
  refine ⟨q,e,?_⟩
  have p := h q
  rw [e] at p
  have w : (firstFrame k y j.val).atSite (generation g)
      ((Event.path k (X q)).site (j.val+1+generation g)) (↑(1024+2^generation g:ℕ)) := by
    push_cast
    exact p
  intro i ne l low z child
  exact retiredTree (anchor k y j.val)
    (targetTurn j.val d (len (generation g) d) (by unfold len;omega) (by unfold len;omega) k r)
    w (by omega) hd ne low child
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
