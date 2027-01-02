import Uniform2754ChainOrderedProofCondition
import Uniform2754ChainOrderedProofCone
import Uniform2754ChainOrderedProofPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
section
section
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
#print axioms retiredTree
end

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
#print axioms retiredPhysical
end

section
variable {j : Fin 44} {k : Fin 3} {m : Fin 9} {n : ℕ} {g : List Tile}

def farAge (j : Fin 44) (i : ℕ) := min (43-j.val) (if i=0 then 9 else 10)
def used (g : List Tile) (i : Fin g.length) := (g.get i).1 +
  if i.val+1=g.length then 1 else 0
def fee (j : Fin 44) (g : List Tile) (i : Fin g.length) : ℚ :=
  1 / 2^(farAge j i.val-used g i)

theorem ages (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (i : Fin g.length) :
    used g i ≤ farAge j i.val ∧ j.val+1+used g i ≤ 43 ∧ farAge j i.val ≤ 10 := by
  unfold ordered at h
  rw [if_pos hi] at h
  have x := (nearSlot a (by omega)).1
  have z := ((mem_filter.mp a).2.1 _ (List.get_mem g i)).1
  unfold used farAge
  split_ifs <;> omega

def reads (j : Fin 44) (k : Fin 3) (r : Ticket) (g : List Tile)
    (B : Bool) (i : Fin g.length) (x : Ticket) :=
  Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i) x ∧
    (i.val+1=g.length → Event.turn x (j.val+1+(g.get i).1)=B)

theorem readsFree (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool) (i : Fin g.length) :
    Exposed k (j.val+1+used g i) (reads j k r g B i) := by
  have u := (ages h lo hi a i).2.1
  unfold used at *
  intro c hc l x b e
  obtain ⟨p,q⟩ := e
  refine ⟨?_,?_⟩
  · unfold Reentry.Uniform2754.HighSource.occupied
    rw [Wide.start _ _ _ _ (by omega) (by omega)]
    exact p
  intro v
  rw [if_pos v] at hc
  rw [Wide.before _ _ _ (by omega) (by omega)]
  exact q v

theorem reuseFee (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (H : Fin g.length → Ticket → Prop)
    (free : ∀ i, Exposed k (j.val+1+used g i) (H i))
    (S : Finset (Fin g.length)) (t : Fin g.length → ℕ) (x : Fin g.length → Site)
    (time : ∀ i ∈ S, j.val+1+farAge j i.val ≤ t i ∧ t i ≤ 46) :
    probability (fun X => Reentry.Uniform2754.HighSource.history H X ∧
      ∀ i ∈ S, (Event.path k (X i)).site (t i)=x i) ≤
    probability (Reentry.Uniform2754.HighSource.history H) * ∏ i ∈ S, fee j g i := by
  let P := fun i y => (Event.path k y).site (t i)=x i
  refine le_trans ?_ (historyHit S S (Subset.refl _) H P (fee j g) ?_)
  · apply probMono
    intro X e
    refine ⟨e.1, ?_⟩
    intro i hi
    have add (Q : Fin g.length → Ticket → Prop) (q : Q i (X i)) : i ∈ liveSet S Q X := mem_filter.mpr ⟨hi,q⟩
    exact add P (e.2 i hi)
  intro i hS
  obtain ⟨l,u⟩ := time i hS
  obtain ⟨s,_,b⟩ := ages h lo hi a i
  apply le_trans (pointAfter (free i) (by omega) u (x i))
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  unfold fee
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)
#print axioms reuseFee
end

variable {j : Fin 44} {k : Fin 3} {m : Fin 9} {n : ℕ} {g : List Tile}

theorem paidBit (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool) (i : Fin g.length) :
    let U := Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i)
    probability (fun x => U x ∧ Event.turn x (j.val+1+(g.get i).1) = B) ≤
      probability U * (1/2) := by
  intro U
  have e := inTime a _ (List.get_mem g i)
  have free : Exposed k (j.val+1+(g.get i).1) U := by
    intro c hc l x b p
    unfold U Reentry.Uniform2754.HighSource.occupied
    rw [Wide.start _ _ _ _ hc (by omega)]
    exact p
  by_cases ex : ∃ y, U y
  · obtain ⟨y,h⟩ := ex
    exact bitAfter free (by omega) ((Event.path k y).site (j.val+1+(g.get i).1))
      (fun x hx => FrameOf.siteUnique (show (firstFrame k r j.val).atSite (g.get i).1 _ _ from hx) h) B
  have no := not_exists.mp ex
  simp [probability,no,Masks.ind,avgConst]

theorem paidHistory (a : g ∈ filtered k n j.val m) (size : 0 < g.length)
    (r : Ticket) (B : Bool) :
    probability (Reentry.Uniform2754.HighSource.history (reads j k r g B)) ≤
      probability (markers k r j.val g) * (1/2) := by
  let q : Fin g.length := ⟨g.length-1,by omega⟩
  have ql : q.val+1=g.length := by unfold q; simp;omega
  let H := fun i : Fin g.length => Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i)
  let P := fun (i : Fin g.length) x => Event.turn x (j.val+1+(g.get i).1)=B
  have h := historyHit {q} {q} (Subset.refl _) H P (fun _ => 1/2)
      (fun i _ => paidBit a r B i)
  rw [prod_singleton] at h
  refine le_trans ?_ h
  apply probMono
  intro X e
  refine ⟨fun i => (e i).1,?_⟩
  intro i hi
  have add (Q : Fin g.length → Ticket → Prop) (v : Q i (X i)) : i ∈ liveSet {q} Q X :=
    mem_filter.mpr ⟨hi,v⟩
  exact add P ((e i).2 (by rw [mem_singleton.mp hi]; exact ql))

theorem paidReuse (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool)
    (S : Finset (Fin g.length)) (t : Fin g.length → ℕ) (x : Fin g.length → Site)
    (time : ∀ i ∈ S, j.val+1+farAge j i.val ≤ t i ∧ t i ≤ 46) :
    probability (fun X => Reentry.Uniform2754.HighSource.history (reads j k r g B) X ∧
      ∀ i ∈ S, (Event.path k (X i)).site (t i)=x i) ≤
      probability (markers k r j.val g) * (1/2) * ∏ i ∈ S, fee j g i := by
  have hm : m.val < 8 := by unfold ordered at h;rw [if_pos hi] at h;omega
  have L := (nearSlot a hm).1
  apply le_trans (reuseFee h lo hi a _ (readsFree h lo hi a r B) S t x time)
  exact mul_le_mul_of_nonneg_right (paidHistory a (by omega) r B)
    (prod_nonneg fun i _ => by unfold fee; positivity)
#print axioms paidReuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
