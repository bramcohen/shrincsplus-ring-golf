import Uniform2754ChainRepairGapPatch
import Uniform2754ChainRepairGapStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {u v : ℕ}
def finishCore (u v : ℕ) (z x : Core k) :=
  patchCore u x (patchCore v z x)

theorem finishPrefix (z x : Core k) :
    Prefix u (routeOf k x) (routeOf k (finishCore u v z x)) := patchPrefix .. 

theorem finishJoin (z x : Core k) (eq : (routeOf k x).site u=(routeOf k z).site u)
    (i : ℕ) (l : u ≤ i) (e : i<v) :
    (routeOf k (finishCore u v z x)).site i=(routeOf k z).site i ∧
    (routeOf k (finishCore u v z x)).dir i=(routeOf k z).dir i := by
  have d (t) (a : u ≤ t) (b : t<v) :
      (routeOf k (finishCore u v z x)).dir t=(routeOf k z).dir t := by
    simp [finishCore,routeOf,patchCore,not_lt.mpr a,b]
  refine ⟨?_,d i l e⟩
  induction i, l using Nat.le_induction with
  | base => exact ((finishPrefix (u:=u) (v:=v) z x).1 u le_rfl).symm.trans eq
  | succ i l ih => rw [Path.follows,Path.follows,ih (by omega),d i l (by omega)]

def tailBits (u v : ℕ) (x : Core k) : Bits (v-u) :=
  fun i => (routeOf k x).dir (u+i.val)

theorem tailCapture (z : Core k) (T : Finset (Core k)) :
    T.card  ≤  ((T.image (finishCore u v z)).card * 2^(v-u)) := by
  let f := fun x : Core k => (finishCore u v z x,tailBits u v x)
  rw [←bitCount (v-u),←card_univ,←card_product]
  apply card_le_card_of_injOn f
  · intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  intro x _ y _ h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  have fst := congrArg Prod.fst a
  refine Prod.ext fst ?_
  funext i
  by_cases m : u ≤ i.val ∧ i.val<v
  · have e := congrFun b ⟨i.val-u,by omega⟩
    simpa only [f,tailBits,Nat.add_sub_of_le m.1,routeOf,dif_pos i.isLt] using e
  have g := congrFun (congrArg Prod.snd a) i
  simp only [f,finishCore,patchCore] at g
  split_ifs at g <;> first | exact g | omega
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Paired.Forest
variable {k : Fin 3} {z x y : Core k} {b c : ℕ} {A S T : Finset (Core k)} {M : ℚ}
    {r : Choice} {g : Status}

def followsOn (b c : ℕ) (z x : Core k) :=
  (routeOf k x).site (4*b+c+1)=(routeOf k z).site (4*b+c+1)

def copied (b c : ℕ) (z x : Core k) := finishCore (4*b+c+1) (4*b+4) z x

def survives (b c : ℕ) (z x : Core k) (r : Choice) :=
  followsOn b c z x ∧ Choice.Matches (routeOf k (copied b c z x)) (routeOf k z) (4*b) r

def lifted (b c : ℕ) (z : Core k) (A : Finset (Core k)) (r : Choice) :=
  A.filter fun x => survives b c z x r

theorem survivesStable (h : Prefix (4*b+c+1) (routeOf k x) (routeOf k y))
    (p : survives b c z x r) : survives b c z y r := by
  refine ⟨(h.1 _ le_rfl).symm.trans p.1, sameRun p.2 ?_⟩
  have limit : r.shape.finalBit ≤ 4 := by
    by_cases d : r.shape=.dark
    · rw [d];exact le_rfl
    exact (Run.span (Choice.valid p.2) d).2.2
  have agree (i : ℕ) (hi : i<4*b+4) :
      (routeOf k (copied b c z x)).dir i=(routeOf k (copied b c z y)).dir i := by
    by_cases a : i<4*b+c+1
    · exact ((finishPrefix z x).2 i a).symm.trans ((h.2 i a).trans ((finishPrefix z y).2 i a))
    simp only [routeOf,copied,finishCore,patchCore,if_pos hi,if_neg a]
  refine ⟨?_,fun i hi => agree i (by omega)⟩
  intro i hi
  induction i with
  | zero => exact h.1 0 (by omega)
  | succ i ih => rw [Path.follows,Path.follows,ih (by omega),agree i (by omega)]

theorem liftBound (u : Package (routeOf k) Prod.fst (routeOf k z) S A b M g)
    (ne : T.Nonempty) (sub : T⊆S) (fit : ∀ x∈T,survives b c z x r)
    (l : (r.shape.atSlot 3).live=true)
    (hb : b<11) (mark : Bool) (ok : Available r.radius (r.shape.finalBit-1) mark) :
    let B := lifted b c z A r
    Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Slice k B
      (routeOf k z) (4*b+c) (M*cost g (Event.width k) b mark r * 2^(4*b+4-(4*b+c+1))) .centered := by
  let B := lifted b c z A r
  let D := B.image (copied b c z)
  have mem (y) (hy : y∈B) := mem_filter.mp hy
  have fits (y) (hy : y∈D) : Choice.Matches (routeOf k y) (routeOf k z) (4*b) r := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem x hx).2.2
  have subD : D⊆A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact u.stable x (mem x hx).1 _
      ⟨fun i hi => (finishPrefix z x).1 i (hi.trans (u.carry.depth.trans (by omega))),
       fun i hi => (finishPrefix z x).2 i (hi.trans_le (u.carry.depth.trans (by omega)))⟩
  obtain ⟨x,hx⟩ := ne
  have h := fit x hx
  have alive : (r.shape.atSlot 0).central=true ↔ g.live=true := by
    rw [Choice.outset h.2,(current _ _ h.2.1).1.symm,←u.carry.2.1 x (sub hx)]
    rw [(finishPrefix (u:=4*b+c+1) (v:=4*b+4) z x).1 (4*b) (by omega)];rfl
  have old := u.carry.active subD (fun y hy => by
    rw [←alive,Choice.outset (fits y hy)];exact (current _ _ (fits y hy).1).1)
  have pre : (D.card:ℚ) ≤ M*cost g (Event.width k) b mark r := by
    have p := advance (widthOK k) (show ((routeOf k z).site 0).val<Event.width k from z.1.isLt)
      (fun y h => u.width y (subD h)) hb old (Subset.refl D)
      ((show B.Nonempty from ⟨x,mem_filter.mpr ⟨u.carry.1 (sub hx),h⟩⟩).image _) fits mark ok
    exact Paired.totalHistory (widthOK k) z.1.isLt p.2
  refine ⟨?_,?_,fun _ y hy => (mem y hy).2.1,by intro e;contradiction,by intros;contradiction⟩
  · intro x hx y p
    change Prefix (4*b+c+1) _ _ at p
    refine mem_filter.mpr ⟨u.stable x (mem x hx).1 y ?_,survivesStable p (mem x hx).2⟩
    have := u.carry.depth
    exact ⟨fun i hi => p.1 i (by omega),fun i hi => p.2 i (by omega)⟩
  simp only [Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit,Nat.cast_one,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right pre (by positivity))
  exact_mod_cast tailCapture (u:=4*b+c+1) (v:=4*b+4) z B
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {z x : Core k} {b c : ℕ} {r : Choice}

def complete (b c : ℕ) (z x : Core k) :=
  if followsOn b c z x then copied b c z x else x

def Short (b c : ℕ) (z x : Core k) (r : Choice) :=
  if r.shape=.dark then
    ∀ t ≤ c,slot (routeOf k x) (routeOf k z) (4*b) t=.silent
  else r.shape.first ≤ c ∧
    if (r.shape.atSlot 3).live then survives b c z x r
    else r.shape.finalBit ≤ c+1 ∧ Choice.Matches (routeOf k x) (routeOf k z) (4*b) r

theorem completePrefix (z x : Core k) :
    Prefix (4*b+c+1) (routeOf k x) (routeOf k (complete b c z x)) := by
  unfold complete
  split
  · exact finishPrefix ..
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem currentEnd (hc : c<4) (m : Choice.Matches (routeOf k (complete b c z x))
      (routeOf k z) (4*b) r)
    (first : r.shape.first ≤ c) :
    (r.shape.atSlot 3).live=true ↔ followsOn b c z x := by
  have center : (r.run.atSlot c).live=true ↔ followsOn b c z x := by
    rw [←m.1.2 c hc,carry,sameCenter,←Nat.add_assoc,
      ←(completePrefix z x).1 _ le_rfl]
    rfl
  rw [Choice.finish m,←(current _ _ m.1).2]
  constructor
  · intro e
    apply center.mp
    rw [(current _ _ m.1).2] at e
    have v := m.1.1
    have l : r.run.first ≤ c := by
      cases r with
      | plain _ => exact first
      | muted i o t => simp [Choice.run,Run.atSlot,Event.live] at e
    cases u : r.run <;> simp only [u,Run.first,Run.atSlot,Run.valid] at v e l ⊢ <;>
      (try split_ifs at e ⊢) <;> first | rfl | contradiction | omega
  intro h
  rw [complete,if_pos h]
  unfold copied
  have q := (finishPrefix (u:=4*b+c+1) (v:=4*b+4) z x).1 _ le_rfl
  by_cases he : c=3
  · rw [show 4*(b+1)=4*b+c+1 by omega]
    exact q.symm.trans h
  obtain ⟨a,v⟩ := finishJoin (u:=4*b+c+1) (v:=4*b+4) z x h (4*b+3) (by omega) (by omega)
  rw [show 4*(b+1)=4*b+3+1 by omega,Path.follows,(routeOf k z).follows (4*b+3),a,v]

theorem shortActive (hc : c<4) (m : Choice.Matches (routeOf k (complete b c z x))
      (routeOf k z) (4*b) r) (first : r.shape.first ≤ c) : Short b c z x r := by
  have nd : r.shape≠.dark := by intro q;rw [q,Run.first] at first;omega
  rw [Short,if_neg nd]
  refine ⟨first,?_⟩
  by_cases e : followsOn b c z x
  · rw [if_pos ((currentEnd hc m first).mpr e)]
    exact ⟨e,by simpa only [complete,if_pos e] using m⟩
  rw [if_neg (mt (currentEnd hc m first).mp e)]
  have h : Choice.Matches (routeOf k x) (routeOf k z) (4*b) r := by
    simpa only [complete,if_neg e] using m
  refine ⟨?_,h⟩
  have ne : (r.run.atSlot c).live≠true := by
    change ¬ _ = true
    rw [←h.1.2 c hc,carry,sameCenter,←Nat.add_assoc];exact e
  have v := Choice.valid h
  cases r with
  | muted i o m => simp [Choice.shape,Run.first,Run.finalBit] at first ⊢;omega
  | plain r =>
    cases r <;> simp only [Choice.run,Choice.shape,Run.first,Run.finalBit,Run.atSlot,
      Run.valid] at v first ne ⊢ <;> (try split_ifs at ne) <;> first | contradiction | omega
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {z x : Core k} {b c : ℕ} {A S : Finset (Core k)}
    {M : ℚ} {r : Choice} {g : Status}

theorem reservedFirst : ∀ (i : Fin 4) (o a : Bool), ∀ r ∈ Choice.reserved i.val o a,
    r.shape.first=i.val := by decide

theorem shortSlot (v : Short b c z x r) (hc : c<4) (n : ℕ) (hn : n ≤ c) :
    slot (routeOf k x) (routeOf k z) (4*b) n=r.run.atSlot n := by
  unfold Short at v
  split at v
  · rename_i e
    rw [v n hn]
    cases r <;> simp [Choice.shape,Choice.run] at e ⊢
    rw [e];rfl
  obtain ⟨_,m⟩ := v
  split at m
  · have p := finishPrefix (u:=4*b+c+1) (v:=4*b+4) z x
    rw [←m.2.1.2 n (by omega)]
    unfold slot event copied
    rw [p.1 _ (by omega),p.2 _ (by omega)]
  exact m.2.1.2 n (by omega)

theorem shortMenu (u : Package (routeOf k) Prod.fst (routeOf k z) S A b M g)
    (hb : b<11) (hc : c<4) (m : x∈S) {l : Role}
    (hl : ∀ i o,l=some (i,o) → i.val ≤ c)
    (e : assigned (routeOf k x) (routeOf k z) (4*b) l) :
    ∃ r∈offers g (Event.width k) b (flipWord (routeOf k z) (4*b)) l,Short b c z x r := by
  let y := complete b c z x
  have q := completePrefix (b:=b) (c:=c) z x
  have t := u.carry.depth
  have sub : ({y}:Finset (Core k))⊆A := by
    rw [singleton_subset_iff]
    exact u.stable x (u.carry.1 m) y ⟨fun i h => q.1 i (by omega),fun i h => q.2 i (by omega)⟩
  have old := u.carry.active sub (by
    intro v h
    rw [mem_singleton.mp h,←u.carry.2.1 x m]
    rw [q.1 (4*b) (by omega)])
  have yrole : assigned (routeOf k y) (routeOf k z) (4*b) l := by
    rcases l with _ | ⟨i,o⟩
    · trivial
    have := hl i o rfl
    exact ⟨e.1,(q.1 _ (by omega)).symm.trans e.2⟩
  obtain ⟨i,h⟩ := Paired.cover (widthOK k)
    (show ((routeOf k z).site 0).val<Event.width k from z.1.isLt)
    (fun v h => u.width v (sub h)) hb old y (mem_singleton_self _) yrole
  obtain ⟨r,h,verified⟩ : ∃ r∈offers g (Event.width k) b (flipWord (routeOf k z) (4*b)) l,
      Choice.Matches (routeOf k y) (routeOf k z) (4*b) r :=
    ⟨_,List.get_mem _ i,(mem_filter.mp h).2⟩
  by_cases d : r.shape.first ≤ c
  · exact ⟨r,h,shortActive hc verified d⟩
  rcases l with _|⟨a,o⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    have no : g.live=false := by
      by_contra p
      simp [menu,Bool.eq_true_of_not_eq_false p,rootRuns] at hs
      obtain ⟨_,_,rfl⟩ := hs
      exact d (Nat.zero_le _)
    refine ⟨.plain .dark,by simp [offers,menu,no],?_⟩
    rw [Short,if_pos (show (Choice.plain Run.dark).shape=Run.dark from rfl)]
    intro t l
    unfold slot event
    rw [q.1 _ (by omega),q.2 _ (by omega)]
    refine (verified.1.2 t (by omega)).trans ?_
    cases s <;> simp only [Choice.shape,Choice.run,Run.first,Run.atSlot] at d ⊢ <;>
      (try split_ifs) <;> first | rfl | omega
  rw [offers] at h
  split at h
  · contradiction
  exact (d ((reservedFirst a o _ _ h).trans_le (hl a o rfl))).elim
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
