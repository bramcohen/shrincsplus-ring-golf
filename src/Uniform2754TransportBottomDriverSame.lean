import Uniform2754TransportBottomDriverStrike
import Uniform2754TransportBottomDriverReindex
import Uniform2754TransportBottomDriverReplay
namespace Uniform2754.Compiler.Tape
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)

theorem past (e : Tape n) (j : ℕ) (same : ∀ i : Fin n, i.val < j → e i = d i) (h : j ≤ n) :
    walk w a u draw s pg g e j = walk w a u draw s pg g d j := by
  induction j with
  | zero => simp only [walk,PublicRun.run,Service.machine]
  | succ j ih =>
    let x := original (w.build a u)
    let b := install w a u draw (taped s g e)
    let c := install w a u draw (taped s g d)
    have he : (b.machine pg).run x j = (c.machine pg).run x j := ih (fun i hi => same i (by omega)) (by omega)
    change (b.machine pg).run x (j+1) = (c.machine pg).run x (j+1)
    rw [PublicRun.run,PublicRun.run,he]
    have bound : ((c.machine pg).run x j).1.2.length ≤ j := (current c pg x j).1
    generalize (c.machine pg).run x j = state at bound ⊢
    rcases state with ⟨⟨r,es⟩,v⟩
    change es.length ≤ j at bound
    have merge : (b.machine pg).merge ((r,es),v) = (c.machine pg).merge ((r,es),v) := by
      funext l
      cases r <;> simp [PublicRun.merge,Service.machine,Service.offer,b,c,install,taped]
    unfold PublicRun.step
    rw [merge]
    have hj : es.length < n := by omega
    have val := same ⟨es.length,hj⟩ (by simp;omega)
    cases r <;> simp only [Service.machine,Service.next,b,c,install,taped,dif_pos hj,val]

open Uniform2754.Menu.Transport (Cell)

def one (q : Query) : Option Cell :=
  if h : addr q < 2^512 then some ⟨addr q,h⟩ else none

theorem one_unique {q r : Query} {k : Cell} (hq : one q = some k) (hr : one r = some k) :
    q = r := by
  rcases q with ⟨b,q⟩
  rcases r with ⟨c,r⟩
  unfold one at hq hr
  split at hq <;> [skip; contradiction]
  rename_i x
  split at hr <;> [skip; contradiction]
  rename_i y
  have hb : b = 0 := by by_contra h; simp [addr,h] at x
  have hc : c = 0 := by by_contra h; simp [addr,h] at y
  subst b c
  have eq := congrArg Fin.val (Option.some.inj (hq.trans hr.symm))
  simp only [addr,if_true] at eq
  exact congrArg (fun z => (⟨0,z⟩ : Query)) (BitVec.eq_of_toNat_eq eq)

theorem read_once {D : Type} (p : Service sz D) (t : Raw sz Bool) (x : D → Label)
    (q : Query) (i j : ℕ) (lt : i < j) (k es r)
    (eq : (p.machine t).run x i = ((.ask q k,es),r)) :
    cached q ((p.machine t).run x j).1.2 ≠ none := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [PublicRun.run]
    by_cases h : i = j
    · subst j
      rw [eq]
      simp [PublicRun.step,Service.machine,Service.next,cached]
    have prev := ih (by omega)
    generalize (p.machine t).run x j = state at prev ⊢
    rcases state with ⟨⟨b,us⟩,z⟩
    change cached q us ≠ none at prev
    cases b <;> simp [PublicRun.step,Service.machine,Service.next,cached,prev]
    split <;> simp [prev]
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Uniform2754.Menu.Transport (Cell)
variable (ok : Cell → Prop)
def eligible (q : Query) : Option Cell :=
  (one q).filter fun k => decide (ok k)

def atStep (state : Session sz × (K × Coord → Bool)) :=
  (observation w a u g state).bind (eligible ok)

theorem source (state : Session sz × (K × Coord → Bool)) (k : Cell)
    (he : atStep w a u g ok state = some k) :
    ∃ q cont es r, state = ((.ask q cont,es),r) ∧
      cached q es = none ∧ one q = some k ∧ ok k ∧
      g es q (PublicRun.visible (original (w.build a u)) r) = true := by
  rcases state with ⟨⟨b,es⟩,r⟩
  cases b with
  | done | sign => contradiction
  | ask q cont =>
    refine ⟨q,cont,es,r,rfl,?_⟩
    simp only [atStep,observation] at he
    split at he
    · rename_i h
      simp only [Option.bind_some,eligible] at he
      cases e : one q with
      | none => simp [e] at he
      | some j =>
        rw [e] at he
        simp only [Option.filter] at he
        split at he
        · rename_i ho
          have ej := Option.some.inj he
          subst j
          exact ⟨h.1,rfl,of_decide_eq_true ho,h.2⟩
        contradiction
    contradiction

theorem ordered (i j : Fin n) (k : Cell)
    (hi : atStep w a u g ok (walk w a u draw s pg g d i.val) = some k)
    (hj : atStep w a u g ok (walk w a u draw s pg g d j.val) = some k) :
    i.val ≥ j.val := by
  obtain ⟨q,c,es,r,e,_,eq,_⟩ := source w a u g ok _ _ hi
  obtain ⟨q',c',es',r',e',empty,eq',_⟩ := source w a u g ok _ _ hj
  have same := one_unique eq eq'
  subst q'
  by_contra! h
  have read := read_once (install w a u draw (taped s g d)) pg
    (original (w.build a u)) q _ j.val h c es r e
  change cached q (walk w a u draw s pg g d j.val).1.2 ≠ none at read
  rw [e'] at read
  exact read empty

def plan (n : ℕ) : Exchange.Schedule Cell Answer n where
  key t i := atStep w a u g ok (walk w a u draw s pg g t i.val)
  before t v i same := by
    rw [past w a u draw s pg g v t i.val same i.isLt.le]
  distinct t i j k hi hj :=
    Fin.ext (le_antisymm (ordered w a u draw s pg g t ok j i k hj hi)
      (ordered w a u draw s pg g t ok i j k hi hj))
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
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
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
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
noncomputable section
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option exponentiation.threshold 550
set_option linter.constructorNameAsVariable false

variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K)
    (b : Base) (T U : Table) (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A}
    {choose : A → K → Menu.Half × Menu.Half}
    (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w))

def AgreesOff (a : K → Accepted) {B : Type} (u : Setup K B) :=
  ∀ k, ¬vacant w a u k → U k = T k

theorem untouched (safe : AgreesOff w T U (w.menus b T d g) (w.summary b T d g again fs)) :
    U ∈ w.historyPart b T d g again fs
      (original (w.build (w.menus b T d g) (w.summary b T d g again fs))) ∩ surroundings T := by
  let a := w.menus b T d g
  let u := w.summary b T d g again fs
  let x := original (w.build a u)
  have keep (r) (hr : w.legitimate a r) :
      w.reducedAt a u x U r = w.reducedAt a u x T r :=
    congrArg Menu.label (safe _ (fun e => e.2 r hr rfl))
  let win := w.projected_win b T d g
  let schedule := w.history b T d g again fs
  have obs : w.observes a u x T :=
    w.observed_start T b _ win schedule (fallback T b)
  simp only [mem_inter,surroundings_mem,historyPart,part,mem_filter,mem_univ,true_and]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    exact (keep _ (.inl ⟨_,chosen_examined a j,rfl⟩)).trans (obs.1 j)
  · intro r hr
    have hm := ((w.ordinary_iff a _ r).mp (List.mem_toFinset.mp hr)).1
    have mem := w.plays_sub a u schedule.reads ⟨rfl,rfl,rfl⟩ hm
    have ok : w.legitimate a r := w.valid_script _ _ _ (schedule.order.mem_iff.mp mem)
    exact (congrArg (output (w.hidden a) r) (keep r ok)).trans (obs.2 r hr)
  · intro k hk
    exact safe k (fun h => hk h.1)
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A B : Type} [Fintype K] [DecidableEq K] (w : Layout K)
    (a c : K → Accepted) (u : Setup K A) (v : Setup K B)
    (m : MatchSlots a c)
    (sel : original (w.build c v) = original (w.build a u))
    (T U : Table)

omit [Fintype K] [DecidableEq K] in
theorem unfilled (q : Query) (k : Cell) (use : selectedRegion w q) (key : one q = some k) :
    vacant w a u k ↔ ∀ o, ¬Matches w a u (original (w.build a u)) q o := by
  constructor
  · intro empty o h
    have eq : addr q = k.val := by
      unfold one at key
      split at key
      · exact congrArg Fin.val (Option.some.inj key)
      contradiction
    exact empty.2 _ (.inl ⟨o,h.1,rfl⟩) (Fin.ext (h.2.2.symm.trans eq))
  intro h
  obtain ⟨j,hj,vj⟩ := empty_key w a u q use h
  rw [Option.some.inj (key.symm.trans hj)]
  exact vj

include m sel
theorem test_same (q : Query) (use : selectedRegion w q) :
    eligible (vacant w a u) q = eligible (vacant w c v) q := by
  unfold eligible
  cases e : one q with
  | none => rfl
  | some k =>
    have t (o : Layout.Output K) : Matches w a u (original (w.build a u)) q o ↔
        Matches w c v (original (w.build c v)) q o := by
      unfold Matches
      rw [←examined_same a c m o,sel]
      refine and_congr_right fun seen => and_congr_right fun mid => ?_
      rw [mid_keys w a c u v m _ o seen mid]
    have eq : vacant w a u k ↔ vacant w c v k := by
      rw [unfilled w a u q k use e,unfilled w c v q k use e]
      exact forall_congr' fun o => not_congr (t o)
    by_cases h : vacant w a u k
    · simp [Option.filter,h,eq.mp h]
    simp [Option.filter,h,mt eq.mpr h]

theorem same_at (state : Session sz × (K × Coord → Bool)) :
    atStep w a u (gate w) (vacant w a u) state =
    atStep w c v (gate w) (vacant w c v) state := by
  rcases state with ⟨⟨r,es⟩,z⟩
  cases r with
  | done | sign => rfl
  | ask q k =>
    by_cases h : selectedRegion w q
    · by_cases fresh : cached q es = none
      · simpa only [atStep,observation,fresh,gate,h,decide_true,eq_self_iff_true,and_self,
          if_true,Option.bind_some] using test_same w a c u v m sel q h
      simp [atStep,observation,fresh]
    simp [atStep,observation,gate,h]

theorem same_walk (safe : AgreesOff w T U a u) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) {n : ℕ} (d : Tape n) (j : ℕ) :
    walk w a u (physicalDraw w a u T) s pg (gate w) d j =
    walk w c v (physicalDraw w c v U) s pg (gate w) d j := by
  have ret : Retained w c v U (physicalDraw w a u T) := by
    intro o ho mid
    have seen := (examined_same a c m o).mpr ho
    have eq : (w.build c v).cell (original (w.build c v)) (w.read o) =
        (w.build a u).cell (original (w.build a u)) (w.read o) := by
      rw [sel]
      exact Fin.ext (mid_keys w a c u v m _ o seen mid).symm
    rw [eq,safe _ (fun h => h.2 _ (.inl ⟨o,seen,rfl⟩) rfl)]
    rfl
  unfold walk
  have he := retained_run w c v U _ (taped s (gate w) d) pg ret j
  dsimp only at he
  rw [← he,sel,install_same w a c u v m]
end
end Uniform2754.Compiler.Tape
