import Uniform2754TransportBottomDriverStrike
import Uniform2754TransportBottomDriverReindex
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
section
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
end Uniform2754.Compiler.Tape
