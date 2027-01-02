import Uniform2754ChainRepairDecode
import Uniform2754HighSourceOrbitFirstRoleSilence
import Uniform2754ChainRepairReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Plan
variable {q z : ℕ} {b : Bucket n} {ys : OrderedOffers n} {i : Fin n}

theorem sleeping (h : viable q z 28 k x b ys) (m : i∈marksOf ys.1) :
    i ∉ Wide.Repair.direct k b x 32 := by
  have init := h.2
  rw [if_pos rfl] at init
  obtain ⟨⟨j,t⟩,ht,e⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  change j=i at e
  subst j
  obtain ⟨xs,xm,tm⟩ := List.mem_flatten.mp ht
  have hit := init.2 xs xm (i,t) tm
  obtain ⟨y,l,u,g⟩ := inGroup.hit hit
  have pos := size_pos t.j
  have mark : markAt (Event.path k (b i)) (Event.path k x) (28+t.d.val) t.j y :=
    ⟨l,by change y ≤ size t.j/2 at u;omega,g⟩
  intro a
  apply (mem_filter.mp a).2
  refine ⟨trivial,?_⟩
  intro d hd
  change y ≤ size t.j/2 at u
  exact afterSilent mark t.small (by omega) (by omega : 28+t.d.val < 32+d) (by omega)

def replayEvent (s : Shape n) (i : Fin n) (t : ℕ) :=
  Reentry.emit (loc 28 (s.2 i) t) (turnAt 28 (s.2 i) t)
    (loc 28 (origin s.1) t) (turnAt 28 (origin s.1) t)

theorem eventEq {s : Shape n} (h : s.1=readBits x 28 18)
    (u : contact k 28 x (b i) (s.2 i)) (l : (s.2 i).lag < 4)
    {t : ℕ} (lo : 32 ≤ t) (hi : t < 46) :
    replayEvent s i t = Reentry.event (Event.path k (b i)) (Event.path k x) t := by
  let z := (Event.path k x).site 28
  have p : tracks k z 28 (s.2 i) (b i) := ⟨u.1.2.1,u.2⟩
  have y : tracks k z 28 (origin s.1) x := by rw [h];exact targetTracks k x (by decide)
  have a : 28+(s.2 i).lag ≤ t := by omega
  have f : 28+(origin s.1).lag ≤ t := by unfold origin;dsimp;omega
  unfold replayEvent
  rw [p.pos a hi.le,p.dir a hi,y.pos f hi.le,y.dir f hi]
  simp only [Reentry.event,Reentry.emit,←normalStep z (by omega : 28 ≤ t),normalEq]
end Plan
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Plan
variable {q z : ℕ} {U : Finset (Fin n)} {e : Key n} {v : DrawRanks n}

def entered32 (U : Finset (Fin n)) (e : Key n) :=
  U.filter fun i => i ∉ marksOf e.1.1 ∧ i ∉ marksOf e.1.2 ∧
    (if (e.2.1.2 i).lag < 4 then ¬∀ d : ℕ,d<4 → replayEvent e.2.1 i (32+d)=.silent
      else (e.2.1.2 i).lag < 8)

theorem decode32 {x : Ticket} {b : Bucket n} {T : Finset (Fin n)}
    (h : viable q z 28 k x b e.1)
    (u : U=used 28 k x b T e.1) (y : e.2.1.1=readBits x 28 18)
    (ch : ∀ i∈U,Timing.chosen k 28 x b e.1 i (e.2.1.2 i)) :
    entered32 U e = Wide.Repair.direct k b x 32 := by
  ext i
  rw [entered32,mem_filter]
  by_cases m : i ∈ U
  · rw [and_iff_right m]
    by_cases mh : i ∈ marksOf e.1.1
    · simp [mh,sleeping h mh]
    by_cases ml : i ∈ marksOf e.1.2
    · have not := fun a => disjoint_left.mp h.1.shape.1 a ml
      simpa [ml] using not
    rw [and_iff_right mh,and_iff_right ml]
    have t := (ch i m).1.1
    by_cases l : (e.2.1.2 i).lag < 4
    · rw [if_pos l]
      have a (d : ℕ) (hd : d<4) := eventEq (s:=e.2.1) (b:=b) (i:=i)
        y (ch i m).1.2 l (t:=32+d) (by omega) (by omega)
      rw [Wide.Repair.direct,Wide.busy,mem_filter,and_iff_right (mem_univ i)]
      apply not_congr
      constructor
      · exact fun u => ⟨trivial,fun j hj => (a j hj).symm.trans (u j hj)⟩
      exact fun v j hj => (a j hj).trans (v.2 j hj)
    rw [if_neg l]
    rw [Timing.whenPaid] at t
    split at t
    · rename_i p
      have d : i∈Wide.Repair.direct k b x 28 := (mem_union.mp p.2).resolve_right mh
      rw [Timing.onTime,if_pos d] at t
      have z := t.2.1
      omega
    split at t
    · rename_i p
      have d : i∈Wide.Repair.direct k b x 32 := (mem_union.mp p).resolve_right ml
      rw [Timing.onTime,if_pos d] at t
      have z := t.2.1
      exact iff_of_true (by omega) d
    rename_i p
    have z := t.1
    exact iff_of_false (by omega) (fun w => p (mem_union.mpr (Or.inl w)))
  have d : i ∉ Wide.Repair.direct k b x 32 := by
    intro w
    apply m
    rw [u]
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl w)))))
  simp [m,d]
def ticketFee (q z B : ℕ) (U : Finset (Fin n)) (e : Key n) :=
  if B=28 then
    Wide.Repair.quote 28 q z (entries U e e.1.1).card e.1.1 *
      Wide.Repair.quote 32 q z (entered32 U e).card e.1.2
  else Wide.Repair.quote 32 q z (entries U e e.1.2).card e.1.2

theorem ticketEq (l : B=28 ∨ B=32) (h : realizedRow q z B k U v e) :
    e.2.2 = ticketFee q z B U e := by
  rcases l with rfl|rfl
  case inr => simpa [ticketFee] using (realizes32 h).2
  obtain ⟨x,b,T,_,_,h,u,c,_,y,ch,_⟩ := h
  have second := decode32 h u y (fun i m => (ch i m).2)
  subst U
  have init := h.2
  rw [if_pos rfl] at init
  have act : entries (used 28 k x b T e.1) e e.1.1 = Wide.Repair.direct k b x 28 := by
    ext i
    rw [entries,mem_filter]
    have sub (m : i∈Wide.Repair.direct k b x 28) : 28=28 ∧ i∈paidHere k x b 28 e.1.1 :=
      ⟨rfl,mem_union.mpr (Or.inl m)⟩
    constructor
    · rintro ⟨m,d,f⟩
      have u := (ch i m).2.1.1
      rw [Timing.whenPaid] at u
      split at u
      · rename_i prior
        exact (mem_union.mp prior.2).resolve_right d
      split at u
      · rw [Timing.onTime] at u
        split at u
        · have low := u.1
          omega
        obtain ⟨t,_,l⟩ := u
        omega
      have low := u.1
      omega
    intro m
    have mem : i∈used 28 k x b T e.1 := by
      rw [used,if_pos rfl]
      exact mem_union.mpr (Or.inr (sub m).2)
    have u := (ch i mem).2.1.1
    rw [Timing.whenPaid,if_pos (sub m),Timing.onTime,if_pos m] at u
    have t := u.2.1
    exact ⟨mem,disjoint_left.mp init.shape.1 m,by omega⟩
  rw [c,shares,ticketFee,if_pos rfl,if_pos rfl,act,second,init.quoteEq,h.1.quoteEq]

end Plan
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
def bitAt (a : Tape) (t : ℕ) := a ⟨45-t,by omega⟩
def motion (a : Tape) (x : Site) : ℕ → Site
  | 0 => x
  | t+1 => step (motion a x t) (bitAt a t)
def through (a : Tape) (x : Site) : Contacts.Path :=
  ⟨motion a x,bitAt a,fun _ => rfl⟩

theorem moveInjective (b : Bool) : Function.Injective fun x => step x b := by
  intro x y e
  have h := childInjective (eqChild _ _ _ _ e)
  unfold Geometry.same at h
  exact Fin.ext (by omega)

theorem travel (a : Tape) (t : ℕ) : Function.Bijective (fun x => motion a x t) := by
  apply Finite.injective_iff_bijective.mp
  induction t with
  | zero => exact fun _ _ h => h
  | succ t ih => exact fun _ _ h => ih (moveInjective (bitAt a t) h)

def backward (a : Tape) (t : ℕ) (x : Site) :=
  (Equiv.ofBijective (fun y => motion a y t) (travel a t)).symm x

theorem right (a : Tape) (t : ℕ) (x : Site) :
    (through a (backward a t x)).site t = x :=
  (Equiv.ofBijective (fun y => motion a y t) (travel a t)).apply_symm_apply x

def start (B : ℕ) (a : Tape) (v : Role) := backward a (B+v.lag) (siteAt v.offset)
def simulated (B : ℕ) (a : Tape) (v : Role) := through a (start B a v)

variable {v : Role} {s : Site} {a : Tape} {t : ℕ}

theorem turnSame (r : tracks k s B v x) (hit : exposes v.bits a ≠ 0)
    (lo : B+v.lag≤t) (hi : t<46) :
    bitAt a t=(Event.path k x).dir t := by
  have len := r.1
  have m : 45-t<v.bits.reverse.length := by rw [List.length_reverse];omega
  have u := forced hit _ m (by omega)
  rw [List.getElem_reverse] at u
  have e : v.bits.length-1-(45-t)=t-(B+v.lag) := by omega
  rw [←r.dir lo hi,turnAt,direction,List.getElem?_eq_getElem (by omega),Option.getD_some]
  unfold bitAt
  simpa only [e] using u.symm

theorem siteSame (r : tracks k s B v x) (hit : exposes v.bits a ≠ 0)
    (lo : B+v.lag≤t) (hi : t≤46) :
    (simulated B a v).site t=normal s B t ((Event.path k x).site t) := by
  induction t,lo using Nat.le_induction with
  | base =>
    rw [←r.pos le_rfl hi,simulated,start,right,loc,tsub_self,walk]
  | succ t l ih =>
    rw [Contacts.Path.follows,Contacts.Path.follows (Event.path k x),normalStep _ (by omega),
      ih (by omega)]
    exact congrArg _ (turnSame r hit l (by omega))
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
