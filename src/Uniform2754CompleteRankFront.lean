import Uniform2754CompleteSuffixCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 460000
set_option Elab.async false
set_option maxRecDepth 16000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]

/-- Trade all rank words strictly before the aligned start s. -/
def front (s : ℕ) (u v : DrawRanks n) : DrawRanks n :=
  (AnyCut.refresh (s/4) u.1 v.1,fun i => AnyCut.refresh (s/4) (u.2 i) (v.2 i))

theorem frontBack (s : ℕ) (u v : DrawRanks n) :
    front s (front s u v) (front s v u) = u := by
  simp only [front,revertRank]

def insertFront (s : ℕ) (u : AnyCut.Rank) (x : Ticket) : Ticket :=
  (x.1,AnyCut.refresh (s/4) u x.2)

theorem frontTurn (s : ℕ) (u : AnyCut.Rank) (x : Ticket) :
    Event.turn (insertFront s u x) = Event.turn x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [Event.turn,decide_eq_true_eq,insertFront]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem frontOwner (k : Fin 3) (s : ℕ) (u : AnyCut.Rank) (x : Ticket) :
    Event.owner k (insertFront s u x) = Event.owner k x := by
  simp only [Event.owner,insertFront]

theorem frontPath (k : Fin 3) (s : ℕ) (u : AnyCut.Rank) (x : Ticket) :
    Event.path k (insertFront s u x) = Event.path k x := by
  simp only [Event.path,frontOwner,frontTurn]

theorem frontTapes (k : Fin 3) (s : ℕ) (u : DrawRanks n) (b : Bucket n) :
    Event.tapes k (fun i => insertFront s (u.2 i) (b i)) = Event.tapes k b := by
  simp only [Event.tapes,frontPath,frontTurn]

theorem sameLast (k : Fin 3) (s : ℕ) (u : AnyCut.Rank) (x : Ticket) :
    Event.terminal k (insertFront s u x) = Event.terminal k x := by
  have e : Event.last (insertFront s u x) = Event.last x := by
    simp only [Event.last,insertFront,AnyCut.refresh,Equiv.apply_symm_apply]
  unfold Event.terminal
  rw [e,frontPath]

theorem sameDigit {t : ℕ} (ht : s ≤ t) (u : AnyCut.Rank) (x : Ticket) :
    Event.digits (insertFront s u x) t = Event.digits x t := by
  simp only [Event.digits,insertFront,AnyCut.refresh,Equiv.apply_symm_apply,Paths.ordinary,
    if_neg (Nat.not_lt.mpr (Nat.div_le_div_right ht : s/4 ≤ t/4))]

theorem keepSuffix {x : Ticket} {b : Bucket n} (hj : j < s)
    (h : HighSource.suffix k n x j b) (u : DrawRanks n) :
    HighSource.suffix k n (insertFront s u.1 x) (s-1)
      (fun i => insertFront s (u.2 i) (b i)) := by
  constructor
  · intro t ht hi
    have lo : s ≤ t := by omega
    unfold Event.valid
    rw [frontTapes,frontPath]
    rcases h.1 t (by omega) hi with p|⟨i,m,r⟩
    · exact Or.inl p
    refine Or.inr ⟨i,m,?_⟩
    simp only [Function.comp_apply,sameDigit lo]
    exact r
  simpa only [Function.comp_def,sameLast] using h.2

theorem frontTurns (s : ℕ) (u : AnyCut.Rank) (x : Ticket) (t : ℕ) (bs : List Bool) :
    turns (insertFront s u x) t bs ↔ turns x t bs := by
  induction bs generalizing t with
  | nil => simp only [turns]
  | cons b bs ih =>
    simp only [turns,ih,frontTurn]

theorem frontContact {x y : Ticket} {v : Role} (s : ℕ) (u r : AnyCut.Rank)
    (cf : firstContact k B x y v) :
    firstContact k B (insertFront s u x) (insertFront s r y) v := by
  have eq (w : Role) : contact k B (insertFront s u x) (insertFront s r y) w ↔
      contact k B x y w := by
    unfold contact Suffix.visit
    rw [frontTurns,frontPath,frontPath]
  exact ⟨(eq v).mpr cf.1,fun w h => cf.2.1 w ((eq w).mp h),
    fun w h => cf.2.2 w ((eq w).mp h)⟩

theorem frontTape (s : ℕ) (u : AnyCut.Rank) (x : Ticket) :
    turnTape (insertFront s u x) = turnTape x := by
  funext i
  exact congrFun (frontTurn s u x) (45-i.val)

theorem frontSnd (s : ℕ) (u : AnyCut.Rank) (x : Ticket) :
    (insertFront s u x).2 = AnyCut.refresh (s/4) u x.2 := rfl

theorem frontSeeds (s B : ℕ) (u : DrawRanks n) (b : Bucket n) (vs : Fin n → Role) :
    seedsOf B (fun i => insertFront s (u.2 i) (b i)) vs = seedsOf B b vs := by
  funext i
  unfold seedsOf
  rw [frontTape]

theorem frontRound (s B : ℕ) (u : DrawRanks n) (x : Ticket) (b : Bucket n) (vs : Fin n → Role) :
    roundOf B (fun i => insertFront s (u.2 i) (b i)) (insertFront s u.1 x) vs =
      (front s u (x.2,fun i => (b i).2),turnTape x,seedsOf B b vs) := by
  unfold roundOf
  rw [frontTape,frontSeeds]
  simp only [frontSnd,front]

/-- Replace the unused rank prefix by a free draw. The path, first
contacts, and the rank words consumed by the suffix are unchanged. -/
theorem frontEvent {x : Ticket} {b : Bucket n} {vs : Fin n → Role}
    (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26)
    (cf : ∀ i, firstContact k B x (b i) (vs i)) (hj : j < s)
    (h : HighSource.suffix k n x j b) (u : DrawRanks n) :
    allEvent univ s B q f (datesFrom s) (fun i => live (play (seedsOf B b vs i))
      (goal B (turnTape x)) s)
      (front s u (x.2,fun i => (b i).2),turnTape x,seedsOf B b vs) := by
  have out := allEvent_of_suffix (q:=q) (f:=f) (k:=k) (x:=insertFront s u.1 x) (b:=fun i => insertFront s (u.2 i) (b i))
    (j:=s-1) (vs:=vs) h4 hs hB h26 (fun i => frontContact s u.1 (u.2 i) (cf i))
    (by omega) (keepSuffix hj h u)
  rw [frontRound,frontSeeds,frontTape] at out
  exact out

#print axioms frontBack
#print axioms frontEvent
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
