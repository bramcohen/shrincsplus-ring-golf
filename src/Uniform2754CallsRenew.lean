import Uniform2754CallsSigner
namespace Uniform2754.Calls.Fixed
open Alias29 (S1 S2 S3)
open Alias29.U2754.Digest (Answer Place X)
open Digest (Failure Stage width)
open Hypertree (Tape Path State Instructions VisitData Program)
open Wire (Table Packet physical searchAt Unread)
open Retry (Attempt)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 87500
set_option synthInstance.maxSize 20480
set_option maxRecDepth 5000
def blend {K V : Type} (d : K → Prop) (z x : K → V) : K → V :=
 fun k => if d k then z k else x k
section
variable {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
end
abbrev Forest := (S1 X → Hypertree.Tape 0) × (S2 X → Hypertree.Tape 1) × (S3 → Hypertree.Tape 2)
abbrev World := Table × Forest
abbrev Layout := Place ↪ Wire.Place
variable (addr : Layout) (fs : List Failure)
section
variable {I J K L A B C D : Type}
 [Fintype I] [Fintype J] [Fintype K] [Fintype L]
 [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
 [Fintype A] [Fintype B] [Fintype C] [Fintype D]
 [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
end
end
end Uniform2754.Calls.Fixed
namespace Uniform2754.Calls.Fixed
open Alias29 (S1 S2 S3)
open Alias29.U2754.Digest (Answer Place X)
open Digest (Failure Stage width)
open Hypertree (Tape Path State Instructions VisitData Program)
open Wire (Table Packet physical searchAt Unread)
open Retry (Attempt)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 87500
set_option synthInstance.maxSize 20480
set_option maxRecDepth 5000
variable (addr : Layout) (fs : List Failure) (s : Place)
variable (z : World) (v : VisitData (width s) (addr s))
variable {addr} {H : Type} (d : Instructions H addr)
end
end Uniform2754.Calls.Fixed
