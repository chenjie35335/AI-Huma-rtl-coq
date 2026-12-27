From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineCell.
Module PipelineOccupancy.
Include PipelineCell.
Theorem latest rows (live active:State->nat->bool) init env s k i :
 (forall j,DutTrace.legal init env s (S j) -> live (fst(s(S j))) i=true ->
 running env s j /\ (active (fst(s j)) i=true \/ live (fst(s j)) i=true)) ->
 DutTrace.legal init env s k -> (0<k)%nat -> (i<rows)%nat ->
 live (fst(s k)) i=true ->
 exists t, PipelineIssue.bound rows active s t k i /\
 active (fst(s (S t))) i=true /\
 (forall q,(S t<=q<k)%nat -> running env s q).
Proof.
 intros Prev L K I Y.
 assert (Boot:DutTrace.legal init env s 1%nat -> ~ (running env s O)).
 { intros F [P _]. rewrite (MatchPipeEdge.begin_reset _ _ _ _ F) in P. discriminate P. }
 destruct (IssueHistory.latest (DutTrace.legal init env s) (fun j=>live (fst(s j)) i)
   (fun j=>active (fst(s j)) i) (DutEdge.previous init env s)
   (running env s) Boot Prev k L K Y) as (t&T&B&A&R).
 exists t. exact (conj (conj T (conj I B)) (conj A R)).
Qed.
End PipelineOccupancy.
