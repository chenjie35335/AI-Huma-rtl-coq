From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutIssueHistory HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady
 HumaDutNpcDeepLdIqOcc.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqGrant
 HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine
 HumaDutWbRobRetained.
Import ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay WbRobRetained
 NpcDeepLdIqEdge.
From Huma Require Import HumaDutPipelineLoadAgField HumaDutNpcDeepLdIqHistory.
From Huma Require Import HumaDutBus HumaDutGprOpIqPacket HumaDutMatchExtract HumaDutStqWrite
 HumaDutReclaim HumaDutLoadCore HumaDutPc HumaDutPipelineLoadBusyIssue
 HumaDutPipelineLoadBusyEdge HumaDutPipelineLoadBusyBus HumaDutPipelineLoadBusyMask.
From Huma Require Import HumaDutPipelineLoadBusyHistory HumaDutPipelineLoadBusyPins.
Module PipelineLoadBusySuffix.
Import Bus PipelineLoadBusyEdge PipelineLoadBusyBus NpcDeepLdIqHistory PipelineLoadBusyHistory
 PipelineLoadBusyPins.
(* A cancellation may be resolved at the very edge on which it blocks selection. *)
Lemma suffix (wait cancel wake:nat->bool) p j :
 (p<j)%nat ->
 (forall u,(p<=u<j)%nat -> wait (S u)=((wait u || cancel u) && negb (wake u))) ->
 (wait p || cancel p)=true -> wait j=false ->
 exists u,(p<=u<j)%nat /\ wake u=true.
Proof.
 induction j as [|j IH];intros T R C W;[lia|].
 rewrite (R j ltac:(lia)) in W.
 destruct (wake j) eqn:B;[exists j;split;[lia|exact B]|].
 rewrite andb_true_r in W.
 destruct (Nat.eq_dec p j) as [->|N];[congruence|].
 destruct (IH ltac:(lia) ltac:(intros;apply R;lia) C (proj1 (proj1 (orb_false_iff _ _) W))) as [u [P A]].
 exists u. split;[lia|exact A].
Qed.
Theorem recover init env s t l j i p :
 DutTrace.legal init env s j -> (l<6)%nat -> PipelineIssue.bound 64 active s t j i ->
 pick (fst(s(S t))) 1 (put i l)=1 ->
 (forall u,(S t<=u<j)%nat -> PipelineOccupancy.running env s u) ->
 pop (fst(s j)) i=true -> (S(S t)<=p<j)%nat ->
 (waiting (fst(s p)) i || LoadLogic.flag (fst(s p)) (id (cancel (line i))))=true ->
 exists u,(p<=u<j)%nat /\ awakened (fst(s u)) (dispatched s t l)=true.
Proof.
 intros L B [T [I R]] X Run D P C.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 refine (suffix (fun u=>waiting (fst(s u)) i)
   (fun u=>LoadLogic.flag (fst(s u)) (id (cancel (line i))))
   (fun u=>awakened (fst(s u)) (dispatched s t l)) p j ltac:(lia) _ C (open_row _ _ _ H I D)).
 intros u U.
 pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as V.
 pose proof (DutEdge.previous _ _ _ _ V) as A.
 destruct (Frame.at_edge _ _ _ _ A) as [e G].
 pose proof (proj1 (history init env s t l u i A B
  ltac:(split;[lia|split;[exact I|intros;apply R;lia]]) X ltac:(intros;apply Run;lia))) as Tag.
 pose proof (edge _ _ _ _ _ V I (proj1 (Run u ltac:(lia)))) as E. cbv zeta in E.
 rewrite (R u ltac:(lia)),(select _ _ _ G I),Tag in E. exact E.
Qed.
End PipelineLoadBusySuffix.
