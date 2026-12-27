From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutInput.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchPath HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl.
From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutSqNextWb.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaResult HumaDutStqProtocol
 HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBReceipt HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBFNotify HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBSuccess HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSource HumaDutStqFastTypeQBDelivered HumaDutStqFastTypeQBPayloadValid.
Module StqFastTypeQBFResponse.

Import StqFastTypeQPendingTools StqFastTypeQBPayload StqFastTypeQBPayloadAge
 StqFastTypeQBPayloadRoutes StqFastTypeQBPayloadFault StqFastTypeQBPayloadReady.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Theorem noticed start env s j i a b :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 span env s j i a b ->
 exists k r v,(a<r<k)%nat /\ (k<j)%nat /\ response env s j i r=Some v /\
 pending (fst (s k)) (qid s j i)=true.
Proof.
 intros L E N F T S0 B.
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 set (q:=qid s j i) in *. pose proof (proj1 (held _ _ _ _ _ _ _ O B)) as Q. change (0<=q<64) in Q.

 pose proof (StqFastTypeQBDDecoded.kind _ _ _ _ _ _ _ O N B) as Z.
 pose proof (eq_trans (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 B)))))) Z) as K0.
 destruct (StqFastTypeQBFNotify.past _ _ _ _ _ _ _ L E N F B K0 T) as (k&X&H&V).
 destruct B as [C [A [W G]]]. unfold qid in q. fold q in W,G.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a O ltac:(lia))) as [d M].
 assert (R:SqNextControl.fresh (fst (s a)) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ M q Q)). exists b. split;[exact W|].
   intros t K. exact (StqFastTypeQExact.unique _ _ _ _ W K). }
 destruct (StqFastTypeQBSuccess.earlier _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k O ltac:(lia)) Q (proj1 X) R
   V (or_introl H)) as [r [v [I J]]].
 exists k,r,v. exact (conj I (conj (proj2 X) (conj J H))).
Qed.

Theorem status start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst(s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 let st:=fst(s j) in let q:=qid s j i in
 StqFastTypeQBPayloadValid.available st q 21=true /\ physical st q=true.
Proof.
 intros L E N F T S0 st q. pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (lifetime _ _ _ _ _ L E N F T S0) as (a&b&B).
 destruct (noticed _ _ _ _ _ _ _ L E N F T S0 B) as (k&r&v&R&X&H&_).
 destruct (history (response env s j i) a j ltac:(exists r,v;split;[lia|exact H])) as (m&w&W).
 pose proof (StqFastTypeQBSingleControl.stable _ _ _ _ _ _ _ O N B
   (StqFastTypeQBSingleClosed.history _ _ _ _ O N F i a b B)) as K.
 destruct (StqFastTypeQBDelivered.kept _ _ _ _ _ _ _ _ _ O B W K) as [P U].
 exact (conj (proj2 U (StqFastTypeQBSource.covered _ _ _ _ _ _ _ O B m w W)) P).
Qed.
End StqFastTypeQBFResponse.
