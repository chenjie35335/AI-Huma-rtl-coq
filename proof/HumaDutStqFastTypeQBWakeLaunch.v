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

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchPath HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqUpdate HumaDutStqDataForward.

From Huma Require Import HumaDutWbRobCommit.
From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataSelect HumaDutStqDataIssue
 HumaDutStqStaFields HumaDutStqDataSelect HumaDutStqDataIssue HumaDutStqFastMixed.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutStqDataVersion
 HumaDutLoadHistory.

From Huma Require Import HumaDutStqFastTypeQBStdControl.

From Huma Require Import HumaDutStqDataIssue HumaDutStqDataSelect HumaDutStqDataPrf.

From Huma Require Import HumaDutStqFastTypeQBDBound.

From Huma Require Import HumaDutStqFastTypeQBDClosed HumaDutStqDataSelect HumaDutStqDataPrf.
From Huma Require Import HumaDutStqFastTypeQBDTag HumaDutStqFastMixed HumaDutStqFastHistory
 HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataTag HumaDutStqDataVersion
 HumaDutStqFastTypeQBStdControl HumaDutStqDataFold HumaDutStqDataLive HumaDutWbRobCommit.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBWakeEdge HumaDutStqFastTypeQBWakeBus HumaDutStqFastTypeQBWakeCompact HumaDutStqFastTypeQBWakeHistory.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeQBStdNormal HumaDutStqFastTypeQBFHistory.
Module StqFastTypeQBWakeLaunch.
Import LoadLogic.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBDTag StqDataVersion.
Definition accepted (s:nat->IFF) a b k :=
 flag (fst(s a)) (StqFastTypeQBWakeCompact.busy b)=false \/
 exists q,(a<=q<k)%nat /\ StqFastTypeQBWakeBus.awakened (fst(s q)) (tag s a b)=true.
Theorem dispatched start env s j i a b k p :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 span env s j i a b ->
 last (std s j i) a j k p ->
 (a<k)%nat /\ accepted s a b k.
Proof.
 intros L N F B W.
 pose proof (StqFastTypeQBFHistory.history _ _ _ _ L N F i a b B) as G.
 destruct (StqFastTypeQBDBound.actual _ _ _ _ _ _ _ k p L N B G (proj1 W) (proj1 (proj2 W))) as (P&T&t&U&X).
 subst a. pose proof (proj1 W) as Q.
 destruct X as [r [R [A V]]]. pose proof V as [[M _] [K D]]. split;[exact M|].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (StqFastTypeQBDBound.issue _ _ _ _ H K D) as (Act&Y&[Z|Z]&_).
 2:{ exfalso;exact (N (S t) b ltac:(lia) Act Y Z). }
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia))) as [e O].
 pose proof (proj1 (StqFastTypeQBStdNormal.wires _ P)) as I.
 pose proof (StqFastTypeQBWakeEdge.issued _ _ _ _ O I R A) as W0.
 destruct (StqFastTypeQBWakeHistory.reason _ _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia)) R V W0)
   as [J|(q&T0&E)].
 - destruct (StqFastTypeQBWakeCompact.gate _ _ _ _ H R K D Z J) as [Y0|Y0].
   + now left.
   + right. exists (S t). split;[lia|exact Y0].
 - right. exists q. split;[lia|exact E].
Qed.
End StqFastTypeQBWakeLaunch.
