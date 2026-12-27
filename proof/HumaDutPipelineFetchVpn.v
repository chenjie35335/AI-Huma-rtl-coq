From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextControl.
Import PtwControl.
From Huma Require Import HumaDutPtwNextFlush.
Import PtwFlush.
From Huma Require Import HumaDutPtwNextInflight HumaDutPtwNextValid.
From Huma Require Import HumaDutPipelineFetchPending HumaDutPipelineFetchPicked.
From Huma Require Import HumaDutPipelineFetchOccupancy.
Import PipelineFetchOccupancy.
From Huma Require Import HumaDutPipelineFetchTransition HumaDutPipelineFetchVpnEdge HumaDutStqWrite.
Import PipelineFetchVpnEdge StqWrite.
From Huma Require Import HumaDutPipelineFetchInvariant HumaDutPipelineFetchIssue HumaDutPipelineFetchConsume HumaDutPipelineFetchHold.
Module PipelineFetchVpn.
Theorem same init env s j: DutTrace.legal init env s j -> (0<j)%nat ->
 PtwValid.ready (fst(s j)) PtwValid.inst_c=true -> word (fst(s j)) 262132=word (fst(s j)) 271567.
Proof.
 destruct j;[lia|]. intros L _ V.
 pose proof (PipelineFetchInvariant.invariant init env s
  (fun d st H U C=>conj (PipelineFetchIssue.sent d st H U C)
    (fun A=>PipelineFetchIssue.noissue d st H U C (proj1 A) (proj2 A)))
  (fun d st H U C=>conj (PipelineFetchConsume.consume d st H U C)
    (fun A N=>PipelineFetchHold.hold d st H U C A N)) j L) as I.
 apply (proj2 (proj2 I ltac:(unfold busy;apply orb_true_iff;right;exact V))).
Qed.
End PipelineFetchVpn.
