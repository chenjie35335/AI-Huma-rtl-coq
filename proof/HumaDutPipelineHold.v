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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutStqFastTypeQBHeldStage HumaDutStqFastTypeQBHeldLaunch
 HumaDutStqFastTypeQBHeldFeedback HumaDutExAluEnable HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutStqFastTypeQBHeldPacketRoute HumaDutCsrPathSerialLive HumaDutStqFastTypeQBHeldRelay
 HumaDutWbRobRetained.
Module PipelineHold.
Section Edge.
Variables d st:State.
Hypothesis H:observed d st.
Lemma clear p block : StqFastTypeQBHeldStage.setup p ->
 StqFastTypeQBHeldStage.holds p block -> flag st (id (ExAluEnable.held p))=true ->
 flag st 89879=false.
Proof.
 intros (_&_&_&V&_&_&_&_&_&_&_&_&Y&G&A) [X Z] E.
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ Z (width_of _ _ _ A) X E)) as D.
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ A (width_of _ _ _ Y) (width_of _ _ _ G) D)) as U.
 apply (CsrPathSerialLive.enabled _ _ H).
 exact (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ (L 53168 288 67) Y V ltac:(vm_compute;auto) U)).
Qed.
Lemma wired l p path f t r block :
 StqFastTypeQBHeldLaunch.circuit l p path f t r block ->
 flag st (id (ExAluEnable.held p))=true -> flag st 89879=false.
Proof. intros [W [T _]]. exact (clear _ _ (StqFastTypeQBHeldLaunch.setup _ W) T). Qed.
Import StqFastTypeQBHeldPacketRoute StqFastTypeQBHeldSelectAlu.
Theorem alu u : (u<6)%nat -> flag st (held u)=true -> flag st 89879=false.
Proof.
 intro B. destruct u as [|[|[|[|[|[|u]]]]]];try lia.
 - exact (wired _ _ _ _ _ _ _ wired0).
 - exact (wired _ _ _ _ _ _ _ wired1).
 - exact (wired _ _ _ _ _ _ _ wired2).
 - exact (wired _ _ _ _ _ _ _ wired3).
 - exact (wired _ _ _ _ _ _ _ wired4).
 - exact (wired _ _ _ _ _ _ _ wired5).
Qed.
End Edge.
Theorem interval init env s j n u k :
 DutTrace.legal init env s j -> (u<6)%nat -> StqFastTypeQBHeldRelay.prior s j n u k ->
 forall q,(k<q<j)%nat -> flag (fst(s q)) 89879=false.
Proof.
 intros L B (_&_&_&_&D&_) q Q.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [d H].
 exact (alu _ _ H u B (proj2 (D q Q))).
Qed.
End PipelineHold.
