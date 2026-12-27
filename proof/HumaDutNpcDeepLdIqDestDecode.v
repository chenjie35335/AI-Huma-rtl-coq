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
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge HumaDutNpcDeepRelay.
Import NpcDeepLdIqHistory NpcDeepLdSample.

From Huma Require Import HumaDutNpcDeepLdIqDestHistory HumaDutNpcDeepLdIqDestLatch HumaDutNpcDeepLdIqDestEdge
 HumaDutNpcDeepLdIqOrigin HumaDutGprOpSource HumaDutWbRobOwned HumaDutWbRobOrigin HumaDutCapture HumaDutExLoadAgUpdate HumaDutExLoadAgSelect.
Module NpcDeepLdIqDestDecode.
Import NpcDeepLdIqOrigin.
Lemma pins m : (m<8)%nat ->
 MatchExtract.seek (NpcDeepLdIqTree.bus m) 161 7 = Some (GprOpSource.tag m,0).
Proof. intro M. do 8 (destruct m;[reflexivity|]);lia. Qed.
Lemma decoded init env s t m z p:
 DutTrace.legal init env s (S t) -> (m<8)%nat ->
 NpcDeepLdIqRoute.owns (fst(s(S t))) m p ->
 NpcDeepLdIqDestEdge.same z (payload (fst(s(S t))) p) ->
 StqWrite.cut z 158 7=WbRobOwned.rename s t m.
Proof.
 intros L I O Same. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H Y]].
 destruct (Frame.at_edge _ _ _ _ L) as [a A].
 pose proof (Capture.capture _ _ _ H Y _ _ _ (proj1 (GprOpSource.metadata _ I))) as U.
 change (word (fst(s(S t))) (GprOpSource.tag m)=WbRobOwned.rename s t m) in U.
 specialize (Same NpcDeepLdIqDestEdge.Tag).
 change (MatchExtract.cut z 158 7=MatchExtract.cut (payload (fst(s(S t))) p) 158 7) in Same.
 unfold payload in Same. rewrite (NpcDeepLdIqOrigin.port _ (proj1 O)),(NpcDeepLdIqRoute.forwarded _ _ A _ _ I O),
   GprOpIqPacket.high in Same by lia.
 pose proof (proj1 (NpcDeepLdIqTree.wires _ I)) as W.
 change StqWrite.cut with MatchExtract.cut. rewrite Same. change (158+3) with 161.
 rewrite (NpcDeepLdIqTree.extract _ _ 161 7 _ _ (NpcDeepLdIqTree.well_bus _ I)
    ltac:(lia) ltac:(lia) ltac:(lia) (pins m I)),U.
 change (StqWrite.cut (WbRobOwned.rename s t m) 0 7=WbRobOwned.rename s t m).
 rewrite StqWrite.cut_zero by lia. apply Z.mod_small. exact (bitSlice_bounds 161 168 _).
Qed.
Theorem find init env s t q:DutTrace.legal init env s t -> 0<=q<64 -> (0<t)%nat ->
 ExLoadAgUpdate.accepted (fst(s t)) q=true ->
 exists h m,event env s t q (S h) m /\
 word (fst(s t)) (NpcDeepLdIqDestLatch.dest (ExLoadAgSelect.selected (fst(s t)) q))=WbRobOwned.rename s h m.
Proof.
 destruct t as [|j];[lia|]. intros L Range J0 A0.
 destruct (NpcDeepLdIqDestLatch.origin _ _ _ _ _ L Range A0) as (R&r&I&F&Q&J&Latch).
 rewrite (LdOwnerHistory.reconstructed _ _ _ _ _ L Range) in J.
 assert (K:(0<j)%nat).
 { destruct j;[|lia]. destruct L as (a&b&c&d&_&_&_&_&_&Z0&_). discriminate (Retire.unique _ _ _ _ _ R Z0). }
 destruct (NpcDeepLdIqDestHistory.source _ _ _ _ _ (DutEdge.previous _ _ _ _ L) K I F) as (h&p&T&[P A]&Y&M&Data).
 assert (B:(S(S h)<=j)%nat) by (destruct T as [i [[B _] _]];exact B).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia))) as [d H].
 destruct (NpcDeepLdIqDispatch.recover _ _ _ H P A) as (m&D&O&U&Fire).
 destruct (decode _ _ _ _ _ H (proj1 D) O M) as [X Z0].

 exists h,m. split;[|exact (eq_trans Latch (decoded _ _ _ _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia)) (proj1 D) O Data))]. unfold event. cbn [Nat.pred]. unfold number. rewrite <- U.
 split;[lia|]. exact (conj (conj D Fire) (conj (eq_trans (eq_sym X) Q) (conj (eq_trans (eq_sym Z0) J)
  (conj (conj P A) (conj T (conj Y R)))))).
Qed.
End NpcDeepLdIqDestDecode.
