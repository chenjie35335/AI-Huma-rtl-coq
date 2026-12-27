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
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPtwNextData HumaDutPtwNextDPaths HumaDutStqWrite.
From Huma Require Import HumaDutPipelineDataPermPins.
From Huma Require Import HumaDutPipelineDataPermGate HumaDutPtwNextDChoice HumaDutPtwNextDSolve HumaDutPtwNextDrobCheck
 HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepStaTlbReply
 HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepStaTlbPort HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepStaTlbLane
 HumaDutNpcDeepStaTlbMode HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutNpcDeepStaTlbOne HumaDutNpcDeepLoadTlbOne
 HumaDutNpcDeepStaTlbRows HumaDutNpcDeepLoadTlbRows
 HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident
 HumaDutNpcDeepStaTlbMerge HumaDutNpcDeepLoadTlbMerge
 HumaDutNpcDeepStaTlbCache HumaDutNpcDeepLoadTlbCache
 HumaDutNpcDeepStaTlbHitWay HumaDutNpcDeepLoadTlbHitWay
 HumaDutNpcDeepStaTlbChannel HumaDutNpcDeepLoadTlbChannel
 HumaDutNpcDeepStaTlbConsumed HumaDutNpcDeepLoadTlbConsumed
 HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepLoadTlbSv32 HumaDutNpcDeepStaTlbBitmap HumaDutPtwNextDport HumaDutPtwNextDLayout
 HumaDutPipelineDataPermChosen HumaDutPipelineDataPermHistory HumaDutArbBus HumaDutResultCheck HumaDutNpcBankCheck.
Module PipelineDataPermTable.
Import PipelineDataBypassConsumed PipelineDataPermGate PipelineDataPermPins PipelineDataPermChosen.
Lemma pack d st q:observed d st -> 0<=q<64 ->
 bitSlice (ArbBus.val st (NpcDeepStaTlbRows.pack q)) 0 8=PipelineDataPermHistory.perms st q.
Proof.
 intros H Q.
 assert (T:ArbBus.valid (NpcDeepStaTlbRows.pack q)).
 { assert (A:forallb (NpcDeepStaTlbMerge.packed_ok (ResultCheck.cache NpcDeepStaTlbRows.dbmask)) (seq 0 64)=true)
     by (vm_compute;reflexivity).
   apply forallb_forall with (x:=Z.to_nat q) in A;[|apply in_seq;lia].
   unfold NpcDeepStaTlbMerge.packed_ok in A. rewrite Z2Nat.id in A by lia. exact (NpcBankCheck.bus_ok _ _ A). }
 set (k:=NpcDeepStaTlbRows.tag q+1).
 exact (ArbBus.slice _ _ _ 0 8 (Some (Tap k 8 None (ReadZero.page (NpcDeepStaTlbRows.cell_ k)) (idx (NpcDeepStaTlbRows.cell_ k))))
      H T ltac:(lia) ltac:(lia) ltac:(change (0+8<=29);lia) eq_refl).
Qed.
Definition record st i:=word st (id(PtwDport.result(chan i))).
Lemma read d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat)
 (M:NpcDeepStaTlbMode.direct st=false) (V:valid st i)
 (B:flag st (id(PtwDport.bypass(chan i)))=false):
 cached st i=true /\ exists q,0<=q<64 /\ NpcDeepStaTlbBitmap.present st q=true /\
 flags st (lane i)=PipelineDataPermHistory.perms st q /\ record st i=PtwDLayout.read st q.
Proof.
 unfold valid in V. unfold cached,bank. destruct (Nat.ltb i 4) eqn:D.
 - apply Nat.ltb_lt in D.
   set (j:=i) in *. pose proof D as J.
   assert (Eq:chan j=NpcDeepLoadTlbChannel.channel j) by (clear - J;do 4 (destruct j;[reflexivity|]);lia).
   unfold record. rewrite Eq in B |- *.
   destruct (NpcDeepLoadTlbChannel.links j J) as (_&_&_&_&A&F&G).
   pose proof B as B1.
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ G
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))) in B1.
   apply orb_false_iff in B1 as [R N].
   assert (C:NpcDeepLoadTlbPort.cached st j=true).
   { destruct (NpcDeepLoadTlbPort.cached st j) eqn:X;[reflexivity|].
     pose proof (NpcDeepLoadTlbConsumed.seen _ _ _ H U J V M X). congruence. }
   split;[exact C|].
   destruct (NpcDeepLoadTlbCache.table_hit _ _ _ H U J V M C B) as (q&Q&W&_&_&Z).
   exists q. refine (conj Q (conj (NpcDeepLoadTlbResident.current _ _ _ _ H J Q W) (conj _ Z))).
   assert (K:id(xl(lane j))=NpcDeepLoadTlbSv32.xlat j) by (clear - J;do 4 (destruct j;[reflexivity|]);lia).
   unfold flags. rewrite K,(proj1 (NpcDeepLoadTlbHitWay.exists_way _ _ _ H J C R)),(NpcDeepLoadTlbMerge.read _ _ H _ J _ Q W).
   exact (pack _ _ _ H Q).
 - apply Nat.ltb_ge in D.
   set (j:=(i-4)%nat) in *. assert (J:(j<3)%nat) by (unfold j;lia). assert (E:i=(4+j)%nat) by (unfold j;lia). rewrite E in B|-*.
   assert (Eq:chan (4+j)%nat=NpcDeepStaTlbChannel.channel j) by (clear - J;do 3 (destruct j;[reflexivity|]);lia).
   unfold record. rewrite Eq in B |- *.
   destruct (NpcDeepStaTlbChannel.links j J) as (_&_&_&_&A&F&G).
   pose proof B as B1.
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ G
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))) in B1.
   apply orb_false_iff in B1 as [R N].
   assert (C:NpcDeepStaTlbPort.cached st j=true).
   { destruct (NpcDeepStaTlbPort.cached st j) eqn:X;[reflexivity|].
     pose proof (NpcDeepStaTlbConsumed.seen _ _ _ H U J V M X). congruence. }
   split;[exact C|].
   destruct (NpcDeepStaTlbCache.table_hit _ _ _ H U J V M C B) as (q&Q&W&_&_&Z).
   exists q. refine (conj Q (conj (NpcDeepStaTlbResident.current _ _ _ _ H J Q W) (conj _ Z))).
   assert (K:id(xl(lane (4+j)%nat))=NpcDeepStaTlbSv32.xlat j) by (clear - J;do 3 (destruct j;[reflexivity|]);lia).
   unfold flags. rewrite K,(proj1 (NpcDeepStaTlbHitWay.exists_way _ _ _ H J C R)),(NpcDeepStaTlbMerge.read _ _ H _ J _ Q W).
   exact (pack _ _ _ H Q).
Qed.
End PipelineDataPermTable.
