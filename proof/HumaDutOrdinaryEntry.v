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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutModeEvent HumaDutIrqExact HumaDutIrqWinner.
Module OrdinaryEntry.
Definition clear old st := word old 89879=0 /\ IrqWinner.admits old /\ word st 99521=0.
Lemma quiet start env s j :
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let st:=fst (s (S j)) in
 Priority.event (env j) (env (S j)) old (Slots.slot (env (S j))) ->
 word old 89879=0 -> IrqWinner.admits old -> LdEnable.trap old=false /\ word st 208728=0.
Proof.
 intros L old st E F I.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (T:LdEnable.trap old=false).
 { destruct (LdEnable.trap old) eqn:D; [|reflexivity].
   pose proof (ModeEvent.flush d old H D) as B.
   unfold flag in B. fold old in B. rewrite F in B. discriminate. }
 split;[exact T|].
 unfold LdEnable.trap in T. apply orb_false_iff in T as [N _].
 destruct (Frame.at_edge _ _ _ _ L) as [q R].
 apply (LdStep.zero q st R 208728 160 14 ltac:(vm_compute;auto)).
 rewrite (LdStep.irq q st R (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
 unfold st. rewrite <- (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I). exact N.
Qed.
Lemma equivalent start env s j :
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let st:=fst (s (S j)) in
 Priority.event (env j) (env (S j)) old (Slots.slot (env (S j))) ->
 clear old st <-> LdEnable.trap old=false /\ word st 208728=0 /\
 word st 99521=0 /\ word old 89879=0.
Proof.
 intros L old st E. split.
 - intro C. destruct (quiet _ _ _ _ L E (proj1 C) (proj1 (proj2 C))) as [T R].
   exact (conj T (conj R (conj (proj2 (proj2 C)) (proj1 C)))).
 - intros [T [R [S0 F]]]. split;[exact F|]. split;[|exact S0].
   apply (proj1 (IrqExact.presence_iff _ _ _ _ _ L E)).
   unfold LdEnable.trap in T. apply orb_false_iff in T as [N _].
   destruct (Frame.at_edge _ _ _ _ L) as [q H].
   fold st old. rewrite N, <- (LdStep.irq q st H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
   unfold flag. rewrite R. reflexivity.
Qed.
End OrdinaryEntry.
